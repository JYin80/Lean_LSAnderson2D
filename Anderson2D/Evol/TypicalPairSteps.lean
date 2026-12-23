module

public import Anderson2D.Evol.TypicalMixture

/-!
# Steps of the pair estimate (13.28) of §13.6

The deterministic and probabilistic ingredients of the proof of (13.28): Hilbert–Schmidt
inequalities for the double restriction `p_o𝖠𝒵𝖠p_x`, the maximal estimate for a vector of
coordinates frozen at the reached nodes (Doob's inequality for the compensated part and the
time sum of the drift), one Gaussian grid step of the linear observables
`c(G̃ − F)_{ab}` at a good node, and the translation covariance of the coefficients.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier
open Filter Topology

noncomputable section

namespace Anderson2D.Evol

/-! ### Hilbert–Schmidt inequalities -/

section HS

variable {ι : Type*} [Fintype ι]

/-- `∑_{ij}|M_ij|² = Tr(MMᴴ)`. -/
private theorem tps_hs_tr (M : Matrix ι ι ℂ) :
    ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = trace (M * Mᴴ) := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `|Tr(XY)| ≤ ‖X‖_HS‖Y‖_HS`. -/
private theorem tps_tr_le (X Y : Matrix ι ι ℂ) :
    ‖trace (X * Y)‖ ≤ Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
  have e : trace (X * Y) = ∑ p : ι × ι, X p.1 p.2 * Y p.2 p.1 := by
    simp only [trace, diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have e1 : ∑ p : ι × ι, ‖X p.1 p.2‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := Fintype.sum_prod_type _
  have e2 : ∑ p : ι × ι, ‖Y p.2 p.1‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [e1, e2]

/-- `‖Mᴴ‖_HS = ‖M‖_HS`. -/
private theorem tps_hs_star (M : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖Mᴴ i j‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp only [conjTranspose_apply, norm_star]
  exact Finset.sum_comm

/-- The Hilbert–Schmidt Hölder inequality `‖AB‖²_HS ≤ ‖AᴴA‖_HS‖BBᴴ‖_HS`. -/
private theorem tps_hs_mul (A B : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(A * B) i j‖ ^ 2 ≤
      Real.sqrt (∑ i, ∑ j, ‖(Aᴴ * A) i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖(B * Bᴴ) i j‖ ^ 2) := by
  have h := tps_hs_tr (A * B)
  have e : trace (A * B * (A * B)ᴴ) = trace ((Aᴴ * A) * (B * Bᴴ)) := by
    calc trace (A * B * (A * B)ᴴ) = trace (A * (B * Bᴴ * Aᴴ)) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = trace (B * Bᴴ * Aᴴ * A) := trace_mul_comm _ _
      _ = trace ((B * Bᴴ) * (Aᴴ * A)) := by simp only [Matrix.mul_assoc]
      _ = trace ((Aᴴ * A) * (B * Bᴴ)) := trace_mul_comm _ _
  rw [e] at h
  have h0 : 0 ≤ ∑ i, ∑ j, ‖(A * B) i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  calc ∑ i, ∑ j, ‖(A * B) i j‖ ^ 2 = ‖((∑ i, ∑ j, ‖(A * B) i j‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h0]
    _ = ‖trace ((Aᴴ * A) * (B * Bᴴ))‖ := by rw [h]
    _ ≤ _ := tps_tr_le _ _

/-- `‖AᴴA‖_HS = ‖AAᴴ‖_HS`. -/
private theorem tps_hs_gram (A : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(Aᴴ * A) i j‖ ^ 2 = ∑ i, ∑ j, ‖(A * Aᴴ) i j‖ ^ 2 := by
  have h1 := tps_hs_tr (Aᴴ * A)
  have h2 := tps_hs_tr (A * Aᴴ)
  have e : trace (Aᴴ * A * (Aᴴ * A)ᴴ) = trace (A * Aᴴ * (A * Aᴴ)ᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [show Aᴴ * A * (Aᴴ * A) = Aᴴ * (A * Aᴴ * A) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, ← h2] at h1
  exact_mod_cast h1

/-- An operator bound `‖P‖ ≤ c` gives `‖PQ‖²_HS ≤ c²‖Q‖²_HS`. -/
private theorem tps_hs_opmul {P : Matrix ι ι ℂ} {c : ℝ}
    (hP : ∀ x : ι → ℂ, ∑ a, ‖(P *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2) (Q : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(P * Q) i j‖ ^ 2 ≤ c ^ 2 * ∑ i, ∑ j, ‖Q i j‖ ^ 2 := by
  have hcol : ∀ j, ∑ i, ‖(P * Q) i j‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖Q i j‖ ^ 2 := fun j => by
    have h := hP (fun i => Q i j)
    have e : ∀ i, (P *ᵥ fun i => Q i j) i = (P * Q) i j := fun i => by
      simp only [mulVec, dotProduct, Matrix.mul_apply]
    simp only [e] at h
    exact h
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖Q i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hcol j

/-- `‖Q Pᴴ‖²_HS ≤ c²‖Q‖²_HS` for `‖P‖ ≤ c`. -/
private theorem tps_hs_mulop {P : Matrix ι ι ℂ} {c : ℝ}
    (hP : ∀ x : ι → ℂ, ∑ a, ‖(P *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2) (Q : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(Q * Pᴴ) i j‖ ^ 2 ≤ c ^ 2 * ∑ i, ∑ j, ‖Q i j‖ ^ 2 := by
  rw [← tps_hs_star (Q * Pᴴ), conjTranspose_mul, conjTranspose_conjTranspose, ← tps_hs_star Q]
  exact tps_hs_opmul hP Qᴴ

/-- The Gram matrix `AAᴴ` is dominated in `‖·‖_HS` by `A diag(d) Aᴴ` for real weights `d ≥ 1`. -/
private theorem tps_hs_psd [DecidableEq ι] (A : Matrix ι ι ℂ) (d : ι → ℝ) (hd : ∀ k, 1 ≤ d k) :
    ∑ i, ∑ j, ‖(A * Aᴴ) i j‖ ^ 2 ≤
      ∑ i, ∑ j, ‖(A * diagonal (fun k => (d k : ℂ)) * Aᴴ) i j‖ ^ 2 := by
  set X := A * Aᴴ with hX
  set Λ : Matrix ι ι ℂ := diagonal fun k => ((d k - 1 : ℝ) : ℂ) with hΛ
  set D := A * Λ * Aᴴ with hD
  have hsplit : A * diagonal (fun k => (d k : ℂ)) * Aᴴ = X + D := by
    have : diagonal (fun k => (d k : ℂ)) = 1 + Λ := by
      rw [hΛ, ← diagonal_one, diagonal_add]
      congr 1
      funext k
      push_cast
      ring
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  rw [hsplit]
  have hXh : Xᴴ = X := by rw [hX, conjTranspose_mul, conjTranspose_conjTranspose]
  have hΛh : Λᴴ = Λ := by
    rw [hΛ, diagonal_conjTranspose]
    congr 1
    funext k
    simp
  have hDh : Dᴴ = D := by
    rw [hD, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hΛh,
      Matrix.mul_assoc]
  -- the cross term `Tr(XD)` is real and nonnegative
  set C := Aᴴ * A with hC
  have hCh : Cᴴ = C := by rw [hC, conjTranspose_mul, conjTranspose_conjTranspose]
  have hcross : trace (X * D) = ((∑ k, (d k - 1) * ∑ j, ‖C k j‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : trace (X * D) = trace (C * C * Λ) := by
      calc trace (X * D) = trace (A * (Aᴴ * A * Λ * Aᴴ)) := by
            simp only [hX, hD, Matrix.mul_assoc]
        _ = trace (Aᴴ * A * Λ * Aᴴ * A) := trace_mul_comm _ _
        _ = trace ((C * Λ) * C) := by simp only [hC, Matrix.mul_assoc]
        _ = trace (C * (C * Λ)) := trace_mul_comm _ _
        _ = trace (C * C * Λ) := congrArg trace (Matrix.mul_assoc C C Λ).symm
    rw [e1]
    have e3 : trace (C * C * Λ) = ∑ k, (C * C) k k * ((d k - 1 : ℝ) : ℂ) := by
      simp only [trace, diag, hΛ, mul_diagonal]
    rw [e3]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : C j k = star (C k j) := by
      calc C j k = Cᴴ j k := by rw [hCh]
        _ = star (C k j) := rfl
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have key : ((∑ i, ∑ j, ‖(X + D) i j‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i, ∑ j, ‖X i j‖ ^ 2 : ℝ) : ℂ) + 2 * trace (X * D) +
        ((∑ i, ∑ j, ‖D i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [tps_hs_tr, tps_hs_tr, tps_hs_tr, conjTranspose_add, hXh, hDh, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, trace_mul_comm D X]
    ring
  rw [hcross] at key
  have key' := congrArg Complex.re key
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_im, zero_mul, sub_zero] at key'
  rw [key']
  have h0 : 0 ≤ ∑ k, (d k - 1) * ∑ j, ‖C k j‖ ^ 2 := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by linarith [hd k]) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have h1 : 0 ≤ ∑ i, ∑ j, ‖D i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

end HS

/-! ### The Schatten-four estimate of the drift -/

section Schatten

variable {ι : Type*} [Fintype ι]

/-- The adjoint of a matrix of operator norm at most `c ≥ 0` has operator norm at most `c`. -/
private theorem tps_op_star {M : Matrix ι ι ℂ} {c : ℝ}
    (hM : ∀ x : ι → ℂ, ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2) :
    ∀ x : ι → ℂ, ∑ a, ‖(Mᴴ *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  intro x
  set y := Mᴴ *ᵥ x with hy
  set S := ∑ a, ‖y a‖ ^ 2 with hS
  set Sx := ∑ a, ‖x a‖ ^ 2 with hSx
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : (S : ℂ) = star (M *ᵥ y) ⬝ᵥ x := by
    rw [star_mulVec, ← dotProduct_mulVec, ← hy]
    simp only [hS, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.conj_mul']
    rfl
  have h2 : S ≤ ∑ b, ‖(M *ᵥ y) b‖ * ‖x b‖ := by
    have : ‖(S : ℂ)‖ ≤ ∑ b, ‖(M *ᵥ y) b‖ * ‖x b‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    rwa [Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have h3 : (∑ b, ‖(M *ᵥ y) b‖ * ‖x b‖) ^ 2 ≤ (∑ b, ‖(M *ᵥ y) b‖ ^ 2) * Sx :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h5 : S * S ≤ (c ^ 2 * Sx) * S := by
    calc S * S = S ^ 2 := by ring
      _ ≤ (∑ b, ‖(M *ᵥ y) b‖ * ‖x b‖) ^ 2 := pow_le_pow_left₀ hS0 h2 2
      _ ≤ (∑ b, ‖(M *ᵥ y) b‖ ^ 2) * Sx := h3
      _ ≤ (c ^ 2 * S) * Sx := mul_le_mul_of_nonneg_right (hM y) hSx0
      _ = (c ^ 2 * Sx) * S := by ring
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h5 h0

/-- `‖u + v‖² ≤ 2‖u‖² + 2‖v‖²`. -/
private theorem tps_sq_add (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_add_le u v
  have h0 := norm_nonneg (u + v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

variable [DecidableEq ι]

/-- For a symmetric `G` and a real weight `p`, the Gram matrices `(Gp)ᴴ(Gp)` and
`(pG)(pG)ᴴ` have entries of equal modulus. -/
private theorem tps_gram_conj (G : Matrix ι ι ℂ) (hG : ∀ i j, G j i = G i j) (p : ι → ℝ)
    (i j : ι) :
    ‖((G * diagonal (fun k => (p k : ℂ)))ᴴ * (G * diagonal (fun k => (p k : ℂ)))) i j‖ =
      ‖((diagonal (fun k => (p k : ℂ)) * G) * (diagonal (fun k => (p k : ℂ)) * G)ᴴ) i j‖ := by
  have hs : (star fun k => (p k : ℂ)) = fun k => (p k : ℂ) := by
    funext k
    simp [Complex.conj_ofReal]
  have e1 : (G * diagonal (fun k => (p k : ℂ)))ᴴ * (G * diagonal (fun k => (p k : ℂ))) =
      diagonal (fun k => (p k : ℂ)) * (Gᴴ * G) * diagonal (fun k => (p k : ℂ)) := by
    rw [conjTranspose_mul, diagonal_conjTranspose, hs]
    simp only [Matrix.mul_assoc]
  have e2 : (diagonal (fun k => (p k : ℂ)) * G) * (diagonal (fun k => (p k : ℂ)) * G)ᴴ =
      diagonal (fun k => (p k : ℂ)) * (G * Gᴴ) * diagonal (fun k => (p k : ℂ)) := by
    rw [conjTranspose_mul, diagonal_conjTranspose, hs]
    simp only [Matrix.mul_assoc]
  have e3 : (Gᴴ * G) i j = star ((G * Gᴴ) i j) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG k i, hG k j]
  rw [e1, e2, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul, e3, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_star]

/-- `‖(pG)(pG)ᴴ‖²_HS ≤ κ²∑_{ij}p_i²p_j²|G_ij|²` when `|(G diag(r) Gᴴ)_ij| ≤ κ|G_ij|` with
`r ≥ 1`. -/
private theorem tps_gram_le (G : Matrix ι ι ℂ) (r p : ι → ℝ) (hr : ∀ k, 1 ≤ r k) {κ : ℝ}
    (hW : ∀ i j, ‖(G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j‖ ≤ κ * ‖G i j‖) :
    ∑ i, ∑ j, ‖((diagonal (fun k => (p k : ℂ)) * G) *
      (diagonal (fun k => (p k : ℂ)) * G)ᴴ) i j‖ ^ 2 ≤
      κ ^ 2 * ∑ i, ∑ j, p i ^ 2 * p j ^ 2 * ‖G i j‖ ^ 2 := by
  refine (tps_hs_psd _ r hr).trans ?_
  have e : ∀ i j, ((diagonal (fun k => (p k : ℂ)) * G) * diagonal (fun k => (r k : ℂ)) *
      (diagonal (fun k => (p k : ℂ)) * G)ᴴ) i j =
      (p i : ℂ) * (G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j * (p j : ℂ) := fun i j => by
    have hs : (star fun k => (p k : ℂ)) = fun k => (p k : ℂ) := by
      funext k
      simp [Complex.conj_ofReal]
    have e0 : (diagonal (fun k => (p k : ℂ)) * G) * diagonal (fun k => (r k : ℂ)) *
        (diagonal (fun k => (p k : ℂ)) * G)ᴴ = diagonal (fun k => (p k : ℂ)) *
          (G * diagonal (fun k => (r k : ℂ)) * Gᴴ) * diagonal (fun k => (p k : ℂ)) := by
      rw [conjTranspose_mul, diagonal_conjTranspose, hs]
      simp only [Matrix.mul_assoc]
    rw [e0, mul_diagonal, diagonal_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h := hW i j
  have h0 := norm_nonneg ((G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j)
  have h1 : ‖(G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j‖ ^ 2 ≤ (κ * ‖G i j‖) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  calc (|p i| * ‖(G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j‖ * |p j|) ^ 2
      = p i ^ 2 * p j ^ 2 * ‖(G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j‖ ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring
    _ ≤ p i ^ 2 * p j ^ 2 * (κ * ‖G i j‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = κ ^ 2 * (p i ^ 2 * p j ^ 2 * ‖G i j‖ ^ 2) := by ring

/-- The Schatten-four estimate behind the drift bound of (13.28): for a symmetric `G` with
`|(G diag(r) Gᴴ)_ij| ≤ κ|G_ij|`, `r ≥ 1`, `‖𝒵₀‖ ≤ c` and `‖G diag(p_x)‖ ≤ b`,
`∑_{ij}p_o(i)²p_x(j)²|(G(𝒵₀ + diag w)G)_ij|²` is at most
`2c²κ²(Ψ_oΨ_x)^{1/2} + 2κb(Ψ_oS_x)^{1/2}` with `Ψ_p = ∑_{ij}p_i²p_j²|G_ij|²` and
`S_x = ∑_k|w_k|⁴∑_j|G_kj|²p_x(j)²` (Schatten Hölder and Cauchy–Schwarz). -/
theorem typicalPairSteps_schatten (G Z0 : Matrix ι ι ℂ) (w : ι → ℂ) (po px r : ι → ℝ)
    (hG : ∀ i j, G j i = G i j) (hr : ∀ k, 1 ≤ r k) {κ c b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hW : ∀ i j, ‖(G * diagonal (fun k => (r k : ℂ)) * Gᴴ) i j‖ ≤ κ * ‖G i j‖)
    (hZ : ∀ x : ι → ℂ, ∑ a, ‖(Z0 *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2)
    (hB : ∀ x : ι → ℂ, ∑ a, ‖((G * diagonal (fun j => (px j : ℂ))) *ᵥ x) a‖ ^ 2 ≤
      b ^ 2 * ∑ a, ‖x a‖ ^ 2) :
    ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ‖(G * (Z0 + diagonal w) * G) i j‖ ^ 2 ≤
      2 * c ^ 2 * κ ^ 2 * Real.sqrt (∑ i, ∑ j, po i ^ 2 * po j ^ 2 * ‖G i j‖ ^ 2) *
        Real.sqrt (∑ i, ∑ j, px i ^ 2 * px j ^ 2 * ‖G i j‖ ^ 2) +
      2 * κ * b * Real.sqrt (∑ i, ∑ j, po i ^ 2 * po j ^ 2 * ‖G i j‖ ^ 2) *
        Real.sqrt (∑ k, ‖w k‖ ^ 4 * ∑ j, ‖G k j‖ ^ 2 * px j ^ 2) := by
  set Po : Matrix ι ι ℂ := diagonal fun k => (po k : ℂ) with hPo
  set Px : Matrix ι ι ℂ := diagonal fun k => (px k : ℂ) with hPx
  set X := Po * G with hX
  set Bm := G * Px with hBm
  set Ψo := ∑ i, ∑ j, po i ^ 2 * po j ^ 2 * ‖G i j‖ ^ 2 with hΨo
  set Ψx := ∑ i, ∑ j, px i ^ 2 * px j ^ 2 * ‖G i j‖ ^ 2 with hΨx
  set S := ∑ k, ‖w k‖ ^ 4 * ∑ j, ‖G k j‖ ^ 2 * px j ^ 2 with hS
  have hΨo0 : 0 ≤ Ψo := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hΨx0 : 0 ≤ Ψx := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have hHS0 : ∀ M : Matrix ι ι ℂ, 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := fun M =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- the Gram matrices of the two legs
  have hXX : ∑ i, ∑ j, ‖(X * Xᴴ) i j‖ ^ 2 ≤ κ ^ 2 * Ψo := tps_gram_le G r po hr hW
  have hXX' : ∑ i, ∑ j, ‖(Xᴴ * X) i j‖ ^ 2 ≤ κ ^ 2 * Ψo := by rw [tps_hs_gram]; exact hXX
  have hBB : ∑ i, ∑ j, ‖(Bm * Bmᴴ) i j‖ ^ 2 ≤ κ ^ 2 * Ψx := by
    rw [← tps_hs_gram]
    simp only [hBm, hPx, tps_gram_conj G hG px]
    exact tps_gram_le G r px hr hW
  have hsq : ∀ {u v : ℝ}, 0 ≤ v → u ≤ v ^ 2 → Real.sqrt u ≤ v := fun hv h =>
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hv)
  have hsXX : Real.sqrt (∑ i, ∑ j, ‖(Xᴴ * X) i j‖ ^ 2) ≤ κ * Real.sqrt Ψo := by
    refine hsq (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hΨo0]
    exact hXX'
  have hsBB : Real.sqrt (∑ i, ∑ j, ‖(Bm * Bmᴴ) i j‖ ^ 2) ≤ κ * Real.sqrt Ψx := by
    refine hsq (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hΨx0]
    exact hBB
  -- the part of `𝒵₀`
  have hZs := tps_op_star hZ
  have h1 : ∑ i, ∑ j, ‖(X * Z0 * Bm) i j‖ ^ 2 ≤ c ^ 2 * κ ^ 2 * Real.sqrt Ψo * Real.sqrt Ψx := by
    refine (tps_hs_mul (X * Z0) Bm).trans ?_
    have e : (X * Z0)ᴴ * (X * Z0) = Z0ᴴ * (Xᴴ * X) * Z0ᴴᴴ := by
      rw [conjTranspose_conjTranspose, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h2 : ∑ i, ∑ j, ‖((X * Z0)ᴴ * (X * Z0)) i j‖ ^ 2 ≤
        c ^ 2 * (c ^ 2 * ∑ i, ∑ j, ‖(Xᴴ * X) i j‖ ^ 2) := by
      rw [e]
      exact (tps_hs_mulop hZs _).trans (mul_le_mul_of_nonneg_left (tps_hs_opmul hZs _)
        (sq_nonneg c))
    have h3 : Real.sqrt (∑ i, ∑ j, ‖((X * Z0)ᴴ * (X * Z0)) i j‖ ^ 2) ≤
        c ^ 2 * (κ * Real.sqrt Ψo) := by
      refine hsq (by positivity) ?_
      calc _ ≤ c ^ 2 * (c ^ 2 * ∑ i, ∑ j, ‖(Xᴴ * X) i j‖ ^ 2) := h2
        _ = (c ^ 2) ^ 2 * Real.sqrt (∑ i, ∑ j, ‖(Xᴴ * X) i j‖ ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (hHS0 _)]
            ring
        _ ≤ (c ^ 2) ^ 2 * (κ * Real.sqrt Ψo) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsXX 2)
              (by positivity)
        _ = _ := by ring
    calc _ ≤ c ^ 2 * (κ * Real.sqrt Ψo) * (κ * Real.sqrt Ψx) :=
          mul_le_mul h3 hsBB (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  -- the diagonal part
  set D : Matrix ι ι ℂ := diagonal w with hD
  have hDB : ∑ i, ∑ j, ‖((D * Bm) * (D * Bm)ᴴ) i j‖ ^ 2 ≤ b ^ 2 * S := by
    set N := Bm * Bmᴴ with hN
    have hNs : ∀ k j, ‖N j k‖ = ‖N k j‖ := fun k j => by
      have : N j k = star (N k j) := by
        rw [hN]
        simp only [Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, norm_star]
    have hrow : ∀ k, ∑ j, ‖N k j‖ ^ 2 ≤ b ^ 2 * ∑ j, ‖G k j‖ ^ 2 * px j ^ 2 := fun k => by
      have e1 : ∀ j, ‖(Bm *ᵥ fun j => star (Bm k j)) j‖ = ‖N k j‖ := fun j => by
        have : N k j = star ((Bm *ᵥ fun j => star (Bm k j)) j) := by
          simp only [hN, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply,
            star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [this, norm_star]
      have e2 : ∀ j, ‖star (Bm k j)‖ ^ 2 = ‖G k j‖ ^ 2 * px j ^ 2 := fun j => by
        rw [norm_star, hBm, hPx, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      have h := hB (fun j => star (Bm k j))
      simp only [e1, e2] at h
      exact h
    have e : ∀ i j, ((D * Bm) * (D * Bm)ᴴ) i j = w i * N i j * star (w j) := fun i j => by
      rw [conjTranspose_mul, hD, diagonal_conjTranspose]
      simp only [hN, Matrix.mul_assoc, diagonal_mul]
      simp only [← Matrix.mul_assoc, mul_diagonal, Pi.star_apply]
      ring
    have hpt : ∀ i j, ‖((D * Bm) * (D * Bm)ᴴ) i j‖ ^ 2 ≤
        (‖w i‖ ^ 4 * ‖N i j‖ ^ 2 + ‖w j‖ ^ 4 * ‖N j i‖ ^ 2) / 2 := fun i j => by
      rw [e, norm_mul, norm_mul, norm_star, hNs j i]
      nlinarith [sq_nonneg (‖w i‖ ^ 2 - ‖w j‖ ^ 2), sq_nonneg ‖N i j‖, norm_nonneg (w i),
        norm_nonneg (w j)]
    have hsym : ∑ i, ∑ j, ‖w j‖ ^ 4 * ‖N j i‖ ^ 2 = ∑ i, ∑ j, ‖w i‖ ^ 4 * ‖N i j‖ ^ 2 :=
      Finset.sum_comm
    calc ∑ i, ∑ j, ‖((D * Bm) * (D * Bm)ᴴ) i j‖ ^ 2
        ≤ ∑ i, ∑ j, (‖w i‖ ^ 4 * ‖N i j‖ ^ 2 + ‖w j‖ ^ 4 * ‖N j i‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = ((∑ i, ∑ j, ‖w i‖ ^ 4 * ‖N i j‖ ^ 2) + ∑ i, ∑ j, ‖w j‖ ^ 4 * ‖N j i‖ ^ 2) / 2 := by
          rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ‖w i‖ ^ 4 * ∑ j, ‖N i j‖ ^ 2 := by
          rw [hsym, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
          simp only [Finset.mul_sum]
      _ ≤ ∑ i, ‖w i‖ ^ 4 * (b ^ 2 * ∑ j, ‖G i j‖ ^ 2 * px j ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (by positivity)
      _ = b ^ 2 * S := by
          rw [hS, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, ∑ j, ‖(X * D * Bm) i j‖ ^ 2 ≤ κ * b * Real.sqrt Ψo * Real.sqrt S := by
    rw [Matrix.mul_assoc]
    refine (tps_hs_mul X (D * Bm)).trans ?_
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => by positivity)
    have h3 : Real.sqrt (∑ i, ∑ j, ‖((D * Bm) * (D * Bm)ᴴ) i j‖ ^ 2) ≤ b * Real.sqrt S := by
      refine hsq (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt hS0]
      exact hDB
    calc _ ≤ κ * Real.sqrt Ψo * (b * Real.sqrt S) :=
          mul_le_mul hsXX h3 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  -- the sum
  have hsplit : ∀ i j, (po i : ℂ) * (G * (Z0 + diagonal w) * G) i j * (px j : ℂ) =
      (X * Z0 * Bm) i j + (X * D * Bm) i j := fun i j => by
    have e0 : Po * (G * (Z0 + diagonal w) * G) * Px = X * Z0 * Bm + X * D * Bm := by
      simp only [hX, hBm, hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.add_apply, ← e0, hPo, hPx, mul_diagonal, diagonal_mul]
  calc ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ‖(G * (Z0 + diagonal w) * G) i j‖ ^ 2
      = ∑ i, ∑ j, ‖(X * Z0 * Bm) i j + (X * D * Bm) i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← hsplit, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        ring
    _ ≤ ∑ i, ∑ j, (2 * ‖(X * Z0 * Bm) i j‖ ^ 2 + 2 * ‖(X * D * Bm) i j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => tps_sq_add _ _
    _ = 2 * (∑ i, ∑ j, ‖(X * Z0 * Bm) i j‖ ^ 2) + 2 * ∑ i, ∑ j, ‖(X * D * Bm) i j‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (c ^ 2 * κ ^ 2 * Real.sqrt Ψo * Real.sqrt Ψx) +
          2 * (κ * b * Real.sqrt Ψo * Real.sqrt S) := by gcongr
    _ = _ := by ring

end Schatten

/-! ### The bracket rates -/

section Brackets

variable {ι : Type*} [Fintype ι]

/-- `(α + β)(γ + δ) ≤ α² + β² + γ² + δ²`. -/
private theorem tps_four (α β γ δ : ℝ) : (α + β) * (γ + δ) ≤ α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 := by
  nlinarith [sq_nonneg (α + β - γ - δ), sq_nonneg (α - β), sq_nonneg (γ - δ)]

/-- The bracket rate of the column coordinates `p_o(j)(G̃ − F)_jx` in the proof of (13.28):
for symmetric `G̃`,
`η²∑_jp_j²∑_y|G̃_jy|²|G̃_yx|² ≤ 4(‖F₀p²‖² + ‖F₁p²‖² + η∑_y|F_yx|⁴ + η∑_y|(G̃ − F)_yx|⁴)`, the
norms in `μ`. -/
theorem typicalPairSteps_bracket1 (G F : Matrix ι ι ℂ) (hG : ∀ i j, G j i = G i j)
    (p : ι → ℝ) (x : ι) {η : ℝ} (hη : 0 ≤ η) :
    η ^ 2 * ∑ j, p j ^ 2 * ∑ y, ‖G j y‖ ^ 2 * ‖G y x‖ ^ 2 ≤
      4 * (η * (∑ y, (η * ∑ j, ‖F y j‖ ^ 2 * p j ^ 2) ^ 2) +
        η * (∑ y, (η * ∑ j, ‖G y j - F y j‖ ^ 2 * p j ^ 2) ^ 2) +
        η * (∑ y, ‖F y x‖ ^ 4) + η * ∑ y, ‖G y x - F y x‖ ^ 4) := by
  set A0 : ι → ℝ := fun y => η * ∑ j, ‖F y j‖ ^ 2 * p j ^ 2 with hA0
  set A1 : ι → ℝ := fun y => η * ∑ j, ‖G y j - F y j‖ ^ 2 * p j ^ 2 with hA1
  have hGF : ∀ i j, ‖G i j‖ ^ 2 ≤ 2 * ‖F i j‖ ^ 2 + 2 * ‖G i j - F i j‖ ^ 2 := fun i j => by
    have := tps_sq_add (F i j) (G i j - F i j)
    rwa [add_sub_cancel] at this
  have hrow : ∀ y, η * ∑ j, p j ^ 2 * ‖G j y‖ ^ 2 ≤ 2 * (A0 y + A1 y) := fun y => by
    calc η * ∑ j, p j ^ 2 * ‖G j y‖ ^ 2
        ≤ η * ∑ j, p j ^ 2 * (2 * ‖F y j‖ ^ 2 + 2 * ‖G y j - F y j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
            rw [← hG j y]
            exact mul_le_mul_of_nonneg_left (hGF y j) (sq_nonneg _)) hη
      _ = 2 * (A0 y + A1 y) := by
          simp only [hA0, hA1, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  have e : η ^ 2 * ∑ j, p j ^ 2 * ∑ y, ‖G j y‖ ^ 2 * ‖G y x‖ ^ 2 =
      η * ∑ y, (η * ∑ j, p j ^ 2 * ‖G j y‖ ^ 2) * ‖G y x‖ ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hpt : ∀ y, (η * ∑ j, p j ^ 2 * ‖G j y‖ ^ 2) * ‖G y x‖ ^ 2 ≤
      4 * (A0 y ^ 2 + A1 y ^ 2 + ‖F y x‖ ^ 4 + ‖G y x - F y x‖ ^ 4) := fun y => by
    have h1 := hrow y
    have h2 := hGF y x
    have h3 : 0 ≤ ‖G y x‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ A0 y + A1 y := by
      simp only [hA0, hA1]
      positivity
    calc (η * ∑ j, p j ^ 2 * ‖G j y‖ ^ 2) * ‖G y x‖ ^ 2
        ≤ (2 * (A0 y + A1 y)) * (2 * ‖F y x‖ ^ 2 + 2 * ‖G y x - F y x‖ ^ 2) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = 4 * ((A0 y + A1 y) * (‖F y x‖ ^ 2 + ‖G y x - F y x‖ ^ 2)) := by ring
      _ ≤ 4 * (A0 y ^ 2 + A1 y ^ 2 + (‖F y x‖ ^ 2) ^ 2 + (‖G y x - F y x‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (tps_four _ _ _ _) (by norm_num)
      _ = _ := by ring
  calc η * ∑ y, (η * ∑ j, p j ^ 2 * ‖G j y‖ ^ 2) * ‖G y x‖ ^ 2
      ≤ η * ∑ y, 4 * (A0 y ^ 2 + A1 y ^ 2 + ‖F y x‖ ^ 4 + ‖G y x - F y x‖ ^ 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) hη
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        ring

/-- The bracket rate of the coordinates `p_o(i)(G̃ − F)_ij p_x(j)` in the proof of (13.28): for
symmetric `G̃`, `η³∑_{ij}p_o(i)²p_x(j)²∑_y|G̃_iy|²|G̃_yj|²` is at most
`4(‖F₀p_o²‖² + ‖F₁p_o²‖² + ‖F₀p_x²‖² + ‖F₁p_x²‖²)`, the norms in `μ`. -/
theorem typicalPairSteps_bracket2 (G F : Matrix ι ι ℂ) (hG : ∀ i j, G j i = G i j)
    (po px : ι → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    η ^ 3 * ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ∑ y, ‖G i y‖ ^ 2 * ‖G y j‖ ^ 2 ≤
      4 * (η * (∑ y, (η * ∑ j, ‖F y j‖ ^ 2 * po j ^ 2) ^ 2) +
        η * (∑ y, (η * ∑ j, ‖G y j - F y j‖ ^ 2 * po j ^ 2) ^ 2) +
        η * (∑ y, (η * ∑ j, ‖F y j‖ ^ 2 * px j ^ 2) ^ 2) +
        η * ∑ y, (η * ∑ j, ‖G y j - F y j‖ ^ 2 * px j ^ 2) ^ 2) := by
  have hGF : ∀ i j, ‖G i j‖ ^ 2 ≤ 2 * ‖F i j‖ ^ 2 + 2 * ‖G i j - F i j‖ ^ 2 := fun i j => by
    have := tps_sq_add (F i j) (G i j - F i j)
    rwa [add_sub_cancel] at this
  have hrow : ∀ (p : ι → ℝ) y, η * ∑ j, p j ^ 2 * ‖G y j‖ ^ 2 ≤
      2 * (η * (∑ j, ‖F y j‖ ^ 2 * p j ^ 2) + η * ∑ j, ‖G y j - F y j‖ ^ 2 * p j ^ 2) :=
    fun p y => by
      calc η * ∑ j, p j ^ 2 * ‖G y j‖ ^ 2
          ≤ η * ∑ j, p j ^ 2 * (2 * ‖F y j‖ ^ 2 + 2 * ‖G y j - F y j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hGF y j) (sq_nonneg _)) hη
        _ = _ := by
            simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
  have e : η ^ 3 * ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ∑ y, ‖G i y‖ ^ 2 * ‖G y j‖ ^ 2 =
      η * ∑ y, (η * ∑ i, po i ^ 2 * ‖G y i‖ ^ 2) * (η * ∑ j, px j ^ 2 * ‖G y j‖ ^ 2) := by
    have h1 : η ^ 3 * ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ∑ y, ‖G i y‖ ^ 2 * ‖G y j‖ ^ 2 =
        ∑ i, ∑ j, ∑ y, η ^ 3 * (po i ^ 2 * px j ^ 2 * (‖G i y‖ ^ 2 * ‖G y j‖ ^ 2)) := by
      simp only [Finset.mul_sum]
    have h2 : η * ∑ y, (η * ∑ i, po i ^ 2 * ‖G y i‖ ^ 2) * (η * ∑ j, px j ^ 2 * ‖G y j‖ ^ 2) =
        ∑ y, ∑ i, ∑ j, η ^ 3 * (po i ^ 2 * px j ^ 2 * (‖G i y‖ ^ 2 * ‖G y j‖ ^ 2)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hG y i]
      ring
    rw [h1, h2]
    calc ∑ i, ∑ j, ∑ y, η ^ 3 * (po i ^ 2 * px j ^ 2 * (‖G i y‖ ^ 2 * ‖G y j‖ ^ 2))
        = ∑ i, ∑ y, ∑ j, η ^ 3 * (po i ^ 2 * px j ^ 2 * (‖G i y‖ ^ 2 * ‖G y j‖ ^ 2)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [e]
  have hpt : ∀ y, (η * ∑ i, po i ^ 2 * ‖G y i‖ ^ 2) * (η * ∑ j, px j ^ 2 * ‖G y j‖ ^ 2) ≤
      4 * ((η * ∑ j, ‖F y j‖ ^ 2 * po j ^ 2) ^ 2 +
        (η * ∑ j, ‖G y j - F y j‖ ^ 2 * po j ^ 2) ^ 2 +
        (η * ∑ j, ‖F y j‖ ^ 2 * px j ^ 2) ^ 2 +
        (η * ∑ j, ‖G y j - F y j‖ ^ 2 * px j ^ 2) ^ 2) := fun y => by
    have h1 := hrow po y
    have h2 := hrow px y
    have h3 : 0 ≤ η * ∑ j, px j ^ 2 * ‖G y j‖ ^ 2 := by positivity
    have h4 : 0 ≤ η * (∑ j, ‖F y j‖ ^ 2 * po j ^ 2) + η * ∑ j, ‖G y j - F y j‖ ^ 2 * po j ^ 2 := by
      positivity
    calc _ ≤ (2 * (η * (∑ j, ‖F y j‖ ^ 2 * po j ^ 2) + η * ∑ j, ‖G y j - F y j‖ ^ 2 * po j ^ 2)) *
          (2 * (η * (∑ j, ‖F y j‖ ^ 2 * px j ^ 2) + η * ∑ j, ‖G y j - F y j‖ ^ 2 * px j ^ 2)) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = 4 * ((η * (∑ j, ‖F y j‖ ^ 2 * po j ^ 2) + η * ∑ j, ‖G y j - F y j‖ ^ 2 * po j ^ 2) *
          (η * (∑ j, ‖F y j‖ ^ 2 * px j ^ 2) + η * ∑ j, ‖G y j - F y j‖ ^ 2 * px j ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tps_four _ _ _ _) (by norm_num)
  calc _ ≤ η * ∑ y, 4 * ((η * ∑ j, ‖F y j‖ ^ 2 * po j ^ 2) ^ 2 +
        (η * ∑ j, ‖G y j - F y j‖ ^ 2 * po j ^ 2) ^ 2 +
        (η * ∑ j, ‖F y j‖ ^ 2 * px j ^ 2) ^ 2 +
        (η * ∑ j, ‖G y j - F y j‖ ^ 2 * px j ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) hη
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        ring

end Brackets

/-! ### The maximal estimate for frozen coordinates -/

section Core

/-- The product of two functions with integrable squares is integrable. -/
private theorem tps_integrable_mul {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf.mul hg) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

/-- Weighted Cauchy–Schwarz: `(∑ w c)² ≤ (∑ w)(∑ w c²)` for `w ≥ 0`. -/
private theorem tps_wcs {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * c i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * c i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * c i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * c i) = w i * c i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * c i) ^ 2 = w i * c i ^ 2 := fun i => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at h
  exact h

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

set_option maxHeartbeats 1000000 in -- Doob, the orthogonality of the increments and the drift
/-- The maximal estimate for coordinates driven by frozen increments: for weights `w ≥ 0`,
bounded increments `ξ_t` measurable for the past at `t + 1`, coordinates `x_k = ∑_{t<k} ξ_t` on
events `R_k`, and conditional means `|E[ξ_t | ℱ_t]| ≤ Δs_t d_t + e_t`, the expected maximum over
`k ≤ k₀` of `1_{R_k}∑_c w_c x_{k,c}²` is at most
`8∑_t E∑_c w_cξ_{t,c}² + 4T∑_tΔs_t E∑_c w_c d_{t,c}² + 4(∑_c w_c)(∑_t e_t)²` for `∑_tΔs_t ≤ T`
(Doob's inequality for the compensated sums and the time sum of the conditional means). -/
theorem typicalPairSteps_core (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {κ : Type} [Fintype κ] (k₀ : ℕ) (R : ℕ → Set (GridSpace ι n Ωs))
    (hR : ∀ k, MeasurableSet (R k)) (w : κ → ℝ) (hw : ∀ c, 0 ≤ w c)
    (ξ : ℕ → κ → GridSpace ι n Ωs → ℝ) (hξ : ∀ t c, Measurable[gridPast (t + 1)] (ξ t c))
    (M : ℝ) (hξM : ∀ t c ω, |ξ t c ω| ≤ M)
    (x : ℕ → κ → GridSpace ι n Ωs → ℝ) (hxm : ∀ k c, Measurable (x k c))
    (hx : ∀ k ≤ k₀, ∀ ω ∈ R k, ∀ c, x k c ω = ∑ t ∈ Finset.range k, ξ t c ω)
    (Δs e : ℕ → ℝ) (hΔ : ∀ t, 0 ≤ Δs t) (T : ℝ)
    (hT : ∑ t ∈ Finset.range k₀, Δs t ≤ T)
    (d : ℕ → κ → GridSpace ι n Ωs → ℝ)
    (hdi : ∀ t < k₀, Integrable (fun ω => ∑ c, w c * d t c ω ^ 2) (gridMeasure P))
    (hα : ∀ t < k₀, ∀ c, ∀ᵐ ω ∂(gridMeasure P),
      |(gridMeasure P)[ξ t c | gridPast t] ω| ≤ Δs t * d t c ω + e t) :
    Integrable (fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator
      (fun ω => ∑ c, w c * x k c ω ^ 2) ω) (gridMeasure P) ∧
    ∫ ω, (⨆ k : Fin (k₀ + 1), (R k).indicator (fun ω => ∑ c, w c * x k c ω ^ 2) ω)
        ∂(gridMeasure P) ≤
      8 * ∑ t ∈ Finset.range k₀, ∫ ω, ∑ c, w c * ξ t c ω ^ 2 ∂(gridMeasure P) +
        4 * T * ∑ t ∈ Finset.range k₀, Δs t * ∫ ω, ∑ c, w c * d t c ω ^ 2 ∂(gridMeasure P) +
        4 * (∑ c, w c) * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
  have : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := ι) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := ι) (n := n) P with hμ
  -- regularity of the increments and their conditional means
  have hξM' : ∀ t c, Measurable (ξ t c) := fun t c => (hξ t c).mono (gridPast_le _) le_rfl
  have hξL : ∀ t c, MemLp (ξ t c) 2 μ := fun t c =>
    MemLp.of_bound (hξM' t c).aestronglyMeasurable M (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hξM t c ω)
  have hξI : ∀ t c, Integrable (ξ t c) μ := fun t c => (hξL t c).integrable one_le_two
  set α : ℕ → κ → GridSpace ι n Ωs → ℝ := fun t c => μ[ξ t c | gridPast t] with hαdef
  have hαS : ∀ t c, StronglyMeasurable[gridPast t] (α t c) := fun t c =>
    stronglyMeasurable_condExp
  have hαM : ∀ t c, Measurable (α t c) := fun t c =>
    ((hαS t c).measurable).mono (gridPast_le _) le_rfl
  have hαL : ∀ t c, MemLp (α t c) 2 μ := fun t c => (hξL t c).condExp one_le_two
  have hαI : ∀ t c, Integrable (α t c) μ := fun t c => integrable_condExp
  -- the compensated sums
  set Mg : ℕ → κ → GridSpace ι n Ωs → ℝ := fun j c ω =>
    ∑ t ∈ Finset.range j, (ξ t c ω - α t c ω) with hMg
  have hMgS : ∀ j c, StronglyMeasurable[gridPast j] (Mg j c) := fun j c => by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast j
    refine (Finset.measurable_sum _ fun t ht => ?_).stronglyMeasurable
    have htj : t < j := Finset.mem_range.1 ht
    exact ((hξ t c).mono (gridPast_mono htj) le_rfl).sub
      (((hαS t c).measurable).mono (gridPast_mono htj.le) le_rfl)
  have hMgL : ∀ j c, MemLp (Mg j c) 2 μ := fun j c =>
    memLp_finsetSum _ fun t _ => (hξL t c).sub (hαL t c)
  have hMgM : ∀ j c, Measurable (Mg j c) := fun j c =>
    ((hMgS j c).measurable).mono (gridPast_le _) le_rfl
  -- the martingale property
  have hmart : ∀ c j, μ[fun ω => Mg (j + 1) c ω - Mg j c ω | gridPast (0 + j)] =ᵐ[μ] 0 := by
    intro c j
    have e : (fun ω => Mg (j + 1) c ω - Mg j c ω) = fun ω => ξ j c ω - α j c ω := by
      funext ω
      simp only [hMg, Finset.sum_range_succ, add_sub_cancel_left]
    rw [e, Nat.zero_add]
    have h1 := condExp_sub (hξI j c) (hαI j c) (gridPast j) (μ := μ)
    have h2 : μ[α j c | gridPast j] = α j c :=
      condExp_of_stronglyMeasurable (gridPast_le j) (hαS j c) (hαI j c)
    filter_upwards [h1] with ω hω
    rw [show (fun ω => ξ j c ω - α j c ω) = ξ j c - α j c from rfl, hω, Pi.sub_apply, h2]
    simp [hαdef]
  -- Doob
  have hdoob : ∀ c, ∫ ω, (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) ∂μ ≤ 4 * ∫ ω, Mg k₀ c ω ^ 2 ∂μ :=
    fun c => grid_doobL2 P 0 k₀ (fun j => Mg j c)
      (fun j => by rw [Nat.zero_add]; exact (hMgS j c).measurable)
      (fun j => (hMgL j c).integrable_sq) (hmart c)
  -- orthogonality
  have horth : ∀ c j, ∫ ω, Mg j c ω ^ 2 ∂μ ≤
      ∑ t ∈ Finset.range j, ∫ ω, ξ t c ω ^ 2 ∂μ := by
    intro c j
    induction j with
    | zero => simp [hMg]
    | succ j ih =>
      have hsplit : (fun ω => Mg (j + 1) c ω ^ 2) = fun ω => Mg j c ω ^ 2 +
          2 * (Mg j c ω * (ξ j c ω - α j c ω)) + (ξ j c ω - α j c ω) ^ 2 := by
        funext ω
        simp only [hMg, Finset.sum_range_succ]
        ring
      have hD : MemLp (fun ω => ξ j c ω - α j c ω) 2 μ := (hξL j c).sub (hαL j c)
      have hP : Integrable (fun ω => Mg j c ω * (ξ j c ω - α j c ω)) μ :=
        tps_integrable_mul (hMgM j c).aestronglyMeasurable hD.aestronglyMeasurable
          (hMgL j c).integrable_sq
          hD.integrable_sq
      have hP0 : ∫ ω, Mg j c ω * (ξ j c ω - α j c ω) ∂μ = 0 := by
        have h1 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := gridPast j)
          (hMgS j c) hP (hD.integrable one_le_two)
        have h2 : μ[fun ω => ξ j c ω - α j c ω | gridPast j] =ᵐ[μ] 0 := by
          have := hmart c j
          rw [Nat.zero_add] at this
          refine (condExp_congr_ae (ae_of_all _ fun ω => ?_)).trans this
          simp only [hMg, Finset.sum_range_succ, add_sub_cancel_left]
        rw [← integral_condExp (gridPast_le j)]
        refine (integral_congr_ae (h1.trans ?_)).trans (integral_zero _ _)
        filter_upwards [h2] with ω hω
        simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
      have hQ : ∫ ω, (ξ j c ω - α j c ω) ^ 2 ∂μ ≤ ∫ ω, ξ j c ω ^ 2 ∂μ := by
        have hA : Integrable (fun ω => α j c ω * ξ j c ω) μ :=
          tps_integrable_mul (hαM j c).aestronglyMeasurable (hξM' j c).aestronglyMeasurable
            (hαL j c).integrable_sq (hξL j c).integrable_sq
        have h1 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := gridPast j)
          (hαS j c) hA (hξI j c)
        have h3 : ∫ ω, α j c ω * ξ j c ω ∂μ = ∫ ω, α j c ω ^ 2 ∂μ := by
          rw [← integral_condExp (gridPast_le j)]
          refine integral_congr_ae (h1.trans (ae_of_all _ fun ω => ?_))
          simp only [Pi.mul_apply, hαdef]
          ring
        have e : (fun ω => (ξ j c ω - α j c ω) ^ 2) = fun ω => ξ j c ω ^ 2 -
            2 * (α j c ω * ξ j c ω) + α j c ω ^ 2 := by
          funext ω; ring
        rw [e, integral_add (f := fun ω => ξ j c ω ^ 2 - 2 * (α j c ω * ξ j c ω))
          (g := fun ω => α j c ω ^ 2) ((hξL j c).integrable_sq.sub (hA.const_mul 2))
          (hαL j c).integrable_sq, integral_sub (hξL j c).integrable_sq (hA.const_mul 2),
          integral_const_mul, h3]
        have : 0 ≤ ∫ ω, α j c ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
        linarith
      rw [hsplit, integral_add (f := fun ω => Mg j c ω ^ 2 + 2 * (Mg j c ω * (ξ j c ω - α j c ω)))
        (g := fun ω => (ξ j c ω - α j c ω) ^ 2) ((hMgL j c).integrable_sq.add (hP.const_mul 2))
        hD.integrable_sq, integral_add (f := fun ω => Mg j c ω ^ 2)
        (g := fun ω => 2 * (Mg j c ω * (ξ j c ω - α j c ω))) (hMgL j c).integrable_sq
        (hP.const_mul 2), integral_const_mul, hP0, Finset.sum_range_succ]
      linarith
  -- the uniform bound of the conditional means
  have hαall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range k₀, ∀ c,
      |α t c ω| ≤ Δs t * d t c ω + e t := by
    rw [ae_all_iff]
    intro t
    by_cases ht : t < k₀
    · have h : ∀ᵐ ω ∂μ, ∀ c, |α t c ω| ≤ Δs t * d t c ω + e t := by
        rw [ae_all_iff]
        exact fun c => hα t ht c
      filter_upwards [h] with ω hω
      exact fun _ c => hω c
    · exact ae_of_all _ fun ω h => absurd (Finset.mem_range.1 h) ht
  -- the pointwise bound
  set U : GridSpace ι n Ωs → ℝ := fun ω =>
    4 * T * (∑ t ∈ Finset.range k₀, Δs t * ∑ c, w c * d t c ω ^ 2) +
      4 * (∑ c, w c) * (∑ t ∈ Finset.range k₀, e t) ^ 2 with hU
  have hTnn : 0 ≤ T := (Finset.sum_nonneg fun t _ => hΔ t).trans hT
  have hpt : ∀ᵐ ω ∂μ, (⨆ k : Fin (k₀ + 1), (R k).indicator
      (fun ω => ∑ c, w c * x k c ω ^ 2) ω) ≤
      2 * (∑ c, w c * (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2)) + U ω := by
    filter_upwards [hαall] with ω hω
    have hu : ∀ c, 2 * (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2 ≤
        4 * T * (∑ t ∈ Finset.range k₀, Δs t * d t c ω ^ 2) +
          4 * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
      intro c
      have h1 := tps_wcs (Finset.range k₀) Δs (fun t => d t c ω) hΔ
      have h2 : (∑ t ∈ Finset.range k₀, Δs t) * ∑ t ∈ Finset.range k₀, Δs t * d t c ω ^ 2 ≤
          T * ∑ t ∈ Finset.range k₀, Δs t * d t c ω ^ 2 :=
        mul_le_mul_of_nonneg_right hT (Finset.sum_nonneg fun t _ =>
          mul_nonneg (hΔ t) (sq_nonneg _))
      rw [Finset.sum_add_distrib]
      nlinarith [sq_nonneg ((∑ t ∈ Finset.range k₀, Δs t * d t c ω) -
        ∑ t ∈ Finset.range k₀, e t)]
    refine ciSup_le fun k => ?_
    by_cases hk : ω ∈ R k
    · rw [Set.indicator_of_mem hk]
      have hsum : ∑ c, w c * x k c ω ^ 2 ≤ ∑ c, w c * (2 * (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) +
          2 * (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2) := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hw c)
        have hxk : x k c ω = Mg k c ω + ∑ t ∈ Finset.range k, α t c ω := by
          rw [hx k (Nat.lt_succ_iff.1 k.isLt) ω hk c, hMg]
          simp only [Finset.sum_sub_distrib]
          ring
        have hA : |∑ t ∈ Finset.range k, α t c ω| ≤
            ∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hsub : Finset.range (k : ℕ) ⊆ Finset.range k₀ :=
            Finset.range_subset_range.2 (Nat.lt_succ_iff.1 k.isLt)
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => abs_nonneg _).trans ?_
          exact Finset.sum_le_sum fun t ht => hω t ht c
        have hM : Mg k c ω ^ 2 ≤ ⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2 :=
          le_ciSup (f := fun j : Fin (k₀ + 1) => Mg j c ω ^ 2) (Set.finite_range _).bddAbove k
        have hA2 : (∑ t ∈ Finset.range k, α t c ω) ^ 2 ≤
            (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hA 2
        rw [hxk]
        nlinarith [sq_nonneg (Mg k c ω - ∑ t ∈ Finset.range k, α t c ω)]
      refine hsum.trans ?_
      have h2 : ∑ c, w c * (2 * (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2) ≤ U ω := by
        calc ∑ c, w c * (2 * (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2)
            ≤ ∑ c, w c * (4 * T * (∑ t ∈ Finset.range k₀, Δs t * d t c ω ^ 2) +
                4 * (∑ t ∈ Finset.range k₀, e t) ^ 2) :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hu c) (hw c)
          _ = U ω := by
              simp only [hU, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring
              · rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun c _ => by ring
      have e2 : ∑ c, w c * (2 * (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) +
          2 * (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2) =
          2 * (∑ c, w c * (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2)) +
            ∑ c, w c * (2 * (∑ t ∈ Finset.range k₀, (Δs t * d t c ω + e t)) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [e2]
      linarith
    · rw [Set.indicator_of_notMem hk]
      have h1 : 0 ≤ ∑ c, w c * (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) :=
        Finset.sum_nonneg fun c _ => mul_nonneg (hw c) ((sq_nonneg (Mg 0 c ω)).trans
          (le_ciSup (f := fun j : Fin (k₀ + 1) => Mg j c ω ^ 2) (Set.finite_range _).bddAbove 0))
      have h2 : 0 ≤ U ω := by
        simp only [hU]
        refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hTnn) (Finset.sum_nonneg
          fun t _ => mul_nonneg (hΔ t) (Finset.sum_nonneg fun c _ =>
            mul_nonneg (hw c) (sq_nonneg _)))) (mul_nonneg (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun c _ => hw c)) (sq_nonneg _))
      linarith
  -- integrability
  have hsupI : ∀ c, Integrable (fun ω => ⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) μ := by
    intro c
    have hsI : Integrable (fun ω => ∑ j : Fin (k₀ + 1), Mg j c ω ^ 2) μ :=
      integrable_finsetSum Finset.univ fun j _ => (hMgL (j : ℕ) c).integrable_sq
    refine hsI.mono' (Measurable.iSup fun j : Fin (k₀ + 1) =>
      (hMgM j c).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ ⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2 := (sq_nonneg (Mg 0 c ω)).trans
      (le_ciSup (f := fun j : Fin (k₀ + 1) => Mg j c ω ^ 2) (Set.finite_range _).bddAbove 0)
    rw [Real.norm_of_nonneg h0]
    refine ciSup_le fun j => ?_
    exact Finset.single_le_sum (f := fun j : Fin (k₀ + 1) => Mg j c ω ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hUI : Integrable U μ := by
    refine Integrable.add (Integrable.const_mul (integrable_finsetSum _ fun t ht =>
      (hdi t (Finset.mem_range.1 ht)).const_mul (Δs t)) _) (integrable_const _)
  have hRHS : Integrable (fun ω => 2 * (∑ c, w c * (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2)) + U ω) μ :=
    ((integrable_finsetSum _ fun c _ => (hsupI c).const_mul (w c)).const_mul 2).add hUI
  have hΦm : Measurable (fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator
      (fun ω => ∑ c, w c * x k c ω ^ 2) ω) :=
    Measurable.iSup fun k => (Finset.measurable_sum _ fun c _ =>
      ((hxm k c).pow_const 2).const_mul (w c)).indicator (hR k)
  have hΦ0 : ∀ ω, 0 ≤ ⨆ k : Fin (k₀ + 1), (R k).indicator
      (fun ω => ∑ c, w c * x k c ω ^ 2) ω := fun ω =>
    (Set.indicator_nonneg (fun ω _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (hw c) (sq_nonneg _)) ω).trans
      (le_ciSup (f := fun k : Fin (k₀ + 1) => (R k).indicator
        (fun ω => ∑ c, w c * x k c ω ^ 2) ω) (Set.finite_range _).bddAbove 0)
  have hΦI : Integrable (fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator
      (fun ω => ∑ c, w c * x k c ω ^ 2) ω) μ :=
    hRHS.mono' hΦm.aestronglyMeasurable (hpt.mono fun ω hω => by
      rw [Real.norm_of_nonneg (hΦ0 ω)]; exact hω)
  refine ⟨hΦI, (integral_mono_ae hΦI hRHS hpt).trans ?_⟩
  -- the expectation of the bound
  rw [integral_add ((integrable_finsetSum _ fun c _ => (hsupI c).const_mul (w c)).const_mul 2)
    hUI, integral_const_mul, integral_finsetSum _ fun c _ => (hsupI c).const_mul (w c)]
  simp only [integral_const_mul]
  have hUe : ∫ ω, U ω ∂μ = 4 * T * ∑ t ∈ Finset.range k₀, Δs t * ∫ ω, ∑ c, w c * d t c ω ^ 2 ∂μ +
      4 * (∑ c, w c) * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
    simp only [hU]
    rw [integral_add (Integrable.const_mul (integrable_finsetSum _ fun t ht =>
      (hdi t (Finset.mem_range.1 ht)).const_mul (Δs t)) _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun t ht =>
        (hdi t (Finset.mem_range.1 ht)).const_mul (Δs t)]
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hUe]
  have hM : ∑ c, w c * ∫ ω, (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) ∂μ ≤
      4 * ∑ t ∈ Finset.range k₀, ∫ ω, ∑ c, w c * ξ t c ω ^ 2 ∂μ := by
    have h1 : ∀ c, w c * ∫ ω, (⨆ j : Fin (k₀ + 1), Mg j c ω ^ 2) ∂μ ≤
        4 * (w c * ∑ t ∈ Finset.range k₀, ∫ ω, ξ t c ω ^ 2 ∂μ) := fun c => by
      have := mul_le_mul_of_nonneg_left ((hdoob c).trans
        (mul_le_mul_of_nonneg_left (horth c k₀) (by norm_num))) (hw c)
      linarith
    refine (Finset.sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum _ fun c _ => ((hξL t c).integrable_sq).const_mul (w c)]
    simp only [integral_const_mul]
  linarith

end Core

section Helpers

variable {l : ℕ} [NeZero l]

/-! ### Second derivatives along a direction -/

section Calculus

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The second derivative along `e` is the derivative along `e` of the derivative along `e`. -/
private theorem tps_iter2 {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (e : E') :
    iteratedFDeriv ℝ 2 f x (fun _ => e) = fderiv ℝ (fun y => fderiv ℝ f y e) x e := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const e)]
  simp

/-- Near a point where `f` is `C²`, `f` is differentiable. -/
private theorem tps_ev_diff {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

/-- The derivative along `e` of a `C²` function is differentiable. -/
private theorem tps_diff_dir {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (e : E') :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y e) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const e)

/-- Leibniz rule for the second derivative along `e`. -/
private theorem tps_d2_mul {u v : E' → ℂ} {x : E'} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) (e : E') :
    fderiv ℝ (fun y => fderiv ℝ (fun y => u y * v y) y e) x e =
      u x * fderiv ℝ (fun y => fderiv ℝ v y e) x e + 2 * (fderiv ℝ u x e * fderiv ℝ v x e) +
        v x * fderiv ℝ (fun y => fderiv ℝ u y e) x e := by
  have heq : (fun y => fderiv ℝ (fun y => u y * v y) y e) =ᶠ[𝓝 x]
      fun y => u y * fderiv ℝ v y e + v y * fderiv ℝ u y e := by
    filter_upwards [tps_ev_diff hu, tps_ev_diff hv] with y h1 h2
    rw [fderiv_fun_mul h1 h2]
    simp [smul_eq_mul]
  rw [heq.fderiv_eq]
  have hu1 := hu.differentiableAt (by norm_num)
  have hv1 := hv.differentiableAt (by norm_num)
  have hdu := tps_diff_dir hu e
  have hdv := tps_diff_dir hv e
  rw [fderiv_fun_add (hu1.fun_mul hdv) (hv1.fun_mul hdu), fderiv_fun_mul hu1 hdv,
    fderiv_fun_mul hv1 hdu]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The second derivative along `e` of `star ∘ f`. -/
private theorem tps_d2_star {f : E' → ℂ} {x : E'} (hf : ContDiffAt ℝ 2 f x) (e : E') :
    fderiv ℝ (fun y => fderiv ℝ (fun y => star (f y)) y e) x e =
      star (fderiv ℝ (fun y => fderiv ℝ f y e) x e) := by
  have hst : ∀ {g : E' → ℂ} {y : E'}, DifferentiableAt ℝ g y →
      fderiv ℝ (fun y => star (g y)) y = Complex.conjCLE.toContinuousLinearMap.comp
        (fderiv ℝ g y) := fun {g y} hg => by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := g y)).comp y
      hg.hasFDerivAt
    have e : (fun y => star (g y)) = ⇑Complex.conjCLE.toContinuousLinearMap ∘ g := rfl
    rw [e]
    exact h.fderiv
  have heq : (fun y => fderiv ℝ (fun y => star (f y)) y e) =ᶠ[𝓝 x]
      fun y => star (fderiv ℝ f y e) := by
    filter_upwards [tps_ev_diff hf] with y h1
    rw [hst h1]
    rfl
  rw [heq.fderiv_eq, hst (tps_diff_dir hf e)]
  rfl

/-- The derivative of `star ∘ f`. -/
private theorem tps_d1_star {f : E' → ℂ} {x : E'} (hf : DifferentiableAt ℝ f x) (e : E') :
    fderiv ℝ (fun y => star (f y)) x e = star (fderiv ℝ f x e) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp x
    hf.hasFDerivAt
  have e : (fun y => star (f y)) = ⇑Complex.conjCLE.toContinuousLinearMap ∘ f := rfl
  rw [e, h.fderiv]
  rfl

end Calculus

/-! ### The generator of products -/

section Generator

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem tps_sliceZ {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 :=
  hf.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem tps_sliceS {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : DifferentiableAt ℝ (fun s => f (p.1, s)) p.2 :=
  ((hf.differentiableAt (by norm_num)).comp p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id))

/-- The generator and the noise of a product: `𝓛(uv) = u𝓛v + v𝓛u + ∑_j n_ju n_jv`. -/
private theorem tps_gen_mul {γ : ℝ} (hγ : 0 ≤ γ) {u v : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    gen γ (fun q => u q * v q) p = u p * gen γ v p + v p * gen γ u p +
        ∑ j, noiseCoef γ u p j * noiseCoef γ v p j ∧
      ∀ j, noiseCoef γ (fun q => u q * v q) p j =
        u p * noiseCoef γ v p j + v p * noiseCoef γ u p j := by
  have huZ := tps_sliceZ hu
  have hvZ := tps_sliceZ hv
  have huZ1 := huZ.differentiableAt (by norm_num)
  have hvZ1 := hvZ.differentiableAt (by norm_num)
  have hβ : 0 ≤ remVar γ p.2 := mul_nonneg hγ (Real.exp_pos _).le
  have hsq : (Real.sqrt (remVar γ p.2) : ℂ) * (Real.sqrt (remVar γ p.2) : ℂ) =
      (remVar γ p.2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  have hfd : ∀ j : Site l, fderiv ℝ (fun Z => u (Z, p.2) * v (Z, p.2)) p.1 (Pi.single j 1) =
      u p * fderiv ℝ (fun Z => v (Z, p.2)) p.1 (Pi.single j 1) +
        v p * fderiv ℝ (fun Z => u (Z, p.2)) p.1 (Pi.single j 1) := fun j => by
    rw [fderiv_fun_mul huZ1 hvZ1]
    simp [smul_eq_mul]
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen, noiseCoef]
    rw [deriv_fun_mul (tps_sliceS hu) (tps_sliceS hv)]
    simp only [tps_iter2 (huZ.mul hvZ), tps_iter2 huZ, tps_iter2 hvZ, tps_d2_mul huZ hvZ]
    rw [show ((remVar γ p.2 / 2 : ℝ) : ℂ) = (remVar γ p.2 : ℂ) / 2 by push_cast; ring]
    rw [← hsq]
    simp only [Prod.mk.eta, Finset.sum_add_distrib,
      mul_mul_mul_comm _ _ (Real.sqrt (remVar γ p.2) : ℂ), ← Finset.mul_sum]
    ring
  · simp only [noiseCoef, hfd]
    ring

/-- `star ∘ f` is `C²` where `f` is. -/
private theorem tps_cda_star {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → ℂ}
    {x : E'} (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hf

/-- The generator and the noise of `star ∘ u`. -/
private theorem tps_gen_star {γ : ℝ} {u : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hu : ContDiffAt ℝ 2 u p) :
    gen γ (fun q => star (u q)) p = star (gen γ u p) ∧
      ∀ j, noiseCoef γ (fun q => star (u q)) p j = star (noiseCoef γ u p j) := by
  have huZ := tps_sliceZ hu
  have hs : deriv (fun s => star (u (p.1, s))) p.2 = star (deriv (fun s => u (p.1, s)) p.2) := by
    have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
      (x := u (p.1, p.2))).comp_hasDerivAt p.2 (tps_sliceS hu).hasDerivAt
    exact h.deriv
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen]
    rw [hs]
    simp only [tps_iter2 (tps_cda_star huZ), tps_iter2 huZ, tps_d2_star huZ]
    simp only [star_add, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
  · simp only [noiseCoef]
    rw [tps_d1_star (huZ.differentiableAt (by norm_num))]
    simp

/-- The generator and the noise of a combination `∑ c_iu_i` with constant coefficients. -/
private theorem tps_gen_sum {γ : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {u : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hu : ∀ i ∈ s, ContDiffAt ℝ 2 (u i) p) :
    gen γ (fun q => ∑ i ∈ s, c i * u i q) p = ∑ i ∈ s, c i * gen γ (u i) p ∧
      ∀ j, noiseCoef γ (fun q => ∑ i ∈ s, c i * u i q) p j =
        ∑ i ∈ s, c i * noiseCoef γ (u i) p j := by
  have hZ : ∀ i ∈ s, ContDiffAt ℝ 2 (fun Z => u i (Z, p.2)) p.1 := fun i hi => tps_sliceZ (hu i hi)
  have hfun : (fun Z => ∑ i ∈ s, c i * u i (Z, p.2)) =
      ∑ i ∈ s, (fun Z => c i • u i (Z, p.2)) := by
    funext Z
    simp [smul_eq_mul]
  have hd1 : fderiv ℝ (fun Z => ∑ i ∈ s, c i * u i (Z, p.2)) p.1 =
      ∑ i ∈ s, c i • fderiv ℝ (fun Z => u i (Z, p.2)) p.1 := by
    rw [fderiv_fun_sum fun i hi => ((hZ i hi).differentiableAt (by norm_num)).const_mul (c i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact fderiv_const_mul ((hZ i hi).differentiableAt (by norm_num)) (c i)
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen]
    have hds : deriv (fun s' => ∑ i ∈ s, c i * u i (p.1, s')) p.2 =
        ∑ i ∈ s, c i * deriv (fun s' => u i (p.1, s')) p.2 := by
      rw [deriv_fun_sum fun i hi => (tps_sliceS (hu i hi)).const_mul (c i)]
      exact Finset.sum_congr rfl fun i hi => deriv_const_mul _ (tps_sliceS (hu i hi))
    have hit : ∀ y : Site l, iteratedFDeriv ℝ 2 (fun Z => ∑ i ∈ s, c i * u i (Z, p.2)) p.1
        (fun _ => Pi.single y 1) = ∑ i ∈ s, c i * iteratedFDeriv ℝ 2
          (fun Z => u i (Z, p.2)) p.1 (fun _ => Pi.single y 1) := fun y => by
      rw [hfun, iteratedFDeriv_sum_apply fun i hi => (hZ i hi).const_smul (c i)]
      simp only [ContinuousMultilinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [iteratedFDeriv_const_smul_apply' (hZ i hi)]
      simp [smul_eq_mul]
    rw [hds]
    simp only [hit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
  · simp only [noiseCoef, hd1, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The generator and the noise are unchanged by a constant shift. -/
private theorem tps_gen_sub {γ : ℝ} {u : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (c : ℂ) :
    gen γ (fun q => u q - c) p = gen γ u p ∧
      ∀ j, noiseCoef γ (fun q => u q - c) p j = noiseCoef γ u p j := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [gen]
    rw [deriv_sub_const]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    have e : fderiv ℝ (fun Z => u (Z, p.2) - c) = fderiv ℝ (fun Z => u (Z, p.2)) :=
      funext fun Z => fderiv_sub_const c
    rw [e]
  · simp only [noiseCoef]
    rw [fderiv_sub_const]

end Generator

section Ball

/-- The step ball of radius `R` around `p` in the norm `‖Z‖ + |s|` is open. -/
private theorem tps_W (p : (Site l → ℝ) × ℝ) (R : ℝ) :
    IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < R} :=
  isOpen_lt (by fun_prop) continuous_const

end Ball


/-! ### Derivative caps of products, sums and conjugates -/

section Caps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Caps of a product on an open set: if `f, g` are `C³` there with iterated derivatives of
order `0` to `3` at most `B_f, B_g`, then so is `fg` with cap `8B_fB_g`. -/
private theorem tps_cap_mul {W : Set E'} (hW : IsOpen W) {f g : E' → ℂ} {Bf Bg : ℝ}
    (hf : ContDiffOn ℝ 3 f W) (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ Bf)
    (hg : ContDiffOn ℝ 3 g W) (hgB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ Bg) :
    ContDiffOn ℝ 3 (fun q => f q * g q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => f q * g q) q‖ ≤ 8 * Bf * Bg := by
  refine ⟨hf.mul hg, fun q hq j hj => ?_⟩
  have hBf : 0 ≤ Bf := (norm_nonneg _).trans (hfB q hq 0 (by norm_num))
  have hBg : 0 ≤ Bg := (norm_nonneg _).trans (hgB q hq 0 (by norm_num))
  rw [← iteratedFDerivWithin_of_isOpen j hW hq]
  refine (norm_iteratedFDerivWithin_mul_le hf hg hW.uniqueDiffOn hq
    (by exact_mod_cast hj)).trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f W q‖ *
      ‖iteratedFDerivWithin ℝ (j - i) g W q‖ ≤ (j.choose i : ℝ) * (Bf * Bg) := fun i hi => by
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hW hq, iteratedFDerivWithin_of_isOpen (j - i) hW hq,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hfB q hq i (hi'.trans hj))
      (hgB q hq (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hBf) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hsum]
  have h2 : (2 : ℝ) ^ j ≤ 8 := by
    calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
      _ = 8 := by norm_num
  nlinarith [mul_nonneg hBf hBg]

/-- Caps of a conjugate: `star ∘ f` has the caps of `f`. -/
private theorem tps_cap_star {W : Set E'} {f : E' → ℂ} {B : ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ B) :
    ContDiffOn ℝ 3 (fun q => star (f q)) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => star (f q)) q‖ ≤ B := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hf, fun q hq j hj => ?_⟩
  have e : (fun q => star (f q)) = Complex.conjLIE ∘ f := by
    funext q; simp [Complex.conjLIE_apply]
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact hfB q hq j hj

/-- Caps of a constant: `‖c‖`. -/
private theorem tps_cap_const {W : Set E'} (c : ℂ) :
    ContDiffOn ℝ 3 (fun _ : E' => c) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun _ : E' => c) q‖ ≤ ‖c‖ := by
  refine ⟨contDiffOn_const, fun q _ j _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h0.ne' c]; simp

/-- Caps of a sum on an open set: the sum of the caps. -/
private theorem tps_cap_add {W : Set E'} (hW : IsOpen W) {f g : E' → ℂ} {Bf Bg : ℝ}
    (hf : ContDiffOn ℝ 3 f W) (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ Bf)
    (hg : ContDiffOn ℝ 3 g W) (hgB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ Bg) :
    ContDiffOn ℝ 3 (fun q => f q + g q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => f q + g q) q‖ ≤ Bf + Bg := by
  refine ⟨hf.add hg, fun q hq j hj => ?_⟩
  have hfa : ContDiffAt ℝ j f q :=
    ((hf.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj))
  have hga : ContDiffAt ℝ j g q :=
    ((hg.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj))
  have e := iteratedFDeriv_add_apply hfa hga
  change ‖iteratedFDeriv ℝ j (f + g) q‖ ≤ _
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hfB q hq j hj) (hgB q hq j hj))

/-- Caps of a finite combination `∑ c_i f_i` with constant coefficients on an open set:
`∑ ‖c_i‖ B_i`. -/
private theorem tps_cap_sum {W : Set E'} (hW : IsOpen W) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) {f : ι → E' → ℂ} {B : ι → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ 3 (f i) W)
    (hfB : ∀ i ∈ s, ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (f i) q‖ ≤ B i) :
    ContDiffOn ℝ 3 (fun q => ∑ i ∈ s, c i * f i q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => ∑ i ∈ s, c i * f i q) q‖ ≤
        ∑ i ∈ s, ‖c i‖ * B i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffOn_const, fun q _ j _ => by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp
      · rw [iteratedFDeriv_const_of_ne h0.ne' (0 : ℂ)]; simp⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfBa := hfB a (Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfB i (Finset.mem_insert_of_mem hi))
    obtain ⟨hc1, hc2⟩ := tps_cap_mul hW (tps_cap_const (W := W) (c a)).1
      (tps_cap_const (W := W) (c a)).2 hfa hfBa
    have h := tps_cap_add hW hc1 hc2 ih1 ih2
    simp only [Finset.sum_insert ha]
    refine ⟨h.1, fun q hq j hj => ?_⟩
    have hca : ContDiffAt ℝ j (fun x => c a * f a x) q :=
      ((contDiffAt_const.mul (hfa.contDiffAt (hW.mem_nhds hq))).of_le (by exact_mod_cast hj))
    have hcs : ‖iteratedFDeriv ℝ j (fun x => c a * f a x) q‖ ≤ ‖c a‖ * B a := by
      have e : (fun x => c a * f a x) = c a • f a := by funext x; simp
      rw [e, iteratedFDeriv_const_smul_apply ((hfa.contDiffAt (hW.mem_nhds hq)).of_le
        (by exact_mod_cast hj)), norm_smul]
      exact mul_le_mul_of_nonneg_left (hfBa q hq j hj) (norm_nonneg _)
    have hrest : ContDiffAt ℝ j (fun x => ∑ i ∈ s, c i * f i x) q :=
      ((ih1.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj))
    have e := iteratedFDeriv_add_apply hca hrest
    change ‖iteratedFDeriv ℝ j ((fun x => c a * f a x) + fun x => ∑ i ∈ s, c i * f i x) q‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hcs (ih2 q hq j hj))

end Caps

/-! ### Real observables -/

section Obs

/-- Caps of `f − c`: the cap of `f` plus `‖c‖`. -/
private theorem tps_cap_subc {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {f : (Site l → ℝ) × ℝ → ℂ} {B : ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ B) (c : ℂ) :
    ContDiffOn ℝ 3 (fun q => f q - c) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => f q - c) q‖ ≤ B + ‖c‖ := by
  have e : (fun q => f q - c) = fun q => f q + (fun _ => -c) q := by
    funext q; simp [sub_eq_add_neg]
  obtain ⟨h1, h2⟩ := tps_cap_const (W := W) (-c)
  rw [norm_neg] at h2
  rw [e]
  exact tps_cap_add hW hf hfB h1 h2

/-- `u ū = |u|²`. -/
private theorem tps_mulstar (u : ℂ) : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  ring

/-- A real-valued integrand of the grid step: integrability and the integral pass to `ℂ`. -/
private theorem tps_real_int (h : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ) (v Δs r : ℝ)
    (hi : Integrable (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
      ((h (p.1 + Real.sqrt v • w, p.2 + Δs) : ℝ) : ℂ) - ((h p : ℝ) : ℂ) else 0)
      (stdGauss (Site l))) :
    Integrable (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
      h (p.1 + Real.sqrt v • w, p.2 + Δs) - h p else 0) (stdGauss (Site l)) ∧
    (∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then
      ((h (p.1 + Real.sqrt v • w, p.2 + Δs) : ℝ) : ℂ) - ((h p : ℝ) : ℂ) else 0)
        ∂(stdGauss (Site l))) =
      (((∫ w, (if ‖Real.sqrt v • w‖ + Δs < r then
        h (p.1 + Real.sqrt v • w, p.2 + Δs) - h p else 0) ∂(stdGauss (Site l))) : ℝ) : ℂ) := by
  have e : (fun w : Site l → ℝ => if ‖Real.sqrt v • w‖ + Δs < r then
      ((h (p.1 + Real.sqrt v • w, p.2 + Δs) : ℝ) : ℂ) - ((h p : ℝ) : ℂ) else 0) =
      fun w => (((if ‖Real.sqrt v • w‖ + Δs < r then
        h (p.1 + Real.sqrt v • w, p.2 + Δs) - h p else 0 : ℝ)) : ℂ) := by
    funext w
    split_ifs <;> push_cast <;> rfl
  rw [e] at hi ⊢
  refine ⟨?_, integral_complex_ofReal⟩
  have := hi.re
  simpa using this

end Obs

/-! ### The free kernel -/

section Free

/-- The free root is a positive root of (4.2) at the state `(0, 0)`, where `G̃ = F`. -/
private theorem tps_root0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) ∧
      (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
        freeKernel l ((E : ℂ) + (γ : ℂ) * m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨⟨?_, fun x => ?_, fun x => ?_⟩, hinv⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-- The free kernel `F = (H − z)⁻¹` at the free root is symmetric with `μ`-row sums
`η∑_j|F_ij|² = Y` and entries `|F_ab| ≤ 𝔪`, in the window. -/
private theorem tps_free (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    (∀ a b, freeKernel l z b a = freeKernel l z a b) ∧
      (∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 = m.im) ∧
      (∀ a b, ‖freeKernel l z a b‖ ^ 2 ≤ 𝔪) := by
  obtain ⟨CM, 𝔪M, -, hmom⟩ := freeKernel_moments aE haE
  refine ⟨max 𝔪M 1, fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  intro z
  have h𝔪0 : 0 < 𝔪 := by linarith [le_max_right 𝔪M 1]
  obtain ⟨hroot, hinv⟩ := tps_root0 (l := l) E (1 / 𝔪) (by positivity) m hm
  have hs : ∀ a b, freeKernel l z b a = freeKernel l z a b := fun a b => by
    have h := root_resolvent_symm (gen_herm (0 : Site l → ℝ)) (gen_real 0) hroot.1 a b
    have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) = z := rfl
    rw [hinv, e] at h
    exact h
  have hcol : ∀ u, z.im * ∑ x, ‖freeKernel l z x u‖ ^ 2 = m.im := fun u =>
    (hmom 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm u).1
  have hrow : ∀ i, z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 = m.im := fun i => by
    rw [← hcol i]
    simp only [hs i]
  refine ⟨hs, hrow, fun a b => ?_⟩
  have hzim : z.im = m.im / 𝔪 := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  have hz : 0 < z.im := hm.1
  have h1 : ‖freeKernel l z a b‖ ^ 2 ≤ ∑ j, ‖freeKernel l z a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖freeKernel l z a j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)
  have h2 : ∑ j, ‖freeKernel l z a j‖ ^ 2 = 𝔪 := by
    have := hrow a
    rw [hzim] at this hz
    have hY : 0 < m.im := by
      have := mul_pos hz h𝔪0
      rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
    field_simp at this
    nlinarith
  linarith



end Free

/-! ### One grid step of linear coordinates of `G̃ − F` from a good node -/

section Step

/-- Caps of `c f` for a constant `c`: `‖c‖` times the cap of `f`. -/
private theorem tps_cap_cmul {W : Set ((Site l → ℝ) × ℝ)} (hW : IsOpen W)
    {f : (Site l → ℝ) × ℝ → ℂ} {B : ℝ} (hf : ContDiffOn ℝ 3 f W)
    (hfB : ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j f q‖ ≤ B) (c : ℂ) :
    ContDiffOn ℝ 3 (fun q => c * f q) W ∧
      ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => c * f q) q‖ ≤ ‖c‖ * B := by
  refine ⟨contDiffOn_const.mul hf, fun q hq j hj => ?_⟩
  have hfa : ContDiffAt ℝ j f q := (hf.contDiffAt (hW.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have e : (fun x => c * f x) = c • f := by funext x; simp
  rw [e, iteratedFDeriv_const_smul_apply hfa, norm_smul]
  exact mul_le_mul_of_nonneg_left (hfB q hq j hj) (norm_nonneg _)

/-- The generator of `c u` for a constant `c`. -/
private theorem tps_gen_cmul {γ : ℝ} (c : ℂ) {u : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hu : ContDiffAt ℝ 2 u p) : gen γ (fun q => c * u q) p = c * gen γ u p := by
  have h := (tps_gen_sum (γ := γ) (Finset.univ : Finset Unit) (fun _ => c) (u := fun _ => u)
    (p := p) (fun _ _ => hu)).1
  simpa using h

set_option maxHeartbeats 1000000 in -- the window facts, the caps and the Taylor step
/-- One grid step from a good node of §13 in the window for the coordinates
`X_k = c_k(G̃ − F)_{a_kb_k}` and the bracket `Q = ∑_k w_kc_k²|G̃_{a_kb_k} − G̃_{a_kb_k}(p)|²`:
the cut increment of `X_k` has mean `Δs c_k(D₁)_{a_kb_k}` for the drift `D₁ = a_sηG̃𝒵G̃` of
(13.21), and that of `Q` has mean at most `Δs β̃C₁²∑_kw_kc_k²∑_x|G̃_{a_kx}|²|G̃_{xb_k}|²`, both up
to `200(V + 2)²KΔs^{3/2}/r²` with `K = 32(B_c + S_w + 1)(B + V + 1)²`; the step continues on the
step ball, where `|G̃_ab| ≤ B = C₁V^{A₁}`. -/
theorem typicalPairSteps_step (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let F := freeKernel l z
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let B := C₁ * V ^ A₁
    let Gf : (Site l → ℝ) × ℝ → Site l → Site l → ℂ := fun q =>
      (branchData 𝔪 E (1 / 𝔪) (fun q' => (contStep E (1 / 𝔪) ρ q' ν₀).getD 0) q).G
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    let Dm := ((Real.exp (-p.2) * (1 / 𝔪 * m.im) : ℝ) : ℂ) • (d.G * physZ d m.im * d.G)
    1 ≤ m.im ∧ m.im ≤ 𝔪 ∧ remVar (1 / 𝔪) p.2 ≤ 1 ∧ 𝔪 ^ 8 ≤ V ∧
    (∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁) →
      (contStep E (1 / 𝔪) ρ q ν₀).isSome ∧ ∀ a b, ‖Gf q a b‖ ≤ B) ∧
    Gf p = d.G ∧ (∀ a b, ‖F a b‖ ≤ V) ∧ (∀ a b, d.G b a = d.G a b) ∧
    ∀ {κ : Type} [Fintype κ] (a b : κ → Site l) (c w : κ → ℝ) (Bc Sw : ℝ),
    0 ≤ Bc → (∀ k, 0 ≤ w k) → (∀ k, |c k| ≤ Bc) → ∑ k, w k * c k ^ 2 ≤ Sw →
    let K := 32 * (Bc + Sw + 1) * (B + V + 1) ^ 2
    ∀ Δs v r : ℝ, 0 < Δs → Δs ≤ 1 →
      |v - remVar (1 / 𝔪) p.2 * Δs| ≤ remVar (1 / 𝔪) p.2 * Δs ^ 2 / 2 →
      0 < r → r ≤ 1 / C₁ * V ^ (-A₁) → r ≤ 1 →
      (∀ k, Integrable (fun y : Site l → ℝ => if ‖Real.sqrt v • y‖ + Δs < r then
          (c k : ℂ) * (Gf (p.1 + Real.sqrt v • y, p.2 + Δs) (a k) (b k) - F (a k) (b k)) -
          (c k : ℂ) * (Gf p (a k) (b k) - F (a k) (b k)) else 0) (stdGauss (Site l)) ∧
        ‖(∫ y, (if ‖Real.sqrt v • y‖ + Δs < r then
          (c k : ℂ) * (Gf (p.1 + Real.sqrt v • y, p.2 + Δs) (a k) (b k) - F (a k) (b k)) -
          (c k : ℂ) * (Gf p (a k) (b k) - F (a k) (b k)) else 0) ∂(stdGauss (Site l))) -
          (Δs : ℂ) * ((c k : ℂ) * Dm (a k) (b k))‖ ≤
          200 * (V + 2) ^ 2 * K * Real.sqrt Δs ^ 3 / r ^ 2) ∧
      Integrable (fun y : Site l → ℝ => if ‖Real.sqrt v • y‖ + Δs < r then
          (∑ k, w k * c k ^ 2 *
            ‖Gf (p.1 + Real.sqrt v • y, p.2 + Δs) (a k) (b k) - d.G (a k) (b k)‖ ^ 2) -
          ∑ k, w k * c k ^ 2 * ‖Gf p (a k) (b k) - d.G (a k) (b k)‖ ^ 2 else 0)
        (stdGauss (Site l)) ∧
      ∫ y, (if ‖Real.sqrt v • y‖ + Δs < r then
          (∑ k, w k * c k ^ 2 *
            ‖Gf (p.1 + Real.sqrt v • y, p.2 + Δs) (a k) (b k) - d.G (a k) (b k)‖ ^ 2) -
          ∑ k, w k * c k ^ 2 * ‖Gf p (a k) (b k) - d.G (a k) (b k)‖ ^ 2 else 0)
          ∂(stdGauss (Site l)) ≤
        Δs * (remVar (1 / 𝔪) p.2 * C₁ ^ 2 * ∑ k, w k * c k ^ 2 *
          ∑ x, ‖d.G (a k) x‖ ^ 2 * ‖d.G x (b k)‖ ^ 2) +
          200 * (V + 2) ^ 2 * K * Real.sqrt Δs ^ 3 / r ^ 2 := by
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hnode⟩ :=
    typicalMixtureSteps_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪F, hfree⟩ := tps_free aE haE
  refine ⟨C₁, A₁, max 𝔪₁ 𝔪F, hC₁, hA₁, h𝔪₁.trans (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg z F V ρ B Gf d Dm
  obtain ⟨hY, hY𝔪, hβ1, hl2, hsome, hcont, hcapG, hGp, hgen, hnoise, hsym, -⟩ :=
    hnode 𝔪 ((le_max_left _ _).trans h𝔪) l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  obtain ⟨-, -, hFle⟩ := hfree 𝔪 ((le_max_right _ _).trans h𝔪) l hl E hE m hm
  have hGp' : ∀ i j, Gf p i j = d.G i j := fun i j => congrFun (congrFun hGp i) j
  have hgen' : ∀ i j, gen (1 / 𝔪) (fun q => Gf q i j) p = Dm i j := hgen
  have h𝔪1 : 1 ≤ 𝔪 := by linarith [h𝔪₁.trans ((le_max_left 𝔪₁ 𝔪F).trans h𝔪)]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) ≤ 1 / 𝔪 := by positivity
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    simp only [Fintype.card_prod, ZMod.card, V]
    push_cast
    ring
  have hV1 : 1 ≤ V := (one_le_pow₀ h𝔪1).trans hl2
  have hV0 : 0 < V := by linarith
  have hB0 : 0 ≤ B := by positivity
  have hFV : ∀ a b, ‖F a b‖ ≤ V := fun a b => by
    have h1 := hFle a b
    have h2 : 𝔪 ≤ 𝔪 ^ 2 := le_self_pow₀ h𝔪1 two_ne_zero
    have h3 : ‖F a b‖ ≤ 𝔪 := by nlinarith [norm_nonneg (F a b)]
    have h4 : 𝔪 ≤ 𝔪 ^ 8 := le_self_pow₀ h𝔪1 (by norm_num)
    linarith
  set R := 1 / C₁ * V ^ (-A₁) with hR
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < R} with hW
  have hWo : IsOpen W := tps_W p R
  have hpW : p ∈ W := by
    change ‖p.1 - p.1‖ + |p.2 - p.2| < R
    simp only [sub_self, norm_zero, abs_zero, add_zero, hR]
    have : 0 < V ^ (-A₁) := Real.rpow_pos_of_pos hV0 _
    have : 0 < 1 / C₁ := by positivity
    positivity
  have hball : ∀ q ∈ W, ∀ a b, ‖Gf q a b‖ ≤ B := fun q hq a b => by
    have h := hcapG a b q hq 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h
  have hdG : ∀ a b, ‖d.G a b‖ ≤ B := fun a b => by
    rw [← hGp' a b]
    exact hball p hpW a b
  refine ⟨hY, hY𝔪, hβ1, hl2, fun q hq => ⟨hsome q hq, hball q hq⟩, hGp, hFV, hsym, ?_⟩
  intro κ _ a b c w Bc Sw hBc hw hc hSw K Δs v r hΔ0 hΔ1 hv hr0 hrR hr1
  have hSw0 : 0 ≤ Sw := (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)).trans hSw
  have hat : ∀ {f : (Site l → ℝ) × ℝ → ℂ}, ContDiffOn ℝ 3 f W → ContDiffAt ℝ 2 f p :=
    fun hf => (hf.contDiffAt (hWo.mem_nhds hpW)).of_le (by norm_num)
  have hcardε : (Fintype.card (Site l) : ℝ) + 2 = V + 2 := by rw [hcard]
  have hBV : B + V ≤ (B + V + 1) ^ 2 := by nlinarith
  refine ⟨fun k => ?_, ?_⟩
  · -- the coordinate `X_k`
    obtain ⟨hU1, hU2⟩ := tps_cap_subc hWo (hcont (a k) (b k)) (hcapG (a k) (b k)) (F (a k) (b k))
    obtain ⟨hX1, hX2⟩ := tps_cap_cmul hWo hU1 hU2 (c k : ℂ)
    have hK : ∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < R → ∀ j ≤ (3 : ℕ),
        ‖iteratedFDeriv ℝ j (fun q => (c k : ℂ) * (Gf q (a k) (b k) - F (a k) (b k))) q‖ ≤ K := by
      intro q hq j hj
      refine (hX2 q hq j hj).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |c k| * (B + ‖F (a k) (b k)‖) ≤ Bc * (B + V) :=
        mul_le_mul (hc k) (by linarith [hFV (a k) (b k)]) (by positivity) hBc
      have h2 : Bc * (B + V) ≤ K := by
        simp only [K]
        have : Bc ≤ 32 * (Bc + Sw + 1) := by linarith
        calc Bc * (B + V) ≤ (32 * (Bc + Sw + 1)) * (B + V + 1) ^ 2 :=
              mul_le_mul this hBV (by positivity) (by positivity)
          _ = _ := rfl
      linarith
    obtain ⟨hint, hb⟩ := typicalMixtureSteps_step (X := fun q => (c k : ℂ) *
      (Gf q (a k) (b k) - F (a k) (b k))) (p := p) hX1 hK hr0 hrR hr1 hγ hβ1 hΔ0.le hΔ1 hv
    have hg : gen (1 / 𝔪) (fun q => (c k : ℂ) * (Gf q (a k) (b k) - F (a k) (b k))) p =
        (c k : ℂ) * Dm (a k) (b k) := by
      rw [tps_gen_cmul (c k : ℂ) (hat hU1), (tps_gen_sub (u := fun q => Gf q (a k) (b k))
        (p := p) (F (a k) (b k))).1, hgen' (a k) (b k)]
    rw [hg, hcardε] at hb
    exact ⟨hint, hb⟩
  · -- the bracket `Q`
    have hU : ∀ k, ContDiffOn ℝ 3 (fun q => Gf q (a k) (b k) - d.G (a k) (b k)) W ∧
        ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j
          (fun q => Gf q (a k) (b k) - d.G (a k) (b k)) q‖ ≤ B + B := fun k => by
      obtain ⟨h1, h2⟩ := tps_cap_subc hWo (hcont (a k) (b k)) (hcapG (a k) (b k))
        (d.G (a k) (b k))
      exact ⟨h1, fun q hq j hj => (h2 q hq j hj).trans (by linarith [hdG (a k) (b k)])⟩
    have hUs : ∀ k, ContDiffOn ℝ 3 (fun q => star (Gf q (a k) (b k) - d.G (a k) (b k))) W ∧
        ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j
          (fun q => star (Gf q (a k) (b k) - d.G (a k) (b k))) q‖ ≤ B + B :=
      fun k => tps_cap_star (hU k).1 (hU k).2
    have hP : ∀ k, ContDiffOn ℝ 3 (fun q => (Gf q (a k) (b k) - d.G (a k) (b k)) *
        star (Gf q (a k) (b k) - d.G (a k) (b k))) W ∧
        ∀ q ∈ W, ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun q => (Gf q (a k) (b k) -
          d.G (a k) (b k)) * star (Gf q (a k) (b k) - d.G (a k) (b k))) q‖ ≤
          8 * (B + B) * (B + B) := fun k =>
      tps_cap_mul hWo (hU k).1 (hU k).2 (hUs k).1 (hUs k).2
    obtain ⟨hQ1, hQ2⟩ := tps_cap_sum hWo Finset.univ (fun k => ((w k * c k ^ 2 : ℝ) : ℂ))
      (f := fun k q => (Gf q (a k) (b k) - d.G (a k) (b k)) *
        star (Gf q (a k) (b k) - d.G (a k) (b k)))
      (fun k _ => (hP k).1) (fun k _ => (hP k).2)
    have hQv : ∀ q, ∑ k, ((w k * c k ^ 2 : ℝ) : ℂ) * ((Gf q (a k) (b k) -
        d.G (a k) (b k)) * star (Gf q (a k) (b k) - d.G (a k) (b k))) =
        ((∑ k, w k * c k ^ 2 * ‖Gf q (a k) (b k) - d.G (a k) (b k)‖ ^ 2 : ℝ) : ℂ) := fun q => by
      simp only [tps_mulstar]
      push_cast
      rfl
    have hK : ∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < R → ∀ j ≤ (3 : ℕ),
        ‖iteratedFDeriv ℝ j (fun q => ∑ k, ((w k * c k ^ 2 : ℝ) : ℂ) * ((Gf q (a k) (b k) -
          d.G (a k) (b k)) * star (Gf q (a k) (b k) - d.G (a k) (b k)))) q‖ ≤ K := by
      intro q hq j hj
      refine (hQ2 q hq j hj).trans ?_
      have e : ∑ k, ‖((w k * c k ^ 2 : ℝ) : ℂ)‖ * (8 * (B + B) * (B + B)) =
          32 * B ^ 2 * ∑ k, w k * c k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hw k) (sq_nonneg _))]
        ring
      rw [e]
      have h1 : 32 * B ^ 2 * ∑ k, w k * c k ^ 2 ≤ 32 * (B + V + 1) ^ 2 * Sw :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 (by linarith) 2)
          (by norm_num)) hSw (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _))
          (by positivity)
      have h2 : 32 * (B + V + 1) ^ 2 * Sw ≤ K := by
        simp only [K]
        have : Sw ≤ Bc + Sw + 1 := by linarith
        nlinarith [sq_nonneg (B + V + 1)]
      linarith
    obtain ⟨hint, hb⟩ := typicalMixtureSteps_step (X := fun q => ∑ k,
      ((w k * c k ^ 2 : ℝ) : ℂ) * ((Gf q (a k) (b k) - d.G (a k) (b k)) *
        star (Gf q (a k) (b k) - d.G (a k) (b k)))) (p := p) hQ1 hK hr0 hrR hr1 hγ hβ1
      hΔ0.le hΔ1 hv
    -- the generator of `Q` at the node
    have hgQ : gen (1 / 𝔪) (fun q => ∑ k, ((w k * c k ^ 2 : ℝ) : ℂ) * ((Gf q (a k) (b k) -
        d.G (a k) (b k)) * star (Gf q (a k) (b k) - d.G (a k) (b k)))) p =
        ((∑ k, w k * c k ^ 2 * ∑ j, ‖noiseCoef (1 / 𝔪) (fun q => Gf q (a k) (b k)) p j‖ ^ 2 :
          ℝ) : ℂ) := by
      rw [(tps_gen_sum (γ := 1 / 𝔪) Finset.univ (fun k => ((w k * c k ^ 2 : ℝ) : ℂ))
        (fun k _ => hat (hP k).1)).1]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(tps_gen_mul hγ (hat (hU k).1) (hat (hUs k).1)).1]
      have h0 : Gf p (a k) (b k) - d.G (a k) (b k) = 0 := by rw [hGp' (a k) (b k), sub_self]
      simp only [h0, star_zero, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(tps_gen_star (γ := 1 / 𝔪) (hat (hU k).1)).2 j,
        (tps_gen_sub (u := fun q => Gf q (a k) (b k)) (p := p) (d.G (a k) (b k))).2 j,
        tps_mulstar, Complex.ofReal_pow]
    simp only [hQv] at hint hb hgQ
    obtain ⟨hint', hI⟩ := tps_real_int (fun q => ∑ k, w k * c k ^ 2 *
      ‖Gf q (a k) (b k) - d.G (a k) (b k)‖ ^ 2) p v Δs r hint
    rw [hI, hcardε, hgQ] at hb
    refine ⟨hint', ?_⟩
    have hre := (Complex.abs_re_le_norm _).trans hb
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
    have hn : ∑ k, w k * c k ^ 2 * ∑ j, ‖noiseCoef (1 / 𝔪) (fun q => Gf q (a k) (b k)) p j‖ ^ 2 ≤
        remVar (1 / 𝔪) p.2 * C₁ ^ 2 * ∑ k, w k * c k ^ 2 *
          ∑ x, ‖d.G (a k) x‖ ^ 2 * ‖d.G x (b k)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (hnoise (a k) (b k)) (mul_nonneg (hw k) (sq_nonneg (c k)))
      linarith
    have hm' := mul_le_mul_of_nonneg_left hn hΔ0.le
    have := (abs_le.mp hre).2
    linarith

end Step

end Helpers

/-! ### Measurability and the grid -/

/-! ### Norms in `μ` and Borel measurability -/

section Grid

variable {l : ℕ} [NeZero l]

/-- `‖f‖_{2,μ}² = η∑|f|²`. -/
private theorem tps_mu2 {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  rw [muNorm]
  simp only [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `‖f‖_{4,μ}⁴ = η∑|f|⁴`. -/
private theorem tps_mu4 {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 4 f ^ 4 = η * ∑ x, ‖f x‖ ^ 4 := by
  rw [muNorm]
  have e : ∀ x, ‖f x‖ ^ (4 : ℝ) = ‖f x‖ ^ 4 := fun x => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The norm `‖f‖_{q,μ}` is continuous for `q > 0`. -/
private theorem tps_muNorm_continuous (η q : ℝ) (hq : 0 < q) :
    Continuous fun f : Site l → ℂ => muNorm l η q f := by
  unfold muNorm
  exact (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_apply x).norm.rpow_const fun _ => Or.inr hq.le)).rpow_const
    fun _ => Or.inr (one_div_nonneg.2 hq.le)

/-- Complex matrix inversion is Borel. -/
private theorem tps_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

omit [NeZero l] in
/-- An entry of a Borel matrix function is Borel. -/
private theorem tps_meas_entry {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) (a b : Site l) :
    Measurable fun q => M q a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

omit [NeZero l] in
/-- A matrix function with Borel entries is Borel. -/
private theorem tps_meas_of {α : Type*} [MeasurableSpace α] {f : α → Site l → Site l → ℂ}
    (h : ∀ a b, Measurable fun q => f q a b) : Measurable fun q => (of (f q) : Matrix _ _ ℂ) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => h a b

/-- The product of Borel matrix functions is Borel. -/
private theorem tps_meas_mul {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q * B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_mul.measurable2 hA hB

/-- The difference of Borel matrix functions is Borel. -/
private theorem tps_meas_sub {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q - B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_sub.measurable2 hA hB

/-- `𝒵` of (13.21) [cl:physical] is a Borel function of the resolvent and the field, at fixed
`𝔪` and `β`. -/
private theorem tps_physZ_measurable {α : Type*} [MeasurableSpace α] (N β Y : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) :
    Measurable (fun q => physZ (⟨N, β, G q, ν q⟩ : RespData l) Y) ∧
      Measurable fun q => fun a => ((((⟨N, β, G q, ν q⟩ : RespData l).y a / Y : ℝ) : ℂ) *
        (⟨N, β, G q, ν q⟩ : RespData l).v a) := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  set d : α → RespData l := fun q => ⟨N, β, G q, ν q⟩ with hd
  change Measurable (fun q => physZ (d q) Y) ∧
    Measurable fun q => fun a => ((((d q).y a / Y : ℝ) : ℂ) * (d q).v a)
  have hGd : Measurable fun q => (d q).G := hG
  have hm : ∀ q, (d q).m = N := fun q => rfl
  have hβ : ∀ q, (d q).β = β := fun q => rfl
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm, hβ]
    exact measurable_const.mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply, hβ]
    have := tps_meas_entry hGd a b
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hCm : Measurable fun q => (d q).C := tps_meas_of hC
  have hQd : Measurable fun q => (d q).Qd := by
    refine tps_meas_of fun a b => ?_
    simp only [hβ]
    have := tps_meas_entry hGd a b
    have := hy a
    have := hy b
    fun_prop
  have hS : Measurable fun q => (d q).S := tps_meas_inv (tps_meas_sub measurable_const hQd)
  have hZ : ∀ j, Measurable fun q => (d q).Zdir j := fun j => by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.Zdir, hm]
    split_ifs
    · have := hmass j
      fun_prop
    · exact measurable_const
  have hu : ∀ j, Measurable fun q => (d q).u j := fun j => by
    simp only [RespData.u]
    exact ((Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      ((tps_meas_mul hS hQd).prodMk (hZ j))).neg
  have hdiag : ∀ {w : α → Site l → ℂ}, Measurable w → Measurable fun q => diagonal (w q) :=
    fun hw => (continuous_id.matrix_diagonal).measurable.comp hw
  have hB : Measurable fun q => (d q).B := by
    simp only [RespData.B]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact tps_meas_sub (tps_meas_sub
      (tps_meas_mul (tps_meas_mul (hdiag (hu j)) hCm) (hdiag (hu j)))
      (tps_meas_mul (tps_meas_mul (hdiag (hZ j)) hCm) (hdiag (hu j))))
      (tps_meas_mul (tps_meas_mul (hdiag (hu j)) hCm) (hdiag (hZ j)))
  have hgd : Measurable fun q => (d q).gd := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.gd, hm]
    have := tps_meas_entry (tps_meas_mul (tps_meas_mul hCm hB) hCm) a a
    have := hmass a
    fun_prop
  have hv : Measurable fun q => (d q).v := by
    simp only [RespData.v]
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hS.prodMk hgd)
  have hAQ : Measurable fun q => analyticQ (d q).G (d q).β := by
    refine tps_meas_of fun a b => ?_
    simp only [hβ]
    have := tps_meas_entry hGd a b
    fun_prop
  have hPS : Measurable fun q => physS (d q) := tps_meas_inv (tps_meas_sub measurable_const hAQ)
  have hZ0 : Measurable fun q => physZ0 (d q) Y := by
    simp only [physZ0]
    refine (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    have h1 := tps_meas_entry hGd a b
    have h2 := tps_meas_entry (tps_meas_sub (B := fun _ => (1 : Matrix (Site l) (Site l) ℂ))
      (tps_meas_mul hPS hPS) measurable_const) a b
    exact h1.mul h2
  have hW : Measurable fun q => fun a => (((d q).y a / Y : ℝ) : ℂ) * (d q).v a := by
    refine measurable_pi_iff.mpr fun a => ?_
    have := hy a
    have := (measurable_pi_apply a).comp hv
    fun_prop
  refine ⟨?_, hW⟩
  simp only [physZ]
  exact continuous_add.measurable2 hZ0 (hdiag hW)

/-- The resolvent `(H(Z) − E − a_sν)⁻¹` is a Borel function of `(Z, ν)` at fixed `a_s`. -/
private theorem tps_pencil_measurable (E β : ℝ) :
    Measurable fun q : (Site l → ℝ) × (Site l → ℂ) => (fieldPencil (respHam q.1) E β q.2)⁻¹ := by
  have hP : Continuous fun q : (Site l → ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1) E β q.2 := by
    simp only [fieldPencil, respHam]
    fun_prop
  exact tps_meas_inv hP.measurable

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem tps_gridX_past (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The resolvent `G̃` and the field `ν` at node `k` are measurable for the past at `k`. -/
private theorem tps_data_past (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) ∧
      Measurable[gridPast k]
        (fun ω : GridSpace (Site l) n Ωs => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hX : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) k ω :=
    tps_gridX_past g _ le_rfl
  have hν : Measurable fun ω : GridSpace (Site l) n Ωs => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 :=
    (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k).2
  refine ⟨?_, hν⟩
  have e : (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) =
      (fun q : (Site l → ℝ) × (Site l → ℂ) =>
        (fieldPencil (respHam q.1) E (remVar (1 / 𝔪) (gridTime g k)) q.2)⁻¹) ∘
      (fun ω => (gridX g (1 / 𝔪) k ω, (rootPath E (1 / 𝔪) ρ m g ω k).getD 0)) := by
    funext ω
    rfl
  rw [e]
  exact (tps_pencil_measurable (l := l) E (remVar (1 / 𝔪) (gridTime g k))).comp (hX.prodMk hν)

/-- The drift `D₁` at node `k` is measurable for the past at `k`. -/
private theorem tps_drift_past (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable[gridPast k] fun ω : GridSpace (Site l) n Ωs => typDrift E 𝔪 ρ m g ω k := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  obtain ⟨hG, hν⟩ := tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g k
  have hZ := (tps_physZ_measurable 𝔪 (remVar (1 / 𝔪) (gridTime g k)) m.im hG hν).1
  exact (continuous_const_smul _).measurable.comp (tps_meas_mul (tps_meas_mul hG hZ) hG)

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal at node `0` vanishes. -/
private theorem tps_gridX0 (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) :
    gridX g γ 0 ω = 0 := by
  funext x
  simp [gridX]

end Grid

/-! ### Grid times -/

/-- The node times are nonnegative, increasing, and at most the horizon. -/
private theorem tps_gridTime {n : ℕ} (g : GridNodes n) :
    Monotone (gridTime g) ∧ (∀ k, 0 ≤ gridTime g k) ∧ ∀ k, gridTime g k ≤ g.time (Fin.last n) := by
  have hmono : Monotone (gridTime g) := fun j k hjk =>
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hjk))
  refine ⟨hmono, fun k => ?_, fun k => g.strictMono.monotone (Fin.le_last _)⟩
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  rw [← h0]
  exact hmono (Nat.zero_le k)

/-- The time of node `0` is `0`. -/
private theorem tps_gridTime0 {n : ℕ} (g : GridNodes n) : gridTime g 0 = 0 := by
  simp only [gridTime, Nat.zero_min]
  exact g.time_zero

/-- A node `k ≤ k_{T₀}` with `T₀ ≥ 1` has `s_k ≤ log T₀`, and `k_{T₀} ≤ n`. -/
private theorem tps_nodeT0 {n : ℕ} (g : GridNodes n) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {k : ℕ}
    (hk : k ≤ nodeT0 g T₀) : gridTime g k ≤ Real.log T₀ ∧ k ≤ n := by
  classical
  have hne : ((Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨by simp, by rw [tps_gridTime0]; exact Real.log_nonneg hT₀⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ hne id
  have hkj : k ≤ j := by
    have e : nodeT0 g T₀ = ((Finset.range (n + 1)).filter fun k =>
        gridTime g k ≤ Real.log T₀).sup id := by
      unfold nodeT0
      congr
    rw [e, hjs] at hk
    exact hk
  refine ⟨((tps_gridTime g).1 hkj).trans (Finset.mem_filter.1 hj).2, ?_⟩
  have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  omega

/-- A step `Δs_t` of the grid is positive and at most the mesh, and the step variance `v_t`
satisfies `|v_t − a_{s_t}Δs_t| ≤ a_{s_t}Δs_t²/2`. -/
private theorem tps_step {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) {t : ℕ} (ht : t < n) :
    0 < gridTime g (t + 1) - gridTime g t ∧ gridTime g (t + 1) - gridTime g t ≤ g.mesh ∧
      |g.stepVarN γ t - remVar γ (gridTime g t) * (gridTime g (t + 1) - gridTime g t)| ≤
        remVar γ (gridTime g t) * (gridTime g (t + 1) - gridTime g t) ^ 2 / 2 := by
  have e1 : gridTime g t = g.time (⟨t, ht⟩ : Fin n).castSucc := by
    simp only [gridTime, min_eq_left ht.le]
    rfl
  have e2 : gridTime g (t + 1) = g.time (⟨t, ht⟩ : Fin n).succ := by
    simp only [gridTime, min_eq_left (Nat.succ_le_of_lt ht)]
    rfl
  have e3 : g.stepVarN γ t = g.stepVar γ ⟨t, ht⟩ := by
    simp only [GridNodes.stepVarN, ht, dif_pos]
  rw [e1, e2, e3]
  obtain ⟨h1, h2⟩ := stepVar_sub_le g hγ ⟨t, ht⟩
  refine ⟨sub_pos.2 (g.strictMono (Fin.castSucc_lt_succ)), ?_, ?_⟩
  · exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove ⟨t, ht⟩
  · rw [abs_sub_comm, abs_of_nonneg h1]
    exact h2

section Origin

variable {l : ℕ} [NeZero l]

/-- The margin of (13.3) holds at the origin `(0, 0)` with the free root. -/
private theorem tps_origin (𝔪 : ℝ) (h𝔪 : 0 < 𝔪) (E : ℝ) (m : ℂ) (cg Cg : ℝ) (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) :
    comparisonNode_margin E 𝔪 cg m ((0 : Site l → ℝ), 0) fun _ => m := by
  obtain ⟨hUT, hU0, hUP, hUdet⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap 0 le_rfl
  set d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m) with hd0
  have hU : refU d0.Lap (d0.β / d0.m) 0 = offConstInv d0.Lap := by simp [refU]
  have hUP' : refU d0.Lap (d0.β / d0.m) 0 + constProj = (d0.Lap + constProj)⁻¹ := by
    rw [hU, offConstInv, sub_add_cancel]
  have hLdet : IsUnit (d0.Lap + constProj).det := by
    rw [hUP'] at hUdet
    exact isUnit_nonsing_inv_det_iff.mp hUdet
  have hRL : refL d0.Lap (d0.β / d0.m) 0 = d0.Lap := by
    rw [refL, offConstInv, hUP', Matrix.nonsing_inv_nonsing_inv _ hLdet, add_sub_cancel_right]
  have hL0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d0.Lap *ᵥ f) := fun f => by
    obtain ⟨-, W, -, hW, -, hWW, -⟩ := offConst_sqrt hUT hU0 hUP hUdet
    rw [show offConstInv (refU d0.Lap (d0.β / d0.m) 0) = d0.Lap from hRL] at hWW
    rw [← hWW, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hW]
    exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have hr := (tps_root0 (l := l) E (1 / 𝔪) (by positivity) m hm).1
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · refine ciSup_le fun x => ?_
    simp [clData]
  · have e : refQ (analyticQ d0.G d0.β) 0 = analyticQ d0.G d0.β := by simp [refQ]
    change OpNormLe (analyticQ d0.G d0.β - refQ (analyticQ d0.G d0.β) 0) (min 1 cg / 8)
    rw [e, sub_self]
    intro x
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  · change LoewnerLe ((7 / 8 : ℝ) • refL d0.Lap (d0.β / d0.m) 0) d0.Lap
    rw [hRL]
    intro f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [hL0 f]
  · change LoewnerLe d0.Lap ((9 / 8 : ℝ) • refL d0.Lap (d0.β / d0.m) 0)
    rw [hRL]
    intro f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [hL0 f]

/-- The continuation from a positive root `ν₀` is `ν₀` itself whenever it is defined. -/
private theorem tps_cont_self {E γ ρ : ℝ} (hρ : 0 ≤ ρ) {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (hs : (contStep E γ ρ p ν₀).isSome)
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀) : contStep E γ ρ p ν₀ = some ν₀ := by
  unfold contStep at hs ⊢
  split_ifs at hs ⊢ with h
  · congr 1
    exact (h.unique h.exists.choose_spec ⟨hr, fun x => by simpa using hρ⟩)
  · exact absurd hs (by simp)

end Origin


/-! ### Measurability of the reached and live nodes -/

section Reach

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The resolvent `(H(Z) − E − a_sν)⁻¹` is a Borel function of `((Z, s), ν)`. -/
private theorem tps_pencil_meas2 (E γ : ℝ) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  exact tps_meas_inv hP.measurable

/-- If the node tests are measurable for the past and `τ` is a stopping index from node `0`,
then the event that node `k` is reached is measurable for the past at `k`. -/
private theorem tps_reach_meas {E 𝔪 cg ρ : ℝ} {m : ℂ} {g : GridNodes n} {Lb r : ℝ}
    {τ : GridSpace (Site l) n Ωs → ℕ}
    (hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g Lb Lb Lb ω k})
    (hτ : IsStopIdx 0 τ) (k : ℕ) :
    MeasurableSet[gridPast k] {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  have hA : MeasurableSet {ω : GridSpace (Site l) n Ωs | ∀ j < k,
      typNode E 𝔪 cg ρ m g Lb Lb Lb ω j ∧
        ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ + (gridTime g (j + 1) - gridTime g j) <
          r} := by
    have e : {ω : GridSpace (Site l) n Ωs | ∀ j < k,
        typNode E 𝔪 cg ρ m g Lb Lb Lb ω j ∧
          ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
            (gridTime g (j + 1) - gridTime g j) < r} =
        ⋂ j ∈ Finset.range k, ({ω | typNode E 𝔪 cg ρ m g Lb Lb Lb ω j} ∩
          {ω | ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
            (gridTime g (j + 1) - gridTime g j) < r}) := by
      ext ω
      simp
    rw [e]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    refine (gridPast_mono hjk.le _ (hnode j)).inter ?_
    have h1 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) (j + 1) ω :=
      tps_gridX_past g _ (by omega)
    have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω :=
      tps_gridX_past g _ hjk.le
    exact measurableSet_lt ((h1.sub h2).norm.add_const _) measurable_const
  have hB : MeasurableSet {ω : GridSpace (Site l) n Ωs | k ≤ τ ω} := by
    rcases k with _ | k
    · simp
    · have e : {ω : GridSpace (Site l) n Ωs | k + 1 ≤ τ ω} = {ω | τ ω ≤ k}ᶜ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
        omega
      rw [e]
      have h := hτ k
      rw [Nat.zero_add] at h
      exact (gridPast_mono (Nat.le_succ k) _ h).compl
  exact hB.inter hA

end Reach

/-! ### The maximal estimate for a linear family of coordinates of `G̃ − F` -/

section Frozen

set_option maxHeartbeats 1000000 in -- the assembly of the one-step bounds along the grid
/-- The maximal estimate in the proof of (13.28) for a linear family: in the window, for a
stopping index `τ` from node `0`, a node `k₀ ≤ n` with `s_{k₀} ≤ T`, a mesh at most `1`, a radius
`r` inside the step ball, and coordinates `X_k = c_k(G̃ − F)_{a_kb_k}` with weights `w_k ≥ 0`,
`|c_k| ≤ B_c` and `∑_kw_kc_k² ≤ S_w`, if the bracket rate
`β̃C₁²∑_kw_kc_k²∑_y|G̃_{a_ky}|²|G̃_{yb_k}|²` and the squared drift `∑_kw_kc_k²|(D₁)_{a_kb_k}|²`
on the live event `L_t` have majorants of expectation `B_Q(t)` and `B_D(t)` at every node
`t < k₀`, then the maximum over the reached nodes `k ≤ k₀` of `∑_kw_k|X_k|²` has expectation at
most `8∑_t(Δs_tB_Q(t) + e_t) + 8T∑_tΔs_tB_D(t) + 8(∑_kw_k)(∑_te_t)²` with the step errors
`e_t = 200(V + 2)²KΔs_t^{3/2}/r²` of the one-step bound. -/
theorem typicalPairSteps_frozen (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 2 ≤ 𝔪₁ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ 1 →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let F := freeKernel l z
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (Lb : ℝ) (τ : GridSpace (Site l) n Ωs → ℕ), IsStopIdx 0 τ →
    ∀ k₀ : ℕ, k₀ ≤ n → ∀ T : ℝ, gridTime g k₀ ≤ T →
    ∀ r : ℝ, 0 < r → r ≤ 1 / C₁ * V ^ (-A₁) → r ≤ 1 →
    ∀ (κ : Type) [Fintype κ] (a b : κ → Site l) (c w : κ → ℝ) (Bc Sw : ℝ),
    0 ≤ Bc → (∀ k, 0 ≤ w k) → (∀ k, |c k| ≤ Bc) → ∑ k, w k * c k ^ 2 ≤ Sw →
    let L : ℕ → Set (GridSpace (Site l) n Ωs) := fun t =>
      {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω t ∧ t < τ ω ∧ typNode E 𝔪 cg ρ m g Lb Lb Lb ω t}
    ∀ BQ BD : ℕ → ℝ,
    (∀ t < k₀, ∃ q : GridSpace (Site l) n Ωs → ℝ, Integrable q (gridMeasure P) ∧
      (∀ ω, (L t).indicator (fun ω => remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 *
        ∑ k, w k * c k ^ 2 * ∑ y, ‖(typData E 𝔪 ρ m g ω t).G (a k) y‖ ^ 2 *
          ‖(typData E 𝔪 ρ m g ω t).G y (b k)‖ ^ 2) ω ≤ q ω) ∧
      ∫ ω, q ω ∂(gridMeasure P) ≤ BQ t) →
    (∀ t < k₀, ∃ q : GridSpace (Site l) n Ωs → ℝ, Integrable q (gridMeasure P) ∧
      (∀ ω, (L t).indicator (fun ω => ∑ k, w k * c k ^ 2 *
        ‖typDrift E 𝔪 ρ m g ω t (a k) (b k)‖ ^ 2) ω ≤ q ω) ∧
      ∫ ω, q ω ∂(gridMeasure P) ≤ BD t) →
    let B := C₁ * V ^ A₁
    let K := 32 * (Bc + Sw + 1) * (B + V + 1) ^ 2
    let e : ℕ → ℝ := fun t =>
      200 * (V + 2) ^ 2 * K * Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r ^ 2
    let Φ : GridSpace (Site l) n Ωs → ℝ := fun ω => ⨆ k : Fin (k₀ + 1),
      {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k}.indicator (fun ω =>
        ∑ i, w i * c i ^ 2 * ‖(typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i)‖ ^ 2) ω
    Integrable Φ (gridMeasure P) ∧
      ∫ ω, Φ ω ∂(gridMeasure P) ≤
        8 * (∑ t ∈ Finset.range k₀, ((gridTime g (t + 1) - gridTime g t) * BQ t + e t)) +
        8 * T * (∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) * BD t) +
        8 * (∑ i, w i) * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hST⟩ :=
    typicalPairSteps_step aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨C₁, A₁, max 𝔪₁ 𝔪s, hC₁, hA₁, h𝔪₁.trans (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh z F V ρ Lb τ hτ k₀ hk₀ T hTk
    r hr0 hrB hr1 κ _ a b c w Bc Sw hBc hw hc hSw L BQ BD hBQ hBD B K e Φ
  have h𝔪1 : 𝔪₁ ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) ≤ 1 / 𝔪 := by positivity
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) (n := n) P with hμ
  have hV0 : 0 < V := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hV0.le _
  have hs0 : ∀ t, 0 ≤ gridTime g t := (tps_gridTime g).2.1
  have hsT : ∀ t, gridTime g t ≤ CT * Real.log 𝔪 := fun t => ((tps_gridTime g).2.2 t).trans hT
  have hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g Lb Lb Lb ω k} := fun k =>
    ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT Lb Lb Lb Lb 0 0 0 0).1 k).1
  have hB0 : 0 ≤ B := by
    have : 0 < C₁ := by linarith
    positivity
  have hR0 : 0 < 1 / C₁ * V ^ (-A₁) := by
    have : 0 < C₁ := by linarith
    positivity
  -- the free state at node `0`
  obtain ⟨hroot0, hinv0⟩ := tps_root0 (l := l) E (1 / 𝔪) (by positivity) m hm
  obtain ⟨-, -, -, -, hball0, -, -, -, -⟩ := hST 𝔪 h𝔪1 l hl hlC E hE m hm hgap
    ((0 : Site l → ℝ), 0) (fun _ => m) le_rfl ((hs0 0).trans (hsT 0))
    (tps_origin 𝔪 h𝔪0 E m cg Cg hcg hm hgap)
  have hsome0 : (contStep E (1 / 𝔪) ρ ((0 : Site l → ℝ), 0) (fun _ => m)).isSome :=
    (hball0 _ (by simpa using hR0)).1
  have hrp0 : ∀ ω : GridSpace (Site l) n Ωs,
      rootPath E (1 / 𝔪) ρ m g ω 0 = some (fun _ => m) := fun ω => by
    simp only [rootPath, tps_gridX0, tps_gridTime0]
    exact tps_cont_self hρ0 hsome0 hroot0
  have hG0 : ∀ ω : GridSpace (Site l) n Ωs, (typData E 𝔪 ρ m g ω 0).G = F := fun ω => by
    change (fieldPencil (respHam (gridX g (1 / 𝔪) 0 ω)) E (remVar (1 / 𝔪) (gridTime g 0))
      ((rootPath E (1 / 𝔪) ρ m g ω 0).getD 0))⁻¹ = F
    simp only [hrp0, Option.getD_some, tps_gridX0, tps_gridTime0]
    exact hinv0
  -- the next resolvent from a good node
  have hnext : ∀ t (ω : GridSpace (Site l) n Ωs), typNode E 𝔪 cg ρ m g Lb Lb Lb ω t →
      (typData E 𝔪 ρ m g ω (t + 1)).G =
        (fieldPencil (respHam (gridX g (1 / 𝔪) (t + 1) ω)) E
          (remVar (1 / 𝔪) (gridTime g (t + 1)))
          ((contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1))
            ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0)).getD 0))⁻¹ := by
    intro t ω hnd
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hnd.1.1
    change (fieldPencil (respHam (gridX g (1 / 𝔪) (t + 1) ω)) E
      (remVar (1 / 𝔪) (gridTime g (t + 1))) ((rootPath E (1 / 𝔪) ρ m g ω (t + 1)).getD 0))⁻¹ = _
    simp only [rootPath, hν, Option.bind_some, Option.getD_some]
  -- the sets
  set R : ℕ → Set (GridSpace (Site l) n Ωs) := fun t =>
    {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω t} with hR
  set J : ℕ → Set (GridSpace (Site l) n Ωs) := fun t => L t ∩
    {ω | ‖gridX g (1 / 𝔪) (t + 1) ω - gridX g (1 / 𝔪) t ω‖ +
      (gridTime g (t + 1) - gridTime g t) < r} with hJ
  have hRs : ∀ t, R (t + 1) = J t := fun t => by
    ext ω
    simp only [hR, hJ, L, typReach, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨by omega, fun j hj => h2 j (by omega)⟩, by omega, (h2 t (by omega)).1⟩,
        (h2 t (by omega)).2⟩
    · rintro ⟨⟨⟨-, h2⟩, h3, h4⟩, h5⟩
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj
      · exact ⟨h4, h5⟩
  have hJL : ∀ t, J t ⊆ L t := fun t => Set.inter_subset_left
  have hLR : ∀ t, L t ⊆ R t := fun t ω h => h.1
  have hRm : ∀ t, MeasurableSet[gridPast t] (R t) := fun t => tps_reach_meas hnode hτ t
  have hLm : ∀ t, MeasurableSet[gridPast t] (L t) := fun t => by
    have e : L t = R t ∩ {ω | τ ω ≤ t}ᶜ ∩
        {ω | typNode E 𝔪 cg ρ m g Lb Lb Lb ω t} := by
      ext ω
      simp only [L, hR, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le, and_assoc]
    rw [e]
    have h := hτ t
    rw [Nat.zero_add] at h
    exact ((hRm t).inter h.compl).inter (hnode t)
  have hJm : ∀ t, MeasurableSet[gridPast (t + 1)] (J t) := fun t => by
    refine (gridPast_mono (Nat.le_succ t) _ (hLm t)).inter ?_
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (t + 1)
    have h1 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) (t + 1) ω :=
      tps_gridX_past g _ le_rfl
    have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) t ω :=
      tps_gridX_past g _ (Nat.le_succ t)
    exact measurableSet_lt ((h1.sub h2).norm.add_const _) measurable_const
  have hRM : ∀ t, MeasurableSet (R t) := fun t => gridPast_le t _ (hRm t)
  have hLM : ∀ t, MeasurableSet (L t) := fun t => gridPast_le t _ (hLm t)
  have hJM : ∀ t, MeasurableSet (J t) := fun t => gridPast_le (t + 1) _ (hJm t)
  -- the node facts on the live event
  have hGt : ∀ t, ∀ ω ∈ L t, ∀ i j, ‖(typData E 𝔪 ρ m g ω t).G i j‖ ≤ B := by
    intro t ω hω i j
    obtain ⟨-, -, -, -, hball, hGp, -, -, -⟩ := hST 𝔪 h𝔪1 l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) t ω, gridTime g t)
        ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) (hs0 t) (hsT t) hω.2.2.1.2
    have h := (hball (gridX g (1 / 𝔪) t ω, gridTime g t) (by
      simpa using hR0)).2 i j
    rw [hGp] at h
    exact h
  have hGt1 : ∀ t, ∀ ω ∈ J t, ∀ i j, ‖(typData E 𝔪 ρ m g ω (t + 1)).G i j‖ ≤ B := by
    intro t ω hω i j
    obtain ⟨-, -, -, -, hball, -, -, -, -⟩ := hST 𝔪 h𝔪1 l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) t ω, gridTime g t)
        ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) (hs0 t) (hsT t) (hJL t hω).2.2.1.2
    have hmono : gridTime g t ≤ gridTime g (t + 1) := (tps_gridTime g).1 (Nat.le_succ t)
    have hq : ‖(gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1)).1 -
        (gridX g (1 / 𝔪) t ω, gridTime g t).1‖ +
        |(gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1)).2 -
          (gridX g (1 / 𝔪) t ω, gridTime g t).2| < 1 / C₁ * V ^ (-A₁) := by
      simp only
      rw [abs_of_nonneg (sub_nonneg.2 hmono)]
      exact hω.2.trans_le hrB
    rw [hnext t ω (hJL t hω).2.2]
    exact (hball _ hq).2 i j
  -- the frozen resolvent and the cut increments
  set Gc : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → Matrix (Site l) (Site l) ℂ := fun y =>
    (fieldPencil (respHam y.2.1) E (remVar (1 / 𝔪) y.2.2)
      ((contStep E (1 / 𝔪) ρ y.2 y.1).getD 0))⁻¹ with hGc
  have hGcm : Measurable Gc := by
    have h0 := (contStep_measurable (l := l) E (1 / 𝔪) ρ).2
    have hsw : Measurable fun y : (Site l → ℂ) × ((Site l → ℝ) × ℝ) => (y.2, y.1) :=
      measurable_snd.prodMk measurable_fst
    have h1 := h0.comp hsw
    have h2 := measurable_snd.prodMk h1
    have h3 := (tps_pencil_meas2 (l := l) E (1 / 𝔪)).comp h2
    exact h3
  set fcut : ((Site l → ℂ) × ((Site l → ℝ) × ℝ) → (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ) →
      ℕ → ℝ × (Site l → ℝ) × (Site l → ℂ) → (Site l → ℝ) → ℝ := fun H t y u =>
    y.1 * (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • u‖ + (gridTime g (t + 1) - gridTime g t) < r
      then H (y.2.2, (y.2.1 + Real.sqrt (g.stepVarN (1 / 𝔪) t) • u,
        gridTime g t + (gridTime g (t + 1) - gridTime g t))) (y.2.2, (y.2.1, gridTime g t))
      else 0) with hfcut
  have hfm : ∀ H, Measurable (Function.uncurry H) → ∀ t,
      Measurable (Function.uncurry (fcut H t)) := by
    intro H hH t
    have hu : Measurable fun p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) =>
        Real.sqrt (g.stepVarN (1 / 𝔪) t) • p.2 :=
      (continuous_const_smul (Real.sqrt (g.stepVarN (1 / 𝔪) t))).measurable.comp measurable_snd
    have hset : MeasurableSet {p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) |
        ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • p.2‖ + (gridTime g (t + 1) - gridTime g t) < r} :=
      measurableSet_lt (hu.norm.add_const _) measurable_const
    have h1 : Measurable fun p : (ℝ × (Site l → ℝ) × (Site l → ℂ)) × (Site l → ℝ) =>
        H (p.1.2.2, (p.1.2.1 + Real.sqrt (g.stepVarN (1 / 𝔪) t) • p.2,
          gridTime g t + (gridTime g (t + 1) - gridTime g t))) (p.1.2.2, (p.1.2.1, gridTime g t)) :=
      hH.comp ((measurable_fst.snd.snd.prodMk ((measurable_fst.snd.fst.add hu).prodMk
        measurable_const)).prodMk
        (measurable_fst.snd.snd.prodMk (measurable_fst.snd.fst.prodMk measurable_const)))
    exact measurable_fst.fst.mul (Measurable.ite hset h1 measurable_const)
  set Yv : ℕ → GridSpace (Site l) n Ωs → ℝ × (Site l → ℝ) × (Site l → ℂ) := fun t ω =>
    ((L t).indicator (fun _ => (1 : ℝ)) ω, gridX g (1 / 𝔪) t ω,
      (rootPath E (1 / 𝔪) ρ m g ω t).getD 0) with hYv
  have hYm : ∀ t, Measurable[gridPast t] (Yv t) := fun t => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast t
    exact (measurable_const.indicator (hLm t)).prodMk ((tps_gridX_past g _ le_rfl).prodMk
      (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g t).2)
  have hXs : ∀ t (ht : t < n) (ω : GridSpace (Site l) n Ωs),
      gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩ =
        gridX g (1 / 𝔪) (t + 1) ω := fun t ht ω => by
    have h := gridX_succ_sub g (1 / 𝔪) t ht ω
    funext y
    have hy := congrFun h y
    simp only [Pi.sub_apply, drawAt, dif_pos ht] at hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hid : ∀ (H : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ)
      (A : GridSpace (Site l) n Ωs → ℝ) (t : ℕ) (ht : t < n),
      (∀ ω ∈ L t, H ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
        (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1)))
        ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t)) = A ω) →
      (J t).indicator A = fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩) := by
    intro H A t ht hH
    funext ω
    have hsΔ : gridTime g t + (gridTime g (t + 1) - gridTime g t) = gridTime g (t + 1) := by ring
    by_cases hLω : ω ∈ L t
    · have hcond : ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩‖ +
          (gridTime g (t + 1) - gridTime g t) < r ↔ ω ∈ J t := by
        have hd : gridX g (1 / 𝔪) (t + 1) ω - gridX g (1 / 𝔪) t ω =
            Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩ := by
          rw [← hXs t ht ω, add_sub_cancel_left]
        change _ ↔ ω ∈ L t ∧ ‖gridX g (1 / 𝔪) (t + 1) ω - gridX g (1 / 𝔪) t ω‖ +
          (gridTime g (t + 1) - gridTime g t) < r
        rw [hd]
        exact ⟨fun h => ⟨hLω, h⟩, fun h => h.2⟩
      simp only [hfcut, hYv, Set.indicator_of_mem hLω, one_mul]
      by_cases hst : ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • ω.2.1 ⟨t, ht⟩‖ +
          (gridTime g (t + 1) - gridTime g t) < r
      · rw [if_pos hst, Set.indicator_of_mem (hcond.1 hst), hXs t ht ω, hsΔ, hH ω hLω]
      · rw [if_neg hst, Set.indicator_of_notMem (fun h => hst (hcond.2 h))]
    · rw [Set.indicator_of_notMem (fun h => hLω (hJL t h))]
      simp only [hfcut, hYv, Set.indicator_of_notMem hLω, zero_mul]
  -- the values of the frozen resolvent at the two nodes
  have hval : ∀ t (ω : GridSpace (Site l) n Ωs), ω ∈ L t →
      Gc ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
        (gridX g (1 / 𝔪) (t + 1) ω, gridTime g (t + 1))) = (typData E 𝔪 ρ m g ω (t + 1)).G ∧
      Gc ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t)) =
        (typData E 𝔪 ρ m g ω t).G := by
    intro t ω hω
    obtain ⟨-, -, -, -, -, hGp, -, -, -⟩ := hST 𝔪 h𝔪1 l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) t ω, gridTime g t)
        ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) (hs0 t) (hsT t) hω.2.2.1.2
    exact ⟨(hnext t ω hω.2.2).symm, hGp⟩
  -- the constants
  have hΔ : ∀ t, 0 ≤ gridTime g (t + 1) - gridTime g t := fun t =>
    sub_nonneg.2 ((tps_gridTime g).1 (Nat.le_succ t))
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Sw := (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)).trans hSw
    positivity
  have he : ∀ t, 0 ≤ e t := fun t => by positivity
  have hTs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ T := by
    rw [Finset.sum_range_sub (fun t => gridTime g t), tps_gridTime0, sub_zero]
    exact hTk
  have hdata : ∀ t, Measurable fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω t).G :=
    fun t => (tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g t).1.mono (gridPast_le t) le_rfl
  -- the drifts as functions
  set d : ℕ → κ → GridSpace (Site l) n Ωs → ℝ := fun t i => (L t).indicator (fun ω =>
    |c i| * ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖) with hd
  have hdsq : ∀ t ω, ∑ i, w i * d t i ω ^ 2 = (L t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
      ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖ ^ 2) ω := fun t ω => by
    by_cases hω : ω ∈ L t
    · simp only [hd, Set.indicator_of_mem hω, mul_pow, sq_abs, mul_assoc]
    · simp only [hd, Set.indicator_of_notMem hω]
      simp
  have hdi : ∀ t < k₀, Integrable (fun ω => ∑ i, w i * d t i ω ^ 2) μ ∧
      ∫ ω, ∑ i, w i * d t i ω ^ 2 ∂μ ≤ BD t := by
    intro t ht
    obtain ⟨q, hqi, hqle, hqB⟩ := hBD t ht
    have hm : Measurable fun ω => (L t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
        ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖ ^ 2) ω := by
      have hD := (tps_drift_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g t).mono (gridPast_le t) le_rfl
      exact (Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((tps_meas_entry hD (a i) (b i)).norm.pow_const 2)).indicator (hLM t)
    have h0 : ∀ ω, 0 ≤ (L t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
        ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖ ^ 2) ω := fun ω =>
      Set.indicator_nonneg (fun ω _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _)) ω
    have hI : Integrable (fun ω => (L t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
        ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖ ^ 2) ω) μ :=
      hqi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h0 ω)]; exact hqle ω)
    simp only [hdsq]
    exact ⟨hI, (integral_mono hI hqi hqle).trans hqB⟩
  -- one part (real or imaginary) of the coordinates
  have hpart : ∀ Lp : ℂ →L[ℝ] ℝ, (∀ u, |Lp u| ≤ ‖u‖) →
      Integrable (fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator (fun ω => ∑ i, w i *
        Lp ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i))) ^ 2) ω) μ ∧
      ∫ ω, (⨆ k : Fin (k₀ + 1), (R k).indicator (fun ω => ∑ i, w i *
        Lp ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i))) ^ 2) ω) ∂μ ≤
      8 * ∑ t ∈ Finset.range k₀, ∫ ω, ∑ i, w i * ((J t).indicator (fun ω =>
        Lp ((c i : ℂ) * ((typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) -
          (typData E 𝔪 ρ m g ω t).G (a i) (b i)))) ω) ^ 2 ∂μ +
        4 * T * ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) *
          ∫ ω, ∑ i, w i * d t i ω ^ 2 ∂μ +
        4 * (∑ i, w i) * (∑ t ∈ Finset.range k₀, e t) ^ 2 := by
    intro Lp hLp
    set x : ℕ → κ → GridSpace (Site l) n Ωs → ℝ := fun k i ω =>
      Lp ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i))) with hx
    set ξ : ℕ → κ → GridSpace (Site l) n Ωs → ℝ := fun t i => (J t).indicator (fun ω =>
      Lp ((c i : ℂ) * ((typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) -
        (typData E 𝔪 ρ m g ω t).G (a i) (b i)))) with hξ
    have hLpm : Measurable Lp := Lp.continuous.measurable
    have hξm : ∀ t i, Measurable[gridPast (t + 1)] (ξ t i) := fun t i => by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (t + 1)
      have h1 := (tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g (t + 1)).1
      have h2 := ((tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g t).1).mono
        (gridPast_mono (Nat.le_succ t)) le_rfl
      exact (hLpm.comp (measurable_const.mul ((tps_meas_entry h1 (a i) (b i)).sub
        (tps_meas_entry h2 (a i) (b i))))).indicator (hJm t)
    have hξM : ∀ t i ω, |ξ t i ω| ≤ Bc * (B + B) := fun t i ω => by
      by_cases hω : ω ∈ J t
      · simp only [hξ, Set.indicator_of_mem hω]
        refine (hLp _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hc i) ((norm_sub_le _ _).trans (add_le_add (hGt1 t ω hω _ _)
          (hGt t ω (hJL t hω) _ _))) (norm_nonneg _) hBc
      · simp only [hξ, Set.indicator_of_notMem hω, abs_zero]
        positivity
    have hxm : ∀ k i, Measurable (x k i) := fun k i =>
      hLpm.comp (measurable_const.mul ((tps_meas_entry (hdata k) (a i) (b i)).sub
        measurable_const))
    have hxs : ∀ k ≤ k₀, ∀ ω ∈ R k, ∀ i, x k i ω = ∑ t ∈ Finset.range k, ξ t i ω := by
      intro k
      induction k with
      | zero =>
        intro _ ω _ i
        simp only [hx, hG0, sub_self, mul_zero, map_zero, Finset.range_zero, Finset.sum_empty]
      | succ k ih =>
        intro hk ω hω i
        rw [hRs] at hω
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk) ω (hLR k (hJL k hω)) i]
        simp only [hx, hξ, Set.indicator_of_mem hω]
        rw [← map_add]
        congr 1
        ring
    -- the conditional means
    have hα : ∀ t < k₀, ∀ i, ∀ᵐ ω ∂μ,
        |μ[ξ t i | gridPast t] ω| ≤ (gridTime g (t + 1) - gridTime g t) * d t i ω + e t := by
      intro t htk i
      have ht : t < n := lt_of_lt_of_le htk hk₀
      set H : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ :=
        fun y y' => Lp ((c i : ℂ) * (Gc y (a i) (b i) - F (a i) (b i))) -
          Lp ((c i : ℂ) * (Gc y' (a i) (b i) - F (a i) (b i))) with hH
      have hHm : Measurable (Function.uncurry H) := by
        have h1 : Measurable fun p : ((Site l → ℂ) × ((Site l → ℝ) × ℝ)) ×
            ((Site l → ℂ) × ((Site l → ℝ) × ℝ)) => Gc p.1 (a i) (b i) :=
          (tps_meas_entry hGcm (a i) (b i)).comp measurable_fst
        have h2 : Measurable fun p : ((Site l → ℂ) × ((Site l → ℝ) × ℝ)) ×
            ((Site l → ℂ) × ((Site l → ℝ) × ℝ)) => Gc p.2 (a i) (b i) :=
          (tps_meas_entry hGcm (a i) (b i)).comp measurable_snd
        exact (hLpm.comp (measurable_const.mul (h1.sub measurable_const))).sub
          (hLpm.comp (measurable_const.mul (h2.sub measurable_const)))
      have hidi : ξ t i = fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩) := by
        refine hid H _ t ht fun ω hω => ?_
        simp only [hH, (hval t ω hω).1, (hval t ω hω).2]
        rw [← map_sub]
        congr 1
        ring
      have hint : Integrable (fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩)) μ := by
        rw [← hidi]
        exact Integrable.of_bound ((hξm t i).mono (gridPast_le _) le_rfl).aestronglyMeasurable
          (Bc * (B + B)) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hξM t i ω)
      rw [hidi]
      filter_upwards [grid_freeze P ⟨t, ht⟩ (Yv t) (hYm t) (fcut H t) (hfm H hHm t) hint]
        with ω hω
      rw [hω]
      have e1 : ∫ u, fcut H t (Yv t ω) u ∂(stdGauss (Site l)) =
          (L t).indicator (fun _ => (1 : ℝ)) ω * ∫ u, (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • u‖ +
            (gridTime g (t + 1) - gridTime g t) < r then
            H ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
              (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • u,
                gridTime g t + (gridTime g (t + 1) - gridTime g t)))
              ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
            else 0) ∂(stdGauss (Site l)) :=
        integral_const_mul _ _
      rw [e1]
      by_cases hLω : ω ∈ L t
      · rw [Set.indicator_of_mem hLω, one_mul]
        have hdt : d t i ω = |c i| * ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖ := by
          simp only [hd, Set.indicator_of_mem hLω]
        rw [hdt]
        obtain ⟨-, -, -, -, -, -, -, -, hfam⟩ := hST 𝔪 h𝔪1 l hl hlC E hE m hm hgap
          (gridX g (1 / 𝔪) t ω, gridTime g t)
            ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) (hs0 t) (hsT t) hLω.2.2.1.2
        obtain ⟨hΔ0, hΔm, hv⟩ := tps_step g hγ ht
        obtain ⟨hX, -⟩ := hfam a b c w Bc Sw hBc hw hc hSw _ _ r hΔ0 (hΔm.trans hmesh) hv
          hr0 hrB hr1
        obtain ⟨hXi, hXb⟩ := hX i
        set f := fun u : Site l → ℝ => if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • u‖ +
            (gridTime g (t + 1) - gridTime g t) < r then
            (c i : ℂ) * (Gc ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
              (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • u,
                gridTime g t + (gridTime g (t + 1) - gridTime g t))) (a i) (b i) -
                F (a i) (b i)) -
            (c i : ℂ) * (Gc ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
              (gridX g (1 / 𝔪) t ω, gridTime g t)) (a i) (b i) - F (a i) (b i)) else 0
          with hf
        have hfe : (fun u : Site l → ℝ => if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • u‖ +
            (gridTime g (t + 1) - gridTime g t) < r then
            H ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
              (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • u,
                gridTime g t + (gridTime g (t + 1) - gridTime g t)))
              ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
            else 0) = fun u => Lp (f u) := by
          funext u
          simp only [hf, hH]
          split_ifs
          · rw [map_sub]
          · rw [map_zero]
        have hfi : Integrable f (stdGauss (Site l)) := hXi
        rw [hfe, ContinuousLinearMap.integral_comp_comm Lp hfi]
        have h1 : |Lp (∫ u, f u ∂(stdGauss (Site l))) - (gridTime g (t + 1) - gridTime g t) *
            Lp ((c i : ℂ) * typDrift E 𝔪 ρ m g ω t (a i) (b i))| ≤ e t := by
          have e2 : Lp (∫ u, f u ∂(stdGauss (Site l))) - (gridTime g (t + 1) - gridTime g t) *
              Lp ((c i : ℂ) * typDrift E 𝔪 ρ m g ω t (a i) (b i)) =
              Lp ((∫ u, f u ∂(stdGauss (Site l))) - ((gridTime g (t + 1) - gridTime g t : ℝ) :
                ℂ) * ((c i : ℂ) * typDrift E 𝔪 ρ m g ω t (a i) (b i))) := by
            have hsm : ∀ (s : ℝ) (u : ℂ), Lp ((s : ℂ) * u) = s * Lp u := fun s u => by
              rw [show (s : ℂ) * u = s • u from (Complex.real_smul).symm, map_smul, smul_eq_mul]
            simp only [map_sub, hsm]
          rw [e2]
          exact (hLp _).trans hXb
        have h2 : |Lp ((c i : ℂ) * typDrift E 𝔪 ρ m g ω t (a i) (b i))| ≤
            |c i| * ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖ := by
          refine (hLp _).trans (le_of_eq ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        set X := Lp ((c i : ℂ) * typDrift E 𝔪 ρ m g ω t (a i) (b i))
        set A := Lp (∫ u, f u ∂(stdGauss (Site l)))
        calc |A| = |(A - (gridTime g (t + 1) - gridTime g t) * X) +
              (gridTime g (t + 1) - gridTime g t) * X| := by ring_nf
          _ ≤ |A - (gridTime g (t + 1) - gridTime g t) * X| +
              |(gridTime g (t + 1) - gridTime g t) * X| := abs_add_le _ _
          _ ≤ e t + (gridTime g (t + 1) - gridTime g t) *
              (|c i| * ‖typDrift E 𝔪 ρ m g ω t (a i) (b i)‖) := by
            refine add_le_add h1 ?_
            rw [abs_mul, abs_of_nonneg (hΔ t)]
            exact mul_le_mul_of_nonneg_left h2 (hΔ t)
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hLω, zero_mul, abs_zero]
        simp only [hd, Set.indicator_of_notMem hLω, mul_zero, zero_add]
        exact he t
    exact typicalPairSteps_core P k₀ R hRM w hw ξ hξm (Bc * (B + B)) hξM x hxm hxs
      (fun t => gridTime g (t + 1) - gridTime g t) e hΔ T hTs d (fun t ht => (hdi t ht).1) hα
  -- the increments of both parts
  have hξI : ∀ Lp : ℂ →L[ℝ] ℝ, (∀ u, |Lp u| ≤ ‖u‖) → ∀ t, Integrable (fun ω => ∑ i, w i *
      ((J t).indicator (fun ω => Lp ((c i : ℂ) * ((typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) -
        (typData E 𝔪 ρ m g ω t).G (a i) (b i)))) ω) ^ 2) μ := by
    intro Lp hLp t
    have hLpm : Measurable Lp := Lp.continuous.measurable
    refine Integrable.of_bound (Measurable.aestronglyMeasurable
      (Finset.measurable_sum _ fun i _ => measurable_const.mul (((hLpm.comp
        (measurable_const.mul ((tps_meas_entry (hdata (t + 1)) (a i) (b i)).sub
          (tps_meas_entry (hdata t) (a i) (b i))))).indicator (hJM t)).pow_const 2)))
        (∑ i, w i * (Bc * (B + B)) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases hω : ω ∈ J t
    · rw [Set.indicator_of_mem hω]
      refine (hLp _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hc i) ((norm_sub_le _ _).trans (add_le_add (hGt1 t ω hω _ _)
        (hGt t ω (hJL t hω) _ _))) (norm_nonneg _) hBc
    · rw [Set.indicator_of_notMem hω, abs_zero]
      positivity
  -- the bracket
  have hQ : ∀ t < k₀, ∫ ω, (J t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
      ‖(typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) - (typData E 𝔪 ρ m g ω t).G (a i) (b i)‖ ^ 2)
        ω ∂μ ≤ (gridTime g (t + 1) - gridTime g t) * BQ t + e t := by
    intro t htk
    have ht : t < n := lt_of_lt_of_le htk hk₀
    obtain ⟨q, hqi, hqle, hqB⟩ := hBQ t htk
    set H : (Site l → ℂ) × ((Site l → ℝ) × ℝ) → (Site l → ℂ) × ((Site l → ℝ) × ℝ) → ℝ :=
      fun y y' => ∑ i, w i * c i ^ 2 * ‖Gc y (a i) (b i) - Gc y' (a i) (b i)‖ ^ 2 with hH
    have hHm : Measurable (Function.uncurry H) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((((tps_meas_entry hGcm (a i) (b i)).comp measurable_fst).sub
          ((tps_meas_entry hGcm (a i) (b i)).comp measurable_snd)).norm.pow_const 2)
    have hidQ : (J t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
        ‖(typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) - (typData E 𝔪 ρ m g ω t).G (a i) (b i)‖ ^ 2)
        = fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩) :=
      hid H _ t ht fun ω hω => by simp only [hH, (hval t ω hω).1, (hval t ω hω).2]
    have hbd : ∀ ω, |(J t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
        ‖(typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) - (typData E 𝔪 ρ m g ω t).G (a i) (b i)‖ ^ 2)
          ω| ≤ ∑ i, w i * c i ^ 2 * (B + B) ^ 2 := fun ω => by
      have h0 : 0 ≤ ∑ i, w i * c i ^ 2 * (B + B) ^ 2 := Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _)
      by_cases hω : ω ∈ J t
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _))]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (hw i) (sq_nonneg _))
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
          (hGt1 t ω hω _ _) (hGt t ω (hJL t hω) _ _))) 2
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact h0
    have hint : Integrable (fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩)) μ := by
      rw [← hidQ]
      exact Integrable.of_bound ((Finset.measurable_sum _ fun i _ => measurable_const.mul
        (((tps_meas_entry (hdata (t + 1)) (a i) (b i)).sub
          (tps_meas_entry (hdata t) (a i) (b i))).norm.pow_const 2)).indicator (hJM t)
        |>.aestronglyMeasurable) _ (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)
    have hfr := grid_freeze P ⟨t, ht⟩ (Yv t) (hYm t) (fcut H t) (hfm H hHm t) hint
    have hup : ∀ ω, ∫ u, fcut H t (Yv t ω) u ∂(stdGauss (Site l)) ≤
        (gridTime g (t + 1) - gridTime g t) * q ω + e t := by
      intro ω
      have e1 : ∫ u, fcut H t (Yv t ω) u ∂(stdGauss (Site l)) =
          (L t).indicator (fun _ => (1 : ℝ)) ω * ∫ u, (if ‖Real.sqrt (g.stepVarN (1 / 𝔪) t) • u‖ +
            (gridTime g (t + 1) - gridTime g t) < r then
            H ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0,
              (gridX g (1 / 𝔪) t ω + Real.sqrt (g.stepVarN (1 / 𝔪) t) • u,
                gridTime g t + (gridTime g (t + 1) - gridTime g t)))
              ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0, (gridX g (1 / 𝔪) t ω, gridTime g t))
            else 0) ∂(stdGauss (Site l)) :=
        integral_const_mul _ _
      rw [e1]
      by_cases hLω : ω ∈ L t
      · rw [Set.indicator_of_mem hLω, one_mul]
        obtain ⟨-, -, -, -, -, hGp, -, -, hfam⟩ := hST 𝔪 h𝔪1 l hl hlC E hE m hm hgap
          (gridX g (1 / 𝔪) t ω, gridTime g t)
            ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) (hs0 t) (hsT t) hLω.2.2.1.2
        obtain ⟨hΔ0, hΔm, hv⟩ := tps_step g hγ ht
        obtain ⟨-, -, hQb⟩ := hfam a b c w Bc Sw hBc hw hc hSw _ _ r hΔ0 (hΔm.trans hmesh) hv
          hr0 hrB hr1
        have hq := hqle ω
        rw [Set.indicator_of_mem hLω] at hq
        refine le_trans (le_of_eq ?_) (hQb.trans (add_le_add
          (mul_le_mul_of_nonneg_left hq (hΔ t)) (le_of_eq rfl)))
        congr 1
        funext u
        split_ifs
        · simp only [hH, hGp, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, Finset.sum_const_zero, sub_zero]
          rw [(hval t ω hLω).2]
          rfl
        · rfl
      · rw [Set.indicator_of_notMem hLω, zero_mul]
        have hq := hqle ω
        rw [Set.indicator_of_notMem hLω] at hq
        exact add_nonneg (mul_nonneg (hΔ t) hq) (he t)
    calc ∫ ω, (J t).indicator (fun ω => ∑ i, w i * c i ^ 2 *
          ‖(typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) -
            (typData E 𝔪 ρ m g ω t).G (a i) (b i)‖ ^ 2) ω ∂μ
        = ∫ ω, fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩) ∂μ := by rw [hidQ]
      _ = ∫ ω, (μ[fun ω => fcut H t (Yv t ω) (ω.2.1 ⟨t, ht⟩) | gridPast t]) ω ∂μ :=
          (integral_condExp (gridPast_le t)).symm
      _ = ∫ ω, ∫ u, fcut H t (Yv t ω) u ∂(stdGauss (Site l)) ∂μ := integral_congr_ae hfr
      _ ≤ ∫ ω, ((gridTime g (t + 1) - gridTime g t) * q ω + e t) ∂μ :=
          integral_mono (integrable_condExp.congr hfr) ((hqi.const_mul _).add
            (integrable_const _)) hup
      _ = (gridTime g (t + 1) - gridTime g t) * ∫ ω, q ω ∂μ + e t := by
          rw [integral_add (hqi.const_mul _) (integrable_const _), integral_const_mul]
          simp
      _ ≤ _ := by gcongr; exact hΔ t
  -- the two parts
  have hre : ∀ u : ℂ, |Complex.reCLM u| ≤ ‖u‖ := fun u => by
    simpa using Complex.abs_re_le_norm u
  have him : ∀ u : ℂ, |Complex.imCLM u| ≤ ‖u‖ := fun u => by
    simpa using Complex.abs_im_le_norm u
  obtain ⟨hIre, hBre⟩ := hpart Complex.reCLM hre
  obtain ⟨hIim, hBim⟩ := hpart Complex.imCLM him
  have hsq : ∀ i (u : ℂ), w i * Complex.reCLM ((c i : ℂ) * u) ^ 2 +
      w i * Complex.imCLM ((c i : ℂ) * u) ^ 2 = w i * c i ^ 2 * ‖u‖ ^ 2 := fun i u => by
    have h1 : Complex.reCLM ((c i : ℂ) * u) ^ 2 + Complex.imCLM ((c i : ℂ) * u) ^ 2 =
        ‖(c i : ℂ) * u‖ ^ 2 := by
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [← mul_add, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsum : ∀ (S : Set (GridSpace (Site l) n Ωs)) (U : κ → GridSpace (Site l) n Ωs → ℂ) ω,
      S.indicator (fun ω => ∑ i, w i * c i ^ 2 * ‖U i ω‖ ^ 2) ω =
        S.indicator (fun ω => ∑ i, w i * Complex.reCLM ((c i : ℂ) * U i ω) ^ 2) ω +
        S.indicator (fun ω => ∑ i, w i * Complex.imCLM ((c i : ℂ) * U i ω) ^ 2) ω := by
    intro S U ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, ← Finset.sum_add_distrib, hsq]
    · simp only [Set.indicator_of_notMem hω, add_zero]
  set Φre : GridSpace (Site l) n Ωs → ℝ := fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator
    (fun ω => ∑ i, w i * Complex.reCLM ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) -
      F (a i) (b i))) ^ 2) ω with hΦre
  set Φim : GridSpace (Site l) n Ωs → ℝ := fun ω => ⨆ k : Fin (k₀ + 1), (R k).indicator
    (fun ω => ∑ i, w i * Complex.imCLM ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) -
      F (a i) (b i))) ^ 2) ω with hΦim
  have hind0 : ∀ (S : Set (GridSpace (Site l) n Ωs)) (f : GridSpace (Site l) n Ωs → ℝ),
      (∀ ω, 0 ≤ f ω) → ∀ ω, 0 ≤ S.indicator f ω := fun S f hf ω =>
    Set.indicator_nonneg (fun ω _ => hf ω) ω
  have hle : ∀ ω, Φ ω ≤ Φre ω + Φim ω := fun ω => by
    refine ciSup_le fun k => ?_
    rw [hsum]
    exact add_le_add
      (le_ciSup (f := fun k : Fin (k₀ + 1) => (R k).indicator (fun ω => ∑ i, w i *
        Complex.reCLM ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i))) ^ 2)
          ω) (Set.finite_range _).bddAbove k)
      (le_ciSup (f := fun k : Fin (k₀ + 1) => (R k).indicator (fun ω => ∑ i, w i *
        Complex.imCLM ((c i : ℂ) * ((typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i))) ^ 2)
          ω) (Set.finite_range _).bddAbove k)
  have hΦ0 : ∀ ω, 0 ≤ Φ ω := fun ω =>
    (hind0 _ _ (fun ω => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i)
      (sq_nonneg _)) (sq_nonneg _)) ω).trans (le_ciSup (f := fun k : Fin (k₀ + 1) =>
        (R k).indicator (fun ω => ∑ i, w i * c i ^ 2 *
          ‖(typData E 𝔪 ρ m g ω k).G (a i) (b i) - F (a i) (b i)‖ ^ 2) ω)
        (Set.finite_range _).bddAbove 0)
  have hΦm : Measurable Φ := Measurable.iSup fun k => (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (((tps_meas_entry (hdata k) (a i) (b i)).sub
      measurable_const).norm.pow_const 2)).indicator (hRM k)
  have hΦI : Integrable Φ μ := (hIre.add hIim).mono' hΦm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hΦ0 ω)]; exact hle ω)
  refine ⟨hΦI, (integral_mono hΦI (hIre.add hIim) hle).trans ?_⟩
  rw [integral_add' hIre hIim]
  -- the sum of the two bounds
  have hQs : ∑ t ∈ Finset.range k₀, ∫ ω, ∑ i, w i * ((J t).indicator (fun ω =>
        Complex.reCLM ((c i : ℂ) * ((typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) -
          (typData E 𝔪 ρ m g ω t).G (a i) (b i)))) ω) ^ 2 ∂μ +
      ∑ t ∈ Finset.range k₀, ∫ ω, ∑ i, w i * ((J t).indicator (fun ω =>
        Complex.imCLM ((c i : ℂ) * ((typData E 𝔪 ρ m g ω (t + 1)).G (a i) (b i) -
          (typData E 𝔪 ρ m g ω t).G (a i) (b i)))) ω) ^ 2 ∂μ ≤
      ∑ t ∈ Finset.range k₀, ((gridTime g (t + 1) - gridTime g t) * BQ t + e t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← integral_add (hξI _ hre t) (hξI _ him t)]
    refine le_trans (le_of_eq ?_) (hQ t (Finset.mem_range.1 ht))
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = _
    rw [hsum]
    by_cases hω : ω ∈ J t
    · simp only [Set.indicator_of_mem hω]
    · simp only [Set.indicator_of_notMem hω, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  have hDs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) *
      ∫ ω, ∑ i, w i * d t i ω ^ 2 ∂μ ≤
      ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) * BD t :=
    Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hdi t (Finset.mem_range.1 ht)).2
      (hΔ t)
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun t _ => hΔ t).trans hTs
  have h4T := mul_le_mul_of_nonneg_left hDs (by positivity : (0 : ℝ) ≤ 4 * T)
  have hsimp : (8 : ℝ) * T = 4 * T + 4 * T := by ring
  rw [hsimp, add_mul]
  linarith

end Frozen

/-! ### Translation covariance -/

section Cov

variable {l : ℕ} [NeZero l]

section Relabel

variable {e : Site l ≃ Site l}

omit [NeZero l] in
/-- Relabelling commutes with differences. -/
private theorem tps_sub {R : Type*} [Sub R] (r c : Site l → Site l)
    (A B : Matrix (Site l) (Site l) R) :
    (A - B).submatrix r c = A.submatrix r c - B.submatrix r c := rfl

/-- `(I − A)⁻¹` commutes with relabelling the sites. -/
private theorem tps_inv_one_sub (e : Site l ≃ Site l) (A : Matrix (Site l) (Site l) ℂ) :
    (1 - A.submatrix e e)⁻¹ = (1 - A)⁻¹.submatrix e e := by
  have h1 : (1 : Matrix (Site l) (Site l) ℂ) - A.submatrix e e = (1 - A).submatrix e e := by
    rw [tps_sub, submatrix_one_equiv]
  rw [h1, inv_submatrix_equiv]

/-- A relabelled vector under a relabelled matrix. -/
private theorem tps_mulVec (e : Site l ≃ Site l) {R : Type*} [CommRing R]
    (A : Matrix (Site l) (Site l) R) (v : Site l → R) :
    A.submatrix e e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ e := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

section Data

variable {d d' : RespData l}

/-- The mass scale of relabelled data. -/
private theorem tps_m (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) : d'.m = d.m := by
  subst hd
  rfl

/-- The mass of relabelled data. -/
private theorem tps_mass (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (a : Site l) :
    d'.mass a = d.mass (e a) := by
  subst hd
  rfl

/-- The matrix `C` of relabelled data. -/
private theorem tps_C (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.C = d.C.submatrix e e := by
  subst hd
  ext a b
  rfl

/-- The matrix `𝒬` of relabelled data. -/
private theorem tps_Qd (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.Qd = d.Qd.submatrix e e := by
  subst hd
  ext a b
  rfl

/-- The matrix `𝒮` of relabelled data. -/
private theorem tps_S (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.S = d.S.submatrix e e := by
  rw [RespData.S, RespData.S, tps_Qd hd, tps_inv_one_sub]

/-- The noise direction of relabelled data. -/
private theorem tps_Zdir (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (j : Site l) :
    d'.Zdir j = d.Zdir (e j) ∘ e := by
  funext a
  simp only [RespData.Zdir, Function.comp_apply, e.apply_eq_iff_eq, tps_mass hd, tps_m hd]

/-- The vector `u(j)` of relabelled data. -/
private theorem tps_u (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (j : Site l) :
    d'.u j = d.u (e j) ∘ e := by
  rw [RespData.u, RespData.u, tps_S hd, tps_Qd hd, tps_Zdir hd, submatrix_mul_equiv, tps_mulVec]
  rfl

/-- The drift matrix `B` of relabelled data. -/
private theorem tps_B (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.B = d.B.submatrix e e := by
  have hsum : ∀ F : Site l → Matrix (Site l) (Site l) ℂ,
      ∑ j, (F (e j)).submatrix e e = (∑ j, F j).submatrix e e := by
    intro F
    rw [Equiv.sum_comp e fun j => (F j).submatrix e e]
    ext a b
    simp only [submatrix_apply, Matrix.sum_apply]
  rw [RespData.B, RespData.B, ← hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tps_u hd, tps_Zdir hd, tps_C hd, ← submatrix_diagonal_equiv, submatrix_mul_equiv,
    tps_sub]

/-- The vector `g` of relabelled data. -/
private theorem tps_gd (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) (a : Site l) :
    d'.gd a = d.gd (e a) := by
  simp only [RespData.gd, tps_C hd, tps_B hd, submatrix_mul_equiv, submatrix_apply, tps_mass hd,
    tps_m hd]

/-- The vector `v = 𝒮g` of relabelled data. -/
private theorem tps_v (hd : d' = ⟨d.m, d.β, d.G.submatrix e e, d.ν ∘ e⟩) :
    d'.v = d.v ∘ e := by
  have hg : d'.gd = d.gd ∘ e := funext fun a => tps_gd hd a
  rw [RespData.v, RespData.v, tps_S hd, hg, tps_mulVec]

end Data

end Relabel

/-- Ward at a positive root with `Im ν ∈ [Y/2, 2Y]`: `β̃ ∑_j |G̃_ji|² ≤ 4` for `β̃ ≥ 0`. -/
private theorem tps_ward_col (Z : Site l → ℝ) {E β Y : ℝ} (hβ : 0 ≤ β) (hY : 0 < Y)
    {ν : Site l → ℂ} (hν : IsPositiveRoot (respHam Z) E β ν)
    (hy : ∀ x, Y / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * Y) (i : Site l) :
    β * ∑ j, ‖(fieldPencil (respHam Z) E β ν)⁻¹ j i‖ ^ 2 ≤ 4 := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  have hHs : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * G = 1 := by
    have e : fieldPencil (respHam Z) E β ν =
        respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column hHs hGK i
  have hGi : G i i = ν i := (hν.2.1 i).symm
  rw [hGi] at hw
  have hsum : β * (Y / 2) * ∑ j, ‖G j i‖ ^ 2 ≤ (ν i).im := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Complex.im_ofReal_mul]
    have := (hy j).1
    have h0 : 0 ≤ ‖G j i‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  have h2 := (hy i).2
  have hS : 0 ≤ ∑ j, ‖G j i‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-! ### The node facts of the pair estimate -/

section Node

/-- The column profile is symmetric: `p_u(x) = p_x(u)`. -/
private theorem tps_colProfile_symm (z : ℂ) (u x : Site l) :
    colProfile l z u x = colProfile l z x u := by
  simp only [colProfile, crossWeight, cyclicDist, min_comm]

/-- The column profile is invariant under translation. -/
private theorem tps_colProfile_shift (z : ℂ) (a o j : Site l) :
    colProfile l z (o + a) (j + a) = colProfile l z o j := by
  have h1 : ∀ x : Site l, (x + a).1 + (x + a).2 = (x.1 + x.2) + (a.1 + a.2) := fun x => by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  have h2 : ∀ x : Site l, (x + a).1 - (x + a).2 = (x.1 - x.2) + (a.1 - a.2) := fun x => by
    simp only [Prod.fst_add, Prod.snd_add]; ring
  simp only [colProfile, crossWeight, h1, h2, cyclicDist, add_sub_add_right_eq_sub]

/-- A matrix and its entrywise conjugate have the same operator norm bound. -/
private theorem tps_op_conj {M : Matrix (Site l) (Site l) ℂ} {c : ℝ}
    (hM : ∀ x : Site l → ℂ, ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2) :
    ∀ x : Site l → ℂ, ∑ a, ‖(M.map star *ᵥ x) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
  intro x
  have e : ∀ a, (M.map star *ᵥ x) a = star ((M *ᵥ star x) a) := fun a => by
    simp only [mulVec, dotProduct, map_apply, Pi.star_apply, star_sum, star_mul', star_star]
  have h := hM (star x)
  simp only [Pi.star_apply, norm_star] at h
  simp only [e, norm_star]
  exact h

/-- The node facts used for the drift of (13.28): in the window and the low ratio, at a good
node `p = (X, s)` with `e^s ≤ T₀`, `1 ≤ T₀`, `T₀⁴ ≤ Y` and the column tests (13.18) at levels
`T₀`, the resolvent `G̃` is symmetric; `|(G̃ diag(2ỹ/Y) G̃ᴴ)_ij| ≤ (2/(β̃Y))|G̃_ij|` with
`2ỹ/Y ≥ 1` (Ward); `‖𝒵₀‖ ≤ Ce^{−s/2}/Y` (13.21); `‖G̃ diag(p_o)‖ ≤ CT₀/η` (13.17);
`β̃∑_j|G̃_ij|² ≤ 4`; and `L^{−2}∑_k|w_k|⁴ ≤ C/Y⁴` for `w = (ỹ/Y)v` (13.25). -/
theorem typicalPairSteps_nodeFacts (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (T₀ : ℝ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ → Real.exp p.2 ≤ T₀ → 1 ≤ T₀ → T₀ ^ 4 ≤ m.im →
    let d := branchData 𝔪 E (1 / 𝔪) (fun _ => ν₀) p
    let β := remVar (1 / 𝔪) p.2
    let w : Site l → ℂ := fun k => ((d.y k / m.im : ℝ) : ℂ) * d.v k
    ColTests l z d.G T₀ T₀ T₀ →
    (∀ i j, d.G j i = d.G i j) ∧ (∀ k, 1 ≤ 2 * d.y k / m.im) ∧
    (∀ i j, ‖(d.G * diagonal (fun k => ((2 * d.y k / m.im : ℝ) : ℂ)) * d.Gᴴ) i j‖ ≤
      2 / (β * m.im) * ‖d.G i j‖) ∧
    (∀ x : Site l → ℂ, ∑ a, ‖(physZ0 d m.im *ᵥ x) a‖ ^ 2 ≤
      (C * Real.sqrt (Real.exp (-p.2)) / m.im) ^ 2 * ∑ a, ‖x a‖ ^ 2) ∧
    (∀ (o : Site l) (x : Site l → ℂ),
      ∑ a, ‖((d.G * diagonal (fun j => (colProfile l z o j : ℂ))) *ᵥ x) a‖ ^ 2 ≤
        (C * T₀ / z.im) ^ 2 * ∑ a, ‖x a‖ ^ 2) ∧
    (∀ i, β * ∑ j, ‖d.G i j‖ ^ 2 ≤ 4) ∧
    ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖w k‖ ^ 4 ≤ C / m.im ^ 4 := by
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨CFA, 𝔪a, hCFA, hFA⟩ := typ_fourthAvg aE (4 / min 1 cg) (2 * CL + 10) haE hCa
    (by linarith)
  obtain ⟨Cpb, 𝔪p, hCpb, hPB⟩ := cl_physical_bound aE (4 / min 1 cg) (2 * CL + 10) haE hCa
    (by linarith)
  obtain ⟨Clg, 𝔪c, hClg, hLG⟩ := cl_legs aE haE
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨Cpb + Clg + 16 * CFA, max (max 𝔪a 𝔪p) (max 𝔪c (max 𝔪b 2)), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow p ν₀ T₀ hs0 hsT hmarg hT hT1 hT4 d β w hcol
  have h𝔪a : 𝔪a ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪p : 𝔪p ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪c : 𝔪c ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪b : 𝔪b ≤ 𝔪 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪2 : 2 ≤ 𝔪 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h𝔪))
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨hst, hνp, -, hyd, -, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  have hY : 0 < m.im := hst.2.1
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη : 0 < z.im := by rw [hzim]; positivity
  set ν := fun q : (Site l → ℝ) × ℝ =>
    (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) q ν₀).getD 0 with hν
  have hy : ∀ x, m.im / 2 ≤ (ν p x).im ∧ (ν p x).im ≤ 2 * m.im := fun x => by
    rw [hνp]
    have h := hyd x
    change 1 / 2 ≤ (ν₀ x / (m.im : ℂ)).im ∧ (ν₀ x / (m.im : ℂ)).im ≤ 2 at h
    rw [Complex.div_ofReal_im, le_div_iff₀ hY, div_le_iff₀ hY] at h
    constructor <;> linarith [h.1, h.2]
  have hdata : branchData 𝔪 E (1 / 𝔪) ν p = d := by
    simp only [d, branchData, hνp]
  obtain ⟨Z, s⟩ := p
  have hroot : IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν₀ := by
    have h := hst.2.2.2.1.2.2 (Z, s) hst.2.2.2.2.1
    rwa [hνp] at h
  have hy₀ : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im := fun x => by
    have := hy x
    rwa [hνp] at this
  have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
  have hG : d.G = (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν₀)⁻¹ := rfl
  have hsym : ∀ i j, d.G j i = d.G i j := fun i j =>
    root_resolvent_symm (gen_herm Z) (gen_real Z) hroot.1 i j
  have hyd' : ∀ k, d.y k = (ν₀ k).im := fun k => rfl
  refine ⟨hsym, fun k => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyd', le_div_iff₀ hY]
    linarith [(hy₀ k).1]
  · -- Ward
    set A := respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
    have hA : A.IsHermitian := (gen_herm Z).sub
      (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
    have hK : fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν₀ =
        A - diagonal (fun k => ((remVar (1 / 𝔪) s : ℝ) : ℂ) * ν₀ k) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    have hKG : (A - diagonal (fun k => ((remVar (1 / 𝔪) s : ℝ) : ℂ) * ν₀ k)) * d.G = 1 := by
      rw [← hK, hG]
      exact mul_nonsing_inv _ hroot.1
    have hIm := Ward.imaginaryPart_resolvent_row hKG
    rw [Ward.absorption_diagonal hA] at hIm
    have hdiag : diagonal (fun k => ((2 * d.y k / m.im : ℝ) : ℂ)) =
        ((2 / (β * m.im) : ℝ) : ℂ) • diagonal (fun k =>
          ((((remVar (1 / 𝔪) s : ℝ) : ℂ) * ν₀ k).im : ℂ)) := by
      rw [← diagonal_smul]
      congr 1
      funext k
      have hβd : β = remVar (1 / 𝔪) s := rfl
      have hr0 : remVar (1 / 𝔪) s ≠ 0 := by rw [← hβd]; exact hβ0.ne'
      simp only [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hyd', hβd]
      push_cast
      have hr0' : ((remVar (1 / 𝔪) s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0
      have hY0' : ((m.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
      field_simp
    intro i j
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← hIm, Matrix.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sub_apply, conjTranspose_apply, hsym i j]
    simp only [smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [Complex.real_smul, norm_mul, Complex.norm_real]
    have h1 : ‖d.G i j - star (d.G i j)‖ ≤ 2 * ‖d.G i j‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_star]
      linarith
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith
  · -- the operator norm of `𝒵₀`
    intro x
    have h := hPB 𝔪 h𝔪p l hl E hE m hm 𝔪 ν _ Z s T₀ hst (by simpa using hy) hT4
      (by rw [hdata]; exact hcol.1)
    rw [hdata] at h
    refine (h x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ =>
      sq_nonneg _))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    gcongr
    linarith
  · -- the operator norm of `G̃ diag(p_o)`
    intro o x
    set K := weightedKernel l (colProfile l z o) 1 d.G with hKdef
    set c₀ := Clg * Real.sqrt (Real.exp s * T₀) with hc₀
    have hlegs : ∀ f, muNorm l z.im 2 (muApply l z.im K f) ≤ c₀ * muNorm l z.im 2 f :=
      ((hLG 𝔪 h𝔪c l hl E hE m hm hlow Z s ν₀ T₀ T₀ T₀ hs0 hroot hy₀ hT1 hT1 hT1
        (by rw [← hG]; exact hcol)).2.2 o).1
    have hc₀T : c₀ ≤ (Cpb + Clg + 16 * CFA) * T₀ := by
      have h1 : Real.sqrt (Real.exp s * T₀) ≤ T₀ := by
        refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hT (by linarith))).trans ?_
        rw [Real.sqrt_mul_self (by linarith)]
      calc c₀ ≤ Clg * T₀ := mul_le_mul_of_nonneg_left h1 hClg.le
        _ ≤ _ := by nlinarith
    have hop : ∀ f : Site l → ℂ, ∑ a, ‖(K *ᵥ f) a‖ ^ 2 ≤ (c₀ / z.im) ^ 2 * ∑ a, ‖f a‖ ^ 2 := by
      intro f
      have h1 := hlegs f
      have h2 := pow_le_pow_left₀ (show 0 ≤ muNorm l z.im 2 (muApply l z.im K f) from
        Real.rpow_nonneg (mul_nonneg hη.le (Finset.sum_nonneg fun x _ => by positivity)) _) h1 2
      rw [mul_pow, tps_mu2 hη.le, tps_mu2 hη.le] at h2
      have e : ∀ a, ‖muApply l z.im K f a‖ ^ 2 = z.im ^ 2 * ‖(K *ᵥ f) a‖ ^ 2 := fun a => by
        simp only [muApply, mulVec, dotProduct, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hη.le, mul_pow]
      have e2 : z.im * ∑ a, ‖muApply l z.im K f a‖ ^ 2 =
          z.im * ((∑ a, ‖(K *ᵥ f) a‖ ^ 2) * z.im ^ 2) := by
        simp only [e, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e2] at h2
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h4 : z.im * ((∑ a, ‖(K *ᵥ f) a‖ ^ 2) * z.im ^ 2) ≤
          z.im * (c₀ ^ 2 * ∑ x, ‖f x‖ ^ 2) := by linarith [h2]
      exact le_of_mul_le_mul_left h4 hη
    have hT : d.G * diagonal (fun j => (colProfile l z o j : ℂ)) = (Kᴴ).map star := by
      ext i j
      simp only [hKdef, mul_diagonal, map_apply, conjTranspose_apply, star_star, weightedKernel,
        of_apply, Pi.one_apply, Complex.ofReal_one, mul_one, hsym i j]
      ring
    rw [hT]
    refine (tps_op_conj (tps_op_star hop) x).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun a _ => sq_nonneg _))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hc₀T hη.le) 2
  · -- Ward on the rows
    intro i
    have h := tps_ward_col Z hβ0.le hY hroot hy₀ i
    rw [← hG] at h
    simpa only [hsym] using h
  · -- the fourth average of `w`
    have hinv : InvBound (clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))) (4 / min 1 cg) :=
      hst.2.2.2.2.2.1
    have hsize : PolySize (clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))) 𝔪 (2 * CL + 10) :=
      hst.2.2.2.2.2.2
    rw [hνp] at hinv hsize
    have hv4 := hFA 𝔪 h𝔪a l hl E hE m hm hlow Z s ν₀ T₀ hs0 hroot hy₀ hinv hsize hcol.1 hT4
    have hvv : d.v = (clData E (1 / 𝔪) m.im (Z, s) ν₀).v := by
      have h := (branchCl_unitFree (E := E) hγ hY ν (Z, s)).2.2.2.2.2.2.1
      rw [one_div_one_div] at h
      have h' : (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).v =
          (clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))).v := h.symm
      rw [hdata, hνp] at h'
      exact h'
    have hwj : ∀ j, ‖w j‖ ^ 4 ≤ 16 * ‖(clData E (1 / 𝔪) m.im (Z, s) ν₀).v j‖ ^ 4 := fun j => by
      simp only [w]
      rw [norm_mul, Complex.norm_real, hvv]
      have h1 : ‖d.y j / m.im‖ ≤ 2 := by
        rw [hyd', Real.norm_eq_abs, abs_div, abs_of_pos hY, div_le_iff₀ hY,
          abs_of_pos (by linarith [(hy₀ j).1])]
        exact (hy₀ j).2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
      rw [mul_pow]
      nlinarith [pow_nonneg (norm_nonneg ((clData E (1 / 𝔪) m.im (Z, s) ν₀).v j)) 4]
    have hl0 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
    have hY4 : m.im ^ (-4 : ℝ) = 1 / m.im ^ 4 := by
      rw [Real.rpow_neg hY.le, one_div]
      norm_num
    calc ((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖w j‖ ^ 4
        ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ j, 16 * ‖(clData E (1 / 𝔪) m.im (Z, s) ν₀).v j‖ ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hwj j) hl0
      _ = 16 * (((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖(clData E (1 / 𝔪) m.im (Z, s) ν₀).v j‖ ^ 4) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 16 * (CFA * m.im ^ (-4 : ℝ)) := mul_le_mul_of_nonneg_left hv4 (by norm_num)
      _ = 16 * CFA / m.im ^ 4 := by rw [hY4]; ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith

end Node

/-! ### The translation average of the diagonal insertion -/

section Avg

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The site shift is a measurable embedding. -/
private theorem tps_shift_emb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (a : Site l) : MeasurableEmbedding (siteShift (n := n) (Ωs := Ωs) a) := by
  have h1 := (siteShift_measurePreserving (n := n) P a).measurable
  have h2 := (siteShift_measurePreserving (n := n) P (-a)).measurable
  exact (MeasurableEquiv.mk ⟨siteShift a, siteShift (-a), fun ω => by simp [siteShift],
    fun ω => by simp [siteShift]⟩ h1 h2).measurableEmbedding

/-- Integrals are invariant under the site shift. -/
private theorem tps_shift_integral (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (a : Site l) (φ : GridSpace (Site l) n Ωs → ℝ) :
    ∫ ω, φ (siteShift a ω) ∂(gridMeasure P) = ∫ ω, φ ω ∂(gridMeasure P) :=
  (siteShift_measurePreserving P a).integral_comp (tps_shift_emb P a) φ

/-- The physical data at node `k` on the shifted sample are the relabelled data. -/
private theorem tps_typData_shift (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (a : Site l)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) :
    typData E 𝔪 ρ m g (siteShift a ω) k =
      ⟨(typData E 𝔪 ρ m g ω k).m, (typData E 𝔪 ρ m g ω k).β,
        (typData E 𝔪 ρ m g ω k).G.submatrix (Equiv.addRight a) (Equiv.addRight a),
        (typData E 𝔪 ρ m g ω k).ν ∘ Equiv.addRight a⟩ := by
  have hr : (rootPath E (1 / 𝔪) ρ m g (siteShift a ω) k).getD 0 =
      fun y => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 (y + a) := by
    rw [rootPath_siteShift]
    cases rootPath E (1 / 𝔪) ρ m g ω k with
    | none => rfl
    | some ν => rfl
  unfold typData
  rw [hr, gridX_siteShift]
  obtain ⟨-, -, hinv⟩ := fieldPencil_shift (gridX g (1 / 𝔪) k ω) E (remVar (1 / 𝔪) (gridTime g k))
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) a
  simp only [branchData, RespData.mk.injEq, true_and]
  refine ⟨?_, rfl⟩
  rw [hinv]
  rfl

/-- The translation average behind (13.28): in the window and the low ratio, with `1 ≤ T₀`,
`T₀⁴ ≤ Y`, a translation-invariant stopping index `τ` and a node `k` with `e^{s_k} ≤ T₀`, the
expectation on the live event of `a_s∑_k|w_k|⁴∑_j|G̃_kj|²p_x(j)²`, `w = (ỹ/Y)v`, is at most
`C𝔪²/Y⁴` for every `x` (average over `x` by translation covariance, `∑_xp_x(j)² ≤ CY/η`,
Ward and (13.25)). -/
theorem typicalPairSteps_avg (aE cg Cg CL CT aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ^ 4 ≤ m.im →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ k : ℕ, Real.exp (gridTime g k) ≤ T₀ → ∀ x : Site l,
    let A := {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω k}
    let S : GridSpace (Site l) n Ωs → ℝ := fun ω => Real.exp (-gridTime g k) *
      ∑ i, ‖(((typData E 𝔪 ρ m g ω k).y i / m.im : ℝ) : ℂ) * (typData E 𝔪 ρ m g ω k).v i‖ ^ 4 *
        ∑ j, ‖(typData E 𝔪 ρ m g ω k).G i j‖ ^ 2 * colProfile l z x j ^ 2
    Integrable (A.indicator S) (gridMeasure P) ∧
      ∫ ω, A.indicator S ω ∂(gridMeasure P) ≤ C * 𝔪 ^ 2 / m.im ^ 4 := by
  obtain ⟨CN, 𝔪N, hCN, hN⟩ := typicalPairSteps_nodeFacts aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cp, 𝔪p, hCp, hconv⟩ := colProfile_conv aE haE
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨4 * Cp * CN, max (max 𝔪N 𝔪p) (max 𝔪s 2), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT ρ T₀ hT1 hT4 τ hτ hτs k hk x A S
  have h𝔪N : 𝔪N ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪p : 𝔪p ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪s : 𝔪s ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  have hη : 0 < z.im := hm.1
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hY : 0 < m.im := by
    have := hη
    rw [hzim] at this
    exact pos_of_mul_pos_right this (by positivity)
  have hs0 : 0 ≤ gridTime g k := (tps_gridTime g).2.1 k
  have hsT : gridTime g k ≤ CT * Real.log 𝔪 := ((tps_gridTime g).2.2 k).trans hT
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl0 : 0 < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  set B := 4 * Cp * CN * 𝔪 ^ 2 / m.im ^ 4 with hB
  have hB0 : 0 ≤ B := by positivity
  set Sx : Site l → GridSpace (Site l) n Ωs → ℝ := fun x ω => Real.exp (-gridTime g k) *
    ∑ i, ‖(((typData E 𝔪 ρ m g ω k).y i / m.im : ℝ) : ℂ) * (typData E 𝔪 ρ m g ω k).v i‖ ^ 4 *
      ∑ j, ‖(typData E 𝔪 ρ m g ω k).G i j‖ ^ 2 * colProfile l z x j ^ 2 with hSx
  have hS0 : ∀ x ω, 0 ≤ Sx x ω := fun x ω => mul_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => by positivity))
  -- the sum over the centers of the squared profiles
  have hprof : ∀ j, ∑ x, colProfile l z x j ^ 2 ≤ Cp * 𝔪 := fun j => by
    have h := (hconv 𝔪 h𝔪p l hl E hE m hm j).1
    have h2 : muNorm l z.im 2 (fun x => (colProfile l z j x : ℂ)) ^ 2 ≤ Cp * m.im :=
      le_trans (le_add_of_nonneg_right (pow_nonneg (Real.rpow_nonneg (mul_nonneg hη.le
        (Finset.sum_nonneg fun x _ => by positivity)) _) 4)) h
    rw [tps_mu2 hη.le] at h2
    have e : ∑ x, ‖(colProfile l z j x : ℂ)‖ ^ 2 = ∑ x, colProfile l z x j ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, tps_colProfile_symm]
    rw [e, hzim] at h2
    have h3 : 1 / 𝔪 * m.im * ∑ x, colProfile l z x j ^ 2 ≤ 1 / 𝔪 * m.im * (Cp * 𝔪) := by
      calc _ ≤ Cp * m.im := h2
        _ = 1 / 𝔪 * m.im * (Cp * 𝔪) := by field_simp
    exact le_of_mul_le_mul_left h3 (by positivity)
  -- the average over the centers on the event
  have havg : ∀ ω ∈ A, ∑ x, Sx x ω ≤ (l : ℝ) ^ 2 * B := by
    intro ω hω
    obtain ⟨⟨-, hmarg⟩, hcolT⟩ := hω.2 k le_rfl
    have hexp : Real.exp (gridX g (1 / 𝔪) k ω, gridTime g k).2 ≤ T₀ := hk
    obtain ⟨hsym, -, -, -, -, hrow, hw4⟩ := hN 𝔪 h𝔪N l hl hlC E hE m hm hgap hlow
      (gridX g (1 / 𝔪) k ω, gridTime g k) ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) T₀ hs0 hsT
      hmarg hexp hT1 hT4 hcolT
    set d := typData E 𝔪 ρ m g ω k with hd
    set β := remVar (1 / 𝔪) (gridTime g k) with hβ
    have hβ0 : 0 < β := mul_pos (by positivity) (Real.exp_pos _)
    have hrow' : ∀ i, ∑ j, ‖d.G i j‖ ^ 2 ≤ 4 / β := fun i => by
      rw [le_div_iff₀ hβ0, mul_comm]
      exact hrow i
    have hexpβ : Real.exp (-gridTime g k) * (4 / β) = 4 * 𝔪 := by
      rw [hβ, remVar]
      field_simp
    calc ∑ x, Sx x ω
        = Real.exp (-gridTime g k) * ∑ i, ‖((d.y i / m.im : ℝ) : ℂ) * d.v i‖ ^ 4 *
            ∑ j, ‖d.G i j‖ ^ 2 * ∑ x, colProfile l z x j ^ 2 := by
          simp only [hSx, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ ≤ Real.exp (-gridTime g k) * ∑ i, ‖((d.y i / m.im : ℝ) : ℂ) * d.v i‖ ^ 4 *
            ((4 / β) * (Cp * 𝔪)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ?_ (by positivity)) (Real.exp_pos _).le
          calc ∑ j, ‖d.G i j‖ ^ 2 * ∑ x, colProfile l z x j ^ 2
              ≤ ∑ j, ‖d.G i j‖ ^ 2 * (Cp * 𝔪) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hprof j) (sq_nonneg _)
            _ = (∑ j, ‖d.G i j‖ ^ 2) * (Cp * 𝔪) := by rw [Finset.sum_mul]
            _ ≤ (4 / β) * (Cp * 𝔪) :=
                mul_le_mul_of_nonneg_right (hrow' i) (by positivity)
      _ = 4 * 𝔪 * (Cp * 𝔪) * ((l : ℝ) ^ 2 * (((l : ℝ) ^ 2)⁻¹ *
            ∑ i, ‖((d.y i / m.im : ℝ) : ℂ) * d.v i‖ ^ 4)) := by
          rw [← Finset.sum_mul, ← hexpβ, mul_inv_cancel_left₀ hl0.ne']
          ring
      _ ≤ 4 * 𝔪 * (Cp * 𝔪) * ((l : ℝ) ^ 2 * (CN / m.im ^ 4)) := by
          gcongr
          exact hw4
      _ = (l : ℝ) ^ 2 * B := by
          rw [hB]
          ring
  -- translation
  have hdata := fun (a : Site l) (ω : GridSpace (Site l) n Ωs) =>
    tps_typData_shift (Ωs := Ωs) E 𝔪 ρ m g a ω k
  have hSs : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs), Sx 0 (siteShift a ω) = Sx a ω := by
    intro a ω
    have hd := hdata a ω
    set d := typData E 𝔪 ρ m g ω k with hdd
    have hv : (typData E 𝔪 ρ m g (siteShift a ω) k).v = d.v ∘ Equiv.addRight a := tps_v hd
    have hy : ∀ i, (typData E 𝔪 ρ m g (siteShift a ω) k).y i = d.y (i + a) := fun i => by
      rw [hd]
      rfl
    have hG : ∀ i j, (typData E 𝔪 ρ m g (siteShift a ω) k).G i j = d.G (i + a) (j + a) :=
      fun i j => by rw [hd]; rfl
    simp only [hSx, hv, hy, hG, Function.comp_apply, Equiv.coe_addRight]
    congr 1
    have hp : ∀ j, colProfile l z 0 j = colProfile l z a (j + a) := fun j => by
      have := tps_colProfile_shift z a 0 j
      rw [zero_add] at this
      exact this.symm
    simp only [hp]
    rw [← Equiv.sum_comp (Equiv.addRight a) (fun i => ‖((d.y i / m.im : ℝ) : ℂ) * d.v i‖ ^ 4 *
      ∑ j, ‖d.G i j‖ ^ 2 * colProfile l z a j ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_addRight]
    congr 1
    exact (Equiv.sum_comp (Equiv.addRight a) (fun j => ‖d.G (i + a) j‖ ^ 2 *
      colProfile l z a j ^ 2))
  have hAs : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs), siteShift a ω ∈ A ↔ ω ∈ A := by
    intro a ω
    simp only [A, Set.mem_setOf_eq, typLive, hτs]
    exact and_congr Iff.rfl (forall₂_congr fun j _ =>
      (typTests_shift E 𝔪 cg ρ m g T₀ T₀ T₀ 0 0 a ω j).1)
  -- measurability
  have hAm : MeasurableSet A := by
    have e : A = {ω | τ ω ≤ k}ᶜ ∩ ⋂ j, ⋂ (_ : j ≤ k),
        {ω | typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω j} := by
      ext ω
      simp only [A, typLive, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iInter, not_le]
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
    · have h := hτ k
      rw [Nat.zero_add] at h
      exact (gridPast_le k _ h).compl
    · exact gridPast_le j _ ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ 0 0 0 0).1
        j).1
  obtain ⟨hGm, hνm⟩ := tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g k
  have hGm' := hGm.mono (gridPast_le k) le_rfl
  have hνm' := hνm.mono (gridPast_le k) le_rfl
  have hwm := (tps_physZ_measurable 𝔪 (remVar (1 / 𝔪) (gridTime g k)) m.im hGm' hνm').2
  have hSm : ∀ x, Measurable (Sx x) := fun x => by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    refine (((measurable_pi_apply i).comp hwm).norm.pow_const 4).mul
      (Finset.measurable_sum _ fun j _ => ?_)
    exact ((tps_meas_entry hGm' i j).norm.pow_const 2).mul measurable_const
  -- integrability and the equal expectations
  have hsum : ∀ ω, ∑ x, A.indicator (Sx x) ω ≤ (l : ℝ) ^ 2 * B := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      exact havg ω hω
    · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero]
      positivity
  have hfi : ∀ x, Integrable (A.indicator (Sx x)) μ := fun x => by
    refine (integrable_const ((l : ℝ) ^ 2 * B)).mono'
      (((hSm x).indicator hAm).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun ω _ => hS0 x ω) ω)]
    exact (Finset.single_le_sum (f := fun x => A.indicator (Sx x) ω)
      (fun x _ => Set.indicator_nonneg (fun ω _ => hS0 x ω) ω) (Finset.mem_univ x)).trans
      (hsum ω)
  refine ⟨hfi x, ?_⟩
  have hsh : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs),
      A.indicator (Sx 0) (siteShift a ω) = A.indicator (Sx a) ω := fun a ω => by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem ((hAs a ω).2 h), Set.indicator_of_mem h, hSs]
    · rw [Set.indicator_of_notMem (fun h' => h ((hAs a ω).1 h')), Set.indicator_of_notMem h]
  have hI : ∀ j, ∫ ω, A.indicator (Sx j) ω ∂μ = ∫ ω, A.indicator (Sx 0) ω ∂μ := fun j => by
    rw [← tps_shift_integral P j (A.indicator (Sx 0))]
    exact integral_congr_ae (ae_of_all _ fun ω => (hsh j ω).symm)
  have hS : ∑ j, ∫ ω, A.indicator (Sx j) ω ∂μ ≤ (l : ℝ) ^ 2 * B := by
    rw [← integral_finsetSum _ fun j _ => hfi j]
    calc ∫ ω, ∑ j, A.indicator (Sx j) ω ∂μ ≤ ∫ _ω, (l : ℝ) ^ 2 * B ∂μ :=
          integral_mono (integrable_finsetSum _ fun j _ => hfi j) (integrable_const _) hsum
      _ = (l : ℝ) ^ 2 * B := by simp
  simp only [hI, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hS
  have h0 : ∫ ω, A.indicator (Sx 0) ω ∂μ ≤ B := le_of_mul_le_mul_left hS hl0
  change ∫ ω, A.indicator (Sx x) ω ∂μ ≤ B
  rw [hI x]
  exact h0

end Avg

end Cov

/-! ### Auxiliary bounds for the assembly of (13.28) -/

section Aux

/-- In the window, `1 ≤ Y ≤ 𝔪`. -/
private theorem tps_Y (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → 1 ≤ m.im ∧ m.im ≤ 𝔪 := by
  obtain ⟨Cw, hCw, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₁, h𝔪₁⟩ := hW 1 one_pos
  refine ⟨max 𝔪₁ (Real.exp Cw), fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  obtain ⟨hz, hr, -, hlog⟩ := h𝔪₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  have he : Real.exp Cw ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := (Real.exp_pos _).trans_le he
  have hlog𝔪 : Cw ≤ Real.log 𝔪 := by
    rw [← Real.log_exp Cw]
    exact Real.log_le_log (Real.exp_pos _) he
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  rw [hzim] at hz hlog hr
  have hY : 0 < m.im := by
    have := mul_pos hz h𝔪0
    rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hlY : Real.log m.im < 0 := Real.log_neg hY hlt
    have h1 : Real.log 𝔪 - Real.log m.im ≤ |Real.log (m.im / 𝔪)| := by
      rw [Real.log_div hY.ne' h𝔪0.ne']
      rw [abs_sub_comm]
      exact le_abs_self _
    nlinarith
  · have h1 : m.im / 𝔪 ≤ 1 := by linarith [abs_nonneg ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re]
    rwa [div_le_one h𝔪0] at h1

/-- In the window, `1 ≤ Y ≤ 𝔪` for the free root `m` of Lemma 2 [fr:root], `Y = Im m`. -/
theorem typicalPairSteps_im (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → 1 ≤ m.im ∧ m.im ≤ 𝔪 :=
  tps_Y aE haE

/-- The weighted step sum `∑_{t<k₀}Δs_te^{−s_t} ≤ 3` for a mesh at most `1`. -/
private theorem tps_tele {n : ℕ} (g : GridNodes n) (hmesh : g.mesh ≤ 1) {k₀ : ℕ} (hk₀ : k₀ ≤ n) :
    ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) * Real.exp (-gridTime g t) ≤
      3 := by
  have hstep : ∀ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) *
      Real.exp (-gridTime g t) ≤
      Real.exp 1 * (Real.exp (-gridTime g t) - Real.exp (-gridTime g (t + 1))) := by
    intro t ht
    have htn : t < n := lt_of_lt_of_le (Finset.mem_range.1 ht) hk₀
    obtain ⟨hΔ0, hΔm, -⟩ := tps_step g (le_refl (0 : ℝ)) htn
    set Δ := gridTime g (t + 1) - gridTime g t with hΔ
    have hΔ1 : Δ ≤ 1 := hΔm.trans hmesh
    have e : Real.exp (-gridTime g (t + 1)) = Real.exp (-gridTime g t) * Real.exp (-Δ) := by
      rw [← Real.exp_add]
      congr 1
      rw [hΔ]
      ring
    have h1 : Δ * Real.exp (-Δ) ≤ 1 - Real.exp (-Δ) := by
      have h2 := Real.add_one_le_exp Δ
      have h3 : Real.exp Δ * Real.exp (-Δ) = 1 := by rw [← Real.exp_add]; simp
      have h4 : 0 < Real.exp (-Δ) := Real.exp_pos _
      nlinarith
    have h5 : Real.exp (-1) ≤ Real.exp (-Δ) := Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h7 : Δ ≤ Real.exp 1 * (1 - Real.exp (-Δ)) := by
      have h8 : Δ * Real.exp (-1) ≤ 1 - Real.exp (-Δ) :=
        (mul_le_mul_of_nonneg_left h5 hΔ0.le).trans h1
      have h9 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos 1).le
      calc Δ = Real.exp 1 * (Δ * Real.exp (-1)) := by rw [mul_comm Δ, ← mul_assoc, h6, one_mul]
        _ ≤ _ := h9
    rw [e]
    have h10 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-gridTime g t)).le
    calc Δ * Real.exp (-gridTime g t) ≤ Real.exp 1 * (1 - Real.exp (-Δ)) *
          Real.exp (-gridTime g t) := h10
      _ = _ := by ring
  calc _ ≤ ∑ t ∈ Finset.range k₀,
        Real.exp 1 * (Real.exp (-gridTime g t) - Real.exp (-gridTime g (t + 1))) :=
        Finset.sum_le_sum hstep
    _ = Real.exp 1 * (Real.exp (-gridTime g 0) - Real.exp (-gridTime g k₀)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t => Real.exp (-gridTime g t))]
    _ ≤ Real.exp 1 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
        rw [tps_gridTime0, neg_zero, Real.exp_zero]
        linarith [Real.exp_pos (-gridTime g k₀)]
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

/-- The step errors of the maximal estimate sum to at most `1/V²` on a fine mesh. -/
private theorem tps_err {n : ℕ} (g : GridNodes n) {V C₁ W₁ W B K₁ T D r : ℝ} (k₀ : ℕ)
    (hV : 1 ≤ V) (hW : 0 < W) (hW₁ : 0 < W₁) (hD : 1 ≤ D) (hK₁ : 0 ≤ K₁) (hKD : K₁ ≤ D * V ^ 2)
    (hB : 0 ≤ B) (hBV : B + V + 1 ≤ (C₁ + 2) * W₁ * V) (hC₁ : 0 ≤ C₁)
    (hVC : 57600 * D * (C₁ + 2) ^ 2 ≤ V) (hr : r = W⁻¹)
    (hT : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ T) (hTV : T ≤ V)
    (hmesh : Real.sqrt g.mesh ≤ (W₁ ^ 2 * W ^ 2 * V ^ 12)⁻¹) (hk₀ : k₀ ≤ n) :
    ∑ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 * (32 * K₁ * (B + V + 1) ^ 2) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r ^ 2 ≤ 1 / V ^ 2 := by
  have hV0 : 0 < V := by linarith
  have hstep : ∀ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 * (32 * K₁ * (B + V + 1) ^ 2) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r ^ 2 ≤
      57600 * D * (C₁ + 2) ^ 2 / V ^ 6 * (gridTime g (t + 1) - gridTime g t) := by
    intro t ht
    have htn : t < n := lt_of_lt_of_le (Finset.mem_range.1 ht) hk₀
    obtain ⟨hΔ0, hΔm, -⟩ := tps_step g (le_refl (0 : ℝ)) htn
    set Δ := gridTime g (t + 1) - gridTime g t with hΔ
    have hs3 : Real.sqrt Δ ^ 3 ≤ Δ * (W₁ ^ 2 * W ^ 2 * V ^ 12)⁻¹ := by
      have e : Real.sqrt Δ ^ 3 = Δ * Real.sqrt Δ := by
        rw [pow_succ, Real.sq_sqrt hΔ0.le]
      rw [e]
      exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hΔm).trans hmesh) hΔ0.le
    have hV2 : (V + 2) ^ 2 ≤ 9 * V ^ 2 := by nlinarith
    have hBV2 : (B + V + 1) ^ 2 ≤ ((C₁ + 2) * W₁ * V) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hBV 2
    rw [hr]
    calc 200 * (V + 2) ^ 2 * (32 * K₁ * (B + V + 1) ^ 2) * Real.sqrt Δ ^ 3 / W⁻¹ ^ 2
        ≤ 200 * (9 * V ^ 2) * (32 * (D * V ^ 2) * ((C₁ + 2) * W₁ * V) ^ 2) *
            (Δ * (W₁ ^ 2 * W ^ 2 * V ^ 12)⁻¹) / W⁻¹ ^ 2 := by
          gcongr
      _ = 57600 * D * (C₁ + 2) ^ 2 / V ^ 6 * Δ := by
          field_simp
          ring
  calc _ ≤ ∑ t ∈ Finset.range k₀,
        57600 * D * (C₁ + 2) ^ 2 / V ^ 6 * (gridTime g (t + 1) - gridTime g t) :=
        Finset.sum_le_sum hstep
    _ = 57600 * D * (C₁ + 2) ^ 2 / V ^ 6 *
        ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) := by rw [Finset.mul_sum]
    _ ≤ 57600 * D * (C₁ + 2) ^ 2 / V ^ 6 * V :=
        mul_le_mul_of_nonneg_left (hT.trans hTV) (by positivity)
    _ ≤ V / V ^ 6 * V := by gcongr
    _ ≤ 1 / V ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : V ^ 2 ≤ V ^ 4 := pow_le_pow_right₀ hV (by norm_num)
        nlinarith [pow_pos hV0 2, pow_pos hV0 4]

/-- The square root of the mesh in terms of `W₁ = V^{A₁}`, `W = V^A` for
`δ_g ≤ V^{−(4A₁ + 4A + 24)}`. -/
private theorem tps_mesh {n : ℕ} (g : GridNodes n) {V A₁ A : ℝ} (hV : 1 ≤ V)
    (hmesh : g.mesh ≤ V ^ (-(4 * A₁ + 4 * A + 24))) :
    Real.sqrt g.mesh ≤ ((V ^ A₁) ^ 2 * (V ^ A) ^ 2 * V ^ 12)⁻¹ := by
  have hV0 : 0 < V := by linarith
  have e : V ^ (-(4 * A₁ + 4 * A + 24)) = (((V ^ A₁) ^ 2 * (V ^ A) ^ 2 * V ^ 12) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hV0.le, Real.rpow_add hV0, Real.rpow_add hV0,
      show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show 4 * A₁ = A₁ * ((4 : ℕ) : ℝ) by push_cast; ring,
      show 4 * A = A * ((4 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul hV0.le, Real.rpow_mul hV0.le, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [e] at hmesh
  calc Real.sqrt g.mesh ≤ Real.sqrt ((((V ^ A₁) ^ 2 * (V ^ A) ^ 2 * V ^ 12) ^ 2)⁻¹) :=
        Real.sqrt_le_sqrt hmesh
    _ = ((V ^ A₁) ^ 2 * (V ^ A) ^ 2 * V ^ 12)⁻¹ := by
        rw [Real.sqrt_inv, Real.sqrt_sq (by positivity)]

/-- `2√a√b ≤ λa + b/λ` for `a, b ≥ 0`, `λ > 0`. -/
private theorem tps_amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    2 * (Real.sqrt a * Real.sqrt b) ≤ c * a + b / c := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h4 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have h5 : 0 ≤ (c * Real.sqrt a - Real.sqrt b) ^ 2 * c⁻¹ :=
    mul_nonneg (sq_nonneg _) (inv_pos.2 hc).le
  have e : (c * Real.sqrt a - Real.sqrt b) ^ 2 * c⁻¹ =
      c * (c * c⁻¹) * Real.sqrt a ^ 2 - 2 * (c * c⁻¹) * (Real.sqrt a * Real.sqrt b) +
        Real.sqrt b ^ 2 * c⁻¹ := by ring
  rw [h4, h1, h2] at e
  rw [div_eq_mul_inv]
  linarith

/-- `|a| ≤ 1 + a²`. -/
private theorem tps_abs_le (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
  have := sq_abs a
  nlinarith [abs_nonneg a, sq_nonneg (|a| - 1)]

/-- The count of the maximal estimate: with `∑_te_t ≤ 1`, `W(∑_te_t)² ≤ 1`,
`∑_tΔs_te^{−s_t} ≤ 3` and `∑_tΔs_t ≤ T`, the bound of the maximal estimate with
`B_Q(t) = e^{−s_t}Q` and `B_D(t) = D` is at most `24Q + 16 + 8T²D`. -/
private theorem tps_final {n : ℕ} (g : GridNodes n) (k₀ : ℕ) (e : ℕ → ℝ) {Qc Dc T W : ℝ}
    (he0 : ∀ t, 0 ≤ e t) (hε : ∑ t ∈ Finset.range k₀, e t ≤ 1)
    (hWε : W * (∑ t ∈ Finset.range k₀, e t) ^ 2 ≤ 1)
    (hQc : 0 ≤ Qc) (hDc : 0 ≤ Dc) (hT0 : 0 ≤ T)
    (htele : ∑ t ∈ Finset.range k₀,
      (gridTime g (t + 1) - gridTime g t) * Real.exp (-gridTime g t) ≤ 3)
    (hTs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ T) :
    8 * (∑ t ∈ Finset.range k₀, ((gridTime g (t + 1) - gridTime g t) *
        (Real.exp (-gridTime g t) * Qc) + e t)) +
      8 * T * (∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) * Dc) +
      8 * W * (∑ t ∈ Finset.range k₀, e t) ^ 2 ≤ 24 * Qc + 16 + 8 * T ^ 2 * Dc := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) *
      (Real.exp (-gridTime g t) * Qc) = Qc * ∑ t ∈ Finset.range k₀,
        (gridTime g (t + 1) - gridTime g t) * Real.exp (-gridTime g t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) * Dc =
      Dc * ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h1, h2]
  have h3 := mul_le_mul_of_nonneg_left htele hQc
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTs hDc) hT0
  have h5 : 0 ≤ ∑ t ∈ Finset.range k₀, e t := Finset.sum_nonneg fun t _ => he0 t
  nlinarith

/-- `η²∑_{ij}p_i²p_j²|G_ij|² ≤ 2η∑p⁴ + η∑_i(η∑_j|F_ij|²p_j²)² + η∑_i(η∑_j|G_ij − F_ij|²p_j²)²`. -/
private theorem tps_psi {ι : Type*} [Fintype ι] (G F : Matrix ι ι ℂ) (p : ι → ℝ) {η : ℝ}
    (hη : 0 ≤ η) :
    η ^ 2 * ∑ i, ∑ j, p i ^ 2 * p j ^ 2 * ‖G i j‖ ^ 2 ≤
      2 * (η * ∑ i, p i ^ 4) + η * (∑ i, (η * ∑ j, ‖F i j‖ ^ 2 * p j ^ 2) ^ 2) +
        η * ∑ i, (η * ∑ j, ‖G i j - F i j‖ ^ 2 * p j ^ 2) ^ 2 := by
  have hGF : ∀ i j, ‖G i j‖ ^ 2 ≤ 2 * ‖F i j‖ ^ 2 + 2 * ‖G i j - F i j‖ ^ 2 := fun i j => by
    have := tps_sq_add (F i j) (G i j - F i j)
    rwa [add_sub_cancel] at this
  have e1 : η ^ 2 * ∑ i, ∑ j, p i ^ 2 * p j ^ 2 * ‖G i j‖ ^ 2 =
      η * ∑ i, p i ^ 2 * (η * ∑ j, ‖G i j‖ ^ 2 * p j ^ 2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i, η * ∑ j, ‖G i j‖ ^ 2 * p j ^ 2 ≤
      2 * (η * ∑ j, ‖F i j‖ ^ 2 * p j ^ 2) + 2 * (η * ∑ j, ‖G i j - F i j‖ ^ 2 * p j ^ 2) := by
    intro i
    have h3 : η * ∑ j, ‖G i j‖ ^ 2 * p j ^ 2 ≤
        η * ∑ j, (2 * (‖F i j‖ ^ 2 * p j ^ 2) + 2 * (‖G i j - F i j‖ ^ 2 * p j ^ 2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
        nlinarith [hGF i j, sq_nonneg (p j)]) hη
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    linarith
  rw [e1]
  have h4 : ∀ i, p i ^ 2 * (η * ∑ j, ‖G i j‖ ^ 2 * p j ^ 2) ≤
      2 * p i ^ 4 + (η * ∑ j, ‖F i j‖ ^ 2 * p j ^ 2) ^ 2 +
        (η * ∑ j, ‖G i j - F i j‖ ^ 2 * p j ^ 2) ^ 2 := by
    intro i
    have h5 := mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg (p i))
    nlinarith [sq_nonneg (p i ^ 2 - η * ∑ j, ‖F i j‖ ^ 2 * p j ^ 2),
      sq_nonneg (p i ^ 2 - η * ∑ j, ‖G i j - F i j‖ ^ 2 * p j ^ 2)]
  calc η * ∑ i, p i ^ 2 * (η * ∑ j, ‖G i j‖ ^ 2 * p j ^ 2)
      ≤ η * ∑ i, (2 * p i ^ 4 + (η * ∑ j, ‖F i j‖ ^ 2 * p j ^ 2) ^ 2 +
        (η * ∑ j, ‖G i j - F i j‖ ^ 2 * p j ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h4 i) hη
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

end Aux

section Sup

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- A node `t ≤ k₀` reached at radius `r` lies below the maximum over the reached nodes. -/
private theorem tps_le_sup {E 𝔪 cg ρ : ℝ} {m : ℂ} {g : GridNodes n} {Lb r : ℝ}
    {τ : GridSpace (Site l) n Ωs → ℕ} {k₀ t : ℕ} (ht : t ≤ k₀)
    (Φ : GridSpace (Site l) n Ωs → ℕ → ℝ) (ω : GridSpace (Site l) n Ωs)
    (h : typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω t) :
    Φ ω t ≤ typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ ω := by
  classical
  unfold typSup
  have := le_ciSup (Set.finite_range (fun k : Fin (k₀ + 1) =>
    if typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k then Φ ω k else 0)).bddAbove
    (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k₀ + 1))
  simp only [if_pos h] at this
  convert this

/-- The maximum over the reached nodes of a nonnegative family is nonnegative. -/
private theorem tps_sup_nonneg {E 𝔪 cg ρ : ℝ} {m : ℂ} {g : GridNodes n} {Lb r : ℝ}
    {τ : GridSpace (Site l) n Ωs → ℕ} {k₀ : ℕ} (Φ : GridSpace (Site l) n Ωs → ℕ → ℝ)
    (h0 : ∀ ω k, 0 ≤ Φ ω k) (ω : GridSpace (Site l) n Ωs) :
    0 ≤ typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ ω := by
  classical
  unfold typSup
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (0 : Fin (k₀ + 1)))
  split_ifs
  · exact h0 ω _
  · exact le_rfl

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The comparison of the maxima at the radii `r ≤ r₀`. -/
private theorem tps_sup (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {E 𝔪 cg ρ : ℝ} {m : ℂ} {g : GridNodes n} {Lb r r₀ : ℝ} {τ : GridSpace (Site l) n Ωs → ℕ}
    {k₀ : ℕ} (hr : r ≤ r₀)
    (hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g Lb Lb Lb ω k})
    (hτ : IsStopIdx 0 τ) (Φ₁ Φ₂ : GridSpace (Site l) n Ωs → ℕ → ℝ)
    (h0 : ∀ ω k, 0 ≤ Φ₁ ω k) (hle : ∀ ω k, Φ₁ ω k ≤ Φ₂ ω k)
    (hm : ∀ k, Measurable fun ω => Φ₁ ω k)
    (hI : Integrable (fun ω => ⨆ k : Fin (k₀ + 1),
      {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}.indicator (fun ω => Φ₂ ω k) ω)
      (gridMeasure P)) :
    Integrable (typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁) (gridMeasure P) ∧
      ∫ ω, typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁ ω ∂(gridMeasure P) ≤
        ∫ ω, (⨆ k : Fin (k₀ + 1), {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}.indicator
          (fun ω => Φ₂ ω k) ω) ∂(gridMeasure P) := by
  classical
  have hreach : ∀ ω k, typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k →
      typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k := fun ω k h =>
    ⟨h.1, fun j hj => ⟨(h.2 j hj).1, (h.2 j hj).2.trans_le hr⟩⟩
  have hpt : ∀ ω, typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁ ω ≤
      ⨆ k : Fin (k₀ + 1), {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}.indicator
        (fun ω => Φ₂ ω k) ω := by
    intro ω
    unfold typSup
    refine ciSup_mono (Set.finite_range _).bddAbove fun k => ?_
    by_cases h : typReach E 𝔪 cg ρ m g Lb Lb Lb r τ ω k
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω | typReach E 𝔪 cg ρ m g Lb Lb Lb r₀ τ ω k}
        from hreach ω k h)]
      exact hle ω k
    · rw [if_neg h]
      exact Set.indicator_nonneg (fun ω _ => (h0 ω k).trans (hle ω k)) ω
  have hnn := tps_sup_nonneg (E := E) (𝔪 := 𝔪) (cg := cg) (ρ := ρ) (m := m) (g := g) (Lb := Lb)
    (r := r) (τ := τ) (k₀ := k₀) Φ₁ h0
  have hmeas : Measurable (typSup E 𝔪 cg ρ m g Lb Lb Lb r τ k₀ Φ₁) := by
    unfold typSup
    refine Measurable.iSup fun k => Measurable.ite ?_ (hm k) measurable_const
    exact gridPast_le k _ (tps_reach_meas hnode hτ k)
  refine ⟨hI.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (hnn ω)]
    exact hpt ω
  · exact integral_mono_of_nonneg (ae_of_all _ hnn) hI (ae_of_all _ hpt)

end Sup

/-! ### The column part of (13.28) -/

section Col

set_option maxHeartbeats 1000000 in -- the assembly of the column part of (13.28)
/-- The column part of (13.28) [cl:typical] for the stopped solution: in the frame of (13.27),
for every pair `o, x`, the maximum over the reached nodes `k ≤ k₀` of `‖p_o w_x‖²_{2,μ}` has
expectation at most `C(1 + T₀^{C'}Y^{−1/2}(1 + log T₀)²)`. -/
theorem typicalPairSteps_col (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ : ℝ, 4 ≤ CL → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ C C' δ₀ Ar₀ Ag : ℝ, 0 < C ∧ 0 ≤ C' ∧ 0 < δ₀ ∧ 0 ≤ Ar₀ ∧ 0 ≤ Ag ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ Ar : ℝ, Ar₀ ≤ Ar → ∀ k₀ ≤ nodeT0 g T₀, ∀ o x : Site l,
    let r := ((l : ℝ) ^ 2) ^ (-Ar)
    let f := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ (fun ω k =>
        muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
          wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2)
    Integrable f (gridMeasure P) ∧ ∫ ω, f ω ∂(gridMeasure P) ≤
      C * (1 + T₀ ^ C' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) := by
  intro CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hfr⟩ :=
    typicalPairSteps_frozen aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cm, C'm, δm, Arm, Agm, hCm, hC'm, hδm, hArm, hmix⟩ :=
    typ_mixture aE cg Cg haE hcg hCg CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨CD, C'D, δD, hCD, hC'D, hδD, hdrift⟩ :=
    typ_driftCol aE cg Cg haE hcg hCg CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨Cp, 𝔪p, hCp, hconv⟩ := colProfile_conv aE haE
  obtain ⟨CF, 𝔪F, hCF, hmom⟩ := freeKernel_moments aE haE
  obtain ⟨𝔪y, hYw⟩ := tps_Y aE haE
  obtain ⟨𝔪f, hfree⟩ := tps_free aE haE
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨CN, 𝔪N, hCN, hNF⟩ := typicalPairSteps_nodeFacts aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  set A := max (A₁ + 1) Arm with hA
  have hA0 : 0 ≤ A := le_max_of_le_right hArm
  set D := 2 + 2 * Cp with hD
  set C := 96 * C₁ ^ 2 * (Cp ^ 2 + CF) + 192 * C₁ ^ 2 * Cm + 4 * (Cp + CD) + 17 with hC
  have hC0 : 0 < C := by
    have h1 : 0 ≤ 96 * C₁ ^ 2 * (Cp ^ 2 + CF) :=
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) hCF.le)
    have h2 : 0 ≤ 192 * C₁ ^ 2 * Cm := mul_nonneg (by positivity) hCm.le
    linarith
  refine ⟨C, C'm + C'D, min (min δm δD) (1 / 4), A, max Agm (4 * A₁ + 4 * A + 24), hC0,
    by linarith, lt_min (lt_min hδm hδD) (by norm_num), hA0,
    le_max_of_le_right (by linarith), fun δ hδ hδ₀ => ?_⟩
  obtain ⟨𝔪m, hmx⟩ := hmix δ hδ (hδ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨𝔪D, hdr⟩ := hdrift δ hδ (hδ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ4 : δ ≤ 1 / 4 := hδ₀.trans (min_le_right _ _)
  refine ⟨max (max (max 𝔪₁ 𝔪m) (max 𝔪D 𝔪p)) (max (max 𝔪F (max 𝔪y 𝔪f))
    (max (max 𝔪s 𝔪N) (max (57600 * D * (C₁ + 2) ^ 2) (max C₁ 2)))), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ hτs Ar hAr
    k₀ hk₀ o x r f
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪1, h𝔪m⟩, h𝔪D, h𝔪p⟩, ⟨h𝔪F, h𝔪y, h𝔪f⟩, ⟨h𝔪s, h𝔪N⟩, h𝔪c, h𝔪C₁, h𝔪2⟩ := h𝔪
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) (n := n) P with hμ
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hY1, hY𝔪⟩ := hYw 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη : 0 < z.im := hm.1
  have hη1 : z.im ≤ 1 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
    exact hY𝔪
  have hY𝔪η : m.im = 𝔪 * z.im := by rw [hzim]; field_simp
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV8 : 𝔪 ^ 8 ≤ V := by
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ V := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ (by linarith) (by norm_num)).trans hV8
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hYV : m.im ≤ V := hY𝔪.trans h𝔪V
  have hcard : ∑ _i : Site l, z.im = V * z.im := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, ZMod.card, hV]
    push_cast
    ring
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT₀0 : 0 < T₀ := by linarith
  have hT₀Y : T₀ ≤ m.im := by
    calc T₀ = m.im ^ δ := rfl
      _ ≤ m.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = m.im := Real.rpow_one _
  have hT₀4 : T₀ ^ 4 ≤ m.im := by
    change (m.im ^ δ) ^ 4 ≤ m.im
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    calc m.im ^ (δ * ((4 : ℕ) : ℝ)) ≤ m.im ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; linarith)
      _ = m.im := Real.rpow_one _
  obtain ⟨hsk₀, hk₀n⟩ := tps_nodeT0 g hT₀1 hk₀
  have hlog0 : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀1
  have hlogT : Real.log T₀ ≤ T₀ := by
    have := Real.log_le_sub_one_of_pos hT₀0
    linarith
  have hmeshV : g.mesh ≤ V ^ (-(4 * A₁ + 4 * A + 24)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hmeshm : g.MeshCond V Agm :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hTs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ Real.log T₀ := by
    rw [Finset.sum_range_sub (fun t => gridTime g t), tps_gridTime0, sub_zero]
    exact hsk₀
  have hs0 : ∀ t, 0 ≤ gridTime g t := (tps_gridTime g).2.1
  have hsT : ∀ t, gridTime g t ≤ CT * Real.log 𝔪 := fun t => ((tps_gridTime g).2.2 t).trans hT
  have hsk : ∀ t ≤ k₀, Real.exp (gridTime g t) ≤ T₀ := fun t ht => by
    have h1 : gridTime g t ≤ Real.log T₀ := ((tps_gridTime g).1 ht).trans hsk₀
    calc Real.exp (gridTime g t) ≤ Real.exp (Real.log T₀) := Real.exp_le_exp.2 h1
      _ = T₀ := Real.exp_log hT₀0
  set r₀ : ℝ := V ^ (-A) with hr₀
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos hV0 _
  have hr₀1 : r₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hr₀B : r₀ ≤ 1 / C₁ * V ^ (-A₁) := by
    have e : V ^ (-(A₁ + 1)) = V ^ (-A₁) * V⁻¹ := by
      rw [show -(A₁ + 1) = -A₁ + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    have h1 : r₀ ≤ V ^ (-(A₁ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _))
    rw [e] at h1
    refine h1.trans ?_
    rw [mul_comm (1 / C₁)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hV0.le _)
    rw [one_div]
    exact inv_anti₀ (by linarith) (h𝔪C₁.trans h𝔪V)
  have hrr₀ : r ≤ r₀ := Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hAr)
  have hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω k} := fun k =>
    ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ 0 0 0 0).1 k).1
  obtain ⟨hFs, -, -⟩ := hfree 𝔪 h𝔪f l hl E hE m hm
  -- the profile `p = p_o`
  set p : Site l → ℝ := colProfile l z o with hp
  obtain ⟨hpo', -, -, hpo4', -⟩ := hconv 𝔪 h𝔪p l hl E hE m hm o
  have hpo : muNorm l z.im 2 (fun x => (p x : ℂ)) ^ 2 + muNorm l z.im 4 (fun x => (p x : ℂ)) ^ 4
      ≤ Cp * m.im := hpo'
  have hpo4 : muNorm l z.im 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) o y) +
      muNorm l z.im 2 (muApply l z.im (kernelSq l z) fun x => ((p x ^ 2 : ℝ) : ℂ)) +
      muNorm l z.im 2 (muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
        fun x => ((p x ^ 2 : ℝ) : ℂ)) ≤ Cp * Real.sqrt m.im := hpo4'
  have hmu0 : ∀ (q : ℝ) (f : Site l → ℂ), 0 ≤ muNorm l z.im q f := fun q f =>
    Real.rpow_nonneg (mul_nonneg hη.le (Finset.sum_nonneg fun x _ => by positivity)) _
  have hmu2r : ∀ v : Site l → ℝ, muNorm l z.im 2 (fun i => ((v i : ℝ) : ℂ)) ^ 2 =
      z.im * ∑ i, v i ^ 2 := fun v => by
    rw [tps_mu2 hη.le]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmu4r : ∀ v : Site l → ℝ, muNorm l z.im 4 (fun i => ((v i : ℝ) : ℂ)) ^ 4 =
      z.im * ∑ i, v i ^ 4 := fun v => by
    rw [tps_mu4 hη.le]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        sq_abs, ← pow_mul]
  have hP2 : z.im * ∑ i, p i ^ 2 ≤ Cp * m.im := by
    rw [← hmu2r p]
    have : 0 ≤ muNorm l z.im 4 (fun x => (p x : ℂ)) ^ 4 := by
      unfold muNorm
      positivity
    linarith
  have hP4 : z.im * ∑ i, p i ^ 4 ≤ Cp * m.im := by
    rw [← hmu4r p]
    have : 0 ≤ muNorm l z.im 2 (fun x => (p x : ℂ)) ^ 2 := sq_nonneg _
    linarith
  have hA0o : z.im * ∑ y, (z.im * ∑ j, ‖freeKernel l z y j‖ ^ 2 * p j ^ 2) ^ 2 ≤
      Cp ^ 2 * m.im := by
    have h1 : muNorm l z.im 2 (muApply l z.im (kernelSq l z) fun x => ((p x ^ 2 : ℝ) : ℂ)) ≤
        Cp * Real.sqrt m.im := by
      have h0 : ∀ f : Site l → ℂ, 0 ≤ muNorm l z.im 2 f := fun f =>
        Real.rpow_nonneg (mul_nonneg hη.le (Finset.sum_nonneg fun x _ => by positivity)) _
      linarith [h0 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) o y),
        h0 (muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
          fun x => ((p x ^ 2 : ℝ) : ℂ))]
    have e : muApply l z.im (kernelSq l z) (fun x => ((p x ^ 2 : ℝ) : ℂ)) =
        fun y => ((z.im * ∑ j, ‖freeKernel l z y j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ) := by
      funext y
      simp only [muApply, kernelSq, of_apply]
      push_cast
      rfl
    rw [e] at h1
    have h2 := pow_le_pow_left₀ (hmu0 2 _) h1 2
    rw [hmu2r, mul_pow, Real.sq_sqrt hY0.le] at h2
    exact h2
  -- the mixture maxima at radius `r₀`
  set Φw : GridSpace (Site l) n Ωs → ℕ → ℝ := fun ω k =>
    muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4 with hΦwd
  set Φf : GridSpace (Site l) n Ωs → ℕ → ℝ := fun ω k =>
    muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => p j ^ 2) ^ 2 with hΦfd
  set f1 := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ k₀ Φw with hf1
  set f2 := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ k₀ Φf with hf2
  obtain ⟨hf1i, hf1le, -, -⟩ := hmx 𝔪 h𝔪m l hl hlC E hE m hm hgap hlow n Ωs P g hT hmeshm τ hτ
    hτs A (le_max_right _ _) k₀ hk₀ x
  obtain ⟨-, -, hf2i, hf2le⟩ := hmx 𝔪 h𝔪m l hl hlC E hE m hm hgap hlow n Ωs P g hT hmeshm τ hτ
    hτs A (le_max_right _ _) k₀ hk₀ o
  replace hf1i : Integrable f1 μ := hf1i
  replace hf1le : ∫ ω, f1 ω ∂μ ≤ Cm * T₀ ^ C'm / m.im := hf1le
  replace hf2i : Integrable f2 μ := hf2i
  replace hf2le : ∫ ω, f2 ω ∂μ ≤ Cm * T₀ ^ C'm / m.im := hf2le
  have hf10 : ∀ ω, 0 ≤ f1 ω := tps_sup_nonneg Φw (fun ω k => by rw [hΦwd]; positivity)
  have hf20 : ∀ ω, 0 ≤ f2 ω := tps_sup_nonneg Φf (fun ω k => by rw [hΦfd]; positivity)
  -- the events
  set L : ℕ → Set (GridSpace (Site l) n Ωs) := fun t =>
    {ω | typReach E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ ω t ∧ t < τ ω ∧
      typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω t} with hL
  have hLlive : ∀ t ω, ω ∈ L t → typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t := by
    intro t ω hω
    refine ⟨hω.2.1, fun j hj => ?_⟩
    rcases lt_or_eq_of_le hj with h | h
    · exact (hω.1.2 j h).1
    · rw [h]
      exact hω.2.2
  have hsymL : ∀ t, t < k₀ → ∀ ω ∈ L t, ∀ i j,
      (typData E 𝔪 ρ m g ω t).G j i = (typData E 𝔪 ρ m g ω t).G i j := by
    intro t ht ω hω
    obtain ⟨⟨-, hmarg⟩, hcolT⟩ := hω.2.2
    exact (hNF 𝔪 h𝔪N l hl hlC E hE m hm hgap hlow (gridX g (1 / 𝔪) t ω, gridTime g t)
      ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) T₀ (hs0 t) (hsT t) hmarg (hsk t ht.le) hT₀1
      hT₀4 hcolT).1
  -- the bracket majorants
  set Qc := 4 * C₁ ^ 2 * (Cp ^ 2 + CF + 2 * Cm * T₀ ^ C'm / m.im ^ 2) with hQc
  have hRk : (1 + Real.log (kernelRatio z)) / kernelRatio z ≤ 1 := by
    have hR0 : 0 < kernelRatio z := div_pos (by positivity) hη
    rw [div_le_one hR0]
    linarith [Real.log_le_sub_one_of_pos hR0]
  obtain ⟨-, hmom2, -, -⟩ := hmom 𝔪 h𝔪F l hl E hE m hm x
  have hF4 : z.im * ∑ i, ‖freeKernel l z i x‖ ^ 4 ≤ CF * m.im := by
    have := mul_le_mul_of_nonneg_left hRk (by positivity : 0 ≤ CF * m.im)
    calc _ ≤ CF * m.im * (1 + Real.log (kernelRatio z)) / kernelRatio z := hmom2
      _ = CF * m.im * ((1 + Real.log (kernelRatio z)) / kernelRatio z) := by ring
      _ ≤ CF * m.im * 1 := this
      _ = CF * m.im := mul_one _
  have hΦf : ∀ ω k, Φf ω k = z.im * ∑ y, (z.im * ∑ j, ‖(typData E 𝔪 ρ m g ω k).G y j -
      freeKernel l z y j‖ ^ 2 * p j ^ 2) ^ 2 := fun ω k => by
    rw [hΦfd]
    dsimp only
    unfold typF1
    rw [← hzim, hmu2r]
  have hΦw : ∀ ω k, Φw ω k = z.im * ∑ y, ‖(typData E 𝔪 ρ m g ω k).G y x -
      freeKernel l z y x‖ ^ 4 := fun ω k => by
    rw [hΦwd]
    dsimp only
    rw [tps_mu4 hη.le]
    rfl
  have hBQ : ∀ t < k₀, ∃ q : GridSpace (Site l) n Ωs → ℝ, Integrable q μ ∧
      (∀ ω, (L t).indicator (fun ω => remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 *
        ∑ k, (fun _ => z.im) k * p k ^ 2 * ∑ y, ‖(typData E 𝔪 ρ m g ω t).G ((fun i => i) k) y‖ ^ 2 *
          ‖(typData E 𝔪 ρ m g ω t).G y ((fun _ => x) k)‖ ^ 2) ω ≤ q ω) ∧
      ∫ ω, q ω ∂μ ≤ Real.exp (-gridTime g t) * Qc := by
    intro t ht
    set K₀ := Real.exp (-gridTime g t) / m.im * (4 * C₁ ^ 2) with hK₀
    have hK₀0 : 0 ≤ K₀ := mul_nonneg (div_nonneg (Real.exp_pos _).le hY0.le) (by positivity)
    refine ⟨fun ω => K₀ * (Cp ^ 2 * m.im + CF * m.im + f2 ω + f1 ω),
      (((integrable_const (Cp ^ 2 * m.im + CF * m.im)).add hf2i).add hf1i).const_mul K₀,
      fun ω => ?_, ?_⟩
    · by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω]
        set G := (typData E 𝔪 ρ m g ω t).G with hG
        have hb := typicalPairSteps_bracket1 G (freeKernel l z) (hsymL t ht ω hω) p x hη.le
        have hX : z.im * ∑ y, (z.im * ∑ j, ‖G y j - freeKernel l z y j‖ ^ 2 * p j ^ 2) ^ 2 ≤
            f2 ω := by
          rw [← hΦf]
          exact tps_le_sup ht.le Φf ω hω.1
        have hW : z.im * ∑ y, ‖G y x - freeKernel l z y x‖ ^ 4 ≤ f1 ω := by
          rw [← hΦw]
          exact tps_le_sup ht.le Φw ω hω.1
        have e : remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 * ∑ k, z.im * p k ^ 2 *
            ∑ y, ‖G k y‖ ^ 2 * ‖G y x‖ ^ 2 = Real.exp (-gridTime g t) / m.im * C₁ ^ 2 *
            (z.im ^ 2 * ∑ j, p j ^ 2 * ∑ y, ‖G j y‖ ^ 2 * ‖G y x‖ ^ 2) := by
          rw [remVar, hY𝔪η, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
        change remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 * ∑ k, z.im * p k ^ 2 *
            ∑ y, ‖G k y‖ ^ 2 * ‖G y x‖ ^ 2 ≤ _
        rw [e]
        have hc0 : 0 ≤ Real.exp (-gridTime g t) / m.im * C₁ ^ 2 :=
          mul_nonneg (div_nonneg (Real.exp_pos _).le hY0.le) (sq_nonneg _)
        calc Real.exp (-gridTime g t) / m.im * C₁ ^ 2 *
              (z.im ^ 2 * ∑ j, p j ^ 2 * ∑ y, ‖G j y‖ ^ 2 * ‖G y x‖ ^ 2)
            ≤ Real.exp (-gridTime g t) / m.im * C₁ ^ 2 *
              (4 * (Cp ^ 2 * m.im + f2 ω + CF * m.im + f1 ω)) := by
              refine mul_le_mul_of_nonneg_left (hb.trans ?_) hc0
              have hF4' : z.im * ∑ y, ‖freeKernel l z y x‖ ^ 4 ≤ CF * m.im := hF4
              linarith
          _ = K₀ * (Cp ^ 2 * m.im + CF * m.im + f2 ω + f1 ω) := by rw [hK₀]; ring
      · rw [Set.indicator_of_notMem hω]
        have h1 := hf10 ω
        have h2 := hf20 ω
        have h3 := mul_nonneg hCF.le hY0.le
        have h4 := mul_nonneg (sq_nonneg Cp) hY0.le
        exact mul_nonneg hK₀0 (by linarith)
    · change ∫ ω, K₀ * (Cp ^ 2 * m.im + CF * m.im + f2 ω + f1 ω) ∂μ ≤ _
      have e1 : ∫ ω, (Cp ^ 2 * m.im + CF * m.im + f2 ω + f1 ω) ∂μ =
          ∫ ω, (Cp ^ 2 * m.im + CF * m.im + f2 ω) ∂μ + ∫ ω, f1 ω ∂μ :=
        integral_add ((integrable_const _).add hf2i) hf1i
      have e2 : ∫ ω, (Cp ^ 2 * m.im + CF * m.im + f2 ω) ∂μ =
          ∫ _ω, (Cp ^ 2 * m.im + CF * m.im) ∂μ + ∫ ω, f2 ω ∂μ :=
        integral_add (integrable_const _) hf2i
      have hc : ∫ _ω, (Cp ^ 2 * m.im + CF * m.im) ∂μ = Cp ^ 2 * m.im + CF * m.im := by simp
      rw [integral_const_mul, e1, e2, hc]
      calc K₀ * (Cp ^ 2 * m.im + CF * m.im + ∫ ω, f2 ω ∂μ + ∫ ω, f1 ω ∂μ)
          ≤ K₀ * (Cp ^ 2 * m.im + CF * m.im + Cm * T₀ ^ C'm / m.im +
            Cm * T₀ ^ C'm / m.im) := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀0
            linarith
        _ = Real.exp (-gridTime g t) * Qc := by
            rw [hK₀, hQc]
            field_simp
            ring
  -- the drift majorants
  set sY := Real.sqrt m.im with hsY
  have hsY0 : 0 < sY := Real.sqrt_pos.2 hY0
  have hsY2 : sY ^ 2 = m.im := Real.sq_sqrt hY0.le
  set Dc := (Cp + CD * T₀ ^ C'D) / (2 * sY) with hDc
  have hYm2 : m.im ^ (-2 : ℝ) = 1 / m.im ^ 2 := by
    rw [Real.rpow_neg hY0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have hBD : ∀ t < k₀, ∃ q : GridSpace (Site l) n Ωs → ℝ, Integrable q μ ∧
      (∀ ω, (L t).indicator (fun ω => ∑ k, (fun _ => z.im) k * p k ^ 2 *
        ‖typDrift E 𝔪 ρ m g ω t ((fun i => i) k) ((fun _ => x) k)‖ ^ 2) ω ≤ q ω) ∧
      ∫ ω, q ω ∂μ ≤ Dc := by
    intro t ht
    obtain ⟨hhi, hhle0⟩ := hdr 𝔪 h𝔪D l hl hlC E hE m hm hgap hlow n Ωs P g hT τ hτ hτs t
      ((Nat.le_of_lt ht).trans hk₀) x 4 (Or.inr rfl)
    set h := {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator
      fun ω => muNorm l z.im 4 (fun j => typDrift E 𝔪 ρ m g ω t j x) ^ 4 with hh
    have hhle : ∫ ω, h ω ∂μ ≤ CD * T₀ ^ C'D * m.im ^ (-2 : ℝ) := hhle0
    set lam := (m.im * sY)⁻¹ with hlam
    have hlam0 : 0 < lam := inv_pos.2 (mul_pos hY0 hsY0)
    refine ⟨fun ω => lam / 2 * (Cp * m.im) + 1 / (2 * lam) * h ω,
      (integrable_const _).add (hhi.const_mul _), fun ω => ?_, ?_⟩
    · by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω]
        have hlive : ω ∈ {ω : GridSpace (Site l) n Ωs |
            typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t} := hLlive t ω hω
        change ∑ k, z.im * p k ^ 2 * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2 ≤ _
        rw [hh]
        simp only [Set.indicator_of_mem hlive]
        rw [tps_mu4 hη.le]
        have hkey : ∀ k, z.im * p k ^ 2 * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2 ≤
            lam / 2 * (z.im * p k ^ 4) +
              1 / (2 * lam) * (z.im * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 4) := fun k => by
          have h1 := tps_amgm (sq_nonneg (p k ^ 2))
            (sq_nonneg (‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2)) hlam0
          rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)] at h1
          have e : lam / 2 * (z.im * p k ^ 4) +
              1 / (2 * lam) * (z.im * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 4) =
              z.im / 2 * (lam * (p k ^ 2) ^ 2 + (‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2) ^ 2 / lam) := by
            ring
          rw [e]
          have e' : z.im * p k ^ 2 * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2 =
              z.im / 2 * (2 * (p k ^ 2 * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2)) := by ring
          rw [e']
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
        calc ∑ k, z.im * p k ^ 2 * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 2
            ≤ ∑ k, (lam / 2 * (z.im * p k ^ 4) +
              1 / (2 * lam) * (z.im * ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 4)) :=
              Finset.sum_le_sum fun k _ => hkey k
          _ = lam / 2 * (z.im * ∑ k, p k ^ 4) +
              1 / (2 * lam) * (z.im * ∑ k, ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 4) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ lam / 2 * (Cp * m.im) +
              1 / (2 * lam) * (z.im * ∑ k, ‖typDrift E 𝔪 ρ m g ω t k x‖ ^ 4) := by
              gcongr
      · rw [Set.indicator_of_notMem hω]
        have : 0 ≤ h ω := Set.indicator_nonneg (fun ω _ => by positivity) ω
        have h2 : 0 ≤ 1 / (2 * lam) := one_div_nonneg.2 (by linarith)
        exact add_nonneg (mul_nonneg (by linarith) (mul_nonneg hCp.le hY0.le))
          (mul_nonneg h2 this)
    · change ∫ ω, (lam / 2 * (Cp * m.im) + 1 / (2 * lam) * h ω) ∂μ ≤ _
      have e1 : ∫ ω, (lam / 2 * (Cp * m.im) + 1 / (2 * lam) * h ω) ∂μ =
          ∫ _ω, lam / 2 * (Cp * m.im) ∂μ + ∫ ω, 1 / (2 * lam) * h ω ∂μ :=
        integral_add (integrable_const _) (hhi.const_mul _)
      have e2 : ∫ ω, 1 / (2 * lam) * h ω ∂μ = 1 / (2 * lam) * ∫ ω, h ω ∂μ :=
        integral_const_mul _ _
      have hc : ∫ _ω, lam / 2 * (Cp * m.im) ∂μ = lam / 2 * (Cp * m.im) := by simp
      rw [e1, e2, hc]
      have hhle' : ∫ ω, h ω ∂μ ≤ CD * T₀ ^ C'D / m.im ^ 2 := by
        refine hhle.trans (le_of_eq ?_)
        rw [hYm2]
        ring
      calc lam / 2 * (Cp * m.im) + 1 / (2 * lam) * ∫ ω, h ω ∂μ
          ≤ lam / 2 * (Cp * m.im) + 1 / (2 * lam) * (CD * T₀ ^ C'D / m.im ^ 2) := by
            gcongr
        _ = Dc := by
            rw [hlam, hDc, ← hsY2]
            field_simp
  -- the frozen estimate
  have hBc0 : (0 : ℝ) ≤ 1 + Cp * 𝔪 := by have := mul_pos hCp h𝔪0; linarith
  have hpc : ∀ i, |p i| ≤ 1 + Cp * 𝔪 := fun i => by
    refine (tps_abs_le (p i)).trans ?_
    have h1 : z.im * p i ^ 2 ≤ z.im * ∑ j, p j ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => p j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hη.le
    have h2 : z.im * p i ^ 2 ≤ z.im * (Cp * 𝔪) := by
      calc z.im * p i ^ 2 ≤ Cp * m.im := h1.trans hP2
        _ = z.im * (Cp * 𝔪) := by rw [hY𝔪η]; ring
    linarith [le_of_mul_le_mul_left h2 hη]
  have hSw : ∑ k, (fun _ => z.im) k * p k ^ 2 ≤ Cp * m.im := by
    rw [← Finset.mul_sum]
    exact hP2
  obtain ⟨hI, hle⟩ := hfr 𝔪 h𝔪1 l hl hlC E hE m hm hgap n Ωs P g hT hmesh1 T₀ τ hτ k₀ hk₀n
    (Real.log T₀) hsk₀ r₀ hr₀0 hr₀B hr₀1 (Site l) (fun i => i) (fun _ => x) p (fun _ => z.im)
    (1 + Cp * 𝔪) (Cp * m.im) hBc0 (fun _ => hη.le) hpc hSw
    (fun t => Real.exp (-gridTime g t) * Qc) (fun _ => Dc) hBQ hBD
  -- the comparison of the maxima
  have hGmk : ∀ k, Measurable fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G :=
    fun k => (tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g k).1.mono (gridPast_le k) le_rfl
  have hfs := tps_sup P (Lb := T₀) (k₀ := k₀) hrr₀ hnode hτ
    (fun ω k => muNorm l z.im 2 (fun j => (p j : ℂ) *
      wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2)
    (fun ω k => ∑ i, (fun _ => z.im) i * p i ^ 2 *
      ‖(typData E 𝔪 ρ m g ω k).G ((fun i => i) i) ((fun _ => x) i) -
        freeKernel l z ((fun i => i) i) ((fun _ => x) i)‖ ^ 2)
    (fun ω k => sq_nonneg _) (fun ω k => le_of_eq ?_) (fun k => ?_) hI
  rotate_left
  · rw [tps_mu2 hη.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wCol, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  · have hv : Measurable fun ω : GridSpace (Site l) n Ωs =>
        fun j => (p j : ℂ) * wCol l z (typData E 𝔪 ρ m g ω k).G x j := by
      refine measurable_pi_iff.mpr fun j => ?_
      simp only [wCol]
      exact measurable_const.mul ((tps_meas_entry (hGmk k) j x).sub measurable_const)
    exact ((tps_muNorm_continuous z.im 2 (by norm_num)).measurable.comp hv).pow_const 2
  refine ⟨hfs.1, hfs.2.trans (hle.trans ?_)⟩
  -- the final arithmetic
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  set K₁ := 1 + Cp * 𝔪 + Cp * m.im + 1 with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := mul_pos hCp h𝔪0
    have := mul_pos hCp hY0
    rw [hK₁]
    linarith
  have hKD : K₁ ≤ D * V ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h𝔪V hCp.le
    have h2 := mul_le_mul_of_nonneg_left hYV hCp.le
    have h3 : V ≤ V ^ 2 := le_self_pow₀ hV1 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 hCp.le
    have h5 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    rw [hK₁, hD]
    linarith
  have hW₁1 : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 hA₁
  have hBV : C₁ * V ^ A₁ + V + 1 ≤ (C₁ + 2) * V ^ A₁ * V := by
    have h1 : C₁ * V ^ A₁ ≤ C₁ * V ^ A₁ * V :=
      le_mul_of_one_le_right (mul_nonneg hC₁0 (by linarith)) hV1
    have h2 : V ≤ V ^ A₁ * V := le_mul_of_one_le_left hV0.le hW₁1
    have h3 : 1 ≤ V ^ A₁ * V := one_le_mul_of_one_le_of_one_le hW₁1 hV1
    linarith
  set ε := ∑ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 * (32 * K₁ * (C₁ * V ^ A₁ + V + 1) ^ 2) *
    Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r₀ ^ 2 with hεd
  have hε : ε ≤ 1 / V ^ 2 := tps_err g k₀ hV1 (Real.rpow_pos_of_pos hV0 A)
    (Real.rpow_pos_of_pos hV0 A₁) hD1 hK₁0 hKD (mul_nonneg hC₁0 (by linarith)) hBV hC₁0
    (h𝔪c.trans h𝔪V) (Real.rpow_neg hV0.le A) hTs (hlogT.trans (hT₀Y.trans hYV))
    (tps_mesh g hV1 hmeshV) hk₀n
  have het : ∀ t, 0 ≤ 200 * (V + 2) ^ 2 * (32 * K₁ * (C₁ * V ^ A₁ + V + 1) ^ 2) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r₀ ^ 2 := fun t =>
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
      hK₁0) (sq_nonneg _))) (pow_nonneg (Real.sqrt_nonneg _) 3)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := Finset.sum_nonneg fun t _ => het t
  have hV2inv : 1 / V ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hV1
  have hWε : (∑ _i : Site l, z.im) * ε ^ 2 ≤ 1 := by
    rw [hcard]
    have h1 : ε ^ 2 ≤ (1 / V ^ 2) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    have h2 : V * z.im * ε ^ 2 ≤ V * (1 / V ^ 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hη1 hV0.le
      have h3 : V * z.im * ε ^ 2 ≤ V * 1 * (1 / V ^ 2) ^ 2 :=
        mul_le_mul this h1 (sq_nonneg _) (by positivity)
      linarith
    have h3 : V * (1 / V ^ 2) ^ 2 = 1 / V ^ 3 := by
      field_simp
    have h4 : 1 / V ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hV1
    linarith
  have hQc0 : 0 ≤ Qc := mul_nonneg (by positivity) (add_nonneg (add_nonneg (sq_nonneg _) hCF.le)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm.le) (Real.rpow_nonneg hT₀0.le _))
      (sq_nonneg _)))
  have hDc0 : 0 ≤ Dc := div_nonneg (add_nonneg hCp.le (mul_nonneg hCD.le
    (Real.rpow_nonneg hT₀0.le _))) (by linarith)
  refine (tps_final g k₀ (fun t => 200 * (V + 2) ^ 2 * (32 * K₁ * (C₁ * V ^ A₁ + V + 1) ^ 2) *
    Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r₀ ^ 2) (W := ∑ _i : Site l, z.im)
    het (hε.trans hV2inv) hWε hQc0 hDc0 hlog0 (tps_tele g hmesh1 hk₀n) hTs).trans ?_
  have hsYm : m.im ^ (-(1 / 2 : ℝ)) = 1 / sY := by
    rw [Real.rpow_neg hY0.le, hsY, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  rw [hsYm]
  set Z := T₀ ^ (C'm + C'D) * (1 / sY) * (1 + Real.log T₀) ^ 2 with hZ
  have hTC : 1 ≤ T₀ ^ (C'm + C'D) := Real.one_le_rpow hT₀1 (by linarith)
  have hTm : T₀ ^ C'm ≤ T₀ ^ (C'm + C'D) := Real.rpow_le_rpow_of_exponent_le hT₀1 (by linarith)
  have hTD : T₀ ^ C'D ≤ T₀ ^ (C'm + C'D) := Real.rpow_le_rpow_of_exponent_le hT₀1 (by linarith)
  have hsY1 : 1 ≤ sY := Real.one_le_sqrt.2 hY1
  have hlog1 : 1 ≤ (1 + Real.log T₀) ^ 2 := one_le_pow₀ (by linarith)
  have hlogsq : Real.log T₀ ^ 2 ≤ (1 + Real.log T₀) ^ 2 :=
    pow_le_pow_left₀ hlog0 (by linarith) 2
  have hZ0 : 0 ≤ Z := mul_nonneg (mul_nonneg (Real.rpow_nonneg hT₀0.le _)
    (one_div_nonneg.2 hsY0.le)) (sq_nonneg _)
  have ha : T₀ ^ C'm / m.im ^ 2 ≤ Z := by
    have h1 : sY ≤ m.im ^ 2 := by
      have h2 : sY ≤ sY ^ 2 := le_self_pow₀ hsY1 (by norm_num)
      have h3 : m.im ≤ m.im ^ 2 := le_self_pow₀ hY1 (by norm_num)
      linarith
    calc T₀ ^ C'm / m.im ^ 2 ≤ T₀ ^ (C'm + C'D) / sY :=
          div_le_div₀ (Real.rpow_nonneg hT₀0.le _) hTm hsY0 h1
      _ = T₀ ^ (C'm + C'D) * (1 / sY) * 1 := by ring
      _ ≤ Z := mul_le_mul_of_nonneg_left hlog1 (mul_nonneg (Real.rpow_nonneg hT₀0.le _)
          (one_div_nonneg.2 hsY0.le))
  have hb : Real.log T₀ ^ 2 * (Cp + CD * T₀ ^ C'D) / sY ≤ (Cp + CD) * Z := by
    have h1 : Cp + CD * T₀ ^ C'D ≤ (Cp + CD) * T₀ ^ (C'm + C'D) := by
      have := mul_le_mul_of_nonneg_left hTD hCD.le
      have := mul_le_mul_of_nonneg_left hTC hCp.le
      linarith
    have h2 : Real.log T₀ ^ 2 * (Cp + CD * T₀ ^ C'D) ≤
        (1 + Real.log T₀) ^ 2 * ((Cp + CD) * T₀ ^ (C'm + C'D)) :=
      mul_le_mul hlogsq h1 (add_nonneg hCp.le (mul_nonneg hCD.le (Real.rpow_nonneg hT₀0.le _)))
        (sq_nonneg _)
    calc _ ≤ (1 + Real.log T₀) ^ 2 * ((Cp + CD) * T₀ ^ (C'm + C'D)) / sY :=
          div_le_div_of_nonneg_right h2 hsY0.le
      _ = (Cp + CD) * Z := by rw [hZ]; ring
  have hQe : 24 * Qc = 96 * C₁ ^ 2 * (Cp ^ 2 + CF) + 192 * C₁ ^ 2 * Cm * (T₀ ^ C'm / m.im ^ 2) := by
    rw [hQc]; ring
  have hDe : 8 * Real.log T₀ ^ 2 * Dc = 4 * (Real.log T₀ ^ 2 * (Cp + CD * T₀ ^ C'D) / sY) := by
    rw [hDc]; ring
  rw [hQe, hDe]
  have hCm0 : 0 ≤ 192 * C₁ ^ 2 * Cm := mul_nonneg (by positivity) hCm.le
  have h5 : 192 * C₁ ^ 2 * Cm * (T₀ ^ C'm / m.im ^ 2) ≤ 192 * C₁ ^ 2 * Cm * Z :=
    mul_le_mul_of_nonneg_left ha hCm0
  have h6 : (192 * C₁ ^ 2 * Cm + 4 * (Cp + CD)) * Z ≤ C * Z := by
    refine mul_le_mul_of_nonneg_right ?_ hZ0
    have : 0 ≤ 96 * C₁ ^ 2 * (Cp ^ 2 + CF) :=
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) hCF.le)
    rw [hC]
    linarith
  have h7 : 0 ≤ 96 * C₁ ^ 2 * (Cp ^ 2 + CF) :=
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) hCF.le)
  have h8 : 0 ≤ C₁ ^ 2 * Cm := mul_nonneg (sq_nonneg _) hCm.le
  rw [hC] at h6 ⊢
  linarith

end Col

/-! ### The Hilbert–Schmidt part of (13.28) -/

section HSPart

set_option maxHeartbeats 1000000 in -- the assembly of the Hilbert–Schmidt part of (13.28)
/-- The Hilbert–Schmidt part of (13.28) [cl:typical] for the stopped solution: in the frame of
(13.27), for every pair `o, x` (also `o = x`), the maximum over the reached nodes `k ≤ k₀` of
`‖p_o(𝖠 − A_*)p_x‖²_{HS}` has expectation at most
`C(1 + T₀^{C'}Y^{−1/2}(1 + log T₀)²)`. -/
theorem typicalPairSteps_hs (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ : ℝ, 4 ≤ CL → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ C C' δ₀ Ar₀ Ag : ℝ, 0 < C ∧ 0 ≤ C' ∧ 0 < δ₀ ∧ 0 ≤ Ar₀ ∧ 0 ≤ Ag ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ Ar : ℝ, Ar₀ ≤ Ar → ∀ k₀ ≤ nodeT0 g T₀, ∀ o x : Site l,
    let r := ((l : ℝ) ^ 2) ^ (-Ar)
    let f := typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r τ k₀ (fun ω k => typHS E 𝔪 ρ m g ω k o x)
    Integrable f (gridMeasure P) ∧ ∫ ω, f ω ∂(gridMeasure P) ≤
      C * (1 + T₀ ^ C' * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log T₀) ^ 2) := by
  intro CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨C₁, A₁, 𝔪₁, hC₁, hA₁, h𝔪₁, hfr⟩ :=
    typicalPairSteps_frozen aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cm, C'm, δm, Arm, Agm, hCm, hC'm, hδm, hArm, hmix⟩ :=
    typ_mixture aE cg Cg haE hcg hCg CL CT aρ hCL hCT0 hCT haρ
  obtain ⟨Cp, 𝔪p, hCp, hconv⟩ := colProfile_conv aE haE
  obtain ⟨𝔪y, hYw⟩ := tps_Y aE haE
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨CN, 𝔪N, hCN, hNF⟩ := typicalPairSteps_nodeFacts aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨CA, 𝔪A, hCA, hAV⟩ := typicalPairSteps_avg aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  set A := max (A₁ + 1) Arm with hA
  have hA0 : 0 ≤ A := le_max_of_le_right hArm
  set D := 2 + 2 * Cp ^ 2 with hD
  set Cψ := 2 * Cp + Cp ^ 2 with hCψ
  have hCψ0 : 0 ≤ Cψ := by rw [hCψ]; positivity
  set Kd := 8 * CN ^ 2 * Cψ + 8 * CN ^ 2 * Cm + 2 * CN * Cψ + 2 * CN * Cm + 2 * CN * CA
    with hKd
  have hKd0 : 0 ≤ Kd := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg CN)) hCψ0
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg CN)) hCm.le
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le) hCψ0
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le) hCm.le
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le) hCA.le
    rw [hKd]
    linarith
  set C := 192 * C₁ ^ 2 * Cp ^ 2 + 192 * C₁ ^ 2 * Cm + 8 * Kd + 17 with hC
  have hC0 : 0 < C := by
    have h1 : 0 ≤ 192 * C₁ ^ 2 * Cp ^ 2 := by positivity
    have h2 : 0 ≤ 192 * C₁ ^ 2 * Cm := mul_nonneg (by positivity) hCm.le
    linarith
  refine ⟨C, C'm + 1, min δm (1 / 4), A, max Agm (4 * A₁ + 4 * A + 24), hC0,
    by linarith, lt_min hδm (by norm_num), hA0,
    le_max_of_le_right (by linarith), fun δ hδ hδ₀ => ?_⟩
  obtain ⟨𝔪m, hmx⟩ := hmix δ hδ (hδ₀.trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 / 4 := hδ₀.trans (min_le_right _ _)
  refine ⟨max (max (max 𝔪₁ 𝔪m) (max 𝔪A 𝔪p)) (max 𝔪y
    (max (max 𝔪s 𝔪N) (max (57600 * D * (C₁ + 2) ^ 2) (max C₁ 2)))), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ hτs Ar hAr
    k₀ hk₀ o x r f
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨h𝔪1, h𝔪m⟩, h𝔪A, h𝔪p⟩, h𝔪y, ⟨h𝔪s, h𝔪N⟩, h𝔪c, h𝔪C₁, h𝔪2⟩ := h𝔪
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) (n := n) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) (n := n) P with hμ
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hY1, hY𝔪⟩ := hYw 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hη : 0 < z.im := hm.1
  have hη1 : z.im ≤ 1 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
    exact hY𝔪
  have hY𝔪η : m.im = 𝔪 * z.im := by rw [hzim]; field_simp
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV8 : 𝔪 ^ 8 ≤ V := by
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ V := pow_le_pow_left₀ (by positivity) hl 2
  have h𝔪V : 𝔪 ≤ V := (le_self_pow₀ (by linarith) (by norm_num)).trans hV8
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hYV : m.im ≤ V := hY𝔪.trans h𝔪V
  have hcard : ∑ _k : Site l × Site l, z.im ^ 2 = V ^ 2 * z.im ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_prod, ZMod.card, hV]
    push_cast
    ring
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ.le
  have hT₀0 : 0 < T₀ := by linarith
  have hT₀Y : T₀ ≤ m.im := by
    calc T₀ = m.im ^ δ := rfl
      _ ≤ m.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = m.im := Real.rpow_one _
  have hT₀4 : T₀ ^ 4 ≤ m.im := by
    change (m.im ^ δ) ^ 4 ≤ m.im
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    calc m.im ^ (δ * ((4 : ℕ) : ℝ)) ≤ m.im ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; linarith)
      _ = m.im := Real.rpow_one _
  obtain ⟨hsk₀, hk₀n⟩ := tps_nodeT0 g hT₀1 hk₀
  have hlog0 : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀1
  have hlogT : Real.log T₀ ≤ T₀ := by
    have := Real.log_le_sub_one_of_pos hT₀0
    linarith
  have hmeshV : g.mesh ≤ V ^ (-(4 * A₁ + 4 * A + 24)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hmeshm : g.MeshCond V Agm :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hTs : ∑ t ∈ Finset.range k₀, (gridTime g (t + 1) - gridTime g t) ≤ Real.log T₀ := by
    rw [Finset.sum_range_sub (fun t => gridTime g t), tps_gridTime0, sub_zero]
    exact hsk₀
  have hs0 : ∀ t, 0 ≤ gridTime g t := (tps_gridTime g).2.1
  have hsT : ∀ t, gridTime g t ≤ CT * Real.log 𝔪 := fun t => ((tps_gridTime g).2.2 t).trans hT
  have hsk : ∀ t ≤ k₀, Real.exp (gridTime g t) ≤ T₀ := fun t ht => by
    have h1 : gridTime g t ≤ Real.log T₀ := ((tps_gridTime g).1 ht).trans hsk₀
    calc Real.exp (gridTime g t) ≤ Real.exp (Real.log T₀) := Real.exp_le_exp.2 h1
      _ = T₀ := Real.exp_log hT₀0
  set r₀ : ℝ := V ^ (-A) with hr₀
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos hV0 _
  have hr₀1 : r₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
  have hr₀B : r₀ ≤ 1 / C₁ * V ^ (-A₁) := by
    have e : V ^ (-(A₁ + 1)) = V ^ (-A₁) * V⁻¹ := by
      rw [show -(A₁ + 1) = -A₁ + -1 by ring, Real.rpow_add hV0, Real.rpow_neg_one]
    have h1 : r₀ ≤ V ^ (-(A₁ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _))
    rw [e] at h1
    refine h1.trans ?_
    rw [mul_comm (1 / C₁)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hV0.le _)
    rw [one_div]
    exact inv_anti₀ (by linarith) (h𝔪C₁.trans h𝔪V)
  have hrr₀ : r ≤ r₀ := Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hAr)
  have hnode : ∀ k, MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω k} := fun k =>
    ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ 0 0 0 0).1 k).1
  -- the profiles
  have hmu0 : ∀ (q : ℝ) (f : Site l → ℂ), 0 ≤ muNorm l z.im q f := fun q f =>
    Real.rpow_nonneg (mul_nonneg hη.le (Finset.sum_nonneg fun x _ => by positivity)) _
  have hmu2r : ∀ v : Site l → ℝ, muNorm l z.im 2 (fun i => ((v i : ℝ) : ℂ)) ^ 2 =
      z.im * ∑ i, v i ^ 2 := fun v => by
    rw [tps_mu2 hη.le]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmu4r : ∀ v : Site l → ℝ, muNorm l z.im 4 (fun i => ((v i : ℝ) : ℂ)) ^ 4 =
      z.im * ∑ i, v i ^ 4 := fun v => by
    rw [tps_mu4 hη.le]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        sq_abs, ← pow_mul]
  have hprof : ∀ u : Site l, z.im * ∑ i, colProfile l z u i ^ 2 ≤ Cp * m.im ∧
      z.im * ∑ i, colProfile l z u i ^ 4 ≤ Cp * m.im ∧
      z.im * ∑ y, (z.im * ∑ j, ‖freeKernel l z y j‖ ^ 2 * colProfile l z u j ^ 2) ^ 2 ≤
        Cp ^ 2 * m.im := by
    intro u
    set p := colProfile l z u with hp
    obtain ⟨hpo', -, -, hpo4', -⟩ := hconv 𝔪 h𝔪p l hl E hE m hm u
    have hpo : muNorm l z.im 2 (fun x => (p x : ℂ)) ^ 2 +
        muNorm l z.im 4 (fun x => (p x : ℂ)) ^ 4 ≤ Cp * m.im := hpo'
    have hpo4 : muNorm l z.im 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) u y) +
        muNorm l z.im 2 (muApply l z.im (kernelSq l z) fun x => ((p x ^ 2 : ℝ) : ℂ)) +
        muNorm l z.im 2 (muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
          fun x => ((p x ^ 2 : ℝ) : ℂ)) ≤ Cp * Real.sqrt m.im := hpo4'
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmu2r p]
      have : 0 ≤ muNorm l z.im 4 (fun x => (p x : ℂ)) ^ 4 := pow_nonneg (hmu0 _ _) 4
      linarith
    · rw [← hmu4r p]
      have : 0 ≤ muNorm l z.im 2 (fun x => (p x : ℂ)) ^ 2 := sq_nonneg _
      linarith
    · have h1 : muNorm l z.im 2 (muApply l z.im (kernelSq l z)
          fun x => ((p x ^ 2 : ℝ) : ℂ)) ≤ Cp * Real.sqrt m.im := by
        linarith [hmu0 2 (fun y => muComp l z.im (kernelSq l z) (kernelSq l z) u y),
          hmu0 2 (muApply l z.im (muComp l z.im (kernelSq l z) (kernelSq l z))
            fun x => ((p x ^ 2 : ℝ) : ℂ))]
      have e : muApply l z.im (kernelSq l z) (fun x => ((p x ^ 2 : ℝ) : ℂ)) =
          fun y => ((z.im * ∑ j, ‖freeKernel l z y j‖ ^ 2 * p j ^ 2 : ℝ) : ℂ) := by
        funext y
        simp only [muApply, kernelSq, of_apply]
        push_cast
        rfl
      rw [e] at h1
      have h2 := pow_le_pow_left₀ (hmu0 2 _) h1 2
      rw [hmu2r, mul_pow, Real.sq_sqrt hY0.le] at h2
      exact h2
  have hpsq : ∀ u i, colProfile l z u i ^ 2 ≤ Cp * 𝔪 := fun u i => by
    have h1 : z.im * colProfile l z u i ^ 2 ≤ z.im * ∑ j, colProfile l z u j ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => colProfile l z u j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hη.le
    have h2 : z.im * colProfile l z u i ^ 2 ≤ z.im * (Cp * 𝔪) := by
      calc z.im * colProfile l z u i ^ 2 ≤ Cp * m.im := h1.trans (hprof u).1
        _ = z.im * (Cp * 𝔪) := by rw [hY𝔪η]; ring
    exact le_of_mul_le_mul_left h2 hη
  set po := colProfile l z o with hpo
  set px := colProfile l z x with hpx
  -- the mixture maxima at radius `r₀`
  set Φf : Site l → GridSpace (Site l) n Ωs → ℕ → ℝ := fun u ω k =>
    muNorm l z.im 2 (typF1 E 𝔪 ρ m g ω k fun j => colProfile l z u j ^ 2) ^ 2 with hΦfd
  set f2 : Site l → GridSpace (Site l) n Ωs → ℝ := fun u =>
    typSup E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ k₀ (Φf u) with hf2d
  have hf2 : ∀ u, Integrable (f2 u) μ ∧ ∫ ω, f2 u ω ∂μ ≤ Cm * T₀ ^ C'm / m.im := fun u => by
    obtain ⟨-, -, h1, h2⟩ := hmx 𝔪 h𝔪m l hl hlC E hE m hm hgap hlow n Ωs P g hT hmeshm τ hτ
      hτs A (le_max_right _ _) k₀ hk₀ u
    exact ⟨h1, h2⟩
  have hf20 : ∀ u ω, 0 ≤ f2 u ω := fun u =>
    tps_sup_nonneg (Φf u) (fun ω k => by rw [hΦfd]; positivity)
  have hΦf : ∀ u ω k, Φf u ω k = z.im * ∑ y, (z.im * ∑ j, ‖(typData E 𝔪 ρ m g ω k).G y j -
      freeKernel l z y j‖ ^ 2 * colProfile l z u j ^ 2) ^ 2 := fun u ω k => by
    rw [hΦfd]
    dsimp only
    unfold typF1
    rw [← hzim, hmu2r]
  -- the events
  set L : ℕ → Set (GridSpace (Site l) n Ωs) := fun t =>
    {ω | typReach E 𝔪 cg ρ m g T₀ T₀ T₀ r₀ τ ω t ∧ t < τ ω ∧
      typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω t} with hL
  have hLlive : ∀ t ω, ω ∈ L t → typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t := by
    intro t ω hω
    refine ⟨hω.2.1, fun j hj => ?_⟩
    rcases lt_or_eq_of_le hj with h | h
    · exact (hω.1.2 j h).1
    · rw [h]
      exact hω.2.2
  have hX : ∀ t, t < k₀ → ∀ ω ∈ L t, ∀ u, z.im * ∑ y, (z.im * ∑ j,
      ‖(typData E 𝔪 ρ m g ω t).G y j - freeKernel l z y j‖ ^ 2 * colProfile l z u j ^ 2) ^ 2 ≤
      f2 u ω := fun t ht ω hω u => by
    rw [← hΦf]
    exact tps_le_sup ht.le (Φf u) ω hω.1
  -- the bracket majorants
  set Qc := 4 * C₁ ^ 2 * (2 * Cp ^ 2 + 2 * Cm * T₀ ^ C'm / m.im ^ 2) with hQc
  have hBQ : ∀ t < k₀, ∃ q : GridSpace (Site l) n Ωs → ℝ, Integrable q μ ∧
      (∀ ω, (L t).indicator (fun ω => remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 *
        ∑ k : Site l × Site l, (fun _ => z.im ^ 2) k * (fun k => po k.1 * px k.2) k ^ 2 *
          ∑ y, ‖(typData E 𝔪 ρ m g ω t).G (Prod.fst k) y‖ ^ 2 *
            ‖(typData E 𝔪 ρ m g ω t).G y (Prod.snd k)‖ ^ 2) ω ≤ q ω) ∧
      ∫ ω, q ω ∂μ ≤ Real.exp (-gridTime g t) * Qc := by
    intro t ht
    set K₀ := Real.exp (-gridTime g t) / m.im * (4 * C₁ ^ 2) with hK₀
    have hK₀0 : 0 ≤ K₀ := mul_nonneg (div_nonneg (Real.exp_pos _).le hY0.le) (by positivity)
    refine ⟨fun ω => K₀ * (2 * Cp ^ 2 * m.im + f2 o ω + f2 x ω),
      (((integrable_const (2 * Cp ^ 2 * m.im)).add (hf2 o).1).add (hf2 x).1).const_mul K₀,
      fun ω => ?_, ?_⟩
    · by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω]
        set G := (typData E 𝔪 ρ m g ω t).G with hG
        obtain ⟨⟨-, hmarg⟩, hcolT⟩ := hω.2.2
        have hsym := (hNF 𝔪 h𝔪N l hl hlC E hE m hm hgap hlow (gridX g (1 / 𝔪) t ω, gridTime g t)
          ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) T₀ (hs0 t) (hsT t) hmarg (hsk t ht.le) hT₀1
          hT₀4 hcolT).1
        have hb := typicalPairSteps_bracket2 G (freeKernel l z) hsym po px hη.le
        have e : remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 * ∑ k : Site l × Site l,
            z.im ^ 2 * (po k.1 * px k.2) ^ 2 * ∑ y, ‖G k.1 y‖ ^ 2 * ‖G y k.2‖ ^ 2 =
            Real.exp (-gridTime g t) / m.im * C₁ ^ 2 *
            (z.im ^ 3 * ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ∑ y, ‖G i y‖ ^ 2 * ‖G y j‖ ^ 2) := by
          rw [Fintype.sum_prod_type, remVar, hY𝔪η]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          field_simp
        change remVar (1 / 𝔪) (gridTime g t) * C₁ ^ 2 * ∑ k : Site l × Site l,
            z.im ^ 2 * (po k.1 * px k.2) ^ 2 * ∑ y, ‖G k.1 y‖ ^ 2 * ‖G y k.2‖ ^ 2 ≤ _
        rw [e]
        have hc0 : 0 ≤ Real.exp (-gridTime g t) / m.im * C₁ ^ 2 :=
          mul_nonneg (div_nonneg (Real.exp_pos _).le hY0.le) (sq_nonneg _)
        have h1 := (hprof o).2.2
        have h2 := (hprof x).2.2
        have h3 := hX t ht ω hω o
        have h4 := hX t ht ω hω x
        calc Real.exp (-gridTime g t) / m.im * C₁ ^ 2 *
              (z.im ^ 3 * ∑ i, ∑ j, po i ^ 2 * px j ^ 2 * ∑ y, ‖G i y‖ ^ 2 * ‖G y j‖ ^ 2)
            ≤ Real.exp (-gridTime g t) / m.im * C₁ ^ 2 *
              (4 * (2 * Cp ^ 2 * m.im + f2 o ω + f2 x ω)) := by
              refine mul_le_mul_of_nonneg_left (hb.trans ?_) hc0
              linarith
          _ = K₀ * (2 * Cp ^ 2 * m.im + f2 o ω + f2 x ω) := by rw [hK₀]; ring
      · rw [Set.indicator_of_notMem hω]
        have h1 := hf20 o ω
        have h2 := hf20 x ω
        have h4 := mul_nonneg (sq_nonneg Cp) hY0.le
        exact mul_nonneg hK₀0 (by linarith)
    · change ∫ ω, K₀ * (2 * Cp ^ 2 * m.im + f2 o ω + f2 x ω) ∂μ ≤ _
      have e1 : ∫ ω, (2 * Cp ^ 2 * m.im + f2 o ω + f2 x ω) ∂μ =
          ∫ ω, (2 * Cp ^ 2 * m.im + f2 o ω) ∂μ + ∫ ω, f2 x ω ∂μ :=
        integral_add ((integrable_const _).add (hf2 o).1) (hf2 x).1
      have e2 : ∫ ω, (2 * Cp ^ 2 * m.im + f2 o ω) ∂μ =
          ∫ _ω, (2 * Cp ^ 2 * m.im) ∂μ + ∫ ω, f2 o ω ∂μ :=
        integral_add (integrable_const _) (hf2 o).1
      have hc : ∫ _ω, (2 * Cp ^ 2 * m.im) ∂μ = 2 * Cp ^ 2 * m.im := by simp
      rw [integral_const_mul, e1, e2, hc]
      have h1 := (hf2 o).2
      have h2 := (hf2 x).2
      calc K₀ * (2 * Cp ^ 2 * m.im + ∫ ω, f2 o ω ∂μ + ∫ ω, f2 x ω ∂μ)
          ≤ K₀ * (2 * Cp ^ 2 * m.im + Cm * T₀ ^ C'm / m.im + Cm * T₀ ^ C'm / m.im) := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀0
            linarith
        _ = Real.exp (-gridTime g t) * Qc := by
            rw [hK₀, hQc]
            field_simp
            ring
  -- the drift majorants
  set sY := Real.sqrt m.im with hsY
  have hsY0 : 0 < sY := Real.sqrt_pos.2 hY0
  have hsY2 : sY ^ 2 = m.im := Real.sq_sqrt hY0.le
  have hsY1 : 1 ≤ sY := Real.one_le_sqrt.2 hY1
  set Tm := T₀ ^ C'm with hTm
  have hTm1 : 1 ≤ Tm := Real.one_le_rpow hT₀1 hC'm
  set Dc := Kd * (T₀ * Tm) / sY with hDc
  have hBD : ∀ t < k₀, ∃ q : GridSpace (Site l) n Ωs → ℝ, Integrable q μ ∧
      (∀ ω, (L t).indicator (fun ω => ∑ k : Site l × Site l, (fun _ => z.im ^ 2) k *
        (fun k => po k.1 * px k.2) k ^ 2 *
        ‖typDrift E 𝔪 ρ m g ω t (Prod.fst k) (Prod.snd k)‖ ^ 2) ω ≤ q ω) ∧
      ∫ ω, q ω ∂μ ≤ Dc := by
    intro t ht
    obtain ⟨hhi, hhle0⟩ := hAV 𝔪 h𝔪A l hl hlC E hE m hm hgap hlow n Ωs P g hT T₀ hT₀1 hT₀4 τ hτ
      hτs t (hsk t ht.le) x
    set S : GridSpace (Site l) n Ωs → ℝ := fun ω => Real.exp (-gridTime g t) *
      ∑ i, ‖(((typData E 𝔪 ρ m g ω t).y i / m.im : ℝ) : ℂ) * (typData E 𝔪 ρ m g ω t).v i‖ ^ 4 *
        ∑ j, ‖(typData E 𝔪 ρ m g ω t).G i j‖ ^ 2 * px j ^ 2 with hSd
    set h := {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t}.indicator S
      with hh
    have hhi' : Integrable h μ := hhi
    have hhle : ∫ ω, h ω ∂μ ≤ CA * 𝔪 ^ 2 / m.im ^ 4 := hhle0
    set lam := (m.im * sY)⁻¹ with hlam
    have hlam0 : 0 < lam := inv_pos.2 (mul_pos hY0 hsY0)
    set c1 := 4 * CN ^ 2 / m.im ^ 2 with hc1
    set c2 := 2 * CN * T₀ * lam with hc2
    set c3 := 2 * CN * T₀ / lam * z.im ^ 2 with hc3
    have hc10 : 0 ≤ c1 := div_nonneg (by positivity) (by positivity)
    have hc20 : 0 ≤ c2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCN.le) hT₀0.le)
      hlam0.le
    have hc30 : 0 ≤ c3 := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCN.le)
      hT₀0.le) hlam0.le) (sq_nonneg _)
    refine ⟨fun ω => c1 * (2 * Cψ * m.im + f2 o ω + f2 x ω) + c2 * (Cψ * m.im + f2 o ω) +
      c3 * h ω,
      (((((integrable_const (2 * Cψ * m.im)).add (hf2 o).1).add (hf2 x).1).const_mul c1).add
        (((integrable_const (Cψ * m.im)).add (hf2 o).1).const_mul c2)).add (hhi'.const_mul c3),
      fun ω => ?_, ?_⟩
    · by_cases hω : ω ∈ L t
      · rw [Set.indicator_of_mem hω]
        have hlive : ω ∈ {ω : GridSpace (Site l) n Ωs |
            typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω t} := hLlive t ω hω
        have hhω : h ω = S ω := by rw [hh, Set.indicator_of_mem hlive]
        obtain ⟨⟨-, hmarg⟩, hcolT⟩ := hω.2.2
        obtain ⟨hsym, hr1, hWd, hZd, hBd, -, -⟩ := hNF 𝔪 h𝔪N l hl hlC E hE m hm hgap hlow
          (gridX g (1 / 𝔪) t ω, gridTime g t) ((rootPath E (1 / 𝔪) ρ m g ω t).getD 0) T₀
          (hs0 t) (hsT t) hmarg (hsk t ht.le) hT₀1 hT₀4 hcolT
        set d := typData E 𝔪 ρ m g ω t with hd
        set es := Real.exp (-gridTime g t) with hes
        have hes0 : 0 < es := Real.exp_pos _
        have hes1 : es ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hs0 t))
        set β := remVar (1 / 𝔪) (gridTime g t) with hβ
        have hβ0 : 0 < β := mul_pos (by positivity) hes0
        set w : Site l → ℂ := fun k => ((d.y k / m.im : ℝ) : ℂ) * d.v k with hw
        set κ := 2 / (β * m.im) with hκ
        set c := CN * Real.sqrt es / m.im with hc
        set b := CN * T₀ / z.im with hb
        have hκ0 : 0 ≤ κ := div_nonneg (by norm_num) (mul_pos hβ0 hY0).le
        have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hCN.le hT₀0.le) hη.le
        have hsym' : ∀ i j, d.G j i = d.G i j := hsym
        have hS := typicalPairSteps_schatten d.G (physZ0 d m.im) w po px
          (fun k => 2 * d.y k / m.im) hsym' hr1 hκ0 hb0 hWd hZd (hBd x)
        set Ψo := ∑ i, ∑ j, po i ^ 2 * po j ^ 2 * ‖d.G i j‖ ^ 2 with hΨo
        set Ψx := ∑ i, ∑ j, px i ^ 2 * px j ^ 2 * ‖d.G i j‖ ^ 2 with hΨx
        set S2 := ∑ k, ‖w k‖ ^ 4 * ∑ j, ‖d.G k j‖ ^ 2 * px j ^ 2 with hS2
        have hΨo0 : 0 ≤ Ψo := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          positivity
        have hΨx0 : 0 ≤ Ψx := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          positivity
        have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun k _ => by positivity
        set a := es * (1 / 𝔪 * m.im) with ha
        have ha0 : 0 ≤ a := by positivity
        have haκ : a * κ = 2 := by
          rw [ha, hκ, hβ, remVar, ← hes]
          field_simp
        have hab : a * b = CN * T₀ * es := by
          rw [ha, hb, ← hzim]
          field_simp
        have hc2le : c ^ 2 ≤ CN ^ 2 / m.im ^ 2 := by
          rw [hc, div_pow, mul_pow, Real.sq_sqrt hes0.le]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hes1)
            (sq_nonneg _)
        have hM : ∀ i j, ‖typDrift E 𝔪 ρ m g ω t i j‖ ^ 2 =
            a ^ 2 * ‖(d.G * (physZ0 d m.im + diagonal w) * d.G) i j‖ ^ 2 := fun i j => by
          rw [typDrift, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ha0, mul_pow]
          rfl
        have hrate : ∑ k : Site l × Site l, z.im ^ 2 * (po k.1 * px k.2) ^ 2 *
            ‖typDrift E 𝔪 ρ m g ω t k.1 k.2‖ ^ 2 = z.im ^ 2 * a ^ 2 *
            ∑ i, ∑ j, po i ^ 2 * px j ^ 2 *
              ‖(d.G * (physZ0 d m.im + diagonal w) * d.G) i j‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hM i j]
          ring
        change ∑ k : Site l × Site l, z.im ^ 2 * (po k.1 * px k.2) ^ 2 *
            ‖typDrift E 𝔪 ρ m g ω t k.1 k.2‖ ^ 2 ≤ _
        rw [hrate]
        have h1 : z.im ^ 2 * a ^ 2 * ∑ i, ∑ j, po i ^ 2 * px j ^ 2 *
            ‖(d.G * (physZ0 d m.im + diagonal w) * d.G) i j‖ ^ 2 ≤
            z.im ^ 2 * a ^ 2 * (2 * c ^ 2 * κ ^ 2 * Real.sqrt Ψo * Real.sqrt Ψx +
              2 * κ * b * Real.sqrt Ψo * Real.sqrt S2) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
        have e1 : z.im ^ 2 * a ^ 2 * (2 * c ^ 2 * κ ^ 2 * Real.sqrt Ψo * Real.sqrt Ψx +
              2 * κ * b * Real.sqrt Ψo * Real.sqrt S2) =
            2 * z.im ^ 2 * c ^ 2 * (a * κ) ^ 2 * (Real.sqrt Ψo * Real.sqrt Ψx) +
              2 * z.im ^ 2 * (a * κ) * (a * b) * (Real.sqrt Ψo * Real.sqrt S2) := by ring
        rw [e1, haκ, hab] at h1
        have h2 := tps_amgm hΨo0 hΨx0 one_pos
        have h3 := tps_amgm hΨo0 hS20 hlam0
        have h4 : 4 * z.im ^ 2 * c ^ 2 * (2 * (Real.sqrt Ψo * Real.sqrt Ψx)) ≤
            4 * z.im ^ 2 * (CN ^ 2 / m.im ^ 2) * (1 * Ψo + Ψx / 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc2le (by positivity)) h2
            (by positivity) (by positivity)
        have h5 : 2 * z.im ^ 2 * (CN * T₀ * es) * (2 * (Real.sqrt Ψo * Real.sqrt S2)) ≤
            2 * z.im ^ 2 * (CN * T₀ * es) * (lam * Ψo + S2 / lam) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        -- the bounds on `η²Ψ`
        have hΨ : ∀ u : Site l, z.im ^ 2 * ∑ i, ∑ j, colProfile l z u i ^ 2 *
            colProfile l z u j ^ 2 * ‖d.G i j‖ ^ 2 ≤ Cψ * m.im + f2 u ω := fun u => by
          have hpsi : z.im ^ 2 * ∑ i, ∑ j, colProfile l z u i ^ 2 * colProfile l z u j ^ 2 *
              ‖d.G i j‖ ^ 2 ≤ 2 * (z.im * ∑ i, colProfile l z u i ^ 4) +
              z.im * (∑ i, (z.im * ∑ j, ‖freeKernel l z i j‖ ^ 2 * colProfile l z u j ^ 2) ^ 2) +
              z.im * ∑ i, (z.im * ∑ j, ‖d.G i j - freeKernel l z i j‖ ^ 2 *
                colProfile l z u j ^ 2) ^ 2 := tps_psi d.G (freeKernel l z) _ hη.le
          have hXu : z.im * ∑ y, (z.im * ∑ j, ‖d.G y j - freeKernel l z y j‖ ^ 2 *
              colProfile l z u j ^ 2) ^ 2 ≤ f2 u ω := hX t ht ω hω u
          have h4 := (hprof u).2.1
          have hA := (hprof u).2.2
          rw [hCψ]
          linarith
        have hΨo' : z.im ^ 2 * Ψo ≤ Cψ * m.im + f2 o ω := hΨ o
        have hΨx' : z.im ^ 2 * Ψx ≤ Cψ * m.im + f2 x ω := hΨ x
        have hSω : z.im ^ 2 * (es * S2) = z.im ^ 2 * S ω := by
          rw [hSd]
        have h6 : es * (lam * Ψo) ≤ lam * Ψo :=
          mul_le_of_le_one_left (mul_nonneg hlam0.le hΨo0) hes1
        beta_reduce
        rw [hhω]
        have h7 := mul_le_mul_of_nonneg_left hΨo' hc10
        have h8 := mul_le_mul_of_nonneg_left hΨx' hc10
        have h9 := mul_le_mul_of_nonneg_left hΨo' hc20
        have e2 : 2 * z.im ^ 2 * (CN * T₀ * es) * (lam * Ψo + S2 / lam) =
            2 * CN * T₀ * z.im ^ 2 * (es * (lam * Ψo)) + c3 * (es * S2) := by
          rw [hc3]
          ring
        have h10 : 2 * CN * T₀ * z.im ^ 2 * (es * (lam * Ψo)) ≤ c2 * (z.im ^ 2 * Ψo) := by
          rw [hc2]
          have := mul_le_mul_of_nonneg_left h6
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le) hT₀0.le)
              (sq_nonneg z.im))
          linarith
        have e3 : 4 * z.im ^ 2 * (CN ^ 2 / m.im ^ 2) * (1 * Ψo + Ψx / 1) =
            c1 * (z.im ^ 2 * Ψo) + c1 * (z.im ^ 2 * Ψx) := by
          rw [hc1]
          ring
        have hSS : c3 * (es * S2) = c3 * S ω := by
          rw [hSd]
        linarith
      · rw [Set.indicator_of_notMem hω]
        have h1 := hf20 o ω
        have h2 := hf20 x ω
        have h3 : 0 ≤ h ω := Set.indicator_nonneg (fun ω _ => mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun j _ => by positivity))) ω
        have h4 := mul_nonneg hCψ0 hY0.le
        have h5 := mul_nonneg hc10 (show 0 ≤ 2 * Cψ * m.im + f2 o ω + f2 x ω by linarith)
        have h6 := mul_nonneg hc20 (show 0 ≤ Cψ * m.im + f2 o ω by linarith)
        have h7 := mul_nonneg hc30 h3
        linarith
    · change ∫ ω, (c1 * (2 * Cψ * m.im + f2 o ω + f2 x ω) + c2 * (Cψ * m.im + f2 o ω) +
        c3 * h ω) ∂μ ≤ _
      have i1 : Integrable (fun ω => 2 * Cψ * m.im + f2 o ω) μ :=
        (integrable_const _).add (hf2 o).1
      have i2 : Integrable (fun ω => 2 * Cψ * m.im + f2 o ω + f2 x ω) μ := i1.add (hf2 x).1
      have i3 : Integrable (fun ω => Cψ * m.im + f2 o ω) μ := (integrable_const _).add (hf2 o).1
      have e1 : ∫ ω, (c1 * (2 * Cψ * m.im + f2 o ω + f2 x ω) + c2 * (Cψ * m.im + f2 o ω) +
          c3 * h ω) ∂μ = ∫ ω, (c1 * (2 * Cψ * m.im + f2 o ω + f2 x ω) +
            c2 * (Cψ * m.im + f2 o ω)) ∂μ + ∫ ω, c3 * h ω ∂μ :=
        integral_add ((i2.const_mul c1).add (i3.const_mul c2)) (hhi'.const_mul c3)
      have e2 : ∫ ω, (c1 * (2 * Cψ * m.im + f2 o ω + f2 x ω) + c2 * (Cψ * m.im + f2 o ω)) ∂μ =
          ∫ ω, c1 * (2 * Cψ * m.im + f2 o ω + f2 x ω) ∂μ + ∫ ω, c2 * (Cψ * m.im + f2 o ω) ∂μ :=
        integral_add (i2.const_mul c1) (i3.const_mul c2)
      have e3 : ∫ ω, (2 * Cψ * m.im + f2 o ω + f2 x ω) ∂μ =
          ∫ ω, (2 * Cψ * m.im + f2 o ω) ∂μ + ∫ ω, f2 x ω ∂μ := integral_add i1 (hf2 x).1
      have e4 : ∫ ω, (2 * Cψ * m.im + f2 o ω) ∂μ = ∫ _ω, (2 * Cψ * m.im) ∂μ + ∫ ω, f2 o ω ∂μ :=
        integral_add (integrable_const _) (hf2 o).1
      have e5 : ∫ ω, (Cψ * m.im + f2 o ω) ∂μ = ∫ _ω, (Cψ * m.im) ∂μ + ∫ ω, f2 o ω ∂μ :=
        integral_add (integrable_const _) (hf2 o).1
      have hc1' : ∫ _ω, (2 * Cψ * m.im) ∂μ = 2 * Cψ * m.im := by simp
      have hc2' : ∫ _ω, (Cψ * m.im) ∂μ = Cψ * m.im := by simp
      rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, e3, e4, e5, hc1',
        hc2']
      have h1 := (hf2 o).2
      have h2 := (hf2 x).2
      have hq1 : c1 * (2 * Cψ * m.im + ∫ ω, f2 o ω ∂μ + ∫ ω, f2 x ω ∂μ) ≤
          c1 * (2 * Cψ * m.im + 2 * (Cm * Tm / m.im)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc10
      have hq2 : c2 * (Cψ * m.im + ∫ ω, f2 o ω ∂μ) ≤ c2 * (Cψ * m.im + Cm * Tm / m.im) :=
        mul_le_mul_of_nonneg_left (by linarith) hc20
      have hq3 : c3 * ∫ ω, h ω ∂μ ≤ c3 * (CA * 𝔪 ^ 2 / m.im ^ 4) :=
        mul_le_mul_of_nonneg_left hhle hc30
      -- the three contributions
      have hY3 : m.im ^ 3 = m.im * m.im ^ 2 := by ring
      have hf1 : c1 * (2 * Cψ * m.im + 2 * (Cm * Tm / m.im)) =
          8 * CN ^ 2 * Cψ / m.im + 8 * CN ^ 2 * Cm * Tm / m.im ^ 3 := by
        rw [hc1]
        field_simp
        ring
      have hf2' : c2 * (Cψ * m.im + Cm * Tm / m.im) =
          2 * CN * Cψ * T₀ / sY + 2 * CN * Cm * T₀ * Tm / (m.im ^ 2 * sY) := by
        rw [hc2, hlam]
        field_simp
      have hf3 : c3 * (CA * 𝔪 ^ 2 / m.im ^ 4) = 2 * CN * CA * T₀ / sY := by
        have hz : z.im = sY ^ 2 / 𝔪 := by rw [hsY2, hzim]; ring
        rw [hc3, hlam, hz, ← hsY2]
        field_simp
      rw [hf1] at hq1
      rw [hf2'] at hq2
      rw [hf3] at hq3
      have hTT : 1 ≤ T₀ * Tm := one_le_mul_of_one_le_of_one_le hT₀1 hTm1
      have hTT1 : T₀ ≤ T₀ * Tm := le_mul_of_one_le_right hT₀0.le hTm1
      have hTT2 : Tm ≤ T₀ * Tm := le_mul_of_one_le_left (by linarith) hT₀1
      have hsYY : sY ≤ m.im := by
        have := le_self_pow₀ hsY1 (show 2 ≠ 0 by norm_num)
        linarith
      have hk1 : 8 * CN ^ 2 * Cψ / m.im ≤ 8 * CN ^ 2 * Cψ * (T₀ * Tm) / sY := by
        rw [div_le_div_iff₀ hY0 hsY0]
        have h0 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg CN)) hCψ0
        have h' : sY ≤ T₀ * Tm * m.im := hsYY.trans (le_mul_of_one_le_left hY0.le hTT)
        have := mul_le_mul_of_nonneg_left h' h0
        linarith
      have hk2 : 8 * CN ^ 2 * Cm * Tm / m.im ^ 3 ≤ 8 * CN ^ 2 * Cm * (T₀ * Tm) / sY := by
        rw [div_le_div_iff₀ (by positivity) hsY0]
        have h0 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg CN)) hCm.le
        have h3' : sY ≤ m.im ^ 3 := hsYY.trans (le_self_pow₀ hY1 (by norm_num))
        have := mul_le_mul_of_nonneg_left (mul_le_mul hTT2 h3' hsY0.le (by linarith)) h0
        linarith
      have hk3 : 2 * CN * Cψ * T₀ / sY ≤ 2 * CN * Cψ * (T₀ * Tm) / sY := by
        refine div_le_div_of_nonneg_right ?_ hsY0.le
        have := mul_le_mul_of_nonneg_left hTT1
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le) hCψ0)
        linarith
      have hk4 : 2 * CN * Cm * T₀ * Tm / (m.im ^ 2 * sY) ≤ 2 * CN * Cm * (T₀ * Tm) / sY := by
        rw [div_le_div_iff₀ (by positivity) hsY0]
        have h0 : 0 ≤ 2 * CN * Cm * T₀ * Tm := by
          have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le)
            hCm.le) hT₀0.le
          exact mul_nonneg this (by linarith)
        have h3' : sY ≤ m.im ^ 2 * sY := le_mul_of_one_le_left hsY0.le (one_le_pow₀ hY1)
        have := mul_le_mul_of_nonneg_left h3' h0
        linarith
      have hk5 : 2 * CN * CA * T₀ / sY ≤ 2 * CN * CA * (T₀ * Tm) / sY := by
        refine div_le_div_of_nonneg_right ?_ hsY0.le
        have := mul_le_mul_of_nonneg_left hTT1
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCN.le) hCA.le)
        linarith
      have hDc' : Dc = 8 * CN ^ 2 * Cψ * (T₀ * Tm) / sY + 8 * CN ^ 2 * Cm * (T₀ * Tm) / sY +
          2 * CN * Cψ * (T₀ * Tm) / sY + 2 * CN * Cm * (T₀ * Tm) / sY +
          2 * CN * CA * (T₀ * Tm) / sY := by
        rw [hDc, hKd]
        ring
      rw [hDc']
      linarith
  -- the frozen estimate
  have hBc0 : (0 : ℝ) ≤ 1 + (Cp * 𝔪) ^ 2 := by positivity
  have hpc : ∀ k : Site l × Site l, |po k.1 * px k.2| ≤ 1 + (Cp * 𝔪) ^ 2 := fun k => by
    refine (tps_abs_le _).trans ?_
    have h1 := hpsq o k.1
    have h2 := hpsq x k.2
    have h3 : (po k.1 * px k.2) ^ 2 ≤ (Cp * 𝔪) * (Cp * 𝔪) := by
      rw [mul_pow]
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    linarith
  have hSw : ∑ k : Site l × Site l, (fun _ => z.im ^ 2) k * (fun k => po k.1 * px k.2) k ^ 2 ≤
      (Cp * m.im) ^ 2 := by
    have e : ∑ k : Site l × Site l, (fun _ => z.im ^ 2) k * (fun k => po k.1 * px k.2) k ^ 2 =
        (z.im * ∑ i, po i ^ 2) * (z.im * ∑ j, px j ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, sq]
    exact mul_le_mul (hprof o).1 (hprof x).1
      (mul_nonneg hη.le (Finset.sum_nonneg fun j _ => sq_nonneg _))
      (mul_nonneg hCp.le hY0.le)
  obtain ⟨hI, hle⟩ := hfr 𝔪 h𝔪1 l hl hlC E hE m hm hgap n Ωs P g hT hmesh1 T₀ τ hτ k₀ hk₀n
    (Real.log T₀) hsk₀ r₀ hr₀0 hr₀B hr₀1 (Site l × Site l) Prod.fst Prod.snd
    (fun k => po k.1 * px k.2) (fun _ => z.im ^ 2) (1 + (Cp * 𝔪) ^ 2) ((Cp * m.im) ^ 2) hBc0
    (fun _ => sq_nonneg _) hpc hSw (fun t => Real.exp (-gridTime g t) * Qc) (fun _ => Dc)
    hBQ hBD
  -- the comparison of the maxima
  have hGmk : ∀ k, Measurable fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G :=
    fun k => (tps_data_past (Ωs := Ωs) (l := l) E 𝔪 ρ m g k).1.mono (gridPast_le k) le_rfl
  have hfs := tps_sup P (Lb := T₀) (k₀ := k₀) hrr₀ hnode hτ
    (fun ω k => typHS E 𝔪 ρ m g ω k o x)
    (fun ω k => ∑ i : Site l × Site l, (fun _ => z.im ^ 2) i * (fun k => po k.1 * px k.2) i ^ 2 *
      ‖(typData E 𝔪 ρ m g ω k).G (Prod.fst i) (Prod.snd i) -
        freeKernel l z (Prod.fst i) (Prod.snd i)‖ ^ 2)
    (fun ω k => by unfold typHS; positivity) (fun ω k => le_of_eq ?_) (fun k => ?_) hI
  rotate_left
  · unfold typHS
    symm
    rw [Fintype.sum_prod_type, ← hzim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [weightedKernel, of_apply, Matrix.sub_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  · unfold typHS
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    simp only [weightedKernel, of_apply, Matrix.sub_apply]
    exact ((measurable_const.mul ((tps_meas_entry (hGmk k) i j).sub measurable_const)).mul
      measurable_const).norm.pow_const 2
  refine ⟨hfs.1, hfs.2.trans (hle.trans ?_)⟩
  -- the final arithmetic
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hD1 : 1 ≤ D := by rw [hD]; linarith [sq_nonneg Cp]
  set K₁ := 1 + (Cp * 𝔪) ^ 2 + (Cp * m.im) ^ 2 + 1 with hK₁
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hKD : K₁ ≤ D * V ^ 2 := by
    have h1 : (Cp * 𝔪) ^ 2 ≤ Cp ^ 2 * V ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h𝔪0.le h𝔪V 2) (sq_nonneg _)
    have h2 : (Cp * m.im) ^ 2 ≤ Cp ^ 2 * V ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0.le hYV 2) (sq_nonneg _)
    have h5 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    rw [hK₁, hD]
    linarith
  have hW₁1 : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 hA₁
  have hBV : C₁ * V ^ A₁ + V + 1 ≤ (C₁ + 2) * V ^ A₁ * V := by
    have h1 : C₁ * V ^ A₁ ≤ C₁ * V ^ A₁ * V :=
      le_mul_of_one_le_right (mul_nonneg hC₁0 (by linarith)) hV1
    have h2 : V ≤ V ^ A₁ * V := le_mul_of_one_le_left hV0.le hW₁1
    have h3 : 1 ≤ V ^ A₁ * V := one_le_mul_of_one_le_of_one_le hW₁1 hV1
    linarith
  set ε := ∑ t ∈ Finset.range k₀, 200 * (V + 2) ^ 2 * (32 * K₁ * (C₁ * V ^ A₁ + V + 1) ^ 2) *
    Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r₀ ^ 2 with hεd
  have hε : ε ≤ 1 / V ^ 2 := tps_err g k₀ hV1 (Real.rpow_pos_of_pos hV0 A)
    (Real.rpow_pos_of_pos hV0 A₁) hD1 hK₁0 hKD (mul_nonneg hC₁0 (by linarith)) hBV hC₁0
    (h𝔪c.trans h𝔪V) (Real.rpow_neg hV0.le A) hTs (hlogT.trans (hT₀Y.trans hYV))
    (tps_mesh g hV1 hmeshV) hk₀n
  have het : ∀ t, 0 ≤ 200 * (V + 2) ^ 2 * (32 * K₁ * (C₁ * V ^ A₁ + V + 1) ^ 2) *
      Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r₀ ^ 2 := fun t =>
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
      hK₁0) (sq_nonneg _))) (pow_nonneg (Real.sqrt_nonneg _) 3)) (sq_nonneg _)
  have hε0 : 0 ≤ ε := Finset.sum_nonneg fun t _ => het t
  have hV2inv : 1 / V ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ hV1
  have hWε : (∑ _k : Site l × Site l, z.im ^ 2) * ε ^ 2 ≤ 1 := by
    rw [hcard]
    have h1 : ε ^ 2 ≤ (1 / V ^ 2) ^ 2 := pow_le_pow_left₀ hε0 hε 2
    have hη2 : z.im ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    have h2 : V ^ 2 * z.im ^ 2 * ε ^ 2 ≤ V ^ 2 * 1 * (1 / V ^ 2) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hη2 (by positivity)) h1 (sq_nonneg _)
        (by positivity)
    have h3 : V ^ 2 * 1 * (1 / V ^ 2) ^ 2 = 1 / V ^ 2 := by
      field_simp
    linarith
  have hQc0 : 0 ≤ Qc := mul_nonneg (by positivity) (add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCm.le) (Real.rpow_nonneg hT₀0.le _))
      (sq_nonneg _)))
  have hDc0 : 0 ≤ Dc := div_nonneg (mul_nonneg hKd0 (by positivity)) hsY0.le
  refine (tps_final g k₀ (fun t => 200 * (V + 2) ^ 2 * (32 * K₁ * (C₁ * V ^ A₁ + V + 1) ^ 2) *
    Real.sqrt (gridTime g (t + 1) - gridTime g t) ^ 3 / r₀ ^ 2)
    (W := ∑ _k : Site l × Site l, z.im ^ 2)
    het (hε.trans hV2inv) hWε hQc0 hDc0 hlog0 (tps_tele g hmesh1 hk₀n) hTs).trans ?_
  have hsYm : m.im ^ (-(1 / 2 : ℝ)) = 1 / sY := by
    rw [Real.rpow_neg hY0.le, hsY, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hTC : T₀ ^ (C'm + 1) = T₀ * Tm := by
    rw [Real.rpow_add_one hT₀0.ne', hTm, mul_comm]
  rw [hsYm, hTC]
  set Z := T₀ * Tm * (1 / sY) * (1 + Real.log T₀) ^ 2 with hZ
  have hlog1 : 1 ≤ (1 + Real.log T₀) ^ 2 := one_le_pow₀ (by linarith)
  have hlogsq : Real.log T₀ ^ 2 ≤ (1 + Real.log T₀) ^ 2 :=
    pow_le_pow_left₀ hlog0 (by linarith) 2
  have hTT : 1 ≤ T₀ * Tm := one_le_mul_of_one_le_of_one_le hT₀1 hTm1
  have hTT2 : Tm ≤ T₀ * Tm := le_mul_of_one_le_left (by linarith) hT₀1
  have hZ0 : 0 ≤ Z := mul_nonneg (mul_nonneg (by linarith) (one_div_nonneg.2 hsY0.le))
    (sq_nonneg _)
  have ha : Tm / m.im ^ 2 ≤ Z := by
    have h1 : sY ≤ m.im ^ 2 := by
      have h2 : sY ≤ sY ^ 2 := le_self_pow₀ hsY1 (by norm_num)
      have h3 : m.im ≤ m.im ^ 2 := le_self_pow₀ hY1 (by norm_num)
      linarith
    calc Tm / m.im ^ 2 ≤ T₀ * Tm / sY := div_le_div₀ (by linarith) hTT2 hsY0 h1
      _ = T₀ * Tm * (1 / sY) * 1 := by ring
      _ ≤ Z := mul_le_mul_of_nonneg_left hlog1 (mul_nonneg (by linarith)
          (one_div_nonneg.2 hsY0.le))
  have hb : Real.log T₀ ^ 2 * Dc ≤ Kd * Z := by
    rw [hDc, hZ]
    have := mul_le_mul_of_nonneg_left hlogsq (div_nonneg (mul_nonneg hKd0
      (zero_le_one.trans hTT)) hsY0.le)
    calc Real.log T₀ ^ 2 * (Kd * (T₀ * Tm) / sY)
        = Kd * (T₀ * Tm) / sY * Real.log T₀ ^ 2 := by ring
      _ ≤ Kd * (T₀ * Tm) / sY * (1 + Real.log T₀) ^ 2 := this
      _ = Kd * (T₀ * Tm * (1 / sY) * (1 + Real.log T₀) ^ 2) := by ring
  have hQe : 24 * Qc = 192 * C₁ ^ 2 * Cp ^ 2 + 192 * C₁ ^ 2 * Cm * (Tm / m.im ^ 2) := by
    rw [hQc]; ring
  rw [hQe]
  have hCm0 : 0 ≤ 192 * C₁ ^ 2 * Cm := mul_nonneg (by positivity) hCm.le
  have h5 : 192 * C₁ ^ 2 * Cm * (Tm / m.im ^ 2) ≤ 192 * C₁ ^ 2 * Cm * Z :=
    mul_le_mul_of_nonneg_left ha hCm0
  have h6 : (192 * C₁ ^ 2 * Cm + 8 * Kd) * Z ≤ C * Z := by
    refine mul_le_mul_of_nonneg_right ?_ hZ0
    have : 0 ≤ 192 * C₁ ^ 2 * Cp ^ 2 := by positivity
    rw [hC]
    linarith
  have h7 : 0 ≤ 192 * C₁ ^ 2 * Cp ^ 2 := by positivity
  have h8 : 8 * Real.log T₀ ^ 2 * Dc ≤ 8 * (Kd * Z) := by linarith
  rw [hC] at h6 ⊢
  linarith

end HSPart

end Anderson2D.Evol
