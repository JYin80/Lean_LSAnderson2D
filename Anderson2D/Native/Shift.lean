module

public import Anderson2D.Native.Root
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.Root
public import Anderson2D.Flow.Response

/-!
# The deterministic perturbation (40.4)

A small complex diagonal perturbation of a gapped positive root: the perturbed positive root, its
distance to the original one, the resolvent and gap bounds, and uniqueness in a small ball.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Native

section Toolkit

variable {l : ℕ} [NeZero l]

/-- The Euclidean norm `(∑ₐ ‖vₐ‖²)^{1/2}` of a vector on the torus. -/
def shift_l2 (v : Site l → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖

private lemma shift_l2_sq (v : Site l → ℂ) : shift_l2 v ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  unfold shift_l2
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma shift_l2_nonneg (v : Site l → ℂ) : 0 ≤ shift_l2 v := norm_nonneg _

private lemma shift_l2_add (v w : Site l → ℂ) : shift_l2 (v + w) ≤ shift_l2 v + shift_l2 w :=
  norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)

private lemma shift_l2_neg (v : Site l → ℂ) : shift_l2 (-v) = shift_l2 v := by
  unfold shift_l2
  exact norm_neg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))

private lemma shift_l2_sub (v w : Site l → ℂ) : shift_l2 (v - w) ≤ shift_l2 v + shift_l2 w := by
  rw [sub_eq_add_neg, ← shift_l2_neg w]
  exact shift_l2_add v (-w)

private lemma shift_l2_le (v : Site l → ℂ) (x : Site l) : ‖v x‖ ≤ shift_l2 v := by
  refine le_of_sq_le_sq ?_ (shift_l2_nonneg v)
  rw [shift_l2_sq]
  exact Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

private lemma shift_l2_of_le {v : Site l → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ a, ‖v a‖ ≤ r) :
    shift_l2 v ≤ Real.sqrt (Fintype.card (Site l)) * r := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [shift_l2_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ a, ‖v a‖ ^ 2 ≤ ∑ _a : Site l, r ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ = _ := by simp

private lemma shift_opNormLe_iff {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe M t ↔ ∀ x, shift_l2 (M *ᵥ x) ≤ t * shift_l2 x := by
  constructor
  · intro h x
    refine le_of_sq_le_sq ?_ (mul_nonneg ht (shift_l2_nonneg _))
    rw [mul_pow, shift_l2_sq, shift_l2_sq]
    exact h x
  · intro h x
    have := pow_le_pow_left₀ (shift_l2_nonneg _) (h x) 2
    rw [mul_pow, shift_l2_sq, shift_l2_sq] at this
    exact this

private lemma shift_opNormLe_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  rw [shift_opNormLe_iff (add_nonneg hs ht)]
  intro x
  rw [add_mulVec]
  calc shift_l2 (M *ᵥ x + N *ᵥ x) ≤ shift_l2 (M *ᵥ x) + shift_l2 (N *ᵥ x) := shift_l2_add _ _
    _ ≤ s * shift_l2 x + t * shift_l2 x :=
        add_le_add ((shift_opNormLe_iff hs).1 hM x) ((shift_opNormLe_iff ht).1 hN x)
    _ = _ := by ring

private lemma shift_opNormLe_neg {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (hM : OpNormLe M t) :
    OpNormLe (-M) t := by
  intro x
  simpa [Matrix.neg_mulVec] using hM x

private lemma shift_opNormLe_mul {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M * N) (s * t) := by
  rw [shift_opNormLe_iff (mul_nonneg hs ht)]
  intro x
  rw [← mulVec_mulVec]
  calc shift_l2 (M *ᵥ (N *ᵥ x)) ≤ s * shift_l2 (N *ᵥ x) := (shift_opNormLe_iff hs).1 hM _
    _ ≤ s * (t * shift_l2 x) := by
        gcongr
        exact (shift_opNormLe_iff ht).1 hN x
    _ = _ := by ring

private lemma shift_opNormLe_diagonal {W : Site l → ℂ} {d : ℝ} (hW : ∀ a, ‖W a‖ ≤ d) :
    OpNormLe (diagonal W) d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (hW 0)
  intro x
  calc ∑ a, ‖(diagonal W *ᵥ x) a‖ ^ 2 = ∑ a, ‖W a‖ ^ 2 * ‖x a‖ ^ 2 := by
        simp [mulVec_diagonal, mul_pow]
    _ ≤ ∑ a, d ^ 2 * ‖x a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          gcongr
          exact hW a
    _ = _ := by rw [Finset.mul_sum]

private lemma shift_opNormLe_one : OpNormLe (1 : Matrix (Site l) (Site l) ℂ) 1 := by
  intro x
  simp

private lemma shift_opNormLe_pow {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq : 0 ≤ q)
    (hQ : OpNormLe Q q) (k : ℕ) : OpNormLe (Q ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using shift_opNormLe_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact shift_opNormLe_mul (pow_nonneg hq k) hq ih hQ

/-- A matrix that does not shrink the Euclidean norm by more than the factor `m > 0` is invertible,
with inverse of Euclidean norm at most `m⁻¹`. -/
private lemma shift_inv_of_lower {A : Matrix (Site l) (Site l) ℂ} {m : ℝ} (hm : 0 < m)
    (h : ∀ w, m * shift_l2 w ≤ shift_l2 (A *ᵥ w)) : IsUnit A.det ∧ OpNormLe A⁻¹ m⁻¹ := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := h v
    rw [hv] at h1
    have h2 : shift_l2 (0 : Site l → ℂ) = 0 := by simp [shift_l2]
    rw [h2] at h1
    have h3 : shift_l2 v ≤ 0 := by nlinarith [shift_l2_nonneg v]
    exact hv0 (funext fun x => norm_le_zero_iff.mp ((shift_l2_le v x).trans h3))
  refine ⟨hdet, ?_⟩
  rw [shift_opNormLe_iff (inv_nonneg.2 hm.le)]
  intro x
  have h1 := h (A⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  linarith

/-- Cauchy--Schwarz for the Euclidean norm. -/
private lemma shift_cs (f g : Site l → ℂ) : ∑ a, ‖f a‖ * ‖g a‖ ≤ shift_l2 f * shift_l2 g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (shift_l2_nonneg f) (shift_l2_nonneg g))
  rw [mul_pow, shift_l2_sq, shift_l2_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma shift_col_l2 {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hM : OpNormLe M t) (x : Site l) : shift_l2 (fun a => M a x) ≤ t := by
  refine le_of_sq_le_sq ?_ ht
  have h := hM (Pi.single x 1)
  rw [mulVec_single_one] at h
  rw [shift_l2_sq]
  have h1 : ∑ a : Site l, ‖(Pi.single x (1 : ℂ) : Site l → ℂ) a‖ ^ 2 = 1 := by
    simp only [Pi.single_apply, apply_ite norm, norm_one, norm_zero]
    simp
  rw [h1, mul_one] at h
  simpa [Matrix.col] using h

/-- Row sums of the Hadamard product of two symmetric matrices of operator norm `s` and `t`. -/
private lemma shift_hadamard_row {A B : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hA : OpNormLe A s) (hB : OpNormLe B t) (hAs : ∀ x a, A x a = A a x)
    (hBs : ∀ x a, B x a = B a x) (x : Site l) : ∑ a, ‖A x a‖ * ‖B x a‖ ≤ s * t := by
  refine (shift_cs (fun a => A x a) (fun a => B x a)).trans ?_
  have h1 : shift_l2 (fun a => A x a) ≤ s := by
    have : (fun a => A x a) = fun a => A a x := funext fun a => hAs x a
    rw [this]
    exact shift_col_l2 hs hA x
  have h2 : shift_l2 (fun a => B x a) ≤ t := by
    have : (fun a => B x a) = fun a => B a x := funext fun a => hBs x a
    rw [this]
    exact shift_col_l2 ht hB x
  exact mul_le_mul h1 h2 (shift_l2_nonneg _) hs

/-- The Schur test for a symmetric matrix: row sums at most `s` give operator norm at most `s`. -/
private lemma shift_schur {M : Matrix (Site l) (Site l) ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hMs : ∀ x a, M x a = M a x) (hrow : ∀ x, ∑ a, ‖M x a‖ ≤ s) : OpNormLe M s := by
  intro x
  have hpt : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ c, ‖M a c‖ * ‖x c‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have h2 : (∑ c, ‖M a c‖ * ‖x c‖) ^ 2 ≤ (∑ c, ‖M a c‖) * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => Real.sqrt ‖M a c‖)
        (fun c => Real.sqrt ‖M a c‖ * ‖x c‖)
      have e1 : ∀ c, Real.sqrt ‖M a c‖ * (Real.sqrt ‖M a c‖ * ‖x c‖) = ‖M a c‖ * ‖x c‖ := by
        intro c
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ c, Real.sqrt ‖M a c‖ ^ 2 = ‖M a c‖ := fun c =>
        Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ c, (Real.sqrt ‖M a c‖ * ‖x c‖) ^ 2 = ‖M a c‖ * ‖x c‖ ^ 2 := by
        intro c
        rw [mul_pow, e2]
      simpa only [e1, e2, e3] using this
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ c, ‖M a c‖ * ‖x c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ c, ‖M a c‖) * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 := h2
      _ ≤ s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow a) (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) (sq_nonneg _))
  calc ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ∑ a, s * ∑ c, ‖M a c‖ * ‖x c‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hpt a
    _ = s * ∑ c, ‖x c‖ ^ 2 * ∑ a, ‖M a c‖ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ s * ∑ c, ‖x c‖ ^ 2 * s := by
        gcongr with c _
        have : ∑ a, ‖M a c‖ = ∑ a, ‖M c a‖ := Finset.sum_congr rfl fun a _ => by rw [hMs a c]
        rw [this]
        exact hrow c
    _ = s ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

section Root

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The pencil of `H + diag U` at `v` is the pencil of `H` at `ν` plus the diagonal
`U − β(v − ν)`. -/
private lemma shift_pencil_add (H : Matrix (Site l) (Site l) ℂ) (U : Site l → ℂ) (E β : ℝ)
    (ν v : Site l → ℂ) :
    fieldPencil (H + diagonal U) E β v = fieldPencil H E β ν +
      diagonal (fun x => U x - (β : ℂ) * (v x - ν x)) := by
  rw [root_pencil_eq, root_pencil_eq]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply_eq]
    ring
  · simp [h]

/-- The pencil of a symmetric matrix is symmetric, hence so is its inverse. -/
private lemma shift_inv_symm {H : Matrix (Site l) (Site l) ℂ} (hH : Hᵀ = H) (E β : ℝ)
    (w : Site l → ℂ) (x a : Site l) :
    (fieldPencil H E β w)⁻¹ x a = (fieldPencil H E β w)⁻¹ a x := by
  have hT : (fieldPencil H E β w)ᵀ = fieldPencil H E β w := by
    rw [root_pencil_eq, transpose_sub, diagonal_transpose, hH]
  rw [← Matrix.transpose_apply (fieldPencil H E β w)⁻¹ a x, transpose_nonsing_inv, hT]

omit [NeZero l] in
/-- A real symmetric matrix plus a complex diagonal is symmetric. -/
private lemma shift_transpose_add {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H)
    (U : Site l → ℂ) : (H + diagonal U)ᵀ = H + diagonal U := by
  rw [transpose_add, diagonal_transpose, root_transpose_eq hH.1 hH.2]

/-- The imaginary part of the quadratic form of the pencil at a point with positive imaginary
part is `−β ∑ yₐ |wₐ|²`. -/
private lemma shift_quad_im {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) (E β : ℝ)
    (ν : Site l → ℂ) (w : Site l → ℂ) :
    (star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w)).im = -(β * ∑ a, (ν a).im * ‖w a‖ ^ 2) := by
  rw [root_pencil_eq, sub_mulVec]
  have hHv : (star w ⬝ᵥ H *ᵥ w).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH w
  have hdv : (star w ⬝ᵥ (diagonal (fun z => (E : ℂ) + (β : ℂ) * ν z) *ᵥ w)).im =
      β * ∑ a, (ν a).im * ‖w a‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply, Complex.sq_norm]
    ring
  simp only [dotProduct_sub, Complex.sub_im, hHv, hdv, zero_sub]

/-- At a point with `Im ν ≥ m₀ ≥ 0` the pencil with `β > 0` has Euclidean lower bound `β m₀`. -/
private lemma shift_pencil_lower {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E β m₀ : ℝ} (hβ : 0 < β) {ν : Site l → ℂ} (hν : ∀ x, m₀ ≤ (ν x).im)
    (w : Site l → ℂ) : β * m₀ * shift_l2 w ≤ shift_l2 (fieldPencil H E β ν *ᵥ w) := by
  have hq := shift_quad_im hH E β ν w
  have hle : β * m₀ * shift_l2 w ^ 2 ≤ shift_l2 w * shift_l2 (fieldPencil H E β ν *ᵥ w) := by
    have h1 : β * m₀ * shift_l2 w ^ 2 ≤ β * ∑ a, (ν a).im * ‖w a‖ ^ 2 := by
      rw [shift_l2_sq, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hν a) (sq_nonneg _)
    have h2 : β * ∑ a, (ν a).im * ‖w a‖ ^ 2 ≤
        ‖star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w)‖ := by
      have := Complex.abs_im_le_norm (star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w))
      rw [hq, abs_neg] at this
      exact (le_abs_self _).trans this
    have h3 : ‖star w ⬝ᵥ (fieldPencil H E β ν *ᵥ w)‖ ≤
        shift_l2 w * shift_l2 (fieldPencil H E β ν *ᵥ w) := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (le_of_eq ?_) (shift_cs w (fieldPencil H E β ν *ᵥ w))
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    linarith
  rcases (shift_l2_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact shift_l2_nonneg _
  · by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon h0
    nlinarith

/-- Ward's identity at a positive root: `∑ₐ β |G_xa|² yₐ = yₓ`. -/
private lemma shift_ward {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E β : ℝ}
    {ν : Site l → ℂ} (hν : IsPositiveRoot H E β ν) (x : Site l) :
    ∑ a, β * ‖(fieldPencil H E β ν)⁻¹ x a‖ ^ 2 * (ν a).im = (ν x).im := by
  have hG : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * (fieldPencil H E β ν)⁻¹ = 1 := by
    have e : fieldPencil H E β ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e]
    exact mul_nonsing_inv _ hν.1
  have h := fieldKernel_row_sum hH.1 hG (fun x => (hν.2.1 x).symm) hν.2.2 x
  simp only [fieldKernel, div_eq_mul_inv] at h
  rw [← Finset.sum_mul, mul_inv_eq_one₀ (hν.2.2 x).ne'] at h
  exact h

omit [NeZero l] in
/-- The entries of `Q = βG∘G` have norm `β‖G_xa‖²`. -/
private lemma shift_Q_norm {β : ℝ} (hβ : 0 ≤ β) (G : Matrix (Site l) (Site l) ℂ) (x a : Site l) :
    ‖analyticQ G β x a‖ = β * ‖G x a‖ ^ 2 := by
  simp [analyticQ, norm_pow, abs_of_nonneg hβ]

/-- The Ward identity `∑ₐ |Q_xa| yₐ = yₓ` persists for the powers: `∑ₐ |Qᵏ_xa| yₐ ≤ yₓ`. -/
private lemma shift_Q_pow_weighted {Q : Matrix (Site l) (Site l) ℂ} {y : Site l → ℝ}
    (hy : ∀ x, 0 ≤ y x) (hQ : ∀ x, ∑ a, ‖Q x a‖ * y a = y x) (k : ℕ) :
    ∀ x, ∑ a, ‖(Q ^ k) x a‖ * y a ≤ y x := by
  induction k with
  | zero =>
    intro x
    simp only [pow_zero, Matrix.one_apply, apply_ite norm, norm_one, norm_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, le_refl]
  | succ k ih =>
    intro x
    rw [pow_succ']
    calc ∑ a, ‖(Q * Q ^ k) x a‖ * y a ≤ ∑ a, (∑ c, ‖Q x c‖ * ‖(Q ^ k) c a‖) * y a := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (hy a)
          rw [Matrix.mul_apply]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ = ∑ c, ‖Q x c‖ * ∑ a, ‖(Q ^ k) c a‖ * y a := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ c, ‖Q x c‖ * y c :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (ih c) (norm_nonneg _)
      _ = y x := hQ x

/-- Row sums of the powers of `Q` are at most `yₓ / m₀`. -/
private lemma shift_Q_pow_rowsum {Q : Matrix (Site l) (Site l) ℂ} {y : Site l → ℝ} {m₀ : ℝ}
    (hm : 0 < m₀) (hym : ∀ a, m₀ ≤ y a) (hQ : ∀ x, ∑ a, ‖Q x a‖ * y a = y x) (k : ℕ)
    (x : Site l) : ∑ a, ‖(Q ^ k) x a‖ ≤ y x / m₀ := by
  have hy : ∀ x, 0 ≤ y x := fun x => hm.le.trans (hym x)
  rw [le_div_iff₀ hm]
  calc (∑ a, ‖(Q ^ k) x a‖) * m₀ = ∑ a, ‖(Q ^ k) x a‖ * m₀ := Finset.sum_mul _ _ _
    _ ≤ ∑ a, ‖(Q ^ k) x a‖ * y a :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hym a) (norm_nonneg _)
    _ ≤ y x := shift_Q_pow_weighted hy hQ k x

/-- Iterating `w = f + Q w`. -/
private lemma shift_iter {Q : Matrix (Site l) (Site l) ℂ} {f w : Site l → ℂ}
    (hw : w - Q *ᵥ w = f) (m : ℕ) :
    w = (∑ k ∈ Finset.range m, (Q ^ k) *ᵥ f) + (Q ^ m) *ᵥ w := by
  have hw' : w = f + Q *ᵥ w := by rw [← hw]; abel
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have : (Q ^ m) *ᵥ w = (Q ^ m) *ᵥ f + (Q ^ (m + 1)) *ᵥ w := by
      conv_lhs => rw [hw']
      rw [mulVec_add, mulVec_mulVec, ← pow_succ]
    rw [← this]
    exact ih

/-- The Euclidean norm of a solution of `w − Q w = f` is at most `(1 − q)⁻¹` times that of `f`. -/
private lemma shift_l2_solve {Q : Matrix (Site l) (Site l) ℂ} {q : ℝ} (hq1 : q < 1)
    (hQ : OpNormLe Q q) (hq : 0 ≤ q) {f w : Site l → ℂ} (hw : w - Q *ᵥ w = f) :
    shift_l2 w ≤ (1 - q)⁻¹ * shift_l2 f := by
  have h1 : shift_l2 w ≤ shift_l2 f + shift_l2 (Q *ᵥ w) := by
    have : w = f + Q *ᵥ w := by rw [← hw]; abel
    conv_lhs => rw [this]
    exact shift_l2_add _ _
  have h2 := (shift_opNormLe_iff hq).1 hQ w
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- The sup norm of a solution of `w − Q w = f`, split at the power `m`. -/
private lemma shift_sup_bound {Q : Matrix (Site l) (Site l) ℂ} {q R r : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (hQ : OpNormLe Q q) (hQs : ∀ x a, Q x a = Q a x)
    (hR : ∀ k x, ∑ a, ‖(Q ^ k) x a‖ ≤ R) (hr : 0 ≤ r) {f w : Site l → ℂ}
    (hf : ∀ a, ‖f a‖ ≤ r) (hw : w - Q *ᵥ w = f) (m : ℕ) (x : Site l) :
    ‖w x‖ ≤ m * R * r + q ^ m * ((1 - q)⁻¹ * (Real.sqrt (Fintype.card (Site l)) * r)) := by
  have hT : Qᵀ = Q := by
    ext x a
    exact hQs a x
  have hPm : OpNormLe (Q ^ m) (q ^ m) := shift_opNormLe_pow hq hQ m
  have hrowm : shift_l2 (fun a => (Q ^ m) x a) ≤ q ^ m := by
    have hsym : ∀ x a, (Q ^ m) x a = (Q ^ m) a x := by
      intro x a
      have : (Q ^ m)ᵀ = Q ^ m := by rw [transpose_pow, hT]
      exact (congrFun (congrFun this x) a).symm
    have : (fun a => (Q ^ m) x a) = fun a => (Q ^ m) a x := funext fun a => hsym x a
    rw [this]
    exact shift_col_l2 (pow_nonneg hq m) hPm x
  have hfR : ∀ k, ‖((Q ^ k) *ᵥ f) x‖ ≤ R * r := by
    intro k
    simp only [mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖(Q ^ k) x a * f a‖ ≤ ∑ a, ‖(Q ^ k) x a‖ * r := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hf a) (norm_nonneg _)
      _ = (∑ a, ‖(Q ^ k) x a‖) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ R * r := mul_le_mul_of_nonneg_right (hR k x) hr
  have hsum : ‖(∑ k ∈ Finset.range m, (Q ^ k) *ᵥ f) x‖ ≤ m * R * r := by
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range m, ‖((Q ^ k) *ᵥ f) x‖ ≤ ∑ _k ∈ Finset.range m, R * r :=
          Finset.sum_le_sum fun k _ => hfR k
      _ = m * R * r := by simp [mul_assoc]
  have htail : ‖((Q ^ m) *ᵥ w) x‖ ≤
      q ^ m * ((1 - q)⁻¹ * (Real.sqrt (Fintype.card (Site l)) * r)) := by
    have h1 : ‖((Q ^ m) *ᵥ w) x‖ ≤ shift_l2 (fun a => (Q ^ m) x a) * shift_l2 w := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (le_of_eq ?_) (shift_cs (fun a => (Q ^ m) x a) w)
      exact Finset.sum_congr rfl fun a _ => norm_mul _ _
    have h2 : shift_l2 w ≤ (1 - q)⁻¹ * (Real.sqrt (Fintype.card (Site l)) * r) :=
      (shift_l2_solve hq1 hQ hq hw).trans
        (mul_le_mul_of_nonneg_left (shift_l2_of_le hr hf) (inv_nonneg.2 (by linarith)))
    exact h1.trans (mul_le_mul hrowm h2 (shift_l2_nonneg _) (pow_nonneg hq m))
  have hdecomp := congrFun (shift_iter hw m) x
  rw [hdecomp, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add hsum htail)

/-- The splitting power: with `q₁ = max q (1/2)` and `L = log (1/q₁)`, the integer
`m = ⌈log l / L⌉` has `m ≤ log l / L + 1` and `q^m · l ≤ 1`. -/
private lemma shift_split_power {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.log l / Real.log (1 / max q (1 / 2)) + 1 ∧ q ^ m * (l : ℝ) ≤ 1 := by
  have hq₁ : 1 / 2 ≤ max q (1 / 2) := le_max_right _ _
  have hq₁1 : max q (1 / 2) < 1 := max_lt hq1 (by norm_num)
  have hq₁0 : 0 < max q (1 / 2) := by linarith
  have hL : 0 < Real.log (1 / max q (1 / 2)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hq₁0]
    linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl1
  refine ⟨⌈Real.log l / Real.log (1 / max q (1 / 2))⌉₊, ?_, ?_⟩
  · exact (Nat.ceil_lt_add_one (div_nonneg hlog hL.le)).le
  · set m := ⌈Real.log l / Real.log (1 / max q (1 / 2))⌉₊ with hm
    have hm1 : Real.log l ≤ m * Real.log (1 / max q (1 / 2)) := by
      have := Nat.le_ceil (Real.log l / Real.log (1 / max q (1 / 2)))
      rwa [div_le_iff₀ hL] at this
    have h1 : max q (1 / 2) ^ m = Real.exp (-(m * Real.log (1 / max q (1 / 2)))) := by
      have : Real.log (1 / max q (1 / 2)) = -Real.log (max q (1 / 2)) := by
        rw [one_div, Real.log_inv]
      rw [this, mul_neg, neg_neg, Real.exp_natCast_mul, Real.exp_log hq₁0]
    calc q ^ m * (l : ℝ) ≤ max q (1 / 2) ^ m * (l : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq (le_max_left _ _) m) (by positivity)
      _ = Real.exp (-(m * Real.log (1 / max q (1 / 2))) + Real.log l) := by
          rw [h1, Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
      _ = 1 := Real.exp_zero

/-- The sup-norm bound `‖w‖_∞ ≤ t^{10} ‖f‖_∞` for solutions of `w − Q w = f`, from the gap, the
row sums of the powers and the volume bound. -/
private lemma shift_lam_bound {Q : Matrix (Site l) (Site l) ℂ} {q t r : ℝ} (hq : 0 ≤ q)
    (hq1 : q < 1) (ht : 1 ≤ t) (hQ : OpNormLe Q q) (hQs : ∀ x a, Q x a = Q a x)
    (hR : ∀ k x, ∑ a, ‖(Q ^ k) x a‖ ≤ t ^ 2)
    (hvol : 1 + Real.log ((l : ℝ) ^ 2) ≤ t ^ 5) (hn1 : 3 ≤ t ^ 8)
    (hn2 : 3 ≤ 2 * Real.log (1 / max q (1 / 2)) * t ^ 3)
    (hn3 : 3 ≤ (1 - max q (1 / 2)) * t ^ 10) (hr : 0 ≤ r) {f w : Site l → ℂ}
    (hf : ∀ a, ‖f a‖ ≤ r) (hw : w - Q *ᵥ w = f) (x : Site l) : ‖w x‖ ≤ t ^ 10 * r := by
  obtain ⟨m, hm1, hm2⟩ := shift_split_power (l := l) hq hq1
  have hcard : Real.sqrt (Fintype.card (Site l)) = l := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg _)
  have h := shift_sup_bound hq hq1 hQ hQs hR hr hf hw m x
  rw [hcard] at h
  have hq₁ : 1 / 2 ≤ max q (1 / 2) := le_max_right _ _
  have hq₁1 : max q (1 / 2) < 1 := max_lt hq1 (by norm_num)
  have hq₁0 : 0 < max q (1 / 2) := by linarith
  set q₁ := max q (1 / 2) with hq₁def
  set L := Real.log (1 / q₁) with hLdef
  have hL : 0 < L := by
    apply Real.log_pos
    rw [lt_div_iff₀ hq₁0]
    linarith
  have ht0 : 0 < t := by linarith
  have hlogl : Real.log l ≤ t ^ 5 / 2 := by
    have : Real.log ((l : ℝ) ^ 2) = 2 * Real.log l := by
      rw [Real.log_pow]
      norm_num
    linarith
  have hmle : (m : ℝ) ≤ t ^ 5 / (2 * L) + 1 := by
    have : Real.log l / L ≤ t ^ 5 / (2 * L) := by
      rw [div_le_div_iff₀ hL (by positivity)]
      nlinarith
    linarith
  have hq1' : (1 - q)⁻¹ ≤ (1 - q₁)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith [le_max_left q (1 / 2)])
  have hterm2 : q ^ m * ((1 - q)⁻¹ * ((l : ℝ) * r)) ≤ (1 - q₁)⁻¹ * r := by
    calc q ^ m * ((1 - q)⁻¹ * ((l : ℝ) * r)) = (q ^ m * l) * ((1 - q)⁻¹ * r) := by ring
      _ ≤ 1 * ((1 - q₁)⁻¹ * r) := by
          refine mul_le_mul hm2 ?_ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right hq1' hr
      _ = _ := one_mul _
  have hterm1 : (m : ℝ) * t ^ 2 * r ≤ (t ^ 7 / (2 * L) + t ^ 2) * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr
    calc (m : ℝ) * t ^ 2 ≤ (t ^ 5 / (2 * L) + 1) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hmle (by positivity)
      _ = t ^ 7 / (2 * L) + t ^ 2 := by ring
  have hA : t ^ 7 / (2 * L) ≤ t ^ 10 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn2 (pow_nonneg ht0.le 7)]
  have hB : t ^ 2 ≤ t ^ 10 / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hn1 (pow_nonneg ht0.le 2)]
  have hC : (1 - q₁)⁻¹ ≤ t ^ 10 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc ‖w x‖ ≤ (m : ℝ) * t ^ 2 * r + q ^ m * ((1 - q)⁻¹ * ((l : ℝ) * r)) := h
    _ ≤ (t ^ 7 / (2 * L) + t ^ 2) * r + (1 - q₁)⁻¹ * r := add_le_add hterm1 hterm2
    _ ≤ (t ^ 10 / 3 + t ^ 10 / 3) * r + (t ^ 10 / 3) * r := by
        gcongr
    _ = t ^ 10 * r := by ring

/-- The resolvent identity `A⁻¹ − B⁻¹ = A⁻¹ (B − A) B⁻¹`. -/
private lemma shift_inv_sub {A B : Matrix (Site l) (Site l) ℂ} (hA : IsUnit A.det)
    (hB : IsUnit B.det) : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.mul_one,
    nonsing_inv_mul _ hA, Matrix.one_mul]

/-- A bound `‖A⁻¹‖ ≤ g` gives the Euclidean lower bound `g⁻¹ ‖w‖ ≤ ‖A w‖`. -/
private lemma shift_lower_of_inv {A : Matrix (Site l) (Site l) ℂ} {g : ℝ} (hg : 0 < g)
    (hA : IsUnit A.det) (hAg : OpNormLe A⁻¹ g) (w : Site l → ℂ) :
    g⁻¹ * shift_l2 w ≤ shift_l2 (A *ᵥ w) := by
  have h := (shift_opNormLe_iff hg.le).1 hAg (A *ᵥ w)
  rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec] at h
  rw [inv_mul_eq_div, div_le_iff₀ hg]
  linarith

/-- A perturbation `D` of norm `d ≤ 1/(2g)` of a matrix `A` with `‖A⁻¹‖ ≤ g` keeps it invertible,
with `‖(A + D)⁻¹‖ ≤ 2g` and `‖(A + D)⁻¹ − A⁻¹‖ ≤ 2g²d`. -/
private lemma shift_perturb {A D : Matrix (Site l) (Site l) ℂ} {g d : ℝ} (hg : 0 < g)
    (hd : 0 ≤ d) (hA : IsUnit A.det) (hAg : OpNormLe A⁻¹ g) (hD : OpNormLe D d)
    (hgd : 2 * g * d ≤ 1) :
    IsUnit (A + D).det ∧ OpNormLe (A + D)⁻¹ (2 * g) ∧
      OpNormLe ((A + D)⁻¹ - A⁻¹) (2 * g * d * g) := by
  have hlow : ∀ w, (2 * g)⁻¹ * shift_l2 w ≤ shift_l2 ((A + D) *ᵥ w) := by
    intro w
    have h1 := shift_lower_of_inv hg hA hAg w
    have h2 := (shift_opNormLe_iff hd).1 hD w
    have h3 : shift_l2 (A *ᵥ w) ≤ shift_l2 ((A + D) *ᵥ w) + shift_l2 (D *ᵥ w) := by
      have : A *ᵥ w = (A + D) *ᵥ w - D *ᵥ w := by rw [add_mulVec]; abel
      conv_lhs => rw [this]
      exact shift_l2_sub _ _
    have h4 : d ≤ (2 * g)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    have h5 : g⁻¹ = 2 * (2 * g)⁻¹ := by field_simp
    rw [h5] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (shift_l2_nonneg w)]
  obtain ⟨hdet, hinv⟩ := shift_inv_of_lower (by positivity : 0 < (2 * g)⁻¹) hlow
  rw [inv_inv] at hinv
  refine ⟨hdet, hinv, ?_⟩
  have hid : (A + D)⁻¹ - A⁻¹ = -((A + D)⁻¹ * D * A⁻¹) := by
    have := shift_inv_sub hdet hA
    rw [this, sub_add_cancel_left]
    simp
  rw [hid]
  refine shift_opNormLe_neg ?_
  exact shift_opNormLe_mul (by positivity) hg.le (shift_opNormLe_mul (by positivity) hd hinv hD) hAg

/-- Banach's fixed-point theorem on a closed ball for a map that contracts by `1/2` and moves the
centre by at most `ρ/2`: a fixed point exists, lies within twice the displacement of the centre,
and is the only fixed point in the ball. -/
private lemma shift_banach {N : (Site l → ℂ) → (Site l → ℂ)} {c : Site l → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hlip : ∀ v ∈ Metric.closedBall c ρ, ∀ w ∈ Metric.closedBall c ρ,
      dist (N v) (N w) ≤ 1 / 2 * dist v w)
    (hdisp : dist (N c) c ≤ ρ / 2) :
    ∃ y ∈ Metric.closedBall c ρ, N y = y ∧ dist y c ≤ 2 * dist (N c) c ∧
      ∀ v ∈ Metric.closedBall c ρ, N v = v → v = y := by
  set s := Metric.closedBall c ρ with hs
  have hc : c ∈ s := Metric.mem_closedBall_self hρ
  have hmaps : Set.MapsTo N s s := by
    intro v hv
    have hv' : dist v c ≤ ρ := hv
    change dist (N v) c ≤ ρ
    calc dist (N v) c ≤ dist (N v) (N c) + dist (N c) c := dist_triangle _ _ _
      _ ≤ 1 / 2 * dist v c + ρ / 2 := add_le_add (hlip v hv c hc) hdisp
      _ ≤ ρ := by linarith
  have : CompleteSpace s := (Metric.isClosed_closedBall.isComplete).completeSpace_coe
  let T : s → s := hmaps.restrict N s s
  have hT : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      norm_num
    · have := hlip a a.property b b.property
      rw [Subtype.dist_eq]
      change dist (N a) (N b) ≤ ((1 / 2 : NNReal) : ℝ) * dist (a : Site l → ℂ) b
      simpa using this
  obtain ⟨y, hy, -, -⟩ := hT.exists_fixedPoint ⟨c, hc⟩ (edist_ne_top _ _)
  refine ⟨y, y.property, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hy
  · have h1 := hT.dist_le_of_fixedPoint ⟨c, hc⟩ hy
    have h2 : dist (⟨c, hc⟩ : s) y = dist c (y : Site l → ℂ) := rfl
    have h3 : dist (⟨c, hc⟩ : s) (T ⟨c, hc⟩) = dist c (N c) := rfl
    rw [h2, h3] at h1
    have h4 : (1 - ((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [h4] at h1
    rw [dist_comm (y : Site l → ℂ) c, dist_comm c (N c)] at *
    linarith
  · intro v hv hNv
    have hfix : Function.IsFixedPt T ⟨v, hv⟩ := by
      exact Subtype.ext hNv
    have := hT.fixedPoint_unique' hfix hy
    exact congrArg Subtype.val this

omit [NeZero l] in
/-- The pencils at two points differ by the diagonal `β(v − w)`. -/
private lemma shift_pencil_diff (K : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (v w : Site l → ℂ) :
    fieldPencil K E β w - fieldPencil K E β v = diagonal (fun x => (β : ℂ) * (v x - w x)) := by
  rw [root_pencil_eq, root_pencil_eq]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, diagonal_apply_eq]
    ring
  · simp [h]

/-- The diagonal of the resolvent difference: `G_v,xx − G_w,xx = ∑ₐ β G_v,xa G_w,xa (vₐ − wₐ)`
for a symmetric `K`. -/
private lemma shift_diag_diff {K : Matrix (Site l) (Site l) ℂ} (hK : Kᵀ = K) {E β : ℝ}
    {v w : Site l → ℂ} (hv : IsUnit (fieldPencil K E β v).det)
    (hw : IsUnit (fieldPencil K E β w).det) (x : Site l) :
    (fieldPencil K E β v)⁻¹ x x - (fieldPencil K E β w)⁻¹ x x =
      ∑ a, (β : ℂ) * (fieldPencil K E β v)⁻¹ x a * (fieldPencil K E β w)⁻¹ x a * (v a - w a) := by
  have h := congrFun (congrFun (shift_inv_sub hv hw) x) x
  rw [Matrix.sub_apply] at h
  rw [h, shift_pencil_diff, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [diagonal_apply_eq]
    rw [shift_inv_symm hK E β w a x]
    ring
  · intro b _ hb
    simp [diagonal_apply_ne _ hb]
  · simp

/-- For `t ≥ 2`, every power `t^n` with `n ≥ 5` is at least `30`. -/
private lemma shift_pow_ge {t : ℝ} (ht : 2 ≤ t) {n : ℕ} (hn : 5 ≤ n) : 30 ≤ t ^ n := by
  calc (30 : ℝ) ≤ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ t ^ n := pow_le_pow_left₀ (by norm_num) ht n

/-- The gap and Ward's identity give a sup-norm bound `t^{10}` for the inverse of `1 − Q`. -/
private lemma shift_lam_setup {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E β q t : ℝ}
    {ν : Site l → ℂ} (hq : 0 ≤ q) (hq1 : q < 1) (ht : 2 ≤ t) (hν : IsPositiveRoot H E β ν)
    (hβ0 : 0 < β) (hylo : ∀ x, t⁻¹ ≤ (ν x).im) (hyhi : ∀ x, (ν x).im ≤ t)
    (hgap : OpNormLe (analyticQ (fieldPencil H E β ν)⁻¹ β) q)
    (hvol : 1 + Real.log ((l : ℝ) ^ 2) ≤ t ^ 5)
    (hn2 : 3 ≤ 2 * Real.log (1 / max q (1 / 2)) * t ^ 3)
    (hn3 : 3 ≤ (1 - max q (1 / 2)) * t ^ 10) :
    IsUnit (1 - analyticQ (fieldPencil H E β ν)⁻¹ β).det ∧
      ∀ (f : Site l → ℂ) (r : ℝ), 0 ≤ r → (∀ a, ‖f a‖ ≤ r) →
        ∀ x, ‖((1 - analyticQ (fieldPencil H E β ν)⁻¹ β)⁻¹ *ᵥ f) x‖ ≤ t ^ 10 * r := by
  set G := (fieldPencil H E β ν)⁻¹ with hGdef
  set Q := analyticQ G β with hQdef
  have ht0 : 0 < t := by linarith
  have hGs : ∀ x a, G x a = G a x := fun x a =>
    shift_inv_symm (root_transpose_eq hH.1 hH.2) E β ν x a
  have hQs : ∀ x a, Q x a = Q a x := by
    intro x a
    simp only [hQdef, analyticQ, Matrix.of_apply, hGs x a]
  have hQw : ∀ x, ∑ a, ‖Q x a‖ * (ν a).im = (ν x).im := by
    intro x
    rw [← shift_ward hH hν x]
    exact Finset.sum_congr rfl fun a _ => by rw [shift_Q_norm hβ0.le]
  have hR : ∀ k x, ∑ a, ‖(Q ^ k) x a‖ ≤ t ^ 2 := by
    intro k x
    refine (shift_Q_pow_rowsum (inv_pos.2 ht0) hylo hQw k x).trans ?_
    rw [div_inv_eq_mul, sq]
    exact mul_le_mul_of_nonneg_right (hyhi x) ht0.le
  have hlow : ∀ w, (1 - q) * shift_l2 w ≤ shift_l2 ((1 - Q) *ᵥ w) := by
    intro w
    have h1 : shift_l2 w ≤ shift_l2 ((1 - Q) *ᵥ w) + shift_l2 (Q *ᵥ w) := by
      have : w = (1 - Q) *ᵥ w + Q *ᵥ w := by rw [sub_mulVec, one_mulVec]; abel
      conv_lhs => rw [this]
      exact shift_l2_add _ _
    have h2 := (shift_opNormLe_iff hq).1 hgap w
    nlinarith
  obtain ⟨hdet, hinv⟩ := shift_inv_of_lower (by linarith : 0 < 1 - q) hlow
  refine ⟨hdet, ?_⟩
  intro f r hr hf x
  have hw : (1 - Q)⁻¹ *ᵥ f - Q *ᵥ ((1 - Q)⁻¹ *ᵥ f) = f := by
    have : (1 - Q) *ᵥ ((1 - Q)⁻¹ *ᵥ f) = f := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rwa [sub_mulVec, one_mulVec] at this
  have hn1 : 3 ≤ t ^ 8 := (by norm_num : (3 : ℝ) ≤ 30).trans (shift_pow_ge ht (by norm_num))
  exact shift_lam_bound hq hq1 (by linarith) hgap hQs hR hvol hn1 hn2 hn3 hr hf hw x

/-- A perturbation `diag (U − β(v − ν))` of norm `d ≤ 1/(2g)` of the pencil at a positive root
`ν` with `‖G‖ ≤ g` keeps the pencil of `H + diag U` at `v` invertible, with `‖Ĝ‖ ≤ 2g` and
`‖Ĝ − G‖ ≤ 2g²d`. -/
private lemma shift_ball_G {H : Matrix (Site l) (Site l) ℂ} {E β g d : ℝ} {ν U v : Site l → ℂ}
    (hν : IsPositiveRoot H E β ν) (hg : 0 < g) (hd : 0 ≤ d)
    (hG : OpNormLe (fieldPencil H E β ν)⁻¹ g)
    (hW : ∀ x, ‖U x - (β : ℂ) * (v x - ν x)‖ ≤ d) (hgd : 2 * g * d ≤ 1) :
    IsUnit (fieldPencil (H + diagonal U) E β v).det ∧
      OpNormLe (fieldPencil (H + diagonal U) E β v)⁻¹ (2 * g) ∧
      OpNormLe ((fieldPencil (H + diagonal U) E β v)⁻¹ - (fieldPencil H E β ν)⁻¹)
        (2 * g * d * g) := by
  rw [shift_pencil_add H U E β ν v]
  exact shift_perturb hg hd hν.1 hG (shift_opNormLe_diagonal hW) hgd

private lemma shift_opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s s' : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') (hM : OpNormLe M s) : OpNormLe M s' := by
  intro x
  exact (hM x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hss 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Row sums of `A∘B − C∘C` from the operator norms of `A − C`, `B`, `C`, `B − C`
(all symmetric). -/
private lemma shift_had_diff {A B C : Matrix (Site l) (Site l) ℂ} {a b c d : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hA : OpNormLe (A - C) a) (hB : OpNormLe B b)
    (hC : OpNormLe C c) (hBC : OpNormLe (B - C) d) (hAs : ∀ x y, A x y = A y x)
    (hBs : ∀ x y, B x y = B y x) (hCs : ∀ x y, C x y = C y x) (x : Site l) :
    ∑ y, ‖A x y * B x y - C x y * C x y‖ ≤ a * b + c * d := by
  have h1 := shift_hadamard_row ha hb hA hB
    (fun x y => by simp only [Matrix.sub_apply, hAs x y, hCs x y]) hBs x
  have h2 := shift_hadamard_row hc hd hC hBC hCs
    (fun x y => by simp only [Matrix.sub_apply, hBs x y, hCs x y]) x
  calc ∑ y, ‖A x y * B x y - C x y * C x y‖
      ≤ ∑ y, (‖(A - C) x y‖ * ‖B x y‖ + ‖C x y‖ * ‖(B - C) x y‖) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have : A x y * B x y - C x y * C x y =
            (A x y - C x y) * B x y + C x y * (B x y - C x y) := by ring
        rw [this]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul]
        simp only [Matrix.sub_apply]
    _ = (∑ y, ‖(A - C) x y‖ * ‖B x y‖) + ∑ y, ‖C x y‖ * ‖(B - C) x y‖ :=
        Finset.sum_add_distrib
    _ ≤ a * b + c * d := add_le_add h1 h2

/-- The algebra of the Newton step. -/
private lemma shift_newton_alg {Q Λ Qvw : Matrix (Site l) (Site l) ℂ} (hΛ : Λ * (1 - Q) = 1)
    (z Rv Rw : Site l → ℂ) (h : Rv - Rw = z - Qvw *ᵥ z) :
    z - Λ *ᵥ (Rv - Rw) = Λ *ᵥ ((Qvw - Q) *ᵥ z) := by
  have h1 : z = Λ *ᵥ z - Λ *ᵥ (Q *ᵥ z) := by
    have := congrArg (fun M => M *ᵥ z) hΛ
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub] at this
    exact this.symm
  have key : ∀ z a b c : Site l → ℂ, z = a - c → z - (a - b) = b - c := by
    intro z a b c h
    rw [h]
    abel
  rw [h, mulVec_sub, sub_mulVec, mulVec_sub]
  exact key _ _ _ _ h1

omit [NeZero l] in
/-- `t^a (t⁻¹)^(a+k) = (t⁻¹)^k`. -/
private lemma shift_ts {t : ℝ} (ht : 0 < t) (a k : ℕ) :
    t ^ a * (t⁻¹) ^ (a + k) = (t⁻¹) ^ k := by
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]

omit [NeZero l] in
/-- `c s^(m+k) ≤ s^m` for `c ≤ 30`, `0 ≤ s ≤ 1/2` and `k ≥ 5`. -/
private lemma shift_small_pow {s c : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hc : c ≤ 30) (m k : ℕ)
    (hk : 5 ≤ k) : c * s ^ (m + k) ≤ s ^ m := by
  have h1 : s ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ hs0 hs k
  have h2 : ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h3 : 0 ≤ s ^ m := pow_nonneg hs0 m
  have h4 : 0 ≤ s ^ k := pow_nonneg hs0 k
  rw [pow_add]
  nlinarith [mul_nonneg h3 h4, mul_nonneg h3 (sub_nonneg.2 (h1.trans h2))]

omit [NeZero l] in
/-- `c s^k ≤ 1` for `c ≤ 30`, `0 ≤ s ≤ 1/2` and `k ≥ 5`. -/
private lemma shift_small_one {s c : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hc : c ≤ 30) (k : ℕ)
    (hk : 5 ≤ k) : c * s ^ k ≤ 1 := by
  simpa using shift_small_pow hs0 hs hc 0 k hk

omit [NeZero l] in
/-- `t^a s^b = s^(b−a)` for `t s = 1` and `a ≤ b`. -/
private lemma shift_ts' {t : ℝ} (ht : 0 < t) {a b : ℕ} (h : a ≤ b) :
    t ^ a * (t⁻¹) ^ b = (t⁻¹) ^ (b - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shift_ts ht, Nat.add_sub_cancel_left]

/-- The perturbation theorem in the variable `t = b^{-1/10}`: all constants are explicit powers of
`t`. -/
private lemma shift_core {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E β q t u : ℝ}
    {ν U : Site l → ℂ} (hq : 0 ≤ q) (hq1 : q < 1) (ht : 2 ≤ t) (hν : IsPositiveRoot H E β ν)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hylo : ∀ x, t⁻¹ ≤ (ν x).im) (hyhi : ∀ x, (ν x).im ≤ t)
    (hG : OpNormLe (fieldPencil H E β ν)⁻¹ (t ^ 20))
    (hgap : OpNormLe (analyticQ (fieldPencil H E β ν)⁻¹ β) q)
    (hvol : 1 + Real.log ((l : ℝ) ^ 2) ≤ t ^ 5)
    (hn2 : 3 ≤ 2 * Real.log (1 / max q (1 / 2)) * t ^ 3)
    (hn3 : 3 ≤ (1 - max q (1 / 2)) * t ^ 10) (hU : ∀ x, ‖U x‖ ≤ u) (hu : u ≤ (t⁻¹) ^ 1000) :
    ∃ ν' : Site l → ℂ, IsPositiveRoot (H + diagonal U) E β ν' ∧
      (∀ x, ‖ν' x - ν x‖ ≤ 4 * t ^ 50 * u) ∧
      OpNormLe ((fieldPencil (H + diagonal U) E β ν')⁻¹ - (fieldPencil H E β ν)⁻¹)
        (10 * t ^ 90 * u) ∧
      OpNormLe (analyticQ (fieldPencil (H + diagonal U) E β ν')⁻¹ β) (q + (t⁻¹) ^ 800) ∧
      ∀ v : Site l → ℂ, IsUnit (fieldPencil (H + diagonal U) E β v).det →
        (∀ x, v x = (fieldPencil (H + diagonal U) E β v)⁻¹ x x) →
        (∀ x, ‖v x - ν x‖ ≤ (t⁻¹) ^ 300) → v = ν' := by
  obtain ⟨hdetQ, hΛ⟩ := shift_lam_setup hH hq hq1 ht hν hβ0 hylo hyhi hgap hvol hn2 hn3
  have ht0 : 0 < t := by linarith
  set s := t⁻¹ with hsdef
  have hs0 : 0 < s := inv_pos.2 ht0
  have hs2 : s ≤ 1 / 2 := by
    rw [hsdef, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht
  have hts : ∀ a b : ℕ, a ≤ b → t ^ a * s ^ b = s ^ (b - a) := fun a b h => shift_ts' ht0 h
  set G := (fieldPencil H E β ν)⁻¹ with hGdef
  set Q := analyticQ G β with hQdef
  set Λ := (1 - Q)⁻¹ with hΛdef
  have hΛ1 : Λ * (1 - Q) = 1 := nonsing_inv_mul _ hdetQ
  have hΛ2 : (1 - Q) * Λ = 1 := mul_nonsing_inv _ hdetQ
  have hGs : ∀ x a, G x a = G a x := fun x a =>
    shift_inv_symm (root_transpose_eq hH.1 hH.2) E β ν x a
  have hKs : (H + diagonal U)ᵀ = H + diagonal U := shift_transpose_add hH U
  have hu0 : 0 ≤ u := (norm_nonneg _).trans (hU 0)
  have hg0 : (0 : ℝ) < t ^ 20 := by positivity
  have hus : u ≤ s ^ 300 :=
    hu.trans (pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num))
  -- the ball
  have hball : ∀ v : Site l → ℂ, (∀ x, ‖v x - ν x‖ ≤ s ^ 300) →
      IsUnit (fieldPencil (H + diagonal U) E β v).det ∧
      OpNormLe (fieldPencil (H + diagonal U) E β v)⁻¹ (2 * t ^ 20) ∧
      OpNormLe ((fieldPencil (H + diagonal U) E β v)⁻¹ - G) (4 * t ^ 40 * s ^ 300) := by
    intro v hv
    have h1 : 2 * t ^ 20 * (2 * s ^ 300) ≤ 1 := by
      have h3 := shift_small_one hs0.le hs2 (c := 4) (by norm_num) 280 (by norm_num)
      have h2 := hts 20 300 (by norm_num)
      norm_num at h2
      calc 2 * t ^ 20 * (2 * s ^ 300) = 4 * (t ^ 20 * s ^ 300) := by ring
        _ ≤ 1 := by rw [h2]; exact h3
    have hW : ∀ x, ‖U x - (β : ℂ) * (v x - ν x)‖ ≤ 2 * s ^ 300 := by
      intro x
      calc ‖U x - (β : ℂ) * (v x - ν x)‖ ≤ ‖U x‖ + ‖(β : ℂ) * (v x - ν x)‖ := norm_sub_le _ _
        _ ≤ s ^ 300 + s ^ 300 := by
            refine add_le_add ((hU x).trans hus) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0]
            calc β * ‖v x - ν x‖ ≤ 1 * s ^ 300 :=
                  mul_le_mul hβ1 (hv x) (norm_nonneg _) zero_le_one
              _ = s ^ 300 := one_mul _
        _ = 2 * s ^ 300 := by ring
    have h := shift_ball_G hν hg0 (by positivity) hG hW h1
    refine ⟨h.1, h.2.1, ?_⟩
    have e : 2 * t ^ 20 * (2 * s ^ 300) * t ^ 20 = 4 * t ^ 40 * s ^ 300 := by ring
    rw [e] at h
    exact h.2.2
  have hball' : ∀ v : Site l → ℂ, v ∈ Metric.closedBall ν (s ^ 300) →
      IsUnit (fieldPencil (H + diagonal U) E β v).det ∧
      OpNormLe (fieldPencil (H + diagonal U) E β v)⁻¹ (2 * t ^ 20) ∧
      OpNormLe ((fieldPencil (H + diagonal U) E β v)⁻¹ - G) (4 * t ^ 40 * s ^ 300) := by
    intro v hv
    refine hball v fun x => ?_
    have h1 := dist_le_pi_dist v ν x
    rw [Complex.dist_eq] at h1
    exact h1.trans (Metric.mem_closedBall.1 hv)
  set Nm : (Site l → ℂ) → (Site l → ℂ) := fun v =>
    v - Λ *ᵥ (fun x => v x - (fieldPencil (H + diagonal U) E β v)⁻¹ x x) with hNm
  have hlip : ∀ v ∈ Metric.closedBall ν (s ^ 300), ∀ w ∈ Metric.closedBall ν (s ^ 300),
      dist (Nm v) (Nm w) ≤ 1 / 2 * dist v w := by
    intro v hv w hw
    obtain ⟨hvU, hvG, hvD⟩ := hball' v hv
    obtain ⟨hwU, hwG, hwD⟩ := hball' w hw
    set Gv := (fieldPencil (H + diagonal U) E β v)⁻¹ with hGv
    set Gw := (fieldPencil (H + diagonal U) E β w)⁻¹ with hGw
    set Qvw : Matrix (Site l) (Site l) ℂ := Matrix.of fun x a => (β : ℂ) * Gv x a * Gw x a
      with hQvw
    have hdiag : (fun x => v x - Gv x x) - (fun x => w x - Gw x x) =
        (v - w) - Qvw *ᵥ (v - w) := by
      funext x
      have h := shift_diag_diff hKs hvU hwU x
      simp only [Pi.sub_apply, mulVec, dotProduct, hQvw, Matrix.of_apply]
      rw [show v x - Gv x x - (w x - Gw x x) = (v x - w x) - (Gv x x - Gw x x) by ring, h]
    have hid : Nm v - Nm w = Λ *ᵥ ((Qvw - Q) *ᵥ (v - w)) := by
      have h := shift_newton_alg hΛ1 (v - w) _ _ hdiag
      rw [← h]
      simp only [hNm, mulVec_sub]
      abel
    have hrow : ∀ x, ∑ a, ‖(Qvw - Q) x a‖ ≤ 12 * t ^ 60 * s ^ 300 := by
      intro x
      have hAs : ∀ x y, Gv x y = Gv y x := fun x y => shift_inv_symm hKs E β v x y
      have hBs : ∀ x y, Gw x y = Gw y x := fun x y => shift_inv_symm hKs E β w x y
      have hd := shift_had_diff (A := Gv) (B := Gw) (C := G) (a := 4 * t ^ 40 * s ^ 300)
        (b := 2 * t ^ 20) (c := t ^ 20) (d := 4 * t ^ 40 * s ^ 300) (by positivity)
        (by positivity) (by positivity) (by positivity) hvD hwG hG hwD hAs hBs hGs x
      have e : ∀ a, ‖(Qvw - Q) x a‖ = β * ‖Gv x a * Gw x a - G x a * G x a‖ := by
        intro a
        simp only [hQvw, hQdef, Matrix.sub_apply, Matrix.of_apply, analyticQ]
        rw [show (β : ℂ) * Gv x a * Gw x a - (β : ℂ) * G x a ^ 2 =
          (β : ℂ) * (Gv x a * Gw x a - G x a * G x a) by ring, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hβ0]
      simp only [e]
      rw [← Finset.mul_sum]
      calc β * ∑ a, ‖Gv x a * Gw x a - G x a * G x a‖
          ≤ 1 * (4 * t ^ 40 * s ^ 300 * (2 * t ^ 20) + t ^ 20 * (4 * t ^ 40 * s ^ 300)) :=
            mul_le_mul hβ1 hd (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = 12 * t ^ 60 * s ^ 300 := by ring
    have hf : ∀ y, ‖((Qvw - Q) *ᵥ (v - w)) y‖ ≤ 12 * t ^ 60 * s ^ 300 * dist v w := by
      intro y
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a, ‖(Qvw - Q) y a * (v - w) a‖ ≤ ∑ a, ‖(Qvw - Q) y a‖ * dist v w := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have := dist_le_pi_dist v w a
            rwa [Complex.dist_eq] at this
        _ = (∑ a, ‖(Qvw - Q) y a‖) * dist v w := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hrow y) dist_nonneg
    have hb := hΛ _ _ (by positivity) hf
    have hk : t ^ 10 * (12 * t ^ 60 * s ^ 300) ≤ 1 / 2 := by
      have h3 := shift_small_one hs0.le hs2 (c := 24) (by norm_num) 230 (by norm_num)
      have h2 := hts 70 300 (by norm_num)
      norm_num at h2
      calc t ^ 10 * (12 * t ^ 60 * s ^ 300) = 12 * (t ^ 70 * s ^ 300) := by ring
        _ ≤ 1 / 2 := by rw [h2]; linarith
    rw [dist_pi_le_iff (by positivity)]
    intro x
    rw [Complex.dist_eq, ← Pi.sub_apply, hid]
    calc ‖(Λ *ᵥ ((Qvw - Q) *ᵥ (v - w))) x‖ ≤ t ^ 10 * (12 * t ^ 60 * s ^ 300 * dist v w) := hb x
      _ = (t ^ 10 * (12 * t ^ 60 * s ^ 300)) * dist v w := by ring
      _ ≤ 1 / 2 * dist v w := mul_le_mul_of_nonneg_right hk dist_nonneg
  have htp : ∀ m n : ℕ, m ≤ n → t ^ m ≤ t ^ n := fun m n h =>
    pow_le_pow_right₀ (by linarith) h
  -- the displacement of the centre
  have hu1 : 2 * t ^ 20 * u ≤ 1 := by
    have h3 := shift_small_one hs0.le hs2 (c := 2) (by norm_num) 280 (by norm_num)
    have h2 := hts 20 300 (by norm_num)
    norm_num at h2
    calc 2 * t ^ 20 * u ≤ 2 * t ^ 20 * s ^ 300 :=
          mul_le_mul_of_nonneg_left hus (by positivity)
      _ = 2 * (t ^ 20 * s ^ 300) := by ring
      _ ≤ 1 := by rw [h2]; exact h3
  have hdisp0 : dist (Nm ν) ν ≤ 2 * t ^ 50 * u := by
    have hbU := shift_ball_G (U := U) (v := ν) hν hg0 hu0 hG
      (fun x => by simpa using hU x) hu1
    set Gv := (fieldPencil (H + diagonal U) E β ν)⁻¹ with hGv
    have hR : ∀ x, ‖ν x - Gv x x‖ ≤ 2 * t ^ 40 * u := by
      intro x
      have h1 : ν x - Gv x x = -((Gv - G) x x) := by
        rw [Matrix.sub_apply, hν.2.1 x]
        ring
      rw [h1, norm_neg]
      have h2 := shift_col_l2 (by positivity) hbU.2.2 x
      have h3 := shift_l2_le (fun a => (Gv - G) a x) x
      calc ‖(Gv - G) x x‖ ≤ shift_l2 (fun a => (Gv - G) a x) := h3
        _ ≤ 2 * t ^ 20 * u * t ^ 20 := h2
        _ = 2 * t ^ 40 * u := by ring
    have hb := hΛ _ _ (by positivity) hR
    rw [dist_pi_le_iff (by positivity)]
    intro x
    rw [Complex.dist_eq]
    have : Nm ν x - ν x = -(Λ *ᵥ fun x => ν x - Gv x x) x := by
      simp only [hNm, Pi.sub_apply]
      ring
    rw [this, norm_neg]
    calc ‖(Λ *ᵥ fun x => ν x - Gv x x) x‖ ≤ t ^ 10 * (2 * t ^ 40 * u) := hb x
      _ = 2 * t ^ 50 * u := by ring
  have hdisp : dist (Nm ν) ν ≤ s ^ 300 / 2 := by
    refine hdisp0.trans ?_
    have h3 := shift_small_pow hs0.le hs2 (c := 4) (by norm_num) 300 650 (by norm_num)
    have h2 := hts 50 1000 (by norm_num)
    norm_num at h2
    have h4 : 2 * t ^ 50 * u ≤ 2 * t ^ 50 * s ^ 1000 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have h5 : 2 * t ^ 50 * s ^ 1000 = 2 * s ^ 950 := by
      rw [mul_assoc, h2]
    norm_num at h3
    linarith
  obtain ⟨ν', hν'mem, hfix, hdist, huniq⟩ :=
    shift_banach (pow_nonneg hs0.le 300) hlip hdisp
  have hfixiff : ∀ v : Site l → ℂ,
      Nm v = v ↔ ∀ x, v x = (fieldPencil (H + diagonal U) E β v)⁻¹ x x := by
    intro v
    constructor
    · intro h x
      have h1 : Λ *ᵥ (fun x => v x - (fieldPencil (H + diagonal U) E β v)⁻¹ x x) = 0 :=
        sub_eq_self.mp h
      have h2 : (fun x => v x - (fieldPencil (H + diagonal U) E β v)⁻¹ x x) = 0 := by
        have := congrArg (fun w => (1 - Q) *ᵥ w) h1
        simpa only [mulVec_mulVec, hΛ2, one_mulVec, mulVec_zero] using this
      exact sub_eq_zero.mp (congrFun h2 x)
    · intro h
      have h2 : (fun x => v x - (fieldPencil (H + diagonal U) E β v)⁻¹ x x) = 0 :=
        funext fun x => sub_eq_zero.mpr (h x)
      simp only [hNm]
      rw [h2, mulVec_zero, sub_zero]
  have hν'fix := (hfixiff ν').1 hfix
  have hν'ball : ∀ x, ‖ν' x - ν x‖ ≤ 4 * t ^ 50 * u := by
    intro x
    have h1 := dist_le_pi_dist ν' ν x
    rw [Complex.dist_eq] at h1
    refine h1.trans (hdist.trans ?_)
    linarith [hdisp0]
  obtain ⟨hv1, hv2, hv3⟩ := hball' ν' hν'mem
  have hsmall : 4 * t ^ 50 * u ≤ s ^ 300 := by
    have h3 := shift_small_pow hs0.le hs2 (c := 4) (by norm_num) 300 650 (by norm_num)
    have h2 := hts 50 1000 (by norm_num)
    norm_num at h2
    have h4 : 4 * t ^ 50 * u ≤ 4 * t ^ 50 * s ^ 1000 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have h5 : 4 * t ^ 50 * s ^ 1000 = 4 * s ^ 950 := by
      rw [mul_assoc, h2]
    norm_num at h3
    linarith
  have hpos : ∀ x, 0 < (ν' x).im := by
    intro x
    have h1 : s ^ 300 < s := pow_lt_self_of_lt_one₀ hs0 (by linarith) (by norm_num)
    have h2 : (ν x).im - (ν' x).im ≤ ‖ν' x - ν x‖ := by
      have := Complex.abs_im_le_norm (ν' x - ν x)
      rw [Complex.sub_im] at this
      have h3 := neg_abs_le ((ν' x).im - (ν x).im)
      linarith
    have := hylo x
    have := hν'ball x
    linarith
  -- the difference of the resolvents at `ν'`
  have hW' : ∀ x, ‖U x - (β : ℂ) * (ν' x - ν x)‖ ≤ (1 + 4 * t ^ 50) * u := by
    intro x
    calc ‖U x - (β : ℂ) * (ν' x - ν x)‖ ≤ ‖U x‖ + ‖(β : ℂ) * (ν' x - ν x)‖ := norm_sub_le _ _
      _ ≤ u + 4 * t ^ 50 * u := by
          refine add_le_add (hU x) ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0]
          calc β * ‖ν' x - ν x‖ ≤ 1 * (4 * t ^ 50 * u) :=
                mul_le_mul hβ1 (hν'ball x) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (1 + 4 * t ^ 50) * u := by ring
  have h2gd : 2 * t ^ 20 * ((1 + 4 * t ^ 50) * u) ≤ 1 := by
    have h3 := shift_small_one hs0.le hs2 (c := 10) (by norm_num) 930 (by norm_num)
    have h2 := hts 70 1000 (by norm_num)
    norm_num at h2
    have h4 : 2 * t ^ 20 * ((1 + 4 * t ^ 50) * u) ≤ 10 * t ^ 70 * u := by
      have e : 2 * t ^ 20 * ((1 + 4 * t ^ 50) * u) = 2 * t ^ 20 * u + 8 * t ^ 70 * u := by
        ring
      rw [e]
      nlinarith [mul_nonneg (sub_nonneg.2 (htp 20 70 (by norm_num))) hu0]
    have h5 : 10 * t ^ 70 * u ≤ 10 * t ^ 70 * s ^ 1000 :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    have h6 : 10 * t ^ 70 * s ^ 1000 = 10 * s ^ 930 := by rw [mul_assoc, h2]
    linarith
  have hbG := shift_ball_G (U := U) (v := ν') hν hg0 (by positivity) hG hW' h2gd
  have hGdiff : OpNormLe ((fieldPencil (H + diagonal U) E β ν')⁻¹ - G) (10 * t ^ 90 * u) := by
    refine shift_opNormLe_mono (by positivity) ?_ hbG.2.2
    have e : 2 * t ^ 20 * ((1 + 4 * t ^ 50) * u) * t ^ 20 =
        2 * t ^ 40 * u + 8 * t ^ 90 * u := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 (htp 40 90 (by norm_num))) hu0]
  have hQdiff : OpNormLe (analyticQ (fieldPencil (H + diagonal U) E β ν')⁻¹ β) (q + s ^ 800) := by
    set Gv := (fieldPencil (H + diagonal U) E β ν')⁻¹ with hGv
    have hAs : ∀ x y, Gv x y = Gv y x := fun x y => shift_inv_symm hKs E β ν' x y
    have hd1 : OpNormLe (Gv + G) (2 * t ^ 20 + t ^ 20) :=
      shift_opNormLe_add (by positivity) (by positivity) hv2 hG
    have hrow : ∀ x, ∑ a, ‖(analyticQ Gv β - Q) x a‖ ≤ s ^ 800 := by
      intro x
      have hh := shift_hadamard_row (A := Gv - G) (B := Gv + G) (by positivity) (by positivity)
        hGdiff hd1 (fun x y => by simp only [Matrix.sub_apply, hAs x y, hGs x y])
        (fun x y => by simp only [Matrix.add_apply, hAs x y, hGs x y]) x
      have e : ∀ a, ‖(analyticQ Gv β - Q) x a‖ = β * (‖(Gv - G) x a‖ * ‖(Gv + G) x a‖) := by
        intro a
        simp only [hQdef, Matrix.sub_apply, Matrix.add_apply, analyticQ, Matrix.of_apply]
        rw [show (β : ℂ) * Gv x a ^ 2 - (β : ℂ) * G x a ^ 2 =
          (β : ℂ) * ((Gv x a - G x a) * (Gv x a + G x a)) by ring, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0]
      simp only [e]
      rw [← Finset.mul_sum]
      have h3 := shift_small_pow hs0.le hs2 (c := 30) le_rfl 800 90 (by norm_num)
      have h2 := hts 110 1000 (by norm_num)
      norm_num at h2
      calc β * ∑ a, ‖(Gv - G) x a‖ * ‖(Gv + G) x a‖
          ≤ 1 * (10 * t ^ 90 * u * (2 * t ^ 20 + t ^ 20)) :=
            mul_le_mul hβ1 hh (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
        _ = 30 * t ^ 110 * u := by ring
        _ ≤ 30 * t ^ 110 * s ^ 1000 := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = 30 * s ^ 890 := by rw [mul_assoc, h2]
        _ ≤ s ^ 800 := by norm_num at h3 ⊢; exact h3
    have hsymm : ∀ x y, (analyticQ Gv β - Q) x y = (analyticQ Gv β - Q) y x := by
      intro x y
      simp only [hQdef, Matrix.sub_apply, analyticQ, Matrix.of_apply, hAs x y, hGs x y]
    have hOp := shift_schur (pow_nonneg hs0.le 800) hsymm hrow
    have := shift_opNormLe_add hq (pow_nonneg hs0.le 800) hgap hOp
    rwa [show Q + (analyticQ Gv β - Q) = analyticQ Gv β by abel] at this
  refine ⟨ν', ⟨hv1, hν'fix, hpos⟩, hν'ball, hGdiff, hQdiff, ?_⟩
  intro v hvU hvfix hvb
  refine huniq v ?_ ((hfixiff v).2 hvfix)
  rw [Metric.mem_closedBall, dist_pi_le_iff (pow_nonneg hs0.le 300)]
  intro x
  rw [Complex.dist_eq]
  exact hvb x

omit [NeZero l] in
/-- Powers of `b` in terms of `t = b^{−1/10}`. -/
private lemma shift_t_facts {b : ℝ} (hb : 0 < b) :
    (b ^ (-(1 / 10 : ℝ))) ^ 10 = b⁻¹ ∧ b ^ (-(1 / 2 : ℝ)) = (b ^ (-(1 / 10 : ℝ))) ^ 5 ∧
      b ^ (-(5 : ℝ)) = (b ^ (-(1 / 10 : ℝ))) ^ 50 ∧
      b ^ (-(9 : ℝ)) = (b ^ (-(1 / 10 : ℝ))) ^ 90 ∧
      b ^ (100 : ℕ) = ((b ^ (-(1 / 10 : ℝ)))⁻¹) ^ 1000 ∧
      b ^ (80 : ℕ) = ((b ^ (-(1 / 10 : ℝ)))⁻¹) ^ 800 ∧
      b ^ (30 : ℕ) = ((b ^ (-(1 / 10 : ℝ)))⁻¹) ^ 300 := by
  have key : ∀ n : ℕ, b ^ (-(n / 10 : ℝ)) = (b ^ (-(1 / 10 : ℝ))) ^ n := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    ring
  have h10 : (b ^ (-(1 / 10 : ℝ))) ^ 10 = b⁻¹ := by
    rw [← key 10, show -((10 : ℕ) / 10 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hb' : b = ((b ^ (-(1 / 10 : ℝ)))⁻¹) ^ 10 := by
    rw [inv_pow, h10, inv_inv]
  refine ⟨h10, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← key 5]
    norm_num
  · rw [← key 50]
    norm_num
  · rw [← key 90]
    norm_num
  · conv_lhs => rw [hb']
    rw [← pow_mul]
  · conv_lhs => rw [hb']
    rw [← pow_mul]
  · conv_lhs => rw [hb']
    rw [← pow_mul]

end Root

end Toolkit

/-- (40.4) in scaled units: a diagonal perturbation `U` with `‖U‖ ≤ u ≤ b^{100}` of a gapped
positive root moves the root by `≤ 4b^{−5}u`, the resolvent by `≤ 10b^{−9}u`, the gap by
`≤ b^{80}`, and the new root is the only fixed point in the `b^{30}`-ball. -/
theorem ct_shift (q cκ : ℝ) (hq : 0 ≤ q ∧ q < 1) (hc : 0 < cκ ∧ cκ ≤ 1) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ < 1 ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (l : ℕ) [NeZero l], 1 + Real.log ((l : ℝ) ^ 2) ≤ b ^ (-(1 / 2 : ℝ)) →
    ∀ β : ℝ, cκ ^ 2 * b ≤ β → β ≤ 1 →
    ∀ (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (ν : Site l → ℂ), RealSym H →
      IsPositiveRoot H E β ν → OpNormLe (analyticQ (fieldPencil H E β ν)⁻¹ β) q →
      (∀ x, ‖ν x‖ + 1 / (ν x).im ≤ b ^ (-(1 / 10 : ℝ))) →
    ∀ (U : Site l → ℂ) (u : ℝ), (∀ x, ‖U x‖ ≤ u) → u ≤ b ^ (100 : ℕ) →
    ∃ ν' : Site l → ℂ, IsPositiveRoot (H + diagonal U) E β ν' ∧
      (∀ x, ‖ν' x - ν x‖ ≤ 4 * b ^ (-(5 : ℝ)) * u) ∧
      OpNormLe ((fieldPencil (H + diagonal U) E β ν')⁻¹ - (fieldPencil H E β ν)⁻¹)
        (10 * b ^ (-(9 : ℝ)) * u) ∧
      OpNormLe (analyticQ (fieldPencil (H + diagonal U) E β ν')⁻¹ β) (q + b ^ (80 : ℕ)) ∧
      ∀ v : Site l → ℂ, IsUnit (fieldPencil (H + diagonal U) E β v).det →
        (∀ x, v x = (fieldPencil (H + diagonal U) E β v)⁻¹ x x) →
        (∀ x, ‖v x - ν x‖ ≤ b ^ (30 : ℕ)) → v = ν' := by
  have hq₁0 : 1 / 2 ≤ max q (1 / 2) := le_max_right _ _
  have hq₁1 : max q (1 / 2) < 1 := max_lt hq.2 (by norm_num)
  have hL0 : 0 < Real.log (1 / max q (1 / 2)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hc0 : 0 < cκ ^ 2 := by have := hc.1; positivity
  set T : ℝ := max 2 (max (3 / (2 * Real.log (1 / max q (1 / 2))))
    (max (3 / (1 - max q (1 / 2))) (cκ ^ 2)⁻¹)) with hT
  have hT2 : 2 ≤ T := le_max_left _ _
  have hT3 : 3 / (2 * Real.log (1 / max q (1 / 2))) ≤ T :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hT4 : 3 / (1 - max q (1 / 2)) ≤ T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT5 : (cκ ^ 2)⁻¹ ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT0 : 0 < T := by linarith
  refine ⟨(T ^ 10)⁻¹, by positivity, ?_, ?_⟩
  · exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
  intro b hb hbT l _ hvol β hβlow hβ1 H E ν hH hν hgap hfield U u hU hu
  obtain ⟨h10, h5, h50, h90, h100, h80, h30⟩ := shift_t_facts hb
  set t := b ^ (-(1 / 10 : ℝ)) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hb _
  have htb : t ^ 10 * b = 1 := by rw [h10, inv_mul_cancel₀ hb.ne']
  have htT : T ≤ t := by
    have h1 : T ^ 10 ≤ t ^ 10 := by
      rw [h10]
      exact (le_inv_comm₀ (by positivity) hb).2 hbT
    exact (pow_le_pow_iff_left₀ hT0.le ht0.le (by norm_num)).1 h1
  have ht2 : 2 ≤ t := hT2.trans htT
  have ht1 : 1 ≤ t := by linarith
  have hn2 : 3 ≤ 2 * Real.log (1 / max q (1 / 2)) * t ^ 3 := by
    have h1 : 3 / (2 * Real.log (1 / max q (1 / 2))) ≤ t := hT3.trans htT
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : t ≤ t ^ 3 := le_self_pow₀ ht1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 hL0.le]
  have hn3 : 3 ≤ (1 - max q (1 / 2)) * t ^ 10 := by
    have h1 : 3 / (1 - max q (1 / 2)) ≤ t := hT4.trans htT
    rw [div_le_iff₀ (by linarith)] at h1
    have h2 : t ≤ t ^ 10 := le_self_pow₀ ht1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - max q (1 / 2))]
  have hc4 : 1 ≤ cκ ^ 2 * t ^ 9 := by
    have h1 : (cκ ^ 2)⁻¹ ≤ t := hT5.trans htT
    rw [inv_le_comm₀ hc0 ht0, inv_eq_one_div, div_le_iff₀ (by positivity)] at h1
    have h2 : t ≤ t ^ 9 := le_self_pow₀ ht1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβlow
  have hylo0 : ∀ x, 0 < (ν x).im := hν.2.2
  have hylo : ∀ x, t⁻¹ ≤ (ν x).im := by
    intro x
    have h1 : 1 / (ν x).im ≤ t := by
      have := hfield x
      linarith [norm_nonneg (ν x)]
    rw [inv_le_comm₀ ht0 (hylo0 x), ← one_div]
    exact h1
  have hyhi : ∀ x, (ν x).im ≤ t := by
    intro x
    have h1 := hfield x
    have h2 : (ν x).im ≤ ‖ν x‖ := Complex.im_le_norm _
    have h3 : 0 < 1 / (ν x).im := by have := hylo0 x; positivity
    linarith
  have hG : OpNormLe (fieldPencil H E β ν)⁻¹ (t ^ 20) := by
    have hlow := shift_pencil_lower hH.1 (E := E) hβ0 hylo
    obtain ⟨-, hGinv⟩ := shift_inv_of_lower (by positivity : 0 < β * t⁻¹) hlow
    refine shift_opNormLe_mono (by positivity) ?_ hGinv
    rw [mul_inv, inv_inv, inv_mul_le_iff₀ hβ0]
    have h1 : cκ ^ 2 * b * t ^ 20 ≤ β * t ^ 20 :=
      mul_le_mul_of_nonneg_right hβlow (by positivity)
    have h2 : cκ ^ 2 * b * t ^ 20 = cκ ^ 2 * t ^ 10 := by
      calc cκ ^ 2 * b * t ^ 20 = cκ ^ 2 * t ^ 10 * (t ^ 10 * b) := by ring
        _ = cκ ^ 2 * t ^ 10 := by rw [htb, mul_one]
    have h3 : t ≤ cκ ^ 2 * t ^ 10 := by
      have : cκ ^ 2 * t ^ 10 = t * (cκ ^ 2 * t ^ 9) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hc4 ht0.le]
    linarith
  have hu' : u ≤ (t⁻¹) ^ 1000 := by rw [← h100]; exact hu
  obtain ⟨ν', h1, h2, h3, h4, h5'⟩ := shift_core hH hq.1 hq.2 ht2 hν hβ0 hβ1 hylo hyhi hG hgap
    (by rw [← h5]; exact hvol) hn2 hn3 hU hu'
  refine ⟨ν', h1, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [h50]
    exact h2 x
  · rw [h90]
    exact h3
  · rw [h80]
    exact h4
  · intro v hv1 hv2 hv3
    exact h5' v hv1 hv2 (fun x => (hv3 x).trans_eq (by rw [h30]))

end Anderson2D.Native
