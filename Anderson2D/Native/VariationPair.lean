module

public import Anderson2D.Native.RegResponse
public import Anderson2D.Native.Drift
public import Anderson2D.Native.Initial
public import Anderson2D.Native.TwoCopy
public import Anderson2D.Native.Budget
public import Anderson2D.Native.Contact
public import Anderson2D.Native.Interval1
public import Anderson2D.Native.Interval2Reg
public import Anderson2D.Native.History
public import Anderson2D.Native.Shift
public import Anderson2D.Native.Rows
public import Anderson2D.Native.RootAnalytic
public import Anderson2D.Flow.SourceGen
public import Anderson2D.Flow.GridStep
public import Anderson2D.Grid.Trunc
public import Anderson2D.Host.Spatial
public import Anderson2D.Native.Variation

/-!
# The second variations and the variation bound of the regularized state

(40.14) [ct:variation]: where the regularized tests hold, the drift of the energy `𝓔_f` of a
function that is `1`-Lipschitz for the torus distance is at most `C_* V (1 + J)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Spatial

noncomputable section

namespace Anderson2D.Native

variable {L : ℕ} [NeZero L]

/-! ### Hilbert–Schmidt bounds -/

section HS

variable {ι : Type*} [Fintype ι]

/-- Cauchy–Schwarz for real families on a finite type. -/
private lemma vp_cs {κ : Type*} [Fintype κ] (a b : κ → ℝ) :
    ∑ p, a p * b p ≤ Real.sqrt (∑ p, a p ^ 2) * Real.sqrt (∑ p, b p ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Cauchy–Schwarz for double sums. -/
private lemma vp_cs2 (A B : ι → ι → ℂ) :
    ‖∑ i, ∑ j, A i j * B i j‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) *
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have h := vp_cs (fun p : ι × ι => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  simpa only [norm_mul] using h

/-- `‖a − b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private lemma vp_sq_sub (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
private lemma vp_sq_add (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := vp_sq_sub a (-b)
  rwa [sub_neg_eq_add, norm_neg] at h

variable (S : Matrix ι ι ℂ)

/-- Right multiplication by a symmetric contraction. -/
private lemma vp_hs_mulR (hsym : ∀ i j, S i j = S j i)
    (hcon : ∀ u : ι → ℂ, ∑ i, ‖(S *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) (A : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(A * S) i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hcon (fun l => A i l))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [hsym l j, mul_comm]

/-- Left multiplication by a contraction. -/
private lemma vp_hs_mulL
    (hcon : ∀ u : ι → ℂ, ∑ i, ‖(S *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) (A : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(S * A) i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2)]
  refine Finset.sum_le_sum fun j _ => le_trans (le_of_eq ?_) (hcon (fun l => A l j))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  rfl

/-- The adjoint of a symmetric contraction is a symmetric contraction. -/
private lemma vp_conT (hsym : ∀ i j, S i j = S j i)
    (hcon : ∀ u : ι → ℂ, ∑ i, ‖(S *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) :
    (∀ i j, Sᴴ i j = Sᴴ j i) ∧ ∀ u : ι → ℂ, ∑ i, ‖(Sᴴ *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := by
  refine ⟨fun i j => by simp only [conjTranspose_apply, hsym i j], fun u => ?_⟩
  refine le_trans (le_of_eq ?_) ((hcon (fun l => starRingEnd ℂ (u l))).trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Sᴴ *ᵥ u) i = starRingEnd ℂ ((S *ᵥ fun l => starRingEnd ℂ (u l)) i) := by
      simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul,
        Complex.conj_conj, RCLike.star_def]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l i]
    rw [e, Complex.norm_conj]
  · exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_conj]

/-- Hilbert–Schmidt norm of `A diag(v)`. -/
private lemma vp_hs_diagR [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i, ∑ j, ‖(A * diagonal v) i j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 * ∑ i, ‖A i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, norm_mul, mul_pow, mul_comm]

/-- Hilbert–Schmidt norm of `diag(v) A`. -/
private lemma vp_hs_diagL [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i, ∑ j, ‖(diagonal v * A) i j‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 * ∑ j, ‖A i j‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, norm_mul, mul_pow]

/-- Hilbert–Schmidt norm of a sum. -/
private lemma vp_hs_add (A B : Matrix ι ι ℂ) :
    ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 ≤ 2 * (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => vp_sq_add _ _

/-- `⟪A, BC⟫ = ∑ B (A Cᴴ)‾`. -/
private lemma vp_form1 (A B C : Matrix ι ι ℂ) :
    ∑ i, ∑ j, starRingEnd ℂ (A i j) * (B * C) i j =
      ∑ i, ∑ l, B i l * starRingEnd ℂ ((A * Cᴴ) i l) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
    Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

/-- `⟪A, BC⟫ = ∑ C (Bᴴ A)‾`. -/
private lemma vp_form2 (A B C : Matrix ι ι ℂ) :
    ∑ i, ∑ j, starRingEnd ℂ (A i j) * (B * C) i j =
      ∑ l, ∑ j, C l j * starRingEnd ℂ ((Bᴴ * A) l j) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul, RCLike.star_def,
    Complex.conj_conj, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ l, starRingEnd ℂ (A i j) * (B i l * C l j) =
      ∑ i, ∑ l, ∑ j, starRingEnd ℂ (A i j) * (B i l * C l j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, starRingEnd ℂ (A i j) * (B i l * C l j) := Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ i, starRingEnd ℂ (A i j) * (B i l * C l j) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by ring

end HS

/-! ### The commutator with `f` and the second variation along one direction -/

section Comm

variable (f : Site L → ℝ)

/-- The commutator `[f, X]` with the multiplication by `f` on both copies. -/
def variationPair_comm (X : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ :=
  diagonal (fun i => ((f (twoSite i) : ℝ) : ℂ)) * X -
    X * diagonal (fun i => ((f (twoSite i) : ℝ) : ℂ))

/-- `[f, X]_ij = (f_i − f_j)X_ij`. -/
private lemma vp_comm_apply (X : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (i j) :
    variationPair_comm f X i j = ((f (twoSite i) - f (twoSite j) : ℝ) : ℂ) * X i j := by
  simp only [variationPair_comm, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  push_cast
  ring

/-- `[f, AB] = [f, A]B + A[f, B]`. -/
private lemma vp_comm_mul (A B : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    variationPair_comm f (A * B) = variationPair_comm f A * B + A * variationPair_comm f B := by
  simp only [variationPair_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Diagonal matrices commute with `f`. -/
private lemma vp_comm_diag (v : Site L ⊕ Site L → ℂ) : variationPair_comm f (diagonal v) = 0 := by
  simp only [variationPair_comm, diagonal_mul_diagonal]
  rw [sub_eq_zero]
  congr 1
  funext i
  ring

/-- The local energy `N_x = ∑_i (f_i − f_x)²|𝒯_ix|²` of the column `x`. -/
def variationPair_N (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (x : Site L) : ℝ :=
  ∑ i, (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2

variable (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- The column `x` of `[f, 𝒯]` has squared norm `N_x`. -/
private lemma vp_colPhi (x : Site L) :
    ∑ i, ‖variationPair_comm f T i (Sum.inl x)‖ ^ 2 = variationPair_N f T x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vp_comm_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- The row `x` of `[f, 𝒯]` has squared norm `N_x` when `𝒯` is symmetric. -/
private lemma vp_rowPhi (hsym : ∀ i j, T i j = T j i) (x : Site L) :
    ∑ j, ‖variationPair_comm f T (Sum.inl x) j‖ ^ 2 = variationPair_N f T x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vp_comm_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsym]
  have e : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
  rw [e]
  ring

/-- `‖[f, 𝒯] diag(z̃)‖²_HS = ∑_x |z_x|² N_x`. -/
private lemma vp_hs_PhiD (z : Site L → ℂ) :
    ∑ i, ∑ j, ‖(variationPair_comm f T * diagonal (variation_act z)) i j‖ ^ 2 =
      ∑ x, ‖z x‖ ^ 2 * variationPair_N f T x := by
  rw [vp_hs_diagR, Fintype.sum_sum_type]
  simp only [variation_act, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero, add_zero,
    vp_colPhi]

/-- `‖diag(z̃)[f, 𝒯]‖²_HS = ∑_x |z_x|² N_x`. -/
private lemma vp_hs_DPhi (hsym : ∀ i j, T i j = T j i) (z : Site L → ℂ) :
    ∑ i, ∑ j, ‖(diagonal (variation_act z) * variationPair_comm f T) i j‖ ^ 2 =
      ∑ x, ‖z x‖ ^ 2 * variationPair_N f T x := by
  rw [vp_hs_diagL, Fintype.sum_sum_type]
  simp only [variation_act, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero, add_zero,
    vp_rowPhi f T hsym]

/-- The columns of `[f, 𝒯]𝒯ᴴ` at active sites: `∑_i |([f, 𝒯]𝒯ᴴ)_ia|² ≤ 4N_a`, by the optical
identity `𝒯*𝒯 = Im 𝒯` of (40.8) [ct:full]. -/
private lemma vp_colPhiT (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) (a : Site L) :
    ∑ i, ‖(variationPair_comm f T * Tᴴ) i (Sum.inl a)‖ ^ 2 ≤ 4 * variationPair_N f T a := by
  set v : Site L ⊕ Site L → ℂ := fun j => ((f (twoSite j) - f a : ℝ) : ℂ) *
    starRingEnd ℂ (T j (Sum.inl a)) with hv
  have e : ∀ i, (variationPair_comm f T * Tᴴ) i (Sum.inl a) =
      ((f (twoSite i) - f a : ℝ) : ℂ) * (((T i (Sum.inl a)).im : ℝ) : ℂ) - (T *ᵥ v) i := by
    intro i
    have h1 : ∑ j, T i j * starRingEnd ℂ (T j (Sum.inl a)) = (((T i (Sum.inl a)).im : ℝ) : ℂ) := by
      have := hopt i (Sum.inl a)
      have h2 : starRingEnd ℂ (∑ l, starRingEnd ℂ (T l i) * T l (Sum.inl a)) =
          (((T i (Sum.inl a)).im : ℝ) : ℂ) := by rw [this, Complex.conj_ofReal]
      rw [← h2]
      simp only [map_sum, map_mul, Complex.conj_conj]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l i]
    rw [Matrix.mul_apply, ← h1, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, hv, ← Finset.sum_sub_distrib, vp_comm_apply,
      conjTranspose_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym (Sum.inl a) j]
    have e2 : twoSite (Sum.inl a : Site L ⊕ Site L) = a := rfl
    push_cast
    ring
  have hv2 : ∑ j, ‖v j‖ ^ 2 = variationPair_N f T a := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_conj]
  calc ∑ i, ‖(variationPair_comm f T * Tᴴ) i (Sum.inl a)‖ ^ 2 ≤
      ∑ i, (2 * ‖((f (twoSite i) - f a : ℝ) : ℂ) * (((T i (Sum.inl a)).im : ℝ) : ℂ)‖ ^ 2 +
        2 * ‖(T *ᵥ v) i‖ ^ 2) := Finset.sum_le_sum fun i _ => by rw [e]; exact vp_sq_sub _ _
    _ ≤ 2 * variationPair_N f T a + 2 * variationPair_N f T a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        gcongr
        · refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_real,
            Real.norm_eq_abs]
          gcongr
          exact Complex.abs_im_le_norm _
        · rw [← hv2]
          exact hcon v
    _ = 4 * variationPair_N f T a := by ring

/-- The rows of `𝒯ᴴ[f, 𝒯]` at active sites: `∑_j |(𝒯ᴴ[f, 𝒯])_aj|² ≤ 4N_a`. -/
private lemma vp_rowTPhi (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2) (a : Site L) :
    ∑ j, ‖(Tᴴ * variationPair_comm f T) (Sum.inl a) j‖ ^ 2 ≤ 4 * variationPair_N f T a := by
  refine le_trans (le_of_eq ?_) (vp_colPhiT f T hsym hopt hcon a)
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (Tᴴ * variationPair_comm f T) (Sum.inl a) j =
      -(variationPair_comm f T * Tᴴ) j (Sum.inl a) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, vp_comm_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym j i, hsym (Sum.inl a) i]
    push_cast
    ring
  rw [e, norm_neg]

end Comm

/-! ### The second variation along one direction -/

section Half

variable (f : Site L → ℝ) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- The first variation at zero weights in commutator form: `D𝓔 = Re⟪[f, 𝒯], [f, X]⟫`. -/
private lemma vp_var1_comm (X : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    variation_var1 T X 0 f = (∑ i, ∑ j, starRingEnd ℂ (variationPair_comm f T i j) *
      variationPair_comm f X i j).re := by
  simp only [variation_var1, Pi.zero_apply, add_zero, zero_mul, zero_add, Complex.re_sum,
    vp_comm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  rw [show ((f (twoSite i) - f (twoSite j) : ℝ) : ℂ) * starRingEnd ℂ (T i j) *
      (((f (twoSite i) - f (twoSite j) : ℝ) : ℂ) * X i j) =
      (((f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (T i j) * X i j) by
    push_cast; ring]
  rw [Complex.re_ofReal_mul]
  ring

/-- The entry bound behind the quadratic part. -/
private lemma vp_entry2 (g nm nt ti tj r : ℝ) (_hm : 0 ≤ nm) (_ht : 0 ≤ nt) (hr : |r| ≤ nt * nm) :
    |g ^ 2 * (nm ^ 2 + ti * tj * nt ^ 2 + 2 * (ti + tj) * r)| ≤
      3 * (g ^ 2 * nm ^ 2) + 3 / 2 * (ti ^ 2 * (g ^ 2 * nt ^ 2)) +
        3 / 2 * (tj ^ 2 * (g ^ 2 * nt ^ 2)) := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
  have h1 : |nm ^ 2 + ti * tj * nt ^ 2 + 2 * (ti + tj) * r| ≤
      3 * nm ^ 2 + 3 / 2 * (ti ^ 2 * nt ^ 2) + 3 / 2 * (tj ^ 2 * nt ^ 2) := by
    have hr' := abs_le.1 hr
    have a1 : |ti * r| ≤ |ti| * (nt * nm) := by rw [abs_mul]; gcongr
    have a2 : |tj * r| ≤ |tj| * (nt * nm) := by rw [abs_mul]; gcongr
    have b1 : 2 * (|ti| * (nt * nm)) ≤ ti ^ 2 * nt ^ 2 + nm ^ 2 := by
      nlinarith [sq_nonneg (|ti| * nt - nm), sq_abs ti]
    have b2 : 2 * (|tj| * (nt * nm)) ≤ tj ^ 2 * nt ^ 2 + nm ^ 2 := by
      nlinarith [sq_nonneg (|tj| * nt - nm), sq_abs tj]
    have b3 : |ti * tj * nt ^ 2| ≤ 1 / 2 * (ti ^ 2 * nt ^ 2) + 1 / 2 * (tj ^ 2 * nt ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg nt), abs_mul]
      nlinarith [sq_nonneg (|ti| - |tj|), sq_abs ti, sq_abs tj, sq_nonneg nt]
    have c1 := abs_le.1 a1
    have c2 := abs_le.1 a2
    have c3 := abs_le.1 b3
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg nm]
  calc g ^ 2 * |nm ^ 2 + ti * tj * nt ^ 2 + 2 * (ti + tj) * r| ≤
      g ^ 2 * (3 * nm ^ 2 + 3 / 2 * (ti ^ 2 * nt ^ 2) + 3 / 2 * (tj ^ 2 * nt ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg g)
    _ = _ := by ring

/-- `[f, 𝒯D𝒯] = [f, 𝒯]D𝒯 + 𝒯D[f, 𝒯]` for diagonal `D`. -/
private lemma vp_comm_TDT (D : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (hD : variationPair_comm f D = 0) :
    variationPair_comm f (T * D * T) =
      variationPair_comm f T * D * T + T * D * variationPair_comm f T := by
  rw [vp_comm_mul, vp_comm_mul, hD, Matrix.mul_zero, add_zero]

/-- `[f, 𝒯D𝒯D𝒯]` by the derivation rule. -/
private lemma vp_comm_TDTDT (D : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (hD : variationPair_comm f D = 0) :
    variationPair_comm f (T * D * T * D * T) =
      (variationPair_comm f T * D) * (T * D * T) + (T * D) * (variationPair_comm f T * D * T) +
        (T * D * T) * (D * variationPair_comm f T) := by
  simp only [vp_comm_mul, hD, Matrix.mul_zero, add_zero]
  simp only [Matrix.add_mul, Matrix.mul_assoc]

/-- The Hilbert–Schmidt norm of `A diag(v)` with `v` supported on `𝒜`, `|v_a| = |z_a|`, when
the active columns of `A` are bounded by `4N`. -/
private lemma vp_hs_colD (A : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (z : Site L → ℂ)
    (v : Site L ⊕ Site L → ℂ) (hv : ∀ a, ‖v (Sum.inl a)‖ = ‖z a‖) (hv' : ∀ a, v (Sum.inr a) = 0)
    (hA : ∀ a, ∑ i, ‖A i (Sum.inl a)‖ ^ 2 ≤ 4 * variationPair_N f T a) :
    ∑ i, ∑ j, ‖(A * diagonal v) i j‖ ^ 2 ≤ 4 * ∑ x, ‖z x‖ ^ 2 * variationPair_N f T x := by
  rw [vp_hs_diagR, Fintype.sum_sum_type]
  simp only [hv, hv', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    have := mul_le_mul_of_nonneg_left (hA a) (sq_nonneg ‖z a‖)
    linarith

/-- The Hilbert–Schmidt norm of `diag(v) A` with `v` supported on `𝒜`, `|v_a| = |z_a|`, when
the active rows of `A` are bounded by `4N`. -/
private lemma vp_hs_rowD (A : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (z : Site L → ℂ)
    (v : Site L ⊕ Site L → ℂ) (hv : ∀ a, ‖v (Sum.inl a)‖ = ‖z a‖) (hv' : ∀ a, v (Sum.inr a) = 0)
    (hA : ∀ a, ∑ j, ‖A (Sum.inl a) j‖ ^ 2 ≤ 4 * variationPair_N f T a) :
    ∑ i, ∑ j, ‖(diagonal v * A) i j‖ ^ 2 ≤ 4 * ∑ x, ‖z x‖ ^ 2 * variationPair_N f T x := by
  rw [vp_hs_diagL, Fintype.sum_sum_type]
  simp only [hv, hv', norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    have := mul_le_mul_of_nonneg_left (hA a) (sq_nonneg ‖z a‖)
    linarith

/-- `|⟪A, BC⟫| ≤ ‖B‖_HS‖ACᴴ‖_HS`. -/
private lemma vp_pair1 (A B C : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    ‖∑ i, ∑ j, starRingEnd ℂ (A i j) * (B * C) i j‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖(A * Cᴴ) i j‖ ^ 2) := by
  rw [vp_form1]
  refine (vp_cs2 _ _).trans (le_of_eq ?_)
  simp only [Complex.norm_conj]

/-- `|⟪A, BC⟫| ≤ ‖C‖_HS‖BᴴA‖_HS`. -/
private lemma vp_pair2 (A B C : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) :
    ‖∑ i, ∑ j, starRingEnd ℂ (A i j) * (B * C) i j‖ ≤
      Real.sqrt (∑ i, ∑ j, ‖C i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖(Bᴴ * A) i j‖ ^ 2) := by
  rw [vp_form2]
  refine (vp_cs2 _ _).trans (le_of_eq ?_)
  simp only [Complex.norm_conj]

/-- `√S·√(4S) = 2S`. -/
private lemma vp_sqrt4 (S : ℝ) (hS : 0 ≤ S) : Real.sqrt S * Real.sqrt (4 * S) = 2 * S := by
  rw [← Real.sqrt_mul hS, show S * (4 * S) = (2 * S) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- (40.14) [ct:variation], the second variation along one direction: for a symmetric `𝒯` with
`𝒯*𝒯 = Im 𝒯` and `‖𝒯‖ ≤ 1` as in (40.8) [ct:full], `|½D²_z𝓔_f| ≤ 14∑_x |z_x|² N_x` with
`N_x = ∑_i (f_i − f_x)²|𝒯_ix|²`. -/
theorem variationPair_halfD2_le (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (z : Site L → ℂ) :
    |variation_halfD2 T z f| ≤ 14 * ∑ x, ‖z x‖ ^ 2 * variationPair_N f T x := by
  set S := ∑ x, ‖z x‖ ^ 2 * variationPair_N f T x with hS
  set Φ := variationPair_comm f T with hΦ
  set D : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ := diagonal (variation_act z) with hDdef
  have hD : variationPair_comm f D = 0 := vp_comm_diag f _
  have hN0 : ∀ x, 0 ≤ variationPair_N f T x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hN0 x)
  obtain ⟨hsymH, hconH⟩ := vp_conT T hsym hcon
  have hDH : Dᴴ = diagonal (fun i => starRingEnd ℂ (variation_act z i)) := by
    rw [hDdef, diagonal_conjTranspose]
    rfl
  have hvH : ∀ a, ‖starRingEnd ℂ (variation_act z (Sum.inl a))‖ = ‖z a‖ := fun a => by
    simp [variation_act]
  have hvH' : ∀ a, starRingEnd ℂ (variation_act z (Sum.inr a)) = 0 := fun a => by
    simp [variation_act]
  have hPhiD : ∑ i, ∑ j, ‖(Φ * D) i j‖ ^ 2 = S := vp_hs_PhiD f T z
  have hDPhi : ∑ i, ∑ j, ‖(D * Φ) i j‖ ^ 2 = S := vp_hs_DPhi f T hsym z
  -- the bound `‖[f, 𝒯]𝒯ᴴDᴴ‖²_HS ≤ 4S` and `‖Dᴴ𝒯ᴴ[f, 𝒯]‖²_HS ≤ 4S`
  have hcolH : ∑ i, ∑ j, ‖((Φ * Tᴴ) * Dᴴ) i j‖ ^ 2 ≤ 4 * S := by
    rw [hDH]
    exact vp_hs_colD f T _ z _ hvH hvH' (vp_colPhiT f T hsym hopt hcon)
  have hrowH : ∑ i, ∑ j, ‖(Dᴴ * (Tᴴ * Φ)) i j‖ ^ 2 ≤ 4 * S := by
    rw [hDH]
    exact vp_hs_rowD f T _ z _ hvH hvH' (vp_rowTPhi f T hsym hopt hcon)
  -- the quadratic part
  have hM : ∑ i, ∑ j, ‖variationPair_comm f (T * D * T) i j‖ ^ 2 ≤ 4 * S := by
    rw [vp_comm_TDT f T D hD]
    refine (vp_hs_add _ _).trans ?_
    have h1 : ∑ i, ∑ j, ‖(Φ * D * T) i j‖ ^ 2 ≤ S := hPhiD ▸ vp_hs_mulR T hsym hcon (Φ * D)
    have h2 : ∑ i, ∑ j, ‖(T * D * Φ) i j‖ ^ 2 ≤ S := by
      rw [Matrix.mul_assoc]
      exact hDPhi ▸ vp_hs_mulL T hcon (D * Φ)
    linarith
  have hθrow : ∑ i, ∑ j, variation_imAct z i ^ 2 * ‖Φ i j‖ ^ 2 ≤ S := by
    rw [Fintype.sum_sum_type]
    simp only [variation_imAct, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero,
      add_zero, ← Finset.mul_sum, hΦ, vp_rowPhi f T hsym]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hN0 x)
    rw [← sq_abs, ← sq_abs ‖z x‖]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_norm]; exact Complex.abs_im_le_norm _) 2
  have hθcol : ∑ i, ∑ j, variation_imAct z j ^ 2 * ‖Φ i j‖ ^ 2 ≤ S := by
    rw [Finset.sum_comm, Fintype.sum_sum_type]
    simp only [variation_imAct, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero,
      add_zero, ← Finset.mul_sum, hΦ, vp_colPhi]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hN0 x)
    rw [← sq_abs, ← sq_abs ‖z x‖]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_norm]; exact Complex.abs_im_le_norm _) 2
  have hvar2 : |variation_var2 T (T * D * T) (variation_imAct z) f| ≤ 15 / 2 * S := by
    simp only [variation_var2]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb : ∀ i j, |(f (twoSite i) - f (twoSite j)) ^ 2 * (‖(T * D * T) i j‖ ^ 2 +
        variation_imAct z i * variation_imAct z j * ‖T i j‖ ^ 2 +
        2 * (variation_imAct z i + variation_imAct z j) *
          (starRingEnd ℂ (T i j) * (T * D * T) i j).re)| ≤
        3 * ‖variationPair_comm f (T * D * T) i j‖ ^ 2 +
          3 / 2 * (variation_imAct z i ^ 2 * ‖Φ i j‖ ^ 2) +
          3 / 2 * (variation_imAct z j ^ 2 * ‖Φ i j‖ ^ 2) := by
      intro i j
      have e1 : ‖variationPair_comm f (T * D * T) i j‖ ^ 2 =
          (f (twoSite i) - f (twoSite j)) ^ 2 * ‖(T * D * T) i j‖ ^ 2 := by
        rw [vp_comm_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have e2 : ‖Φ i j‖ ^ 2 = (f (twoSite i) - f (twoSite j)) ^ 2 * ‖T i j‖ ^ 2 := by
        rw [hΦ, vp_comm_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e1, e2]
      refine vp_entry2 _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) ?_
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_conj]
    calc 1 / 2 * |∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (‖(T * D * T) i j‖ ^ 2 +
          variation_imAct z i * variation_imAct z j * ‖T i j‖ ^ 2 +
          2 * (variation_imAct z i + variation_imAct z j) *
            (starRingEnd ℂ (T i j) * (T * D * T) i j).re)| ≤
        1 / 2 * ∑ i, ∑ j, (3 * ‖variationPair_comm f (T * D * T) i j‖ ^ 2 +
          3 / 2 * (variation_imAct z i ^ 2 * ‖Φ i j‖ ^ 2) +
          3 / 2 * (variation_imAct z j ^ 2 * ‖Φ i j‖ ^ 2)) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hb i j)
      _ = 1 / 2 * (3 * (∑ i, ∑ j, ‖variationPair_comm f (T * D * T) i j‖ ^ 2) +
          3 / 2 * (∑ i, ∑ j, variation_imAct z i ^ 2 * ‖Φ i j‖ ^ 2) +
          3 / 2 * ∑ i, ∑ j, variation_imAct z j ^ 2 * ‖Φ i j‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 15 / 2 * S := by linarith
  -- the first-variation part
  have hvar1 : |variation_var1 T (T * D * T * D * T) 0 f| ≤ 6 * S := by
    rw [vp_var1_comm, vp_comm_TDTDT f T D hD]
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    have t1 : ‖∑ i, ∑ j, starRingEnd ℂ (Φ i j) * ((Φ * D) * (T * D * T)) i j‖ ≤ 2 * S := by
      refine (vp_pair1 _ _ _).trans ?_
      rw [hPhiD]
      have e : Φ * (T * D * T)ᴴ = ((Φ * Tᴴ) * Dᴴ) * Tᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [e, ← vp_sqrt4 S hS0]
      gcongr
      exact (vp_hs_mulR _ hsymH hconH _).trans hcolH
    have t2 : ‖∑ i, ∑ j, starRingEnd ℂ (Φ i j) * ((T * D) * (Φ * D * T)) i j‖ ≤ 2 * S := by
      refine (vp_pair2 _ _ _).trans ?_
      have e : (T * D)ᴴ * Φ = Dᴴ * (Tᴴ * Φ) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [e, ← vp_sqrt4 S hS0]
      gcongr
      · exact hPhiD ▸ vp_hs_mulR T hsym hcon (Φ * D)
    have t3 : ‖∑ i, ∑ j, starRingEnd ℂ (Φ i j) * ((T * D * T) * (D * Φ)) i j‖ ≤ 2 * S := by
      refine (vp_pair2 _ _ _).trans ?_
      rw [hDPhi]
      have e : (T * D * T)ᴴ * Φ = Tᴴ * (Dᴴ * (Tᴴ * Φ)) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [e, ← vp_sqrt4 S hS0]
      gcongr
      exact (vp_hs_mulL _ hconH _).trans hrowH
    calc _ ≤ ‖∑ i, ∑ j, starRingEnd ℂ (Φ i j) * ((Φ * D) * (T * D * T)) i j‖ +
          ‖∑ i, ∑ j, starRingEnd ℂ (Φ i j) * ((T * D) * (Φ * D * T)) i j‖ +
          ‖∑ i, ∑ j, starRingEnd ℂ (Φ i j) * ((T * D * T) * (D * Φ)) i j‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 6 * S := by linarith
  simp only [variation_halfD2]
  calc |variation_var2 T (T * D * T) (variation_imAct z) f +
        variation_var1 T (T * D * T * D * T) 0 f| ≤
      |variation_var2 T (T * D * T) (variation_imAct z) f| +
        |variation_var1 T (T * D * T * D * T) 0 f| := abs_add_le _ _
    _ ≤ 14 * S := by linarith

end Half

/-! ### The cross term of the second variations -/

section Cross

variable (f : Site L → ℝ) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- The cross term `½D²_{z+w} − ½D²_z − ½D²_w` for a real direction `z`. -/
private lemma vp_cross (z w : Site L → ℂ) (hz : ∀ x, (z x).im = 0) :
    variation_halfD2 T (z + w) f - variation_halfD2 T z f - variation_halfD2 T w f =
      (∑ i, ∑ j, (((f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ ((T * diagonal (variation_act z) * T) i j) *
            (T * diagonal (variation_act w) * T) i j +
          starRingEnd ℂ (T i j) *
            ((T * diagonal (variation_act z) * T * diagonal (variation_act w) * T) i j +
              (T * diagonal (variation_act w) * T * diagonal (variation_act z) * T) i j))).re +
      ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (variation_imAct w i + variation_imAct w j) *
        (starRingEnd ℂ (T i j) * (T * diagonal (variation_act z) * T) i j).re := by
  have hact : diagonal (variation_act (z + w)) =
      diagonal (variation_act z) + diagonal (variation_act w) := by
    rw [diagonal_add]
    congr 1
    funext i; rcases i with y | y <;> simp [variation_act]
  have him : variation_imAct (z + w) = variation_imAct w := by
    funext i; rcases i with y | y
    · simp [variation_imAct, hz y]
    · rfl
  have himz : variation_imAct z = 0 := by
    funext i; rcases i with y | y
    · simp [variation_imAct, hz y]
    · rfl
  have hX : ∀ Dz Dw : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ,
      T * (Dz + Dw) * T * (Dz + Dw) * T = T * Dz * T * Dz * T + T * Dw * T * Dw * T +
        (T * Dz * T * Dw * T + T * Dw * T * Dz * T) := fun Dz Dw => by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  have hM : ∀ Dz Dw : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ,
      T * (Dz + Dw) * T = T * Dz * T + T * Dw * T := fun Dz Dw => by
    simp only [Matrix.mul_add, Matrix.add_mul]
  simp only [variation_halfD2, hact, him, himz]
  rw [hX, hM]
  simp only [variation_var1, variation_var2,
    Matrix.add_apply, Pi.zero_apply, add_zero, zero_mul, zero_add, mul_zero]
  simp only [Complex.re_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  generalize (T * diagonal (variation_act z) * T) i j = a
  generalize (T * diagonal (variation_act w) * T) i j = b
  generalize T i j = t
  generalize (T * diagonal (variation_act z) * T * diagonal (variation_act w) * T) i j = p
  generalize (T * diagonal (variation_act w) * T * diagonal (variation_act z) * T) i j = q
  generalize (T * diagonal (variation_act z) * T * diagonal (variation_act z) * T) i j = r
  generalize (T * diagonal (variation_act w) * T * diagonal (variation_act w) * T) i j = r'
  generalize f (twoSite i) - f (twoSite j) = g
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The direction `c e_k`. -/
def variationPair_dir (k : Site L) (c : ℝ) : Site L → ℂ := fun a => if a = k then (c : ℂ) else 0

/-- Entries of `A diag(w̃) B`. -/
private lemma vp_ADB (A B : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ) (w : Site L → ℂ)
    (i j : Site L ⊕ Site L) :
    (A * diagonal (variation_act w) * B) i j = ∑ y, A i (Sum.inl y) * w y * B (Sum.inl y) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [mul_diagonal, variation_act]

/-- The kernel `A_kx = ∑_{ij}(f_i − f_j)²(conj(𝒯_ik𝒯_kj)𝒯_ix𝒯_xj + conj 𝒯_ij(𝒯_ik𝒯_kx𝒯_xj +
𝒯_ix𝒯_xk𝒯_kj))` of the cross term. -/
def variationPair_A (k x : Site L) : ℂ :=
  ∑ i, ∑ j, (((f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) *
    (starRingEnd ℂ (T i (Sum.inl k) * T (Sum.inl k) j) * (T i (Sum.inl x) * T (Sum.inl x) j) +
      starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) (Sum.inl x) * T (Sum.inl x) j +
        T i (Sum.inl x) * T (Sum.inl x) (Sum.inl k) * T (Sum.inl k) j))

/-- The cross term between `c e_k` and `w` in kernel form. -/
private lemma vp_cross_k (k : Site L) (c : ℝ) (w : Site L → ℂ) :
    variation_halfD2 T (variationPair_dir k c + w) f -
        variation_halfD2 T (variationPair_dir k c) f - variation_halfD2 T w f =
      c * ((∑ x, w x * variationPair_A f T k x).re +
        ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 *
          (variation_imAct w i + variation_imAct w j) *
            (starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) j)).re) := by
  rw [vp_cross f T _ w (fun x => by
    simp only [variationPair_dir]; split_ifs <;> simp)]
  have hdir : ∀ (a b : Site L → ℂ), ∑ y, a y * variationPair_dir k c y * b y = c * (a k * b k) :=
    fun a b => by
      simp only [variationPair_dir, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
  simp only [vp_ADB, hdir]
  set G : Site L ⊕ Site L → Site L ⊕ Site L → Site L → ℂ := fun i j x =>
    (c : ℂ) * w x * ((((f (twoSite i) - f (twoSite j)) ^ 2 : ℝ) : ℂ) *
      (starRingEnd ℂ (T i (Sum.inl k) * T (Sum.inl k) j) * (T i (Sum.inl x) * T (Sum.inl x) j) +
        starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) (Sum.inl x) * T (Sum.inl x) j +
          T i (Sum.inl x) * T (Sum.inl x) (Sum.inl k) * T (Sum.inl k) j))) with hG
  have h1 : (c : ℂ) * ∑ x, w x * variationPair_A f T k x = ∑ i, ∑ j, ∑ x, G i j x := by
    calc (c : ℂ) * ∑ x, w x * variationPair_A f T k x = ∑ x, ∑ i, ∑ j, G i j x := by
          simp only [variationPair_A, Finset.mul_sum, hG]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ i, ∑ x, ∑ j, G i j x := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ x, G i j x := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have e1 : ∀ i j, (starRingEnd ℂ (T i j) * (↑c * (T i (Sum.inl k) * T (Sum.inl k) j))).re =
      c * (starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) j)).re := fun i j => by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  rw [mul_add, ← Complex.re_ofReal_mul, h1]
  simp only [e1, Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hG, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end Cross

/-! ### The kernel of the cross term in vector form -/

section Kernel

variable (f : Site L → ℝ) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- `g^x_i = f_i − f_x`. -/
def variationPair_g (x : Site L) (i : Site L ⊕ Site L) : ℝ := f (twoSite i) - f x

/-- The vector `F_x²𝒯̄e_x`. -/
def variationPair_v1 (x : Site L) (i : Site L ⊕ Site L) : ℂ :=
  ((variationPair_g f x i ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (T i (Sum.inl x))

/-- The vector `F_x𝒯̄e_x`. -/
def variationPair_v2 (x : Site L) (i : Site L ⊕ Site L) : ℂ :=
  ((variationPair_g f x i : ℝ) : ℂ) * starRingEnd ℂ (T i (Sum.inl x))

/-- The vector `F_x²(Im 𝒯)e_x`. -/
def variationPair_v3 (x : Site L) (i : Site L ⊕ Site L) : ℂ :=
  ((variationPair_g f x i ^ 2 * (T i (Sum.inl x)).im : ℝ) : ℂ)

/-- The vector `conj(𝒯F_x²𝒯e_x)`. -/
def variationPair_v4 (x : Site L) (l : Site L ⊕ Site L) : ℂ :=
  starRingEnd ℂ ((T *ᵥ fun j => ((variationPair_g f x j ^ 2 : ℝ) : ℂ) * T j (Sum.inl x)) l)

/-- The vector `F_x𝒯̄F_x𝒯e_x` of the outer insertion. -/
def variationPair_v5 (x : Site L) (i : Site L ⊕ Site L) : ℂ :=
  ((variationPair_g f x i : ℝ) : ℂ) *
    ∑ j, starRingEnd ℂ (T i j) * (((variationPair_g f x j : ℝ) : ℂ) * T j (Sum.inl x))

/-- `∑_{ij}(g_i − g_j)²a_ia_j = 2(∑g²a)(∑a) − 2(∑ga)²`. -/
private lemma vp_sq_pair {ι : Type*} [Fintype ι] (g : ι → ℝ) (a : ι → ℂ) :
    ∑ i, ∑ j, (((g i - g j) ^ 2 : ℝ) : ℂ) * (a i * a j) =
      2 * ((∑ i, ((g i ^ 2 : ℝ) : ℂ) * a i) * ∑ j, a j) -
        2 * ((∑ i, ((g i : ℝ) : ℂ) * a i) * ∑ j, ((g j : ℝ) : ℂ) * a j) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have e : ∀ i j, (((g i - g j) ^ 2 : ℝ) : ℂ) * (a i * a j) =
      ((g i ^ 2 : ℝ) : ℂ) * a i * a j + ((g j ^ 2 : ℝ) : ℂ) * a j * a i -
        2 * (((g i : ℝ) : ℂ) * a i * (((g j : ℝ) : ℂ) * a j)) := fun i j => by push_cast; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => ((g j ^ 2 : ℝ) : ℂ) * a j * a i)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The kernel `A_kx` in vector form, for a symmetric `𝒯` with `𝒯*𝒯 = Im 𝒯`. -/
private lemma vp_A_eq (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ)) (k x : Site L) :
    variationPair_A f T k x =
      2 * (starRingEnd ℂ ((T *ᵥ variationPair_v1 f T x) (Sum.inl k)) *
          (((T (Sum.inl k) (Sum.inl x)).im : ℝ) : ℂ)) -
        2 * (starRingEnd ℂ ((T *ᵥ variationPair_v2 f T x) (Sum.inl k)) *
          starRingEnd ℂ ((T *ᵥ variationPair_v2 f T x) (Sum.inl k))) +
        2 * (T (Sum.inl k) (Sum.inl x) * ((T *ᵥ variationPair_v3 f T x) (Sum.inl k) +
          starRingEnd ℂ ((T *ᵥ variationPair_v4 f T x) (Sum.inl k)) -
            2 * (T *ᵥ variationPair_v5 f T x) (Sum.inl k))) := by
  set g := variationPair_g f x with hg
  have hφ : ∀ i j, f (twoSite i) - f (twoSite j) = g i - g j := fun i j => by
    simp only [hg, variationPair_g]; ring
  have hoptS : ∀ i j, ∑ l, starRingEnd ℂ (T i l) * T l j = ((T i j).im : ℂ) := fun i j => by
    rw [← hopt i j]
    exact Finset.sum_congr rfl fun l _ => by rw [hsym i l]
  -- the three parts
  set a : Site L ⊕ Site L → ℂ := fun i => starRingEnd ℂ (T i (Sum.inl k)) * T i (Sum.inl x)
    with ha
  set b : Site L ⊕ Site L → Site L ⊕ Site L → ℂ := fun i j =>
    starRingEnd ℂ (T i j) * T i (Sum.inl k) * T (Sum.inl x) j with hb
  have hsplit : variationPair_A f T k x =
      (∑ i, ∑ j, (((g i - g j) ^ 2 : ℝ) : ℂ) * (a i * a j)) +
        2 * (T (Sum.inl k) (Sum.inl x) * ∑ i, ∑ j, (((g i - g j) ^ 2 : ℝ) : ℂ) * b i j) := by
    have hS3 : ∑ i, ∑ j, (((g i - g j) ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (T i j) * (T i (Sum.inl x) * T (Sum.inl x) (Sum.inl k) * T (Sum.inl k) j)) =
        ∑ i, ∑ j, (((g i - g j) ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ (T i j) *
            (T i (Sum.inl k) * T (Sum.inl k) (Sum.inl x) * T (Sum.inl x) j)) := by
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_)
      rw [hsym j (Sum.inl x), hsym (Sum.inl k) i, hsym (Sum.inl x) (Sum.inl k), hsym j i]
      push_cast
      ring
    simp only [variationPair_A, hφ, mul_add, Finset.sum_add_distrib]
    rw [hS3]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [ha, map_mul]
      rw [hsym (Sum.inl k) j, hsym (Sum.inl x) j]
      ring
    · rw [← two_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb]
      ring
  rw [hsplit, vp_sq_pair]
  -- the sums of the first part
  have h1 : ∑ i, ((g i ^ 2 : ℝ) : ℂ) * a i =
      starRingEnd ℂ ((T *ᵥ variationPair_v1 f T x) (Sum.inl k)) := by
    simp only [Matrix.mulVec, dotProduct, variationPair_v1, map_sum, map_mul, Complex.conj_conj,
      Complex.conj_ofReal, ha, hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym (Sum.inl k) i]
    ring
  have h2 : ∑ j, a j = (((T (Sum.inl k) (Sum.inl x)).im : ℝ) : ℂ) := hopt _ _
  have h3 : ∑ i, ((g i : ℝ) : ℂ) * a i =
      starRingEnd ℂ ((T *ᵥ variationPair_v2 f T x) (Sum.inl k)) := by
    simp only [Matrix.mulVec, dotProduct, variationPair_v2, map_sum, map_mul, Complex.conj_conj,
      Complex.conj_ofReal, ha, hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym (Sum.inl k) i]
    ring
  -- the sums of the second part
  have e2 : ∀ i j, (((g i - g j) ^ 2 : ℝ) : ℂ) * b i j =
      ((g i ^ 2 : ℝ) : ℂ) * b i j + ((g j ^ 2 : ℝ) : ℂ) * b i j -
        2 * (((g i : ℝ) : ℂ) * (((g j : ℝ) : ℂ) * b i j)) := fun i j => by push_cast; ring
  have h4 : ∑ i, ∑ j, ((g i ^ 2 : ℝ) : ℂ) * b i j = (T *ᵥ variationPair_v3 f T x) (Sum.inl k) := by
    simp only [Matrix.mulVec, dotProduct, variationPair_v3, hb, hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hoptS i (Sum.inl x)
    have e : ∑ j, ((variationPair_g f x i ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (T i j) * T i (Sum.inl k) * T (Sum.inl x) j) =
        ((variationPair_g f x i ^ 2 : ℝ) : ℂ) * T i (Sum.inl k) *
          ∑ j, starRingEnd ℂ (T i j) * T j (Sum.inl x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym (Sum.inl x) j]
      ring
    rw [e, this, hsym (Sum.inl k) i]
    push_cast
    ring
  have h5 : ∑ i, ∑ j, ((g j ^ 2 : ℝ) : ℂ) * b i j =
      starRingEnd ℂ ((T *ᵥ variationPair_v4 f T x) (Sum.inl k)) := by
    have eL : ∑ i, ∑ j, ((g j ^ 2 : ℝ) : ℂ) * b i j =
        ∑ j, ((g j ^ 2 : ℝ) : ℂ) * T j (Sum.inl x) * (((T (Sum.inl k) j).im : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym (Sum.inl k) j, ← hopt j (Sum.inl k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hb]
      rw [hsym (Sum.inl x) j]
      ring
    have eR : starRingEnd ℂ ((T *ᵥ variationPair_v4 f T x) (Sum.inl k)) =
        ∑ j, ((g j ^ 2 : ℝ) : ℂ) * T j (Sum.inl x) * (((T (Sum.inl k) j).im : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, variationPair_v4, map_sum, map_mul, Complex.conj_conj,
        hg, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hoptS (Sum.inl k) j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [eL, eR]
  have h6 : ∑ i, ∑ j, ((g i : ℝ) : ℂ) * (((g j : ℝ) : ℂ) * b i j) =
      (T *ᵥ variationPair_v5 f T x) (Sum.inl k) := by
    simp only [Matrix.mulVec, dotProduct, variationPair_v5, hb, hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym (Sum.inl x) j, hsym (Sum.inl k) i]
    ring
  have hS2 : ∑ i, ∑ j, (((g i - g j) ^ 2 : ℝ) : ℂ) * b i j =
      (T *ᵥ variationPair_v3 f T x) (Sum.inl k) +
        starRingEnd ℂ ((T *ᵥ variationPair_v4 f T x) (Sum.inl k)) -
          2 * (T *ᵥ variationPair_v5 f T x) (Sum.inl k) := by
    rw [← h4, ← h5, ← h6, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => e2 i j
  rw [hS2, h1, h2, h3]

end Kernel

/-! ### The cross term bounded by the vector kernels -/

section CrossBound

variable (f : Site L → ℝ) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- The pointwise kernel of the cross term between `e_k` and the site `x`. -/
def variationPair_kern (k x : Site L) : ℝ :=
  4 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v1 f T x) (Sum.inl k)‖) +
    2 * ‖(T *ᵥ variationPair_v2 f T x) (Sum.inl k)‖ ^ 2 +
    2 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v3 f T x) (Sum.inl k)‖) +
    2 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v4 f T x) (Sum.inl k)‖) +
    4 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v5 f T x) (Sum.inl k)‖)

/-- The multiplier part of the cross term in site form. -/
private lemma vp_theta (hsym : ∀ i j, T i j = T j i) (k : Site L) (w : Site L → ℂ) :
    ∑ i, ∑ j, (f (twoSite i) - f (twoSite j)) ^ 2 * (variation_imAct w i + variation_imAct w j) *
        (starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) j)).re =
      2 * ∑ x, (w x).im *
        (T (Sum.inl k) (Sum.inl x) * (T *ᵥ variationPair_v1 f T x) (Sum.inl k)).re := by
  set R : Site L ⊕ Site L → Site L ⊕ Site L → ℝ := fun i j =>
    (f (twoSite i) - f (twoSite j)) ^ 2 *
      (starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) j)).re with hR
  have hRs : ∀ i j, R i j = R j i := fun i j => by
    simp only [hR]
    rw [hsym j i, hsym j (Sum.inl k), hsym (Sum.inl k) i]
    ring_nf
  have e : ∀ i j, (f (twoSite i) - f (twoSite j)) ^ 2 *
      (variation_imAct w i + variation_imAct w j) *
        (starRingEnd ℂ (T i j) * (T i (Sum.inl k) * T (Sum.inl k) j)).re =
      variation_imAct w i * R i j + variation_imAct w j * R j i := fun i j => by
    rw [← hRs i j]; simp only [hR]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => variation_imAct w j * R j i), ← two_mul]
  congr 1
  rw [Fintype.sum_sum_type]
  simp only [variation_imAct, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  simp only [hR, Matrix.mulVec, dotProduct, variationPair_v1, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : twoSite (Sum.inl x : Site L ⊕ Site L) = x := rfl
  rw [e2, hsym (Sum.inl x) (Sum.inl k)]
  have e3 : (f x - f (twoSite j)) ^ 2 = variationPair_g f x j ^ 2 := by
    simp only [variationPair_g]; ring
  rw [e3, ← Complex.re_ofReal_mul]
  congr 1
  rw [hsym (Sum.inl x) j]
  push_cast
  ring

/-- The cross term between `c e_k` and `w` is bounded by `∑_x |c w_x| kern_kx`. -/
theorem variationPair_cross_le (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (k : Site L) (c : ℝ) (w : Site L → ℂ) :
    |variation_halfD2 T (variationPair_dir k c + w) f -
        variation_halfD2 T (variationPair_dir k c) f - variation_halfD2 T w f| ≤
      ∑ x, ‖(c : ℂ) * w x‖ * variationPair_kern f T k x := by
  rw [vp_cross_k, vp_theta f T hsym]
  have hA : ∀ x, ‖variationPair_A f T k x‖ ≤
      2 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v1 f T x) (Sum.inl k)‖) +
        2 * ‖(T *ᵥ variationPair_v2 f T x) (Sum.inl k)‖ ^ 2 +
        2 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v3 f T x) (Sum.inl k)‖) +
        2 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v4 f T x) (Sum.inl k)‖) +
        4 * (‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ variationPair_v5 f T x) (Sum.inl k)‖) := by
    intro x
    rw [vp_A_eq f T hsym hopt]
    set t := T (Sum.inl k) (Sum.inl x)
    set a1 := (T *ᵥ variationPair_v1 f T x) (Sum.inl k)
    set a2 := (T *ᵥ variationPair_v2 f T x) (Sum.inl k)
    set a3 := (T *ᵥ variationPair_v3 f T x) (Sum.inl k)
    set a4 := (T *ᵥ variationPair_v4 f T x) (Sum.inl k)
    set a5 := (T *ᵥ variationPair_v5 f T x) (Sum.inl k)
    have him : ‖((t.im : ℝ) : ℂ)‖ ≤ ‖t‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_im_le_norm t
    have n1 : ‖2 * (starRingEnd ℂ a1 * ((t.im : ℝ) : ℂ))‖ ≤ 2 * (‖t‖ * ‖a1‖) := by
      rw [norm_mul, norm_mul, Complex.norm_conj, RCLike.norm_ofNat, mul_comm ‖t‖]
      gcongr
    have n2 : ‖2 * (starRingEnd ℂ a2 * starRingEnd ℂ a2)‖ = 2 * ‖a2‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, RCLike.norm_ofNat, sq]
    have n3 : ‖2 * (t * (a3 + starRingEnd ℂ a4 - 2 * a5))‖ ≤
        2 * (‖t‖ * ‖a3‖) + 2 * (‖t‖ * ‖a4‖) + 4 * (‖t‖ * ‖a5‖) := by
      rw [norm_mul, norm_mul, RCLike.norm_ofNat]
      have := norm_sub_le (a3 + starRingEnd ℂ a4) (2 * a5)
      have h2 := norm_add_le a3 (starRingEnd ℂ a4)
      rw [Complex.norm_conj] at h2
      rw [norm_mul, RCLike.norm_ofNat] at this
      have ht := norm_nonneg t
      nlinarith
    calc _ ≤ ‖2 * (starRingEnd ℂ a1 * ((t.im : ℝ) : ℂ)) -
            2 * (starRingEnd ℂ a2 * starRingEnd ℂ a2)‖ +
          ‖2 * (t * (a3 + starRingEnd ℂ a4 - 2 * a5))‖ := norm_add_le _ _
      _ ≤ _ := by
          have := norm_sub_le (2 * (starRingEnd ℂ a1 * ((t.im : ℝ) : ℂ)))
            (2 * (starRingEnd ℂ a2 * starRingEnd ℂ a2))
          linarith
  have hre : |(∑ x, w x * variationPair_A f T k x).re| ≤
      ∑ x, ‖w x‖ * ‖variationPair_A f T k x‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun x _ => norm_mul _ _
  have hth : |2 * ∑ x, (w x).im * (T (Sum.inl k) (Sum.inl x) *
      (T *ᵥ variationPair_v1 f T x) (Sum.inl k)).re| ≤
      ∑ x, ‖w x‖ * (2 * (‖T (Sum.inl k) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_v1 f T x) (Sum.inl k)‖)) := by
    rw [abs_mul, abs_two]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul]
    have h1 := Complex.abs_im_le_norm (w x)
    have h2 := (Complex.abs_re_le_norm (T (Sum.inl k) (Sum.inl x) *
      (T *ᵥ variationPair_v1 f T x) (Sum.inl k))).trans (le_of_eq (norm_mul _ _))
    have := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    nlinarith
  rw [abs_mul]
  calc |c| * |(∑ x, w x * variationPair_A f T k x).re + 2 * ∑ x, (w x).im *
        (T (Sum.inl k) (Sum.inl x) * (T *ᵥ variationPair_v1 f T x) (Sum.inl k)).re| ≤
      |c| * ∑ x, ‖w x‖ * variationPair_kern f T k x := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        refine (add_le_add hre hth).trans (le_of_eq_of_le (Finset.sum_add_distrib.symm) ?_)
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have := hA x
        simp only [variationPair_kern]
        linarith
    _ = ∑ x, ‖(c : ℂ) * w x‖ * variationPair_kern f T k x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]

end CrossBound

/-! ### The `ℓ² → L⁴(c)` bound of the active rows of `𝒯` (§40.5) -/

section L4

/-- Cauchy–Schwarz for the bilinear pairing of complex vectors. -/
private lemma vp_cs_c {κ : Type*} [Fintype κ] (r z : κ → ℂ) :
    ‖∑ a, r a * z a‖ ≤ Real.sqrt (∑ a, ‖r a‖ ^ 2) * Real.sqrt (∑ a, ‖z a‖ ^ 2) := by
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (vp_cs (fun a => ‖r a‖) fun a => ‖z a‖))
  exact Finset.sum_congr rfl fun a _ => norm_mul _ _

/-- `t^{1/4} = √√t`. -/
private lemma vp_rp14 (t : ℝ) (ht : 0 ≤ t) : t ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt t) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  norm_num

/-- `t^{3/4} = √t·√√t`. -/
private lemma vp_rp34 (t : ℝ) (ht : 0 ≤ t) :
    t ^ (1 / (4 / 3) : ℝ) = Real.sqrt t * Real.sqrt (Real.sqrt t) := by
  rw [← vp_rp14 t ht, Real.sqrt_eq_rpow, ← Real.rpow_add' ht (by norm_num)]
  norm_num

/-- Hölder with exponents `2, 4, 4` against `c`. -/
private lemma vp_holder3 {κ : Type*} [Fintype κ] (c : κ → ℝ) (hc : ∀ x, 0 < c x)
    (X Y Z : κ → ℝ) :
    ∑ x, X x * Y x * Z x ≤ Real.sqrt (∑ x, c x * X x ^ 2) *
      Real.sqrt (Real.sqrt (∑ x, (c x)⁻¹ * Y x ^ 4)) *
        Real.sqrt (Real.sqrt (∑ x, (c x)⁻¹ * Z x ^ 4)) := by
  have e1 : ∀ x, X x * Y x * Z x = (Real.sqrt (c x) * X x) *
      (Y x * Z x / Real.sqrt (c x)) := by
    intro x
    have := Real.sqrt_pos.2 (hc x)
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  refine (vp_cs _ _).trans ?_
  have h1 : ∑ x, (Real.sqrt (c x) * X x) ^ 2 = ∑ x, c x * X x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hc x).le]
  have h2 : ∑ x, (Y x * Z x / Real.sqrt (c x)) ^ 2 =
      ∑ x, (Real.sqrt (c x)⁻¹ * Y x ^ 2) * (Real.sqrt (c x)⁻¹ * Z x ^ 2) :=
    Finset.sum_congr rfl fun x _ => by
      have := Real.sqrt_pos.2 (hc x)
      rw [Real.sqrt_inv]
      field_simp
  have h3 : ∑ x, (Real.sqrt (c x)⁻¹ * Y x ^ 2) * (Real.sqrt (c x)⁻¹ * Z x ^ 2) ≤
      Real.sqrt (∑ x, (c x)⁻¹ * Y x ^ 4) * Real.sqrt (∑ x, (c x)⁻¹ * Z x ^ 4) := by
    refine (vp_cs _ _).trans (le_of_eq ?_)
    congr 2 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (hc x).le)] <;> ring
  rw [h1, h2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt h3

/-- Cauchy–Schwarz with exponents `2, 2` against `c, c⁻¹`. -/
private lemma vp_holder2 {κ : Type*} [Fintype κ] (c : κ → ℝ) (hc : ∀ x, 0 < c x)
    (X Y : κ → ℝ) :
    ∑ x, X x * Y x ^ 2 ≤ Real.sqrt (∑ x, c x * X x ^ 2) *
      Real.sqrt (∑ x, (c x)⁻¹ * Y x ^ 4) := by
  have e1 : ∀ x, X x * Y x ^ 2 = (Real.sqrt (c x) * X x) * (Real.sqrt (c x)⁻¹ * Y x ^ 2) := by
    intro x
    have := Real.sqrt_pos.2 (hc x)
    rw [Real.sqrt_inv]
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  refine (vp_cs _ _).trans (le_of_eq ?_)
  congr 2 <;> refine Finset.sum_congr rfl fun x _ => ?_
  · rw [mul_pow, Real.sq_sqrt (hc x).le]
  · rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (hc x).le)]; ring

/-- Hölder with exponents `4/3, 4` against `c`, with the weights of `wNorm`. -/
private lemma vp_holder43 (c : Site L → ℝ) (hc : ∀ x, 0 < c x) (X Y : Site L → ℝ)
    (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x) :
    ∑ x, X x * Y x ≤ (∑ x, c x ^ (1 - (4 / 3 : ℝ) / 2) * X x ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) *
      (∑ x, c x ^ (1 - (4 : ℝ) / 2) * Y x ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have e : ∀ x, X x * Y x = (c x ^ (1 / 4 : ℝ) * X x) * (c x ^ (-(1 / 4) : ℝ) * Y x) := by
    intro x
    rw [Real.rpow_neg (hc x).le]
    have : 0 < c x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (hc x) _
    field_simp
  rw [Finset.sum_congr rfl fun x _ => e x]
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (hX x))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (hY x))).trans (le_of_eq ?_)
  congr 2
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (hX x), ← Real.rpow_mul (hc x).le]
    norm_num
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (hY x), ← Real.rpow_mul (hc x).le]
    norm_num

/-- `c^{1/3}(c⁻¹z³)^{4/3} = c⁻¹z⁴`. -/
private lemma vp_rp_cube (c z : ℝ) (hc : 0 < c) (hz : 0 ≤ z) :
    c ^ (1 - (4 / 3 : ℝ) / 2) * (c⁻¹ * z ^ 3) ^ (4 / 3 : ℝ) = c⁻¹ * z ^ 4 := by
  rw [Real.mul_rpow (inv_nonneg.2 hc.le) (pow_nonneg hz 3), Real.inv_rpow hc.le,
    ← Real.rpow_natCast z 3, ← Real.rpow_mul hz, ← mul_assoc, ← div_eq_mul_inv,
    ← Real.rpow_sub hc, ← Real.rpow_natCast z 4]
  norm_num
  rw [Real.rpow_neg_one]
  exact Or.inl rfl

/-- `√(GF)·√√(GF) ≤ ((G + F)/2)·√((G + F)/2)`. -/
private lemma vp_amgm (G F : ℝ) (hG : 0 ≤ G) (hF : 0 ≤ F) :
    Real.sqrt G * Real.sqrt (Real.sqrt G) * (Real.sqrt F * Real.sqrt (Real.sqrt F)) ≤
      (G + F) / 2 * Real.sqrt ((G + F) / 2) := by
  have h1 : Real.sqrt (G * F) ≤ (G + F) / 2 := by
    rw [show (G + F) / 2 = Real.sqrt (((G + F) / 2) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (G - F)])
  have h2 : Real.sqrt (Real.sqrt (G * F)) ≤ Real.sqrt ((G + F) / 2) := Real.sqrt_le_sqrt h1
  have e : Real.sqrt G * Real.sqrt (Real.sqrt G) * (Real.sqrt F * Real.sqrt (Real.sqrt F)) =
      Real.sqrt (G * F) * Real.sqrt (Real.sqrt (G * F)) := by
    rw [Real.sqrt_mul hG, Real.sqrt_mul (Real.sqrt_nonneg _)]
    ring
  rw [e]
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)

variable (d : RespData L) (G : CellGrid L)

/-- The cells partition the sites. -/
private lemma vp_restrict_sum (x : Site L → ℂ) :
    ∑ U, restrictTo (cellSet G U) x = x := by
  funext b
  rw [Finset.sum_apply]
  simp only [restrictTo, cellSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_ite_eq]
  simp

/-- The bilinear block bound behind (40.5) [ct:fixednorm]: for `ψ = c⁻¹|x|²x̄`,
`∑_b |ψ_b||(Cψ)_b| ≤ A F^{3/2}`, `F = ∑ c⁻¹|x|⁴`, from `CellWeighted` and the cell sum `Λ`. -/
private lemma vp_bil (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (n : ℕ) (hn : 3 ≤ n) {Cn Λ : ℝ}
    (hCn : 0 ≤ Cn) (hCW : CellWeighted d n Cn G)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (x : Site L → ℂ) :
    ∑ b, ‖(((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)‖ *
        ‖(d.C *ᵥ fun b => (((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)) b‖ ≤
      Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) *
        ((∑ b, (d.mass b)⁻¹ * ‖x b‖ ^ 4) * Real.sqrt (∑ b, (d.mass b)⁻¹ * ‖x b‖ ^ 4)) := by
  set ψ : Site L → ℂ := fun b => (((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)
    with hψ
  have hc : ∀ b, 0 < d.mass b := fun b => mul_pos hh (pow_pos (hy b) 2)
  set f : Site L → ℝ := fun b => (d.mass b)⁻¹ * ‖x b‖ ^ 4 with hf
  have hf0 : ∀ b, 0 ≤ f b := fun b => mul_nonneg (inv_nonneg.2 (hc b).le) (by positivity)
  have hψn : ∀ b, ‖ψ b‖ = (d.mass b)⁻¹ * ‖x b‖ ^ 3 := by
    intro b
    simp only [hψ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    rw [abs_of_nonneg (inv_nonneg.2 (hc b).le), abs_of_nonneg (sq_nonneg _)]
    ring
  set ρ : (Fin G.k₁ × Fin G.k₂) → Site L → ℝ := fun U b => rhoSet d (cellSet G U) b with hρ
  have hρ0 : ∀ U b, 0 ≤ ρ U b := fun U b => detect_rhoSet_nonneg d _ b
  set FU : (Fin G.k₁ × Fin G.k₂) → ℝ := fun U => ∑ b ∈ cellSet G U, f b with hFU
  set GU : (Fin G.k₁ × Fin G.k₂) → ℝ := fun U => ∑ b, f b * ((1 + ρ U b) ^ 4)⁻¹ with hGU
  have hFU0 : ∀ U, 0 ≤ FU U := fun U => Finset.sum_nonneg fun b _ => hf0 b
  have hGU0 : ∀ U, 0 ≤ GU U := fun U => Finset.sum_nonneg fun b _ =>
    mul_nonneg (hf0 b) (inv_nonneg.2 (pow_nonneg (by linarith [hρ0 U b]) 4))
  have hcell : ∀ U, ∑ b, ‖ψ b‖ * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ ≤
      Cn * ((Real.sqrt (GU U) * Real.sqrt (Real.sqrt (GU U))) *
        (Real.sqrt (FU U) * Real.sqrt (Real.sqrt (FU U)))) := by
    intro U
    have hp : ∀ b, 0 < 1 + ρ U b := fun b => by linarith [hρ0 U b]
    set z : Site L → ℂ := fun b => (((1 + rhoSet d (cellSet G U) b) ^ n : ℝ) : ℂ) *
      (d.C *ᵥ restrictTo (cellSet G U) ψ) b with hz
    have hzn : ∀ b, ‖z b‖ = (1 + ρ U b) ^ n * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ := by
      intro b
      simp only [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg (hp b).le n)]
    have e : ∀ b, ‖ψ b‖ * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ =
        (‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹) * ‖z b‖ := by
      intro b
      rw [hzn]
      have := pow_pos (hp b) n
      field_simp
    rw [Finset.sum_congr rfl fun b _ => e b]
    refine (vp_holder43 d.mass hc _ _ (fun b => mul_nonneg (norm_nonneg _)
      (inv_nonneg.2 (pow_nonneg (hp b).le n))) (fun b => norm_nonneg _)).trans ?_
    have hW := hCW d.C (Set.mem_insert _ _) U ψ
    have h2 : (∑ b, d.mass b ^ (1 - (4 : ℝ) / 2) * ‖z b‖ ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤
        Cn * (FU U) ^ (1 / (4 / 3 : ℝ)) := by
      refine hW.trans (le_of_eq ?_)
      unfold wNorm
      congr 2
      rw [hFU]
      simp only []
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ cellSet G U),
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun b => b ∉ cellSet G U)
        (fun b hb => ?_), add_zero]
      · refine Finset.sum_congr rfl fun b hb => ?_
        simp only [restrictTo, hb, ite_true, hψn]
        exact vp_rp_cube _ _ (hc b) (norm_nonneg _)
      · have hb' : b ∉ cellSet G U := (Finset.mem_filter.1 hb).2
        simp only [restrictTo, hb', ite_false, norm_zero]
        rw [Real.zero_rpow (by norm_num), mul_zero]
    have h1 : (∑ b, d.mass b ^ (1 - (4 / 3 : ℝ) / 2) *
        (‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹) ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) ≤
        (GU U) ^ (1 / (4 / 3 : ℝ)) := by
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun b _ => mul_nonneg
        (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (mul_nonneg (norm_nonneg _)
          (inv_nonneg.2 (pow_nonneg (hp b).le n))) _)) ?_ (by norm_num)
      refine Finset.sum_le_sum fun b _ => ?_
      have hzb : 0 ≤ ‖x b‖ / (1 + ρ U b) := div_nonneg (norm_nonneg _) (hp b).le
      have hX : ‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹ ≤ (d.mass b)⁻¹ * (‖x b‖ / (1 + ρ U b)) ^ 3 := by
        rw [hψn, div_pow, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hc b).le)
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact inv_anti₀ (pow_pos (hp b) 3) (pow_le_pow_right₀ (by linarith [hρ0 U b]) hn)
      calc d.mass b ^ (1 - (4 / 3 : ℝ) / 2) * (‖ψ b‖ * ((1 + ρ U b) ^ n)⁻¹) ^ (4 / 3 : ℝ) ≤
          d.mass b ^ (1 - (4 / 3 : ℝ) / 2) *
            ((d.mass b)⁻¹ * (‖x b‖ / (1 + ρ U b)) ^ 3) ^ (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _)
              (inv_nonneg.2 (pow_nonneg (hp b).le n))) hX (by norm_num))
              (Real.rpow_nonneg (hc b).le _)
        _ = (d.mass b)⁻¹ * (‖x b‖ / (1 + ρ U b)) ^ 4 := vp_rp_cube _ _ (hc b) hzb
        _ = f b * ((1 + ρ U b) ^ 4)⁻¹ := by
            simp only [hf]
            rw [div_pow, div_eq_mul_inv]
            ring
    calc _ ≤ (GU U) ^ (1 / (4 / 3 : ℝ)) * (Cn * (FU U) ^ (1 / (4 / 3 : ℝ))) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (Finset.sum_nonneg fun b _ =>
            mul_nonneg (Real.rpow_nonneg (hc b).le _) (Real.rpow_nonneg (norm_nonneg (z b)) _)) _)
            (Real.rpow_nonneg (hGU0 U) _)
      _ = Cn * ((Real.sqrt (GU U) * Real.sqrt (Real.sqrt (GU U))) *
          (Real.sqrt (FU U) * Real.sqrt (Real.sqrt (FU U)))) := by
          rw [vp_rp34 _ (hGU0 U), vp_rp34 _ (hFU0 U)]
          ring
  have hsplit : ∀ b, ‖(d.C *ᵥ ψ) b‖ ≤ ∑ U, ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ := by
    intro b
    conv_lhs => rw [← vp_restrict_sum G ψ, Matrix.mulVec_sum, Finset.sum_apply]
    exact norm_sum_le _ _
  set S := ∑ U, (GU U + FU U) / 2 with hS
  have hF : ∑ U, FU U = ∑ b, f b := by
    simp only [hFU, cellSet]
    exact Finset.sum_fiberwise Finset.univ G.cell f
  have hGsum : ∑ U, GU U ≤ Λ * ∑ b, f b := by
    simp only [hGU]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    have hΛ' : ∑ U, ((1 + rhoSet d (cellSet G U) b) ^ 4)⁻¹ ≤ Λ := by
      simpa only [one_div] using hΛ b
    exact mul_le_mul_of_nonneg_right hΛ' (hf0 b)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun U _ => by linarith [hGU0 U, hFU0 U]
  have hSle : S ≤ (1 + Λ) / 2 * ∑ b, f b := by
    rw [hS, ← Finset.sum_div, Finset.sum_add_distrib, hF]
    linarith
  have hFs0 : 0 ≤ ∑ b, f b := Finset.sum_nonneg fun b _ => hf0 b
  have hΛ0 : 0 ≤ 1 + Λ := by
    have h := hΛ 0
    have : 0 ≤ ∑ U, 1 / (1 + rhoSet d (cellSet G U) 0) ^ 4 := Finset.sum_nonneg fun U _ =>
      div_nonneg zero_le_one (pow_nonneg (by linarith [hρ0 U 0]) 4)
    linarith
  calc ∑ b, ‖ψ b‖ * ‖(d.C *ᵥ ψ) b‖ ≤
      ∑ b, ‖ψ b‖ * ∑ U, ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hsplit b) (norm_nonneg _)
    _ = ∑ U, ∑ b, ‖ψ b‖ * ‖(d.C *ᵥ restrictTo (cellSet G U) ψ) b‖ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ U, Cn * ((GU U + FU U) / 2 * Real.sqrt ((GU U + FU U) / 2)) :=
        Finset.sum_le_sum fun U _ => (hcell U).trans
          (mul_le_mul_of_nonneg_left (vp_amgm _ _ (hGU0 U) (hFU0 U)) hCn)
    _ ≤ ∑ U, Cn * ((GU U + FU U) / 2 * Real.sqrt S) := by
        refine Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith [hGU0 U, hFU0 U])) hCn
        exact Finset.single_le_sum (f := fun U => (GU U + FU U) / 2)
          (fun U _ => by linarith [hGU0 U, hFU0 U]) (Finset.mem_univ U)
    _ = Cn * (S * Real.sqrt S) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ Cn * ((1 + Λ) / 2 * (∑ b, f b) * Real.sqrt ((1 + Λ) / 2 * ∑ b, f b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hSle (Real.sqrt_le_sqrt hSle)
          (Real.sqrt_nonneg _) (by positivity)) hCn
    _ = Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) *
        ((∑ b, f b) * Real.sqrt (∑ b, f b)) := by
        rw [Real.sqrt_mul (by positivity)]
        ring

/-- For symmetric `M`, `Im ∑ conj(uᵢ)Mᵢⱼuⱼ = ∑ conj(uᵢ)(Im Mᵢⱼ)uⱼ`. -/
private lemma vp_im_quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (hM : ∀ i j, M i j = M j i) (u : ι → ℂ) :
    (((∑ i, ∑ j, starRingEnd ℂ (u i) * M i j * u j).im : ℝ) : ℂ) =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((M i j).im : ℝ) : ℂ) * u j := by
  set q := ∑ i, ∑ j, starRingEnd ℂ (u i) * M i j * u j with hq
  have hconj : starRingEnd ℂ q = ∑ i, ∑ j, starRingEnd ℂ (u i) * starRingEnd ℂ (M i j) * u j := by
    simp only [hq, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM i j]
    ring
  have h1 : q - starRingEnd ℂ q =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((2 * (M i j).im : ℝ) : ℂ) * Complex.I) * u j := by
    rw [hconj, hq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.sub_conj]
    ring
  rw [Complex.sub_conj] at h1
  have h2 : (2 * Complex.I) * (((q.im : ℝ)) : ℂ) =
      (2 * Complex.I) * ∑ i, ∑ j, starRingEnd ℂ (u i) * (((M i j).im : ℝ) : ℂ) * u j := by
    have e1 : ((2 * q.im : ℝ) : ℂ) * Complex.I = (2 * Complex.I) * ((q.im : ℝ) : ℂ) := by
      push_cast; ring
    rw [← e1, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  exact mul_left_cancel₀ (by simp) h2

/-- For symmetric `𝒯` with `𝒯*𝒯 = Im 𝒯`, `‖𝒯u‖² = Im⟨u, 𝒯u⟩`. -/
private lemma vp_quad (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (u : Site L ⊕ Site L → ℂ) :
    ∑ i, ‖(T *ᵥ u) i‖ ^ 2 = (∑ i, starRingEnd ℂ (u i) * (T *ᵥ u) i).im := by
  have hN2 : ((∑ i, ‖(T *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, starRingEnd ℂ (u i) * (((T i j).im : ℝ) : ℂ) * u j := by
    calc ((∑ i, ‖(T *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) =
        ∑ l, starRingEnd ℂ ((T *ᵥ u) l) * (T *ᵥ u) l := by
          push_cast
          exact Finset.sum_congr rfl fun l _ => by rw [Complex.conj_mul']
      _ = ∑ l, ∑ i, ∑ j, starRingEnd ℂ (u i) * (starRingEnd ℂ (T l i) * T l j) * u j := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ l, ∑ j, starRingEnd ℂ (u i) * (starRingEnd ℂ (T l i) * T l j) * u j :=
          Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ l, starRingEnd ℂ (u i) * (starRingEnd ℂ (T l i) * T l j) * u j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← hopt i j, Finset.mul_sum, Finset.sum_mul]
  have hq := vp_im_quad T hsym u
  have hqv : ∑ i, ∑ j, starRingEnd ℂ (u i) * T i j * u j =
      ∑ i, starRingEnd ℂ (u i) * (T *ᵥ u) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have := hN2.trans hq.symm
  rw [hqv] at this
  exact Complex.ofReal_injective this

/-- The `ℓ² → L⁴(c)` bound of the active rows of `𝒯` (the `𝒯𝒯*` step of §40.5):
`∑_k c_k⁻¹|(𝒯v)_k|⁴ ≤ A²(∑|v|²)²` for every `v` on both copies. -/
theorem variationPair_L4 (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
    (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b)
    (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (n : ℕ) (hn : 3 ≤ n) {Cn Λ : ℝ}
    (hCn : 0 ≤ Cn) (hCW : CellWeighted d n Cn G)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (v : Site L ⊕ Site L → ℂ) :
    ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      (Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2))) ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2 := by
  set A := Cn * ((1 + Λ) / 2 * Real.sqrt ((1 + Λ) / 2)) with hA
  set x : Site L → ℂ := fun b => (T *ᵥ v) (Sum.inl b) with hx
  set ψ : Site L → ℂ := fun b => (((d.mass b)⁻¹ * ‖x b‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (x b)
    with hψ
  set Ψ : Site L ⊕ Site L → ℂ := Sum.elim ψ 0 with hΨ
  set F := ∑ b, (d.mass b)⁻¹ * ‖x b‖ ^ 4 with hFdef
  have hc : ∀ b, 0 < d.mass b := fun b => mul_pos hh (pow_pos (hy b) 2)
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun b _ =>
    mul_nonneg (inv_nonneg.2 (hc b).le) (by positivity)
  have hbil := vp_bil d G hh hy n hn hCn hCW hΛ x
  have hTΨ : ∀ b, (T *ᵥ Ψ) (Sum.inl b) = (d.C *ᵥ ψ) b := fun b => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hΨ, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hTC]
  have hpair : ((F : ℝ) : ℂ) = ∑ t, (T *ᵥ Ψ) t * v t := by
    have e1 : ((F : ℝ) : ℂ) = ∑ i, Ψ i * (T *ᵥ v) i := by
      rw [Fintype.sum_sum_type, hFdef]
      simp only [hΨ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      push_cast
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [hψ, hx]
      rw [mul_assoc, Complex.conj_mul']
      push_cast
      ring
    rw [e1]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i t]
    ring
  have hFle : F ≤ Real.sqrt (∑ t, ‖(T *ᵥ Ψ) t‖ ^ 2) * Real.sqrt (∑ t, ‖v t‖ ^ 2) := by
    have := vp_cs_c (T *ᵥ Ψ) v
    rw [← hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hF0] at this
    exact this
  have hTΨ2 : ∑ t, ‖(T *ᵥ Ψ) t‖ ^ 2 ≤ A * (F * Real.sqrt F) := by
    rw [vp_quad T hsym hopt Ψ]
    refine (Complex.im_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Fintype.sum_sum_type]
    simp only [hTΨ]
    simp only [hΨ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, norm_zero,
      Finset.sum_const_zero, add_zero, norm_mul, Complex.norm_conj]
    exact hbil
  have hA0 : 0 ≤ A := by
    have h := hΛ 0
    have : 0 ≤ ∑ U, 1 / (1 + rhoSet d (cellSet G U) 0) ^ 4 := Finset.sum_nonneg fun U _ =>
      div_nonneg zero_le_one (pow_nonneg (by linarith [detect_rhoSet_nonneg d (cellSet G U) 0]) 4)
    have : 0 ≤ (1 + Λ) / 2 := by linarith
    positivity
  rcases hF0.eq_or_lt with h0 | hpos
  · change F ≤ _
    rw [← h0]
    positivity
  · have hW0 : 0 ≤ ∑ t, ‖v t‖ ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    have h2 : F ^ 2 ≤ A * (F * Real.sqrt F) * ∑ t, ‖v t‖ ^ 2 := by
      calc F ^ 2 ≤ (Real.sqrt (∑ t, ‖(T *ᵥ Ψ) t‖ ^ 2) * Real.sqrt (∑ t, ‖v t‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hF0 hFle 2
        _ = (∑ t, ‖(T *ᵥ Ψ) t‖ ^ 2) * ∑ t, ‖v t‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _),
              Real.sq_sqrt hW0]
        _ ≤ A * (F * Real.sqrt F) * ∑ t, ‖v t‖ ^ 2 := mul_le_mul_of_nonneg_right hTΨ2 hW0
    have hsF : 0 < Real.sqrt F := Real.sqrt_pos.2 hpos
    have h3 : Real.sqrt F ≤ A * ∑ t, ‖v t‖ ^ 2 := by
      have hF2 : F ^ 2 = F * Real.sqrt F * Real.sqrt F := by
        rw [mul_assoc, Real.mul_self_sqrt hF0, sq]
      rw [hF2] at h2
      have : F * Real.sqrt F * Real.sqrt F ≤ F * Real.sqrt F * (A * ∑ t, ‖v t‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left this (mul_pos hpos hsF)
    change F ≤ _
    calc F = Real.sqrt F ^ 2 := (Real.sq_sqrt hF0).symm
      _ ≤ (A * ∑ t, ‖v t‖ ^ 2) ^ 2 := pow_le_pow_left₀ hsF.le h3 2
      _ = A ^ 2 * (∑ t, ‖v t‖ ^ 2) ^ 2 := by ring

end L4

/-! ### Column weights, shells and cells -/

section Shells

/-- `r^p ≤ 1 + r^k` for `0 ≤ r` and `p ≤ k`. -/
private lemma vp_pow_le (r : ℝ) (hr : 0 ≤ r) {p k : ℕ} (hpk : p ≤ k) : r ^ p ≤ 1 + r ^ k := by
  rcases le_or_gt r 1 with h | h
  · have h1 := pow_le_one₀ hr h (n := p)
    have h2 := pow_nonneg hr k
    linarith
  · have := pow_le_pow_right₀ h.le hpk
    linarith

/-- `(1 + r)^N ≤ 2^N(1 + r^N)` for `0 ≤ r`. -/
private lemma vp_one_add_pow (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  rcases le_or_gt r 1 with h | h
  · calc (1 + r) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + r ^ N) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr N])
  · calc (1 + r) ^ N ≤ (2 * r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * r ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + r ^ N) := by gcongr; linarith

/-- `∑_{q<N} 4^{−q} ≤ 4/3`. -/
private lemma vp_geom (N : ℕ) : ∑ q ∈ Finset.range N, ((1 : ℝ) / 4) ^ q ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num) N]
  have h := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

variable (d : RespData L) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)

/-- The column weight `W_x = ∑_i (1 + ρ_ix^k)|𝒯_ix|² = s_x²H_x²` of §40.6. -/
def variationPair_Wt (k : ℕ) (x : Site L) : ℝ :=
  ∑ i, (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2

/-- The dyadic shell `⌊log₂(1 + ρ_bo)⌋` of `b` around `o`. -/
def variationPair_sh (o : Site L) (b : Site L ⊕ Site L) : ℕ :=
  Nat.log 2 ⌊1 + d.rho (twoSite b) o⌋₊

private lemma vp_sh_lo (o : Site L) (b : Site L ⊕ Site L) :
    (2 : ℝ) ^ variationPair_sh d o b ≤ 1 + d.rho (twoSite b) o := by
  have hr := detect_rho_nonneg d (twoSite b) o
  have hne : ⌊1 + d.rho (twoSite b) o⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊1 + d.rho (twoSite b) o⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  calc (2 : ℝ) ^ variationPair_sh d o b = ((2 ^ variationPair_sh d o b : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ (⌊1 + d.rho (twoSite b) o⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hne
    _ ≤ _ := Nat.floor_le (by linarith)

private lemma vp_sh_hi (o : Site L) (b : Site L ⊕ Site L) :
    1 + d.rho (twoSite b) o < (2 : ℝ) ^ (variationPair_sh d o b + 1) := by
  have h1 : ⌊1 + d.rho (twoSite b) o⌋₊ + 1 ≤ 2 ^ (variationPair_sh d o b + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
  have h2 := Nat.lt_floor_add_one (1 + d.rho (twoSite b) o)
  have h3 : ((⌊1 + d.rho (twoSite b) o⌋₊ : ℕ) : ℝ) + 1 ≤
      ((2 ^ (variationPair_sh d o b + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3
  linarith

/-- `1 + ρ_bo ≤ (1 + ρ_ba)(1 + ρ_ao)`. -/
private lemma vp_R_tri (a b o : Site L) :
    1 + d.rho b o ≤ (1 + d.rho b a) * (1 + d.rho a o) := by
  have := detect_rho_triangle d b a o
  have h1 := detect_rho_nonneg d b a
  have h2 := detect_rho_nonneg d a o
  nlinarith

/-- Multiplication by a bounded diagonal after `𝒯̄`. -/
private lemma vp_mulTbar
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (a w : Site L ⊕ Site L → ℂ) (M : ℝ) (ha : ∀ i, ‖a i‖ ≤ M) :
    ∑ i, ‖a i * ∑ j, starRingEnd ℂ (T i j) * w j‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  have hM : ∀ i, ‖a i‖ ^ 2 ≤ M ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (ha i) 2
  have e : ∀ i, ‖∑ j, starRingEnd ℂ (T i j) * w j‖ =
      ‖(T *ᵥ fun j => starRingEnd ℂ (w j)) i‖ := fun i => by
    rw [← Complex.norm_conj]
    simp only [map_sum, map_mul, Complex.conj_conj, Matrix.mulVec, dotProduct]
  calc ∑ i, ‖a i * ∑ j, starRingEnd ℂ (T i j) * w j‖ ^ 2 ≤
      ∑ i, M ^ 2 * ‖(T *ᵥ fun j => starRingEnd ℂ (w j)) i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, mul_pow, e]
        exact mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)
    _ ≤ M ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((hcon _).trans (le_of_eq ?_)) (sq_nonneg _)
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_conj]

variable {d T}

/-- The weighted column bounds behind (40.14) [ct:variation]: for `k ≥ 8`,
`∑_b (1 + ρ_bx)⁸|𝒯_bx|² ≤ 2⁹W_x`. -/
private lemma vp_W8 {k : ℕ} (hk : 8 ≤ k) (x : Site L) :
    ∑ b, (1 + d.rho (twoSite b) x) ^ 8 * ‖T b (Sum.inl x)‖ ^ 2 ≤
      2 ^ 9 * variationPair_Wt d T k x := by
  unfold variationPair_Wt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hr := detect_rho_nonneg d (twoSite b) x
  have h1 := vp_one_add_pow _ hr 8
  have h2 := vp_pow_le _ hr hk
  have h3 := sq_nonneg ‖T b (Sum.inl x)‖
  have h4 : (1 + d.rho (twoSite b) x) ^ 8 ≤ 2 ^ 9 * (1 + d.rho (twoSite b) x ^ k) := by
    nlinarith [pow_nonneg hr k]
  have := mul_le_mul_of_nonneg_right h4 h3
  linarith

/-- The shell bound `‖E_q𝒯e_a‖ ≤ 64ℓ8^{−q}(1 + ρ_ao)⁴√W_a` for the dyadic shells around `o`. -/
private lemma vp_shell (f : Site L → ℝ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k) (o a : Site L) (q : ℕ) :
    Real.sqrt (∑ b, ‖(if variationPair_sh d o b = q then ((f (twoSite b) - f o : ℝ) : ℂ) else 0) *
        T b (Sum.inl a)‖ ^ 2) ≤
      64 * ℓ * ((1 : ℝ) / 8) ^ q * (1 + d.rho a o) ^ 4 * Real.sqrt (variationPair_Wt d T k a) := by
  set t : ℝ := 2 ^ q with ht
  have ht0 : 0 < t := by positivity
  have h8 : ((1 : ℝ) / 8) ^ q = 1 / t ^ 3 := by
    rw [ht, ← pow_mul, _root_.one_div_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm]
  have hRa := detect_rho_nonneg d a o
  have hpt : ∀ b, ‖(if variationPair_sh d o b = q then ((f (twoSite b) - f o : ℝ) : ℂ) else 0) *
      T b (Sum.inl a)‖ ^ 2 ≤ (4 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8) *
        ((1 + d.rho (twoSite b) a) ^ 8 * ‖T b (Sum.inl a)‖ ^ 2) := by
    intro b
    rw [norm_mul, mul_pow]
    split_ifs with hb
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlo := vp_sh_lo d o b
      have hhi := vp_sh_hi d o b
      rw [hb] at hlo hhi
      have hR0 := detect_rho_nonneg d (twoSite b) o
      have hRb := detect_rho_nonneg d (twoSite b) a
      set R := 1 + d.rho (twoSite b) o
      have hgR : (f (twoSite b) - f o) ^ 2 ≤ ℓ ^ 2 * R ^ 2 := by
        have h1 := hf (twoSite b) o
        have h2 : |f (twoSite b) - f o| ≤ ℓ * R := h1.trans (by nlinarith)
        calc (f (twoSite b) - f o) ^ 2 = |f (twoSite b) - f o| ^ 2 := (sq_abs _).symm
          _ ≤ (ℓ * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = ℓ ^ 2 * R ^ 2 := by ring
      have hR2 : R ^ 2 ≤ 4 * t ^ 2 := by
        have : R ≤ 2 * t := by rw [pow_succ] at hhi; linarith
        nlinarith
      have hR8 : t ^ 8 ≤ R ^ 8 := pow_le_pow_left₀ ht0.le hlo 8
      have htri : R ≤ (1 + d.rho (twoSite b) a) * (1 + d.rho a o) := vp_R_tri d a (twoSite b) o
      have hR8' : R ^ 8 ≤ (1 + d.rho (twoSite b) a) ^ 8 * (1 + d.rho a o) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) htri 8
      have key : (f (twoSite b) - f o) ^ 2 ≤
          4 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 * (1 + d.rho (twoSite b) a) ^ 8 := by
        have ht6 : 0 < t ^ 6 := by positivity
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ht6]
        have e1 : (f (twoSite b) - f o) ^ 2 * t ^ 6 * t ^ 2 ≤ ℓ ^ 2 * R ^ 2 * t ^ 8 := by
          have := mul_le_mul_of_nonneg_right hgR (pow_nonneg ht0.le 8)
          nlinarith [pow_nonneg ht0.le 6, pow_nonneg ht0.le 2]
        have e2 : ℓ ^ 2 * R ^ 2 * t ^ 8 ≤ ℓ ^ 2 * (4 * t ^ 2) * R ^ 8 := by
          have := mul_le_mul hR2 hR8 (pow_nonneg ht0.le 8) (by positivity)
          nlinarith [sq_nonneg ℓ]
        have e3 : 0 < t ^ 2 := by positivity
        have e4 : (f (twoSite b) - f o) ^ 2 * t ^ 6 ≤ ℓ ^ 2 * 4 * R ^ 8 := by
          have := e1.trans e2
          nlinarith
        have := mul_le_mul_of_nonneg_left hR8' (by positivity : (0 : ℝ) ≤ ℓ ^ 2 * 4)
        nlinarith
      have := mul_le_mul_of_nonneg_right key (sq_nonneg ‖T b (Sum.inl a)‖)
      nlinarith
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt b
  rw [← Finset.mul_sum] at hsum
  have hW8 := vp_W8 (d := d) (T := T) hk a
  have hW0 : 0 ≤ variationPair_Wt d T k a := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by linarith [pow_nonneg (detect_rho_nonneg d (twoSite i) a) k]) (sq_nonneg _)
  have hfin : ∑ b, ‖(if variationPair_sh d o b = q then ((f (twoSite b) - f o : ℝ) : ℂ) else 0) *
      T b (Sum.inl a)‖ ^ 2 ≤
      (64 * ℓ * ((1 : ℝ) / 8) ^ q * (1 + d.rho a o) ^ 4 *
        Real.sqrt (variationPair_Wt d T k a)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hW0, h8]
    refine hsum.trans ?_
    have hA : 0 ≤ 4 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 := by positivity
    calc 4 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 *
          ∑ b, (1 + d.rho (twoSite b) a) ^ 8 * ‖T b (Sum.inl a)‖ ^ 2 ≤
        4 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 * (2 ^ 9 * variationPair_Wt d T k a) :=
          mul_le_mul_of_nonneg_left hW8 hA
      _ ≤ (64 * ℓ * (1 / t ^ 3) * (1 + d.rho a o) ^ 4) ^ 2 * variationPair_Wt d T k a := by
          have ht6 : 0 < t ^ 6 := by positivity
          rw [show (64 * ℓ * (1 / t ^ 3) * (1 + d.rho a o) ^ 4) ^ 2 =
              4096 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 by field_simp; ring]
          have : 4 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 * 2 ^ 9 ≤
              4096 * ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 := by
            have : 0 ≤ ℓ ^ 2 / t ^ 6 * (1 + d.rho a o) ^ 8 := by positivity
            rw [show 4 * ℓ ^ 2 / t ^ 6 = 4 * (ℓ ^ 2 / t ^ 6) by ring,
              show 4096 * ℓ ^ 2 / t ^ 6 = 4096 * (ℓ ^ 2 / t ^ 6) by ring]
            nlinarith
          nlinarith
  calc _ ≤ Real.sqrt ((64 * ℓ * ((1 : ℝ) / 8) ^ q * (1 + d.rho a o) ^ 4 *
        Real.sqrt (variationPair_Wt d T k a)) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = _ := Real.sqrt_sq (by positivity)

end Shells

/-! ### The outer insertion: cells, shells and the transposition -/

section Outer

variable (d : RespData L) (G : CellGrid L) (T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ)
  (f : Site L → ℝ)

/-- A representative site of the cell `I`. -/
def variationPair_rep (I : Fin G.k₁ × Fin G.k₂) : Site L :=
  if h : ∃ o, G.cell o = I then h.choose else 0

private lemma vp_rep_cell (x : Site L) :
    G.cell (variationPair_rep G (G.cell x)) = G.cell x := by
  have h : ∃ o, G.cell o = G.cell x := ⟨x, rfl⟩
  simp only [variationPair_rep, h, ↓reduceDIte]
  exact h.choose_spec

/-- The part `F_o𝒯̄F_o𝒯e_x` of the outer insertion around `o`. -/
def variationPair_Y (o x : Site L) (i : Site L ⊕ Site L) : ℂ :=
  ((f (twoSite i) - f o : ℝ) : ℂ) *
    ∑ j, starRingEnd ℂ (T i j) * (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x))

/-- The pairs of shells `p ≤ q` of `F_o𝒯̄F_o𝒯e_x`. -/
def variationPair_Y1 (o x : Site L) (q : ℕ) (i : Site L ⊕ Site L) : ℂ :=
  (if variationPair_sh d o i ≤ q then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
    ∑ j, starRingEnd ℂ (T i j) *
      ((if variationPair_sh d o j = q then ((f (twoSite j) - f o : ℝ) : ℂ) else 0) *
        T j (Sum.inl x))

/-- The pairs of shells `p > q` of `F_o𝒯̄F_o𝒯e_x`. -/
def variationPair_Y2 (o x : Site L) (p : ℕ) (i : Site L ⊕ Site L) : ℂ :=
  (if variationPair_sh d o i = p then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
    ∑ j, starRingEnd ℂ (T i j) *
      ((if variationPair_sh d o j < p then ((f (twoSite j) - f o : ℝ) : ℂ) else 0) *
        T j (Sum.inl x))

/-- The transposed form of `variationPair_Y2`, a vector indexed by the column `k`. -/
def variationPair_W (o k : Site L) (p : ℕ) (j : Site L ⊕ Site L) : ℂ :=
  (if variationPair_sh d o j < p then ((f (twoSite j) - f o : ℝ) : ℂ) else 0) *
    ∑ i, starRingEnd ℂ (T j i) *
      ((if variationPair_sh d o i = p then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
        T i (Sum.inl k))

/-- The shell decomposition `F_o𝒯̄F_o = ∑_q E_{≤q}𝒯̄E_q + ∑_p E_p𝒯̄E_{<p}`. -/
private lemma vp_Y_split (o x : Site L) (N : ℕ) (hN : ∀ b, variationPair_sh d o b < N) :
    variationPair_Y T f o x = fun i => (∑ q ∈ Finset.range N, variationPair_Y1 d T f o x q i) +
      ∑ p ∈ Finset.range N, variationPair_Y2 d T f o x p i := by
  funext i
  simp only [variationPair_Y, variationPair_Y1, variationPair_Y2, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range N), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∑ q ∈ Finset.range N,
      (if variationPair_sh d o i ≤ q then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
        (starRingEnd ℂ (T i j) * ((if variationPair_sh d o j = q then
          ((f (twoSite j) - f o : ℝ) : ℂ) else 0) * T j (Sum.inl x))) =
      (if variationPair_sh d o i ≤ variationPair_sh d o j then (1 : ℂ) else 0) *
        (((f (twoSite i) - f o : ℝ) : ℂ) * (starRingEnd ℂ (T i j) *
          (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x)))) := by
    have : ∀ q, (if variationPair_sh d o i ≤ q then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
        (starRingEnd ℂ (T i j) * ((if variationPair_sh d o j = q then
          ((f (twoSite j) - f o : ℝ) : ℂ) else 0) * T j (Sum.inl x))) =
        if variationPair_sh d o j = q then
          (if variationPair_sh d o i ≤ q then (1 : ℂ) else 0) *
            (((f (twoSite i) - f o : ℝ) : ℂ) * (starRingEnd ℂ (T i j) *
              (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x)))) else 0 := fun q => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q _ => this q, Finset.sum_ite_eq]
    simp only [Finset.mem_range.2 (hN j), ↓reduceIte]
  have e2 : ∑ p ∈ Finset.range N,
      (if variationPair_sh d o i = p then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
        (starRingEnd ℂ (T i j) * ((if variationPair_sh d o j < p then
          ((f (twoSite j) - f o : ℝ) : ℂ) else 0) * T j (Sum.inl x))) =
      (if variationPair_sh d o j < variationPair_sh d o i then (1 : ℂ) else 0) *
        (((f (twoSite i) - f o : ℝ) : ℂ) * (starRingEnd ℂ (T i j) *
          (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x)))) := by
    have : ∀ p, (if variationPair_sh d o i = p then ((f (twoSite i) - f o : ℝ) : ℂ) else 0) *
        (starRingEnd ℂ (T i j) * ((if variationPair_sh d o j < p then
          ((f (twoSite j) - f o : ℝ) : ℂ) else 0) * T j (Sum.inl x))) =
        if variationPair_sh d o i = p then
          (if variationPair_sh d o j < p then (1 : ℂ) else 0) *
            (((f (twoSite i) - f o : ℝ) : ℂ) * (starRingEnd ℂ (T i j) *
              (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x)))) else 0 := fun p => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_ite_eq]
    simp only [Finset.mem_range.2 (hN i), ↓reduceIte]
  rw [e1, e2, ← add_mul]
  split_ifs with h1 h2 h2 <;> first | omega | simp

/-- The transposition `(𝒯E_p𝒯̄E_{<p}𝒯)_kx = (𝒯E_{<p}𝒯̄E_p𝒯)_xk` of a symmetric `𝒯`. -/
private lemma vp_Y2_W (hsym : ∀ i j, T i j = T j i) (o x k : Site L) (p : ℕ) :
    (T *ᵥ variationPair_Y2 d T f o x p) (Sum.inl k) =
      (T *ᵥ variationPair_W d T f o k p) (Sum.inl x) := by
  simp only [Matrix.mulVec, dotProduct, variationPair_Y2, variationPair_W, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsym (Sum.inl k) i, hsym (Sum.inl x) j, hsym j i]
  ring

/-- The outer vector `F_x𝒯̄F_x𝒯e_x` around a representative `o`. -/
private lemma vp_v5_split (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ)) (o x : Site L) :
    variationPair_v5 f T x = fun i => variationPair_Y T f o x i +
      ((f o - f x : ℝ) : ℂ) * (((f (twoSite i) - f o : ℝ) : ℂ) * (((T i (Sum.inl x)).im : ℝ) : ℂ)) +
      ((f o - f x : ℝ) : ℂ) * (∑ j, starRingEnd ℂ (T i j) *
        (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x))) +
      ((f o - f x : ℝ) : ℂ) ^ 2 * (((T i (Sum.inl x)).im : ℝ) : ℂ) := by
  funext i
  have himx : ∑ j, starRingEnd ℂ (T i j) * T j (Sum.inl x) = (((T i (Sum.inl x)).im : ℝ) : ℂ) := by
    rw [← hopt i (Sum.inl x)]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym i j]
  have hsplit : ∀ j, ((variationPair_g f x j : ℝ) : ℂ) =
      ((f (twoSite j) - f o : ℝ) : ℂ) + ((f o - f x : ℝ) : ℂ) := fun j => by
    simp only [variationPair_g]; push_cast; ring
  simp only [variationPair_v5, variationPair_Y, hsplit]
  rw [← himx]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have e : ∀ j, starRingEnd ℂ (T i j) * (((f o - f x : ℝ) : ℂ) * T j (Sum.inl x)) =
      ((f o - f x : ℝ) : ℂ) * (starRingEnd ℂ (T i j) * T j (Sum.inl x)) := fun j => by ring
  simp only [e, ← Finset.mul_sum]
  ring

/-- `|(1_{sh ≤ q}(f − f_o))_i| ≤ ℓ2^{q+1}`. -/
private lemma vp_ind_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b)
    (o : Site L) (i : Site L ⊕ Site L) (r : ℕ) (P : Prop) [Decidable P]
    (hP : P → variationPair_sh d o i + 1 ≤ r) :
    ‖(if P then ((f (twoSite i) - f o : ℝ) : ℂ) else 0)‖ ≤ ℓ * 2 ^ r := by
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hf (twoSite i) o
    have h2 := vp_sh_hi d o i
    have h3 : (2 : ℝ) ^ (variationPair_sh d o i + 1) ≤ 2 ^ r :=
      pow_le_pow_right₀ (by norm_num) (hP h)
    have h4 := detect_rho_nonneg d (twoSite i) o
    calc |f (twoSite i) - f o| ≤ ℓ * d.rho (twoSite i) o := h1
      _ ≤ ℓ * 2 ^ r := mul_le_mul_of_nonneg_left (by linarith) hℓ
  · simp only [norm_zero]
    positivity

end Outer

/-! ### The pairings of the kernels with the `u`-covariance -/

section Pairing

variable {d : RespData L} {T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ}

/-- `√√(a⁴b) = a√√b`. -/
private lemma vp_sqrt4_mul (a b : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (Real.sqrt (a ^ 4 * b)) = a * Real.sqrt (Real.sqrt b) := by
  rw [Real.sqrt_mul (by positivity), show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

/-- `√√(A²S²) = √A·√S`. -/
private lemma vp_sqrt4_sq (A S : ℝ) (hA : 0 ≤ A) (hS : 0 ≤ S) :
    Real.sqrt (Real.sqrt (A ^ 2 * S ^ 2)) = Real.sqrt A * Real.sqrt S := by
  rw [← mul_pow, Real.sqrt_sq (by positivity), Real.sqrt_mul hA]

/-- `√S ≤ B` from `S ≤ B²`. -/
private lemma vp_sqrt_le {S B : ℝ} (hB : 0 ≤ B) (h : S ≤ B ^ 2) : Real.sqrt S ≤ B := by
  calc Real.sqrt S ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h
    _ = B := Real.sqrt_sq hB

/-- `c_a⁻¹|C_ab|⁴ = 𝔪²c_b²·c_aD_ab²`. -/
private lemma vp_C4 (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (a b : Site L) :
    (d.mass a)⁻¹ * ‖d.C a b‖ ^ 4 = (d.m * d.mass b) ^ 2 * (d.mass a * d.D a b ^ 2) := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have ha := (hc a).ne'
  have hb := (hc b).ne'
  have hm' := hm.ne'
  have e : ‖d.C a b‖ ^ 2 = d.m * d.mass a * d.mass b * d.D a b := by
    simp only [RespData.D]
    field_simp
  rw [show ‖d.C a b‖ ^ 4 = (‖d.C a b‖ ^ 2) ^ 2 by ring, e]
  field_simp

/-- The row pairing: `∑_k |μ_k||𝒯_kx||(𝒯v)_k| ≤ (√R/𝔪)·s_x J₀^{1/4}·√A‖v‖`. -/
private lemma vp_PL (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b) (hm : 0 < d.m)
    (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) {J₀ A R : ℝ}
    (hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J₀) (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (μ : Site L → ℂ) (hμ : ∑ k, d.mass k * ‖μ k‖ ^ 2 ≤ R / d.m ^ 2) (x : Site L)
    (v : Site L ⊕ Site L → ℂ) :
    ∑ k, ‖μ k‖ * ‖T (Sum.inl k) (Sum.inl x)‖ * ‖(T *ᵥ v) (Sum.inl k)‖ ≤
      Real.sqrt R / d.m * (Real.sqrt (d.m * d.mass x) * Real.sqrt (Real.sqrt J₀)) *
        (Real.sqrt A * Real.sqrt (∑ i, ‖v i‖ ^ 2)) := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  refine (vp_holder3 d.mass hc (fun k => ‖μ k‖) (fun k => ‖T (Sum.inl k) (Sum.inl x)‖)
    (fun k => ‖(T *ᵥ v) (Sum.inl k)‖)).trans ?_
  have h1 : Real.sqrt (∑ k, d.mass k * ‖μ k‖ ^ 2) ≤ Real.sqrt R / d.m := by
    refine (Real.sqrt_le_sqrt hμ).trans (le_of_eq ?_)
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hm.le]
  have h2 : Real.sqrt (Real.sqrt (∑ k, (d.mass k)⁻¹ * ‖T (Sum.inl k) (Sum.inl x)‖ ^ 4)) ≤
      Real.sqrt (d.m * d.mass x) * Real.sqrt (Real.sqrt J₀) := by
    have hs : 0 ≤ d.m * d.mass x := (mul_pos hm (hc x)).le
    rw [← vp_sqrt4_mul _ _ (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
    simp only [hTC, vp_C4 hm hh hy]
    rw [← Finset.mul_sum, show Real.sqrt (d.m * d.mass x) ^ 4 = (d.m * d.mass x) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs]]
    refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hJ0 x)) (sq_nonneg _)
    exact Finset.sum_congr rfl fun k _ => by rw [hDs]
  have h3 : Real.sqrt (Real.sqrt (∑ k, (d.mass k)⁻¹ * ‖(T *ᵥ v) (Sum.inl k)‖ ^ 4)) ≤
      Real.sqrt A * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    rw [← vp_sqrt4_sq _ _ hA (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hL4 v))
  exact mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)) h3
    (Real.sqrt_nonneg _) (by positivity)

/-- The quadratic row pairing: `∑_k |μ_k||(𝒯v)_k|² ≤ (√R/𝔪)·A‖v‖²`. -/
private lemma vp_PL2 (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) {A R : ℝ} (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (μ : Site L → ℂ) (hμ : ∑ k, d.mass k * ‖μ k‖ ^ 2 ≤ R / d.m ^ 2)
    (v : Site L ⊕ Site L → ℂ) :
    ∑ k, ‖μ k‖ * ‖(T *ᵥ v) (Sum.inl k)‖ ^ 2 ≤ Real.sqrt R / d.m * (A * ∑ i, ‖v i‖ ^ 2) := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  refine (vp_holder2 d.mass hc (fun k => ‖μ k‖) (fun k => ‖(T *ᵥ v) (Sum.inl k)‖)).trans ?_
  have h1 : Real.sqrt (∑ k, d.mass k * ‖μ k‖ ^ 2) ≤ Real.sqrt R / d.m := by
    refine (Real.sqrt_le_sqrt hμ).trans (le_of_eq ?_)
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hm.le]
  have h2 : Real.sqrt (∑ k, (d.mass k)⁻¹ * ‖(T *ᵥ v) (Sum.inl k)‖ ^ 4) ≤ A * ∑ i, ‖v i‖ ^ 2 :=
    vp_sqrt_le (by positivity) ((hL4 v).trans (le_of_eq (by ring)))
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)

/-- The cell pairing: for fixed `k`, `(1 + ρ_kI)ⁿ∑_{x∈I}|μ_x||𝒯_xk||(𝒯w)_x|
≤ (√R/𝔪)·s_k J_n^{1/4}·√A‖w‖`. -/
private lemma vp_PLcell (G : CellGrid L) (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b)
    (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a)
    (n : ℕ) {Jn A R : ℝ}
    (hJn : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ Jn) (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (μ : Site L → ℂ) (hμ : ∑ x, d.mass x * ‖μ x‖ ^ 2 ≤ R / d.m ^ 2) (k : Site L)
    (I : Fin G.k₁ × Fin G.k₂) (w : Site L ⊕ Site L → ℂ) :
    (1 + rhoSet d (cellSet G I) k) ^ n *
        ∑ x ∈ cellSet G I, ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl k)‖ * ‖(T *ᵥ w) (Sum.inl x)‖ ≤
      Real.sqrt R / d.m * (Real.sqrt (d.m * d.mass k) * Real.sqrt (Real.sqrt Jn)) *
        (Real.sqrt A * Real.sqrt (∑ i, ‖w i‖ ^ 2)) := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  set P := (1 + rhoSet d (cellSet G I) k) ^ n with hP
  have hρ0 := detect_rhoSet_nonneg d (cellSet G I) k
  have hP0 : 0 ≤ P := pow_nonneg (by linarith) n
  have e : P * ∑ x ∈ cellSet G I, ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl k)‖ * ‖(T *ᵥ w) (Sum.inl x)‖ =
      ∑ x, (if x ∈ cellSet G I then ‖μ x‖ else 0) *
        (if x ∈ cellSet G I then P * ‖T (Sum.inl x) (Sum.inl k)‖ else 0) *
          ‖(T *ᵥ w) (Sum.inl x)‖ := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ cellSet G I),
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ cellSet G I) (fun x hx => by
        simp [(Finset.mem_filter.1 hx).2]), add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hx, ↓reduceIte]
    ring
  rw [e]
  refine (vp_holder3 d.mass hc _ _ _).trans ?_
  have h1 : Real.sqrt (∑ x, d.mass x * (if x ∈ cellSet G I then ‖μ x‖ else 0) ^ 2) ≤
      Real.sqrt R / d.m := by
    refine (Real.sqrt_le_sqrt ((Finset.sum_le_sum fun x _ => ?_).trans hμ)).trans (le_of_eq ?_)
    · split_ifs
      · exact le_rfl
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (hc x).le (sq_nonneg _)
    · rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hm.le]
  have h2 : Real.sqrt (Real.sqrt (∑ x, (d.mass x)⁻¹ *
      (if x ∈ cellSet G I then P * ‖T (Sum.inl x) (Sum.inl k)‖ else 0) ^ 4)) ≤
      Real.sqrt (d.m * d.mass k) * Real.sqrt (Real.sqrt Jn) := by
    have hs : 0 ≤ d.m * d.mass k := (mul_pos hm (hc k)).le
    rw [← vp_sqrt4_mul _ _ (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
    rw [show Real.sqrt (d.m * d.mass k) ^ 4 = (d.m * d.mass k) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs]]
    calc ∑ x, (d.mass x)⁻¹ * (if x ∈ cellSet G I then P * ‖T (Sum.inl x) (Sum.inl k)‖ else 0) ^ 4
        ≤ ∑ x, (d.m * d.mass k) ^ 2 * (d.mass x * (1 + d.rho k x) ^ (4 * n) * d.D k x ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with hx
          · rw [mul_pow, hTC, mul_left_comm, vp_C4 hm hh hy, hDs x k]
            have hle : P ^ 4 ≤ (1 + d.rho k x) ^ (4 * n) := by
              rw [hP, ← pow_mul, mul_comm n 4]
              exact pow_le_pow_left₀ (by linarith) (by linarith [detect_rhoSet_le d _ k x hx]) _
            have := mul_nonneg (hc x).le (sq_nonneg (d.D k x))
            calc P ^ 4 * ((d.m * d.mass k) ^ 2 * (d.mass x * d.D k x ^ 2)) ≤
                (1 + d.rho k x) ^ (4 * n) * ((d.m * d.mass k) ^ 2 * (d.mass x * d.D k x ^ 2)) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = _ := by ring
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
            have h1 := pow_nonneg (by linarith [detect_rho_nonneg d k x] : (0 : ℝ) ≤ 1 + d.rho k x)
              (4 * n)
            exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (hc x).le h1) (sq_nonneg _))
      _ ≤ (d.m * d.mass k) ^ 2 * Jn := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hJn k) (sq_nonneg _)
  have h3 : Real.sqrt (Real.sqrt (∑ x, (d.mass x)⁻¹ * ‖(T *ᵥ w) (Sum.inl x)‖ ^ 4)) ≤
      Real.sqrt A * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
    rw [← vp_sqrt4_sq _ _ hA (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hL4 w))
  exact mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)) h3
    (Real.sqrt_nonneg _) (by positivity)

end Pairing

/-! ### The bound of the cross kernels -/

section CoreBound

variable {d : RespData L} {G : CellGrid L} {T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ}
  {f : Site L → ℝ}

/-- `(f_i − f_x)² ≤ ℓ²(1 + ρ_ix^k)` and `(f_i − f_x)⁴ ≤ ℓ⁴(1 + ρ_ix^k)` for `k ≥ 4`. -/
private lemma vp_g_le {ℓ : ℝ} (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ}
    (hk : 4 ≤ k) (x : Site L) (i : Site L ⊕ Site L) :
    (f (twoSite i) - f x) ^ 2 ≤ ℓ ^ 2 * (1 + d.rho (twoSite i) x ^ k) ∧
      (f (twoSite i) - f x) ^ 4 ≤ ℓ ^ 4 * (1 + d.rho (twoSite i) x ^ k) := by
  have hr := detect_rho_nonneg d (twoSite i) x
  have h1 : |f (twoSite i) - f x| ≤ ℓ * d.rho (twoSite i) x := hf _ _
  have h2 : (f (twoSite i) - f x) ^ 2 ≤ ℓ ^ 2 * d.rho (twoSite i) x ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : (f (twoSite i) - f x) ^ 4 ≤ ℓ ^ 4 * d.rho (twoSite i) x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) h2 2
  exact ⟨h2.trans (mul_le_mul_of_nonneg_left (vp_pow_le _ hr (by omega)) (sq_nonneg _)),
    h4.trans (mul_le_mul_of_nonneg_left (vp_pow_le _ hr hk) (by positivity))⟩

/-- The norms of the vectors `v₁, …, v₄` of the cross kernel. -/
private lemma vp_norms (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    {ℓ : ℝ} (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 4 ≤ k)
    (x : Site L) :
    ∑ i, ‖variationPair_v1 f T x i‖ ^ 2 ≤ ℓ ^ 4 * variationPair_Wt d T k x ∧
      ∑ i, ‖variationPair_v2 f T x i‖ ^ 2 ≤ ℓ ^ 2 * variationPair_Wt d T k x ∧
      ∑ i, ‖variationPair_v3 f T x i‖ ^ 2 ≤ ℓ ^ 4 * variationPair_Wt d T k x ∧
      ∑ i, ‖variationPair_v4 f T x i‖ ^ 2 ≤ ℓ ^ 4 * variationPair_Wt d T k x := by
  have hv1 : ∑ i, ‖variationPair_v1 f T x i‖ ^ 2 ≤ ℓ ^ 4 * variationPair_Wt d T k x := by
    unfold variationPair_Wt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [variationPair_v1, variationPair_g, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]
    rw [abs_of_nonneg (sq_nonneg _), ← pow_mul]
    have := (vp_g_le hf hk x i).2
    have h0 := sq_nonneg ‖T i (Sum.inl x)‖
    calc (f (twoSite i) - f x) ^ (2 * 2) * ‖T i (Sum.inl x)‖ ^ 2 =
        (f (twoSite i) - f x) ^ 4 * ‖T i (Sum.inl x)‖ ^ 2 := by norm_num
      _ ≤ ℓ ^ 4 * (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  refine ⟨hv1, ?_, ?_, ?_⟩
  · unfold variationPair_Wt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [variationPair_v2, variationPair_g, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have := (vp_g_le hf hk x i).1
    have h0 := sq_nonneg ‖T i (Sum.inl x)‖
    nlinarith
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hv1
    have him : (T i (Sum.inl x)).im ^ 2 ≤ ‖T i (Sum.inl x)‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
    rw [variationPair_v3, Complex.norm_real, Real.norm_eq_abs, sq_abs, variationPair_v1, norm_mul,
      Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left him (sq_nonneg _)
  · set w : Site L ⊕ Site L → ℂ := fun j => ((variationPair_g f x j ^ 2 : ℝ) : ℂ) * T j (Sum.inl x)
    have e1 : ∑ i, ‖variationPair_v4 f T x i‖ ^ 2 = ∑ i, ‖(T *ᵥ w) i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp only [variationPair_v4, Complex.norm_conj, w]
    have e2 : ∑ i, ‖w i‖ ^ 2 = ∑ i, ‖variationPair_v1 f T x i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        simp only [variationPair_v1, norm_mul, Complex.norm_conj, w]
    rw [e1]
    exact (hcon w).trans (e2 ▸ hv1)

/-- The column of `𝒯` around a representative: `‖(f − f_o)𝒯e_x‖ ≤ 2ℓ(1 + κ)√W_x`. -/
private lemma vp_norm_go {ℓ κ : ℝ} (hℓ : 0 ≤ ℓ) (hκ : 0 ≤ κ)
    (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 4 ≤ k) (o x : Site L)
    (hox : d.rho o x ≤ κ) :
    ∑ i, ‖((f (twoSite i) - f o : ℝ) : ℂ) * T i (Sum.inl x)‖ ^ 2 ≤
      (2 * ℓ * (1 + κ)) ^ 2 * variationPair_Wt d T k x := by
  unfold variationPair_Wt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 := (vp_g_le hf hk x i).1
  have h2 : |f o - f x| ≤ ℓ * κ := (hf o x).trans (mul_le_mul_of_nonneg_left hox hℓ)
  have h3 : (f o - f x) ^ 2 ≤ (ℓ * κ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hr := pow_nonneg (detect_rho_nonneg d (twoSite i) x) k
  have h4 : (f (twoSite i) - f o) ^ 2 ≤ (2 * ℓ * (1 + κ)) ^ 2 * (1 + d.rho (twoSite i) x ^ k) := by
    have e : f (twoSite i) - f o = (f (twoSite i) - f x) - (f o - f x) := by ring
    rw [e]
    have h5 : ((f (twoSite i) - f x) - (f o - f x)) ^ 2 ≤
        2 * (f (twoSite i) - f x) ^ 2 + 2 * (f o - f x) ^ 2 := by
      nlinarith [sq_nonneg ((f (twoSite i) - f x) + (f o - f x))]
    have h6 : 2 * (ℓ * κ) ^ 2 ≤ 2 * (ℓ * κ) ^ 2 * (1 + d.rho (twoSite i) x ^ k) := by
      nlinarith [sq_nonneg (ℓ * κ)]
    nlinarith [sq_nonneg ℓ, sq_nonneg κ, mul_nonneg hℓ hκ]
  calc (f (twoSite i) - f o) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 ≤
      (2 * ℓ * (1 + κ)) ^ 2 * (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = _ := by ring

end CoreBound

/-! ### The summed cross kernels -/

section Core

variable {d : RespData L} {G : CellGrid L} {T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ}
  {f : Site L → ℝ}

/-- `√S ≤ B√W` from `S ≤ B²W`. -/
private lemma vp_sqrt_mul_le {S B W : ℝ} (hB : 0 ≤ B) (h : S ≤ B ^ 2 * W) :
    Real.sqrt S ≤ B * Real.sqrt W := by
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]

/-- `‖E_{≤q}𝒯̄E_q(f − f_o)𝒯e_x‖ ≤ 128·4^{−q}(1 + ρ_xo)⁴ℓ²√W_x`. -/
private lemma vp_Y1_norm
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k)
    (o x : Site L) (q : ℕ) :
    Real.sqrt (∑ i, ‖variationPair_Y1 d T f o x q i‖ ^ 2) ≤
      128 * ((1 : ℝ) / 4) ^ q * (1 + d.rho x o) ^ 4 * ℓ ^ 2 *
        Real.sqrt (variationPair_Wt d T k x) := by
  have h1 : ∑ i, ‖variationPair_Y1 d T f o x q i‖ ^ 2 ≤ (ℓ * 2 ^ (q + 1)) ^ 2 *
      ∑ b, ‖(if variationPair_sh d o b = q then ((f (twoSite b) - f o : ℝ) : ℂ) else 0) *
        T b (Sum.inl x)‖ ^ 2 := by
    unfold variationPair_Y1
    exact vp_mulTbar T hcon _ _ _ fun i => vp_ind_le d f ℓ hℓ hf o i (q + 1) _ fun h => by omega
  have h2 := vp_shell (d := d) (T := T) (f := f) (ℓ := ℓ) hℓ hf hk o x q
  have hρ := detect_rho_nonneg d x o
  refine (vp_sqrt_mul_le (by positivity) h1).trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [pow_succ, show ((1 : ℝ) / 4) ^ q = 2 ^ q * (1 / 8) ^ q by rw [← mul_pow]; norm_num]
  ring

/-- `‖E_{<p}𝒯̄E_p(f − f_o)𝒯e_j‖ ≤ 64·4^{−p}(1 + ρ_jo)⁴ℓ²√W_j`. -/
private lemma vp_W_norm
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k)
    (o j : Site L) (p : ℕ) :
    Real.sqrt (∑ i, ‖variationPair_W d T f o j p i‖ ^ 2) ≤
      64 * ((1 : ℝ) / 4) ^ p * (1 + d.rho j o) ^ 4 * ℓ ^ 2 *
        Real.sqrt (variationPair_Wt d T k j) := by
  have h1 : ∑ i, ‖variationPair_W d T f o j p i‖ ^ 2 ≤ (ℓ * 2 ^ p) ^ 2 *
      ∑ b, ‖(if variationPair_sh d o b = p then ((f (twoSite b) - f o : ℝ) : ℂ) else 0) *
        T b (Sum.inl j)‖ ^ 2 := by
    unfold variationPair_W
    exact vp_mulTbar T hcon _ _ _ fun i => vp_ind_le d f ℓ hℓ hf o i p _ fun h => by omega
  have h2 := vp_shell (d := d) (T := T) (f := f) (ℓ := ℓ) hℓ hf hk o j p
  have hρ := detect_rho_nonneg d j o
  refine (vp_sqrt_mul_le (by positivity) h1).trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [show ((1 : ℝ) / 4) ^ p = 2 ^ p * (1 / 8) ^ p by rw [← mul_pow]; norm_num]
  ring

/-- `𝒯(F_x𝒯̄F_x𝒯e_x)` split around a representative `o`, with the shells below `N`. -/
private lemma vp_v5_norm (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ)) (o x : Site L)
    (N : ℕ) (hN : ∀ b, variationPair_sh d o b < N) (k : Site L) :
    ‖(T *ᵥ variationPair_v5 f T x) (Sum.inl k)‖ ≤
      (∑ q ∈ Finset.range N, ‖(T *ᵥ variationPair_Y1 d T f o x q) (Sum.inl k)‖) +
      (∑ p ∈ Finset.range N, ‖(T *ᵥ variationPair_Y2 d T f o x p) (Sum.inl k)‖) +
      |f o - f x| * ‖(T *ᵥ fun i => ((f (twoSite i) - f o : ℝ) : ℂ) *
        (((T i (Sum.inl x)).im : ℝ) : ℂ)) (Sum.inl k)‖ +
      |f o - f x| * ‖(T *ᵥ fun i => ∑ j, starRingEnd ℂ (T i j) *
        (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x))) (Sum.inl k)‖ +
      |f o - f x| ^ 2 * ‖(T *ᵥ fun i => (((T i (Sum.inl x)).im : ℝ) : ℂ)) (Sum.inl k)‖ := by
  have hv : variationPair_v5 f T x = ((∑ q ∈ Finset.range N, variationPair_Y1 d T f o x q) +
      ∑ p ∈ Finset.range N, variationPair_Y2 d T f o x p) +
      ((f o - f x : ℝ) : ℂ) • (fun i => ((f (twoSite i) - f o : ℝ) : ℂ) *
        (((T i (Sum.inl x)).im : ℝ) : ℂ)) +
      ((f o - f x : ℝ) : ℂ) • (fun i => ∑ j, starRingEnd ℂ (T i j) *
        (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x))) +
      ((f o - f x : ℝ) : ℂ) ^ 2 • (fun i => (((T i (Sum.inl x)).im : ℝ) : ℂ)) := by
    rw [vp_v5_split T f hsym hopt o x, vp_Y_split d T f o x N hN]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hc : ‖((f o - f x : ℝ) : ℂ)‖ = |f o - f x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hv]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_pow, hc]))
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, hc]))
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, hc]))
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

/-- The cross kernels at a fixed column `x`, except the inner insertion `E_p𝒯̄E_{<p}`. -/
private lemma vp_row_x (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k) {J₀ A κ R : ℝ}
    (hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J₀) (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (hκ : 0 ≤ κ) (hcell : ∀ a b, G.cell a = G.cell b → d.rho a b ≤ κ) (μ : Site L → ℂ)
    (hμ : ∑ j, d.mass j * ‖μ j‖ ^ 2 ≤ R / d.m ^ 2) (x : Site L)
    (hWt : d.m * d.mass x ≤ variationPair_Wt d T k x) (N : ℕ)
    (hN : ∀ b, variationPair_sh d (variationPair_rep G (G.cell x)) b < N) :
    ∑ j, ‖μ j‖ * variationPair_kern f T j x ≤
      Real.sqrt R / d.m * ℓ ^ 2 * (2 * A + Real.sqrt (Real.sqrt J₀) * Real.sqrt A *
        (8 + 4 * (512 / 3 * (1 + κ) ^ 4 + 4 * κ * (1 + κ) + κ ^ 2))) *
          variationPair_Wt d T k x +
      4 * ∑ p ∈ Finset.range N, ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_Y2 d T f (variationPair_rep G (G.cell x)) x p) (Sum.inl j)‖ := by
  have h5 := fun j => vp_v5_norm (d := d) (f := f) hsym hopt (variationPair_rep G (G.cell x)) x
    N hN j
  have hrep := vp_rep_cell G x
  set o := variationPair_rep G (G.cell x) with ho
  have hox : d.rho x o ≤ κ := hcell x o hrep.symm
  have hc : |f o - f x| ≤ ℓ * κ :=
    (hf o x).trans (mul_le_mul_of_nonneg_left (hcell o x hrep) hℓ)
  have hk4 : 4 ≤ k := by omega
  obtain ⟨n1, n2, n3, n4⟩ := vp_norms (d := d) hcon hf hk4 x
  have ngo := vp_norm_go (T := T) hℓ hκ hf hk4 o x (hcell o x hrep)
  set z1 : Site L ⊕ Site L → ℂ := fun i => ((f (twoSite i) - f o : ℝ) : ℂ) *
    (((T i (Sum.inl x)).im : ℝ) : ℂ) with hz1
  set z2 : Site L ⊕ Site L → ℂ := fun i => ∑ j, starRingEnd ℂ (T i j) *
    (((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x)) with hz2
  set z3 : Site L ⊕ Site L → ℂ := fun i => (((T i (Sum.inl x)).im : ℝ) : ℂ) with hz3
  set W := variationPair_Wt d T k x with hW
  set P := Real.sqrt R / d.m with hP
  set B0 := Real.sqrt (Real.sqrt J₀) * Real.sqrt A with hB0
  have hP0 : 0 ≤ P := div_nonneg (Real.sqrt_nonneg _) hm.le
  have hB00 : 0 ≤ B0 := by positivity
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg
    (by linarith [pow_nonneg (detect_rho_nonneg d (twoSite i) x) k]) (sq_nonneg _)
  have hsW : Real.sqrt (d.m * d.mass x) * Real.sqrt W ≤ W :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hWt) (Real.sqrt_nonneg _)).trans
      (le_of_eq (Real.mul_self_sqrt hW0))
  have hPL : ∀ (v : Site L ⊕ Site L → ℂ) (B : ℝ), 0 ≤ B →
      Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ B * Real.sqrt W →
      ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * ‖(T *ᵥ v) (Sum.inl j)‖ ≤ P * B0 * B * W := by
    intro v B hB hv
    refine (vp_PL hTC hm hh hy hDs hJ0 hA hL4 μ hμ x v).trans ?_
    calc P * (Real.sqrt (d.m * d.mass x) * Real.sqrt (Real.sqrt J₀)) *
          (Real.sqrt A * Real.sqrt (∑ i, ‖v i‖ ^ 2))
        ≤ P * (Real.sqrt (d.m * d.mass x) * Real.sqrt (Real.sqrt J₀)) *
          (Real.sqrt A * (B * Real.sqrt W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
            (by positivity)
      _ = P * B0 * B * (Real.sqrt (d.m * d.mass x) * Real.sqrt W) := by rw [hB0]; ring
      _ ≤ P * B0 * B * W := mul_le_mul_of_nonneg_left hsW (by positivity)
  have hT2 : ∑ i, ‖T i (Sum.inl x)‖ ^ 2 ≤ W := Finset.sum_le_sum fun i _ =>
    le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [pow_nonneg (detect_rho_nonneg d (twoSite i) x) k])
  have hS1 := hPL _ (ℓ ^ 2) (sq_nonneg _)
    (vp_sqrt_mul_le (sq_nonneg _) (by rw [← pow_mul]; exact n1))
  have hS3 := hPL _ (ℓ ^ 2) (sq_nonneg _)
    (vp_sqrt_mul_le (sq_nonneg _) (by rw [← pow_mul]; exact n3))
  have hS4 := hPL _ (ℓ ^ 2) (sq_nonneg _)
    (vp_sqrt_mul_le (sq_nonneg _) (by rw [← pow_mul]; exact n4))
  have hS2 := (vp_PL2 hm hh hy hA hL4 μ hμ (variationPair_v2 f T x)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n2 hA) hP0)
  have nz1 : ∑ i, ‖z1 i‖ ^ 2 ≤ (2 * ℓ * (1 + κ)) ^ 2 * W := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) ngo
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hz1, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_im_le_norm _) (norm_nonneg _)
  have nz2 : ∑ i, ‖z2 i‖ ^ 2 ≤ (2 * ℓ * (1 + κ)) ^ 2 * W := by
    have := vp_mulTbar T hcon (fun _ => (1 : ℂ))
      (fun j => ((f (twoSite j) - f o : ℝ) : ℂ) * T j (Sum.inl x)) 1 (fun _ => by simp)
    simp only [one_mul, one_pow] at this
    exact this.trans ngo
  have nz3 : ∑ i, ‖z3 i‖ ^ 2 ≤ 1 ^ 2 * W := by
    rw [one_pow, one_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hT2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hz3, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  have hz1b := hPL z1 _ (by positivity) (vp_sqrt_mul_le (by positivity) nz1)
  have hz2b := hPL z2 _ (by positivity) (vp_sqrt_mul_le (by positivity) nz2)
  have hz3b := hPL z3 _ zero_le_one (vp_sqrt_mul_le zero_le_one nz3)
  have hc0 : 0 ≤ |f o - f x| := abs_nonneg _
  have hsum0 : ∀ v : Site L ⊕ Site L → ℂ,
      0 ≤ ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * ‖(T *ᵥ v) (Sum.inl j)‖ :=
    fun v => Finset.sum_nonneg fun j _ => by positivity
  have hz1' : ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * (|f o - f x| * ‖(T *ᵥ z1) (Sum.inl j)‖) ≤
      ℓ * κ * (P * B0 * (2 * ℓ * (1 + κ)) * W) := by
    rw [show ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * (|f o - f x| * ‖(T *ᵥ z1) (Sum.inl j)‖) =
        |f o - f x| * ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * ‖(T *ᵥ z1) (Sum.inl j)‖ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul hc hz1b (hsum0 _) (by positivity)
  have hz2' : ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * (|f o - f x| * ‖(T *ᵥ z2) (Sum.inl j)‖) ≤
      ℓ * κ * (P * B0 * (2 * ℓ * (1 + κ)) * W) := by
    rw [show ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * (|f o - f x| * ‖(T *ᵥ z2) (Sum.inl j)‖) =
        |f o - f x| * ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * ‖(T *ᵥ z2) (Sum.inl j)‖ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul hc hz2b (hsum0 _) (by positivity)
  have hz3' : ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
      (|f o - f x| ^ 2 * ‖(T *ᵥ z3) (Sum.inl j)‖) ≤ (ℓ * κ) ^ 2 * (P * B0 * 1 * W) := by
    rw [show ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        (|f o - f x| ^ 2 * ‖(T *ᵥ z3) (Sum.inl j)‖) =
        |f o - f x| ^ 2 * ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * ‖(T *ᵥ z3) (Sum.inl j)‖ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact mul_le_mul (pow_le_pow_left₀ hc0 hc 2) hz3b (hsum0 _) (by positivity)
  have hρ4 : (1 + d.rho x o) ^ 4 ≤ (1 + κ) ^ 4 :=
    pow_le_pow_left₀ (by linarith [detect_rho_nonneg d x o]) (by linarith) 4
  have hY1 : ∑ q ∈ Finset.range N, ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
      ‖(T *ᵥ variationPair_Y1 d T f o x q) (Sum.inl j)‖ ≤
        P * B0 * (512 / 3 * (1 + κ) ^ 4) * ℓ ^ 2 * W := by
    calc _ ≤ ∑ q ∈ Finset.range N,
          P * B0 * (128 * (1 + κ) ^ 4 * ℓ ^ 2 * W) * ((1 : ℝ) / 4) ^ q := by
          refine Finset.sum_le_sum fun q _ => (hPL _ (128 * ((1 : ℝ) / 4) ^ q * (1 + κ) ^ 4 * ℓ ^ 2)
            (by positivity) ?_).trans (le_of_eq (by ring))
          refine (vp_Y1_norm hcon hℓ hf hk o x q).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρ4 (by positivity)) (sq_nonneg _)) (Real.sqrt_nonneg _)
      _ = P * B0 * (128 * (1 + κ) ^ 4 * ℓ ^ 2 * W) * ∑ q ∈ Finset.range N, ((1 : ℝ) / 4) ^ q := by
          rw [Finset.mul_sum]
      _ ≤ P * B0 * (128 * (1 + κ) ^ 4 * ℓ ^ 2 * W) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (vp_geom N) (by positivity)
      _ = _ := by ring
  have hsp : ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
      ‖(T *ᵥ variationPair_v5 f T x) (Sum.inl j)‖ ≤
      (∑ q ∈ Finset.range N, ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_Y1 d T f o x q) (Sum.inl j)‖) +
      (∑ p ∈ Finset.range N, ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_Y2 d T f o x p) (Sum.inl j)‖) +
      (∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * (|f o - f x| * ‖(T *ᵥ z1) (Sum.inl j)‖)) +
      (∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ * (|f o - f x| * ‖(T *ᵥ z2) (Sum.inl j)‖)) +
      ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        (|f o - f x| ^ 2 * ‖(T *ᵥ z3) (Sum.inl j)‖) := by
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h5 j)
      (by positivity)).trans (le_of_eq ?_)
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N),
      Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  have e : ∑ j, ‖μ j‖ * variationPair_kern f T j x =
      4 * (∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_v1 f T x) (Sum.inl j)‖) +
      2 * (∑ j, ‖μ j‖ * ‖(T *ᵥ variationPair_v2 f T x) (Sum.inl j)‖ ^ 2) +
      2 * (∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_v3 f T x) (Sum.inl j)‖) +
      2 * (∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_v4 f T x) (Sum.inl j)‖) +
      4 * ∑ j, ‖μ j‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_v5 f T x) (Sum.inl j)‖ := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold variationPair_kern; ring
  rw [e]
  linear_combination 4 * hS1 + 2 * hS2 + 2 * hS3 + 2 * hS4 + 4 * hsp + 4 * hY1 + 4 * hz1' +
    4 * hz2' + 4 * hz3'

end Core

/-- The constant `K` of the summed cross kernels, from the bounds `J₀`, `J_n` of the
`D`-moments, the `ℓ² → L⁴(c)` constant `A`, the cell packing `Λ` and the cell diameter `κ`. -/
def variationPair_K (J₀ Jn A Λ κ : ℝ) : ℝ :=
  2 * A + Real.sqrt (Real.sqrt J₀) * Real.sqrt A *
    (8 + 4 * (512 / 3 * (1 + κ) ^ 4 + 4 * κ * (1 + κ) + κ ^ 2)) +
  4 * (Real.sqrt (Real.sqrt Jn) * Real.sqrt A * (256 / 3 * (1 + κ) ^ 4 * Λ))

section Core2

variable {d : RespData L} {G : CellGrid L} {T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ}
  {f : Site L → ℝ}

/-- The inner insertion `E_p𝒯̄E_{<p}` summed over the columns `x`, cell by cell. -/
private lemma vp_cell_j (hsym : ∀ i j, T i j = T j i)
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k) {n : ℕ} (hn : 8 ≤ n)
    {Jn A Λ κ R : ℝ}
    (hJn : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ Jn) (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (hκ : 0 ≤ κ)
    (hcell : ∀ a b, G.cell a = G.cell b → d.rho a b ≤ κ) (μ : Site L → ℂ)
    (hμ : ∑ x, d.mass x * ‖μ x‖ ^ 2 ≤ R / d.m ^ 2) (j : Site L) (p : ℕ) :
    ∑ x, ‖μ x‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
        ‖(T *ᵥ variationPair_Y2 d T f (variationPair_rep G (G.cell x)) x p) (Sum.inl j)‖ ≤
      Real.sqrt R / d.m * (Real.sqrt (Real.sqrt Jn) * Real.sqrt A) *
        (64 * (1 + κ) ^ 4 * ℓ ^ 2 * Λ) * ((1 : ℝ) / 4) ^ p *
        (Real.sqrt (d.m * d.mass j) * Real.sqrt (variationPair_Wt d T k j)) := by
  set Q := Real.sqrt R / d.m * (Real.sqrt (Real.sqrt Jn) * Real.sqrt A) *
    (64 * (1 + κ) ^ 4 * ℓ ^ 2) * ((1 : ℝ) / 4) ^ p *
    (Real.sqrt (d.m * d.mass j) * Real.sqrt (variationPair_Wt d T k j)) with hQ
  have hP0 : 0 ≤ Real.sqrt R / d.m := div_nonneg (Real.sqrt_nonneg _) hm.le
  have hQ0 : 0 ≤ Q := by positivity
  have hsum : ∀ x, ‖μ x‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
      ‖(T *ᵥ variationPair_Y2 d T f (variationPair_rep G (G.cell x)) x p) (Sum.inl j)‖ =
      ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl j)‖ *
      ‖(T *ᵥ variationPair_W d T f (variationPair_rep G (G.cell x)) j p) (Sum.inl x)‖ :=
    fun x => by rw [vp_Y2_W d T f hsym, hsym (Sum.inl j)]
  simp only [hsum]
  rw [← Finset.sum_fiberwise Finset.univ G.cell]
  have hI : ∀ I, ∑ x ∈ Finset.univ.filter (fun x => G.cell x = I), ‖μ x‖ *
      ‖T (Sum.inl x) (Sum.inl j)‖ *
      ‖(T *ᵥ variationPair_W d T f (variationPair_rep G (G.cell x)) j p) (Sum.inl x)‖ ≤
      Q * (1 / (1 + rhoSet d (cellSet G I) j) ^ 4) := by
    intro I
    have e : ∑ x ∈ Finset.univ.filter (fun x => G.cell x = I), ‖μ x‖ *
        ‖T (Sum.inl x) (Sum.inl j)‖ *
        ‖(T *ᵥ variationPair_W d T f (variationPair_rep G (G.cell x)) j p) (Sum.inl x)‖ =
        ∑ x ∈ cellSet G I, ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl j)‖ *
        ‖(T *ᵥ variationPair_W d T f (variationPair_rep G I) j p) (Sum.inl x)‖ :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]
    rw [e]
    set r := 1 + rhoSet d (cellSet G I) j with hr
    have hr1 : 1 ≤ r := by linarith [detect_rhoSet_nonneg d (cellSet G I) j]
    rcases (cellSet G I).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.sum_empty]; positivity
    obtain ⟨b, hb⟩ := hne
    have hbI : G.cell b = I := (Finset.mem_filter.1 hb).2
    set o := variationPair_rep G I with ho
    have hoI : G.cell o = I := by
      have := vp_rep_cell G b
      rw [hbI] at this
      exact this
    have ho_mem : o ∈ cellSet G I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hoI⟩
    have hjo : d.rho j o ≤ rhoSet d (cellSet G I) j + κ := by
      have h1 := detect_rhoSet_cell d {o} (cellSet G I) κ o (Finset.mem_singleton_self o) ho_mem
        (fun a ha b' hb' => hcell a b' (((Finset.mem_filter.1 ha).2).trans
          ((Finset.mem_filter.1 hb').2).symm)) j
      have h2 : rhoSet d {o} j = d.rho j o := by
        unfold rhoSet
        simp only [Finset.singleton_nonempty o, ↓reduceDIte, Finset.inf'_singleton]
      linarith
    have hjo' : 1 + d.rho j o ≤ r * (1 + κ) := by
      have := detect_rhoSet_nonneg d (cellSet G I) j
      nlinarith
    have hWn := vp_W_norm hcon hℓ hf hk o j p
    have hPLc := vp_PLcell G hTC hm hh hy hDs n hJn hA hL4 μ hμ j I
      (variationPair_W d T f o j p)
    have hS0 : 0 ≤ ∑ x ∈ cellSet G I, ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl j)‖ *
        ‖(T *ᵥ variationPair_W d T f o j p) (Sum.inl x)‖ :=
      Finset.sum_nonneg fun x _ => by positivity
    have h4 : (1 + d.rho j o) ^ 4 ≤ r ^ 4 * (1 + κ) ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [detect_rho_nonneg d j o]) hjo' 4
    have hb2 : r ^ n * ∑ x ∈ cellSet G I, ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl j)‖ *
        ‖(T *ᵥ variationPair_W d T f o j p) (Sum.inl x)‖ ≤ r ^ 4 * Q := by
      refine hPLc.trans ?_
      have hWn' : Real.sqrt (∑ i, ‖variationPair_W d T f o j p i‖ ^ 2) ≤
          64 * ((1 : ℝ) / 4) ^ p * (r ^ 4 * (1 + κ) ^ 4) * ℓ ^ 2 *
            Real.sqrt (variationPair_Wt d T k j) :=
        hWn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h4 (by positivity)) (sq_nonneg _)) (Real.sqrt_nonneg _))
      calc Real.sqrt R / d.m * (Real.sqrt (d.m * d.mass j) * Real.sqrt (Real.sqrt Jn)) *
            (Real.sqrt A * Real.sqrt (∑ i, ‖variationPair_W d T f o j p i‖ ^ 2)) ≤
          Real.sqrt R / d.m * (Real.sqrt (d.m * d.mass j) * Real.sqrt (Real.sqrt Jn)) *
            (Real.sqrt A * (64 * ((1 : ℝ) / 4) ^ p * (r ^ 4 * (1 + κ) ^ 4) * ℓ ^ 2 *
              Real.sqrt (variationPair_Wt d T k j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWn' (Real.sqrt_nonneg _))
            (by positivity)
        _ = r ^ 4 * Q := by rw [hQ]; ring
    have h8 : r ^ 4 * r ^ 4 ≤ r ^ n := by
      rw [← pow_add]; exact pow_le_pow_right₀ hr1 hn
    have hr4 : 0 < r ^ 4 := by positivity
    have h3 : r ^ 4 * (r ^ 4 * ∑ x ∈ cellSet G I, ‖μ x‖ * ‖T (Sum.inl x) (Sum.inl j)‖ *
        ‖(T *ᵥ variationPair_W d T f o j p) (Sum.inl x)‖) ≤ r ^ 4 * Q := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h8 hS0).trans hb2
    have h3' := le_of_mul_le_mul_left h3 hr4
    rw [mul_one_div, le_div_iff₀ hr4]
    linarith
  have hΛ0 : 0 ≤ Λ := (Finset.sum_nonneg fun U _ => by
    have := detect_rhoSet_nonneg d (cellSet G U) j; positivity).trans (hΛ j)
  calc _ ≤ ∑ I, Q * (1 / (1 + rhoSet d (cellSet G I) j) ^ 4) := Finset.sum_le_sum fun I _ => hI I
    _ = Q * ∑ I, 1 / (1 + rhoSet d (cellSet G I) j) ^ 4 := by rw [Finset.mul_sum]
    _ ≤ Q * Λ := mul_le_mul_of_nonneg_left (hΛ j) hQ0
    _ = _ := by rw [hQ]; ring

/-- (40.14) [ct:variation], the bound of the summed cross kernels:
`∑_k∑_x|μ_kx|·𝒦_kx ≤ (√R/𝔪)ℓ²K∑_xW_x` for a covariance `μ` with rows and columns
of `c`-weighted square sum at most `R/𝔪²`. -/
theorem variationPair_core (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k) {n : ℕ} (hn : 8 ≤ n)
    {J₀ Jn A Λ κ R : ℝ} (hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J₀)
    (hJn : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ Jn) (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (hκ : 0 ≤ κ)
    (hcell : ∀ a b, G.cell a = G.cell b → d.rho a b ≤ κ) (μ : Site L → Site L → ℂ)
    (hrow : ∀ x, ∑ j, d.mass j * ‖μ j x‖ ^ 2 ≤ R / d.m ^ 2)
    (hcol : ∀ j, ∑ x, d.mass x * ‖μ j x‖ ^ 2 ≤ R / d.m ^ 2)
    (hWt : ∀ x, d.m * d.mass x ≤ variationPair_Wt d T k x) :
    ∑ j, ∑ x, ‖μ j x‖ * variationPair_kern f T j x ≤
      Real.sqrt R / d.m * ℓ ^ 2 * variationPair_K J₀ Jn A Λ κ * ∑ x, variationPair_Wt d T k x := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ o b, variationPair_sh d o b < N := by
    refine ⟨Finset.univ.sup (fun pr : Site L × (Site L ⊕ Site L) =>
      variationPair_sh d pr.1 pr.2) + 1, fun o b => ?_⟩
    have := Finset.le_sup (f := fun pr : Site L × (Site L ⊕ Site L) =>
      variationPair_sh d pr.1 pr.2) (Finset.mem_univ (o, b))
    exact Nat.lt_succ_of_le this
  set P := Real.sqrt R / d.m with hP
  set Bn := Real.sqrt (Real.sqrt Jn) * Real.sqrt A with hBn
  have hP0 : 0 ≤ P := div_nonneg (Real.sqrt_nonneg _) hm.le
  have hBn0 : 0 ≤ Bn := by positivity
  have hΛ0 : 0 ≤ Λ := by
    obtain ⟨j⟩ : Nonempty (Site L) := inferInstance
    exact (Finset.sum_nonneg fun U _ => by
      have := detect_rhoSet_nonneg d (cellSet G U) j; positivity).trans (hΛ j)
  have hW0 : ∀ x, 0 ≤ variationPair_Wt d T k x := fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (by linarith [pow_nonneg (detect_rho_nonneg d (twoSite i) x) k]) (sq_nonneg _)
  have hsW : ∀ x, Real.sqrt (d.m * d.mass x) * Real.sqrt (variationPair_Wt d T k x) ≤
      variationPair_Wt d T k x := fun x =>
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hWt x)) (Real.sqrt_nonneg _)).trans
      (le_of_eq (Real.mul_self_sqrt (hW0 x)))
  rw [Finset.sum_comm]
  have hrowx := fun x => vp_row_x (G := G) hsym hopt hcon hTC hm hh hy hDs hℓ hf hk hJ0 hA hL4
    hκ hcell (fun j => μ j x) (hrow x) x (hWt x) N (hN _)
  refine (Finset.sum_le_sum fun x _ => hrowx x).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hY2 : ∑ x, ∑ p ∈ Finset.range N, ∑ j, ‖μ j x‖ * ‖T (Sum.inl j) (Sum.inl x)‖ *
      ‖(T *ᵥ variationPair_Y2 d T f (variationPair_rep G (G.cell x)) x p) (Sum.inl j)‖ ≤
      P * Bn * (256 / 3 * (1 + κ) ^ 4 * Λ) * ℓ ^ 2 * ∑ x, variationPair_Wt d T k x := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    calc _ ≤ ∑ p ∈ Finset.range N, ∑ j, P * Bn * (64 * (1 + κ) ^ 4 * ℓ ^ 2 * Λ) *
          ((1 : ℝ) / 4) ^ p * (Real.sqrt (d.m * d.mass j) *
            Real.sqrt (variationPair_Wt d T k j)) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ =>
            vp_cell_j hsym hcon hTC hm hh hy hDs hℓ hf hk hn hJn hA hL4 hΛ hκ hcell (μ j)
              (hcol j) j p
      _ ≤ ∑ p ∈ Finset.range N, ∑ j, P * Bn * (64 * (1 + κ) ^ 4 * ℓ ^ 2 * Λ) *
          ((1 : ℝ) / 4) ^ p * variationPair_Wt d T k j :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hsW j) (by positivity)
      _ = P * Bn * (64 * (1 + κ) ^ 4 * ℓ ^ 2 * Λ) * (∑ x, variationPair_Wt d T k x) *
          ∑ p ∈ Finset.range N, ((1 : ℝ) / 4) ^ p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ P * Bn * (64 * (1 + κ) ^ 4 * ℓ ^ 2 * Λ) * (∑ x, variationPair_Wt d T k x) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (vp_geom N)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hW0 x))
      _ = _ := by ring
  have hWs0 : 0 ≤ ∑ x, variationPair_Wt d T k x := Finset.sum_nonneg fun x _ => hW0 x
  simp only [hP, hBn, variationPair_K] at hY2 ⊢
  linear_combination 4 * hY2
end Core2

/-! ### The sum of the second variations -/

section SumBound

variable {d : RespData L} {G : CellGrid L} {T : Matrix (Site L ⊕ Site L) (Site L ⊕ Site L) ℂ}
  {f : Site L → ℝ}

/-- (40.14) [ct:variation], the second variations along `D_j + u_j` against those along
`D_j = c_jδ_j`: `∑_j(½D²_{D_j+u_j}𝓔_f − ½D²_{D_j}𝓔_f) ≤
(ℓ²/𝔪)(√R·K + 14C)∑_xW_x` when `μ_jx = c_ju_j(x)` has rows and columns of `c`-weighted
square sum at most `R/𝔪²` and `∑_j|u_j(x)|² ≤ C/𝔪`. -/
theorem variationPair_sum (hsym : ∀ i j, T i j = T j i)
    (hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ))
    (hcon : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2)
    (hTC : ∀ a b, T (Sum.inl a) (Sum.inl b) = d.C a b) (hm : 0 < d.m) (hh : 0 < d.h)
    (hy : ∀ a, 0 < d.y a) (hDs : ∀ a b, d.D a b = d.D b a) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hf : ∀ a b, |f a - f b| ≤ ℓ * d.rho a b) {k : ℕ} (hk : 8 ≤ k) {n : ℕ} (hn : 8 ≤ n)
    {J₀ Jn A Λ κ R C₅ : ℝ} (hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J₀)
    (hJn : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ Jn) (hA : 0 ≤ A)
    (hL4 : ∀ v : Site L ⊕ Site L → ℂ, ∑ b, (d.mass b)⁻¹ * ‖(T *ᵥ v) (Sum.inl b)‖ ^ 4 ≤
      A ^ 2 * (∑ i, ‖v i‖ ^ 2) ^ 2)
    (hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Λ) (hκ : 0 ≤ κ)
    (hcell : ∀ a b, G.cell a = G.cell b → d.rho a b ≤ κ) (c : Site L → ℝ)
    (u : Site L → Site L → ℂ)
    (hrow : ∀ x, ∑ j, d.mass j * ‖(c j : ℂ) * u j x‖ ^ 2 ≤ R / d.m ^ 2)
    (hcol : ∀ j, ∑ x, d.mass x * ‖(c j : ℂ) * u j x‖ ^ 2 ≤ R / d.m ^ 2)
    (hu : ∀ x, ∑ j, ‖u j x‖ ^ 2 ≤ C₅ / d.m)
    (hWt : ∀ x, d.m * d.mass x ≤ variationPair_Wt d T k x) :
    ∑ j, (variation_halfD2 T (variationPair_dir j (c j) + u j) f -
        variation_halfD2 T (variationPair_dir j (c j)) f) ≤
      ℓ ^ 2 / d.m * (Real.sqrt R * variationPair_K J₀ Jn A Λ κ + 14 * C₅) *
        ∑ x, variationPair_Wt d T k x := by
  have h1 : ∀ j, variation_halfD2 T (variationPair_dir j (c j) + u j) f -
      variation_halfD2 T (variationPair_dir j (c j)) f ≤
      (∑ x, ‖(c j : ℂ) * u j x‖ * variationPair_kern f T j x) +
        14 * ∑ x, ‖u j x‖ ^ 2 * variationPair_N f T x := fun j => by
    have e1 := abs_le.1 (variationPair_cross_le (f := f) (T := T) hsym hopt j (c j) (u j))
    have e2 := abs_le.1 (variationPair_halfD2_le (f := f) (T := T) hsym hopt hcon (u j))
    linarith [e1.2, e2.2]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib]
  have hcore := variationPair_core (G := G) hsym hopt hcon hTC hm hh hy hDs hℓ hf hk hn hJ0 hJn
    hA hL4 hΛ hκ hcell (fun j x => (c j : ℂ) * u j x) hrow hcol hWt
  have hk4 : 4 ≤ k := by omega
  have hC5 : 0 ≤ C₅ / d.m := by
    obtain ⟨x⟩ : Nonempty (Site L) := inferInstance
    exact (Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hu x)
  have hN : ∑ j, 14 * ∑ x, ‖u j x‖ ^ 2 * variationPair_N f T x ≤
      14 * (C₅ / d.m * ℓ ^ 2 * ∑ x, variationPair_Wt d T k x) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    have hN0 : 0 ≤ variationPair_N f T x := Finset.sum_nonneg fun i _ => by positivity
    have hNW : variationPair_N f T x ≤ ℓ ^ 2 * variationPair_Wt d T k x := by
      unfold variationPair_N variationPair_Wt
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (f (twoSite i) - f x) ^ 2 * ‖T i (Sum.inl x)‖ ^ 2 ≤
          ℓ ^ 2 * (1 + d.rho (twoSite i) x ^ k) * ‖T i (Sum.inl x)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (vp_g_le hf hk4 x i).1 (sq_nonneg _)
        _ = _ := by ring
    calc (∑ j, ‖u j x‖ ^ 2) * variationPair_N f T x ≤ C₅ / d.m * variationPair_N f T x :=
          mul_le_mul_of_nonneg_right (hu x) hN0
      _ ≤ C₅ / d.m * (ℓ ^ 2 * variationPair_Wt d T k x) := mul_le_mul_of_nonneg_left hNW hC5
      _ = _ := by ring
  linear_combination hcore + hN

end SumBound

/-! ### The regularized state -/

section Resp

variable (d : RespData L)

/-- `|𝒬_wk| = c_k D_wk`. -/
private lemma vp_Qd_norm (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (w k : Site L) :
    ‖d.Qd w k‖ = d.mass k * d.D w k := by
  have hβ : d.β = d.m * d.h := by simp only [RespData.h]; field_simp
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hC : ‖d.C w k‖ ^ 2 = d.β ^ 2 * d.y w * d.y k * ‖d.G w k‖ ^ 2 := by
    simp only [RespData.C, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hy w).le, Real.sq_sqrt (hy k).le]
    ring
  have hyw := (hy w).ne'
  have hyk := (hy k).ne'
  simp only [RespData.Qd, Matrix.of_apply, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hβ0, abs_of_pos (div_pos (hy k) (hy w))]
  simp only [RespData.D, RespData.mass]
  rw [hC, hβ]
  have := hm.ne'
  have := hh.ne'
  field_simp

/-- `D_ab = D_ba` for a symmetric `G`. -/
private lemma vp_D_symm (hGs : ∀ i k, d.G k i = d.G i k) (a b : Site L) :
    d.D a b = d.D b a := by
  simp only [RespData.D, RespData.C, Matrix.of_apply, hGs a b]
  ring_nf

/-- The active block of `𝒯` is `C`. -/
private lemma vp_TC (Y δ : ℝ) (a : Site L → ℝ) (hβ : 0 ≤ d.β) (x z : Site L) :
    ctTwo Y δ a d (Sum.inl x) (Sum.inl z) = d.C x z := by
  simp only [ctTwo, twoW, twoSite, RespData.C, Matrix.of_apply, Sum.elim_inl, id]
  rw [Real.sqrt_mul hβ, Real.sqrt_mul hβ]
  have h : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  push_cast
  linear_combination ((Real.sqrt (d.y x) : ℂ) * d.G x z * (Real.sqrt (d.y z) : ℂ)) * h

/-- The columns of `μ_kx = −u_k(x)/√(𝔪c_k)`: `∑_x c_x|μ_kx|² ≤ q'²J₀/𝔪²`, by duality from the
bound `q'` of `𝒮ᵀ` in the `√(βy²)`-weights. -/
private lemma vp_col (hm : 0 < d.m) (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a)
    (hDs : ∀ a b, d.D a b = d.D b a) {q' J₀ : ℝ} (hq' : 0 ≤ q')
    (hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ J₀)
    (h4 : ∀ b : Site L → ℂ, ∑ j, ‖∑ x, b x * d.ξ j x‖ ^ 2 ≤
      q' ^ 2 * ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2)) (k : Site L) :
    ∑ x, d.mass x * ‖((-(1 / Real.sqrt (d.m * d.mass k)) : ℝ) : ℂ) * d.u k x‖ ^ 2 ≤
      q' ^ 2 * J₀ / d.m ^ 2 := by
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hβ : ∀ a, d.β * d.y a ^ 2 = d.m * d.mass a := fun a => by
    simp only [RespData.mass, RespData.h]; field_simp
  have hs : ∀ a, 0 < Real.sqrt (d.m * d.mass a) := fun a => Real.sqrt_pos.2 (mul_pos hm (hc a))
  have hs2 : ∀ a, Real.sqrt (d.m * d.mass a) ^ 2 = d.m * d.mass a := fun a =>
    Real.sq_sqrt (mul_pos hm (hc a)).le
  set V : Site L → ℂ := fun x => ∑ w, d.S x w * d.Qd w k with hV
  have hZ : ∀ j (v : Site L → ℂ), ∑ z, v z * d.Zdir j z =
      v j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
    intro j v
    simp [RespData.Zdir]
  have hu : ∀ x, d.u k x = -(V x * ((1 / Real.sqrt (d.m * d.mass k) : ℝ) : ℂ)) := fun x => by
    simp only [RespData.u, Pi.neg_apply, Matrix.mulVec, dotProduct, hZ, hV, Matrix.mul_apply]
  have hξ : ∀ j x, d.ξ j x = d.S x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) :=
    fun j x => by simp only [RespData.ξ, Matrix.mulVec, dotProduct, hZ]
  set X := ∑ x, d.m * d.mass x * ‖V x‖ ^ 2 with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun x _ => by have := hc x; positivity
  set b : Site L → ℂ := fun x => ((d.m * d.mass x : ℝ) : ℂ) * starRingEnd ℂ (V x) with hb
  have hbV : ((X : ℝ) : ℂ) = ∑ x, b x * V x := by
    rw [hX]; push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hb]; simp only
    rw [mul_assoc (((d.m * d.mass x : ℝ)) : ℂ), Complex.conj_mul']
    push_cast
    ring
  have hswap : ∑ x, b x * V x = ∑ w, (∑ x, b x * d.ξ w x) *
      (((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k := by
    simp only [hV, hξ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    have h1 : ((1 / Real.sqrt (d.m * d.mass w) : ℝ) : ℂ) *
        ((Real.sqrt (d.m * d.mass w) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel (hs w).ne', Complex.ofReal_one]
    linear_combination (-(b x * d.S x w * d.Qd w k)) * h1
  have hα : ∑ w, ‖∑ x, b x * d.ξ w x‖ ^ 2 ≤ q' ^ 2 * X := by
    refine (h4 b).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hβ x, hb]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    rw [abs_of_pos hm, abs_of_pos (hc x)]
    have := (mul_pos hm (hc x)).ne'
    field_simp
  have hγ : ∑ w, ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖ ^ 2 ≤
      d.m * d.mass k ^ 2 * J₀ := by
    calc ∑ w, ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖ ^ 2 =
        d.m * d.mass k ^ 2 * ∑ w, d.mass w * d.D k w ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs w), mul_pow, hs2,
            vp_Qd_norm d hm hh hy, hDs w k]
          ring
      _ ≤ d.m * d.mass k ^ 2 * J₀ :=
          mul_le_mul_of_nonneg_left (hJ0 k) (by have := hc k; positivity)
  have hXle : X ≤ q' * Real.sqrt X * Real.sqrt (d.m * d.mass k ^ 2 * J₀) := by
    have e : X = ‖((X : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    refine (le_of_eq e).trans ?_
    rw [hbV, hswap]
    refine (norm_sum_le _ _).trans ?_
    have hcs := vp_cs (fun w => ‖∑ x, b x * d.ξ w x‖)
      (fun w => ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖)
    calc ∑ w, ‖(∑ x, b x * d.ξ w x) * (((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖
        = ∑ w, ‖∑ x, b x * d.ξ w x‖ * ‖(((Real.sqrt (d.m * d.mass w)) : ℝ) : ℂ) * d.Qd w k‖ :=
          Finset.sum_congr rfl fun w _ => by rw [mul_assoc, norm_mul]
      _ ≤ _ := hcs
      _ ≤ Real.sqrt (q' ^ 2 * X) * Real.sqrt (d.m * d.mass k ^ 2 * J₀) :=
          mul_le_mul (Real.sqrt_le_sqrt hα) (Real.sqrt_le_sqrt hγ) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = q' * Real.sqrt X * Real.sqrt (d.m * d.mass k ^ 2 * J₀) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq']
  have hX2 : X ≤ q' ^ 2 * (d.m * d.mass k ^ 2 * J₀) := by
    rcases (Real.sqrt_nonneg X).eq_or_lt with h0 | hpos
    · rw [eq_comm, Real.sqrt_eq_zero hX0] at h0
      rw [h0]
      have := hc k
      have hJ00 : 0 ≤ J₀ := (Finset.sum_nonneg fun b _ =>
        mul_nonneg (hc b).le (sq_nonneg _)).trans (hJ0 k)
      positivity
    · have h1 : Real.sqrt X ≤ q' * Real.sqrt (d.m * d.mass k ^ 2 * J₀) := by
        have := Real.mul_self_sqrt hX0
        nlinarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt] at h2
      · exact h2
      · have := hc k
        have hJ00 : 0 ≤ J₀ := (Finset.sum_nonneg fun b _ =>
          mul_nonneg (hc b).le (sq_nonneg _)).trans (hJ0 k)
        positivity
  have hterm : ∀ x, d.mass x * ‖((-(1 / Real.sqrt (d.m * d.mass k)) : ℝ) : ℂ) * d.u k x‖ ^ 2 =
      d.m * d.mass x * ‖V x‖ ^ 2 / (d.m * (d.m * d.mass k) ^ 2) := fun x => by
    simp only [hu x, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.2 (hs k))]
    rw [mul_pow, mul_pow, div_pow, one_pow, hs2 k]
    have := hm.ne'
    have := (hc k).ne'
    field_simp
  simp only [hterm, ← Finset.sum_div]
  rw [← hX, div_le_div_iff₀ (by have := hc k; positivity) (by positivity)]
  have := hc k
  calc X * d.m ^ 2 ≤ q' ^ 2 * (d.m * d.mass k ^ 2 * J₀) * d.m ^ 2 :=
        mul_le_mul_of_nonneg_right hX2 (by positivity)
    _ = q' ^ 2 * J₀ * (d.m * (d.m * d.mass k) ^ 2) := by ring

/-- The packing of the cells around a site (§7.2.1 at `α = 1`, `B = {b}`). -/
private lemma vp_pack (G : CellGrid L) {κm κp : ℝ} (hG : G.Comparable κm κp (1 / Real.sqrt d.h))
    (b : Site L) :
    ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤
      ∑ I, (⨅ x : {x // G.cell x = I}, (1 + 1 * rhoSet d {b} x)) ^ (-(4 : ℝ)) := by
  refine Finset.sum_le_sum fun U _ => ?_
  obtain ⟨a1, len1, hl1, -, hiff1, -⟩ := hG.1 U.1
  obtain ⟨a2, len2, hl2, -, hiff2, -⟩ := hG.2 U.2
  have hx0 : G.cell (a1, a2) = U := by
    simp only [CellGrid.cell]
    rw [(hiff1 a1).2 (by simp [hl1]), (hiff2 a2).2 (by simp [hl2])]
  have hne : (cellSet G U).Nonempty := ⟨(a1, a2), Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
  obtain ⟨x0, hx0m, hx0e⟩ := Finset.exists_mem_eq_inf' hne (d.rho b)
  have hrs : rhoSet d (cellSet G U) b = d.rho b x0 := by
    unfold rhoSet
    simp only [hne, ↓reduceDIte]
    exact hx0e
  have hx0c : G.cell x0 = U := (Finset.mem_filter.1 hx0m).2
  have hrs1 : rhoSet d {b} x0 = d.rho b x0 := by
    unfold rhoSet
    simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton]
    exact detect_rho_comm d x0 b
  set M := ⨅ x : {x // G.cell x = U}, (1 + 1 * rhoSet d {b} x) with hM
  have hM1 : 1 ≤ M := by
    have : Nonempty {x // G.cell x = U} := ⟨⟨x0, hx0c⟩⟩
    exact le_ciInf fun x => by have := detect_rhoSet_nonneg d {b} x; linarith
  have hMle : M ≤ 1 + rhoSet d (cellSet G U) b := by
    refine (ciInf_le (Finite.bddBelow_range _) ⟨x0, hx0c⟩).trans (le_of_eq ?_)
    simp only [one_mul, hrs1, hrs]
  have e : M ^ (-(4 : ℝ)) = 1 / M ^ 4 := by
    rw [Real.rpow_neg (by linarith), one_div]
    norm_cast
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hMle 4)

/-- `∑_b c_b(1 + ρ_ab)^{4n}D_ab² ≤ 2^{4n}(J₀ + J_{2n})`. -/
private lemma vp_Jn (hh : 0 < d.h) (hy : ∀ a, 0 < d.y a) (n : ℕ) {Cn : ℝ}
    (hJ : d.J 0 + d.J (2 * n) ≤ Cn) (a : Site L) :
    ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ 2 ^ (4 * n) * Cn := by
  have hc : ∀ b, 0 ≤ d.mass b := fun b => (mul_pos hh (pow_pos (hy b) 2)).le
  have h0 : ∑ b, d.mass b * d.D a b ^ 2 ≤ d.J 0 := by
    unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) a)
    simp
  have h2 : ∑ b, d.mass b * d.rho a b ^ (4 * n) * d.D a b ^ 2 ≤ d.J (2 * n) := by
    unfold RespData.J
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) a)
    simp only [show 2 * (2 * n) = 4 * n by ring]
  calc ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤
      ∑ b, 2 ^ (4 * n) * (d.mass b * d.D a b ^ 2 +
        d.mass b * d.rho a b ^ (4 * n) * d.D a b ^ 2) := Finset.sum_le_sum fun b _ => by
        have h1 := vp_one_add_pow (d.rho a b) (detect_rho_nonneg d a b) (4 * n)
        have h3 := mul_nonneg (hc b) (sq_nonneg (d.D a b))
        calc d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 =
            (1 + d.rho a b) ^ (4 * n) * (d.mass b * d.D a b ^ 2) := by ring
          _ ≤ 2 ^ (4 * n) * (1 + d.rho a b ^ (4 * n)) * (d.mass b * d.D a b ^ 2) :=
              mul_le_mul_of_nonneg_right h1 h3
          _ = _ := by ring
    _ = 2 ^ (4 * n) * ((∑ b, d.mass b * d.D a b ^ 2) +
        ∑ b, d.mass b * d.rho a b ^ (4 * n) * d.D a b ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ (4 * n) * Cn := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Resp

/-! ### The variation bound -/

/-- (40.14) [ct:variation], the second variations: where the regularized
tests hold, `∑_k(½D²_{−ξ_k}𝓔_f − ½D²_{−Z_k}𝓔_f) ≤ C₂V(1 + J)` for every `f` that is
`1`-Lipschitz for the torus distance, with `−ξ_k = −Z_k + u_k`. -/
theorem variationPair_bound (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      CtRegTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ∑ j, (variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
            (-(ctSt Y E δ γ v₀ a s Z).ξ j) f -
          variation_halfD2 (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))
            (-(ctSt Y E δ γ v₀ a s Z).Zdir j) f) ≤
          Cst * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) := by
  obtain ⟨C1, hC1, hD⟩ := ct_drift q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨C2, hC2, hJ⟩ := ct_joint q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨Cp, hCp, hpack⟩ := probe_cellPacking κm κp 1 4 hκ (by norm_num)
  have hκp : 0 ≤ κp := hκ.1.le.trans hκ.2
  have hCn := hC.2
  have hq1 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.2 (by linarith [hq.2])
  set Jn : ℝ := 2 ^ (4 * n) * Cn with hJn
  set A : ℝ := Cn * ((1 + Cp) / 2 * Real.sqrt ((1 + Cp) / 2)) with hA
  set R : ℝ := C1 + ((1 - q)⁻¹) ^ 2 * Jn with hR
  have hJn0 : 0 < Jn := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hK0 : 0 ≤ variationPair_K Jn Jn A Cp κp := by unfold variationPair_K; positivity
  refine ⟨(Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) * C2, by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  obtain ⟨-, -, -, hv4, hv5, -⟩ := hD L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT
    hG hL
  have hJ' := hJ L Y E δ γ s env (v₀ + Y⁻¹ • Z) a G hY hδ hγ hγ1 hs ha hT hG hL
  obtain ⟨hTs, hIm, -, hcon, hcol⟩ := ct_full Y E δ γ s (v₀ + Y⁻¹ • Z) a hY hδ hγ ha
  obtain ⟨-, -, -, hT4, hCW⟩ := hT
  set d := ctSt Y E δ γ v₀ a s Z with hd
  set T := ctTwo Y δ a d with hTdef
  obtain ⟨-, -, hy, hGs, -, hdet⟩ := regResponse_facts Y E δ γ v₀ a hY hδ hγ ha (Z, s)
  have hy' : ∀ x, 0 < d.y x := hy
  have hdet' : IsUnit (1 - d.Qd).det := hdet
  have hm0 : 0 < d.m := by change 0 < 1 / γ; positivity
  have hβ0 : 0 < d.β := mul_pos hγ (Real.exp_pos _)
  have hh0 : 0 < d.h := by simp only [RespData.h]; positivity
  have hmh : d.m * d.h = d.β := by simp only [RespData.h]; field_simp
  have hc : ∀ x, 0 < d.mass x := fun x => mul_pos hh0 (pow_pos (hy' x) 2)
  have hsym : ∀ i j, T i j = T j i := fun i j => by
    have h := congrFun (congrFun hTs j) i
    rw [Matrix.transpose_apply] at h
    exact h
  have hopt : ∀ i j, ∑ l, starRingEnd ℂ (T l i) * T l j = ((T i j).im : ℂ) := by
    intro i j
    have := congrFun (congrFun hIm i) j
    simp only [of_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def] at this
    exact this.symm
  have hcon' : ∀ u : Site L ⊕ Site L → ℂ, ∑ i, ‖(T *ᵥ u) i‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := hcon
  have hcol' : ∀ x, ∑ i, ‖T i (Sum.inl x)‖ ^ 2 = d.β * d.y x ^ 2 := hcol
  have hv4' : ∀ b : Site L → ℂ, ∑ j, ‖∑ x, b x * d.ξ j x‖ ^ 2 ≤
      (1 - q)⁻¹ ^ 2 * ∑ x, ‖b x‖ ^ 2 / (d.β * d.y x ^ 2) := hv4
  have hv5' : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ C1 / d.m := hv5
  have hDs := vp_D_symm d hGs
  have hTC : ∀ x z, T (Sum.inl x) (Sum.inl z) = d.C x z := vp_TC d Y δ a hβ0.le
  have hG' : G.Comparable κm κp (1 / Real.sqrt d.h) := hG
  have hcell : ∀ a b, G.cell a = G.cell b → d.rho a b ≤ κp := fun a' b' h =>
    detect_cell_diam d G κm κp hG' hh0 a' b' h
  have hΛ : ∀ b, ∑ U, 1 / (1 + rhoSet d (cellSet G U) b) ^ 4 ≤ Cp := fun b => by
    refine (vp_pack d G hG' b).trans ((hpack L d G {b} 1 hh0 (Finset.singleton_nonempty b)
      one_pos le_rfl hG' fun a' ha' b' hb' => ?_).trans (by simp))
    rw [Finset.mem_singleton] at ha' hb'
    simp [ha', hb', RespData.rho, torusDist_self]
  have hJnb : ∀ a, ∑ b, d.mass b * (1 + d.rho a b) ^ (4 * n) * d.D a b ^ 2 ≤ Jn :=
    vp_Jn d hh0 hy' n hT4
  have hJ0 : ∀ a, ∑ b, d.mass b * d.D a b ^ 2 ≤ Jn := fun a' =>
    le_trans (Finset.sum_le_sum fun b _ => by
      have := mul_nonneg (hc b).le (sq_nonneg (d.D a' b))
      have h1 : 1 ≤ (1 + d.rho a' b) ^ (4 * n) :=
        one_le_pow₀ (by linarith [detect_rho_nonneg d a' b])
      nlinarith) (hJnb a')
  have hL4 := variationPair_L4 (d := d) (G := G) T hsym hopt hTC hh0 hy' n (by omega) hCn.le
    hCW hΛ
  have hℓ0 : 0 ≤ 1 / Real.sqrt d.h := by positivity
  have hfl : ∀ a b, |f a - f b| ≤ 1 / Real.sqrt d.h * d.rho a b := fun a' b' => by
    have e : 1 / Real.sqrt d.h * d.rho a' b' = torusDist a' b' := by
      simp only [RespData.rho]
      have := (Real.sqrt_pos.2 hh0).ne'
      field_simp
    rw [e]
    exact hf a' b'
  have hS : d.S = 1 + d.S * d.Qd := by
    have h1 : d.S * (1 - d.Qd) = 1 := Matrix.nonsing_inv_mul _ hdet'
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    rw [← h1]
    abel
  have hZ : ∀ j, -d.Zdir j = variationPair_dir j (-(1 / Real.sqrt (d.m * d.mass j))) :=
    fun j => by
      funext x
      simp only [Pi.neg_apply, RespData.Zdir, variationPair_dir]
      split_ifs <;> simp
  have hξ : ∀ j, -d.ξ j =
      variationPair_dir j (-(1 / Real.sqrt (d.m * d.mass j))) + d.u j := fun j => by
    have e : d.ξ j = d.Zdir j - d.u j := by
      simp only [RespData.ξ, RespData.u]
      conv_lhs => rw [hS]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, sub_neg_eq_add]
    rw [e, neg_sub, sub_eq_neg_add, hZ j]
  simp only [hξ, hZ]
  have hR1 : C1 / d.m ^ 2 ≤ R / d.m ^ 2 := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hrow : ∀ x, ∑ j, d.mass j *
      ‖((-(1 / Real.sqrt (d.m * d.mass j)) : ℝ) : ℂ) * d.u j x‖ ^ 2 ≤ R / d.m ^ 2 := by
    intro x
    have e : ∀ j, d.mass j * ‖((-(1 / Real.sqrt (d.m * d.mass j)) : ℝ) : ℂ) * d.u j x‖ ^ 2 =
        ‖d.u j x‖ ^ 2 / d.m := fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, div_pow,
        one_pow, Real.sq_sqrt (mul_pos hm0 (hc j)).le]
      have := hm0.ne'
      have := (hc j).ne'
      field_simp
    simp only [e, ← Finset.sum_div]
    calc (∑ j, ‖d.u j x‖ ^ 2) / d.m ≤ C1 / d.m / d.m := by gcongr; exact hv5' x
      _ = C1 / d.m ^ 2 := by ring
      _ ≤ R / d.m ^ 2 := hR1
  have hcolb : ∀ j, ∑ x, d.mass x *
      ‖((-(1 / Real.sqrt (d.m * d.mass j)) : ℝ) : ℂ) * d.u j x‖ ^ 2 ≤ R / d.m ^ 2 := fun j =>
    (vp_col d hm0 hh0 hy' hDs hq1 hJ0 hv4' j).trans (by
      gcongr
      exact le_add_of_nonneg_left hC1.le)
  have hWe : ∀ x, variationPair_Wt d T k x = d.β * d.y x ^ 2 * ctHsq k d T x := fun x => by
    simp only [variationPair_Wt, ctHsq, add_mul, one_mul, Finset.sum_add_distrib, hcol' x]
    have := (hy' x).ne'
    field_simp
  have hWt : ∀ x, d.m * d.mass x ≤ variationPair_Wt d T k x := fun x => by
    rw [show d.m * d.mass x = d.β * d.y x ^ 2 by simp only [RespData.mass]; rw [← hmh]; ring,
      ← hcol' x]
    exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _)
      (by linarith [pow_nonneg (detect_rho_nonneg d (twoSite i) x) k])
  have hsum := variationPair_sum (G := G) (A := A) hsym hopt hcon' hTC hm0 hh0 hy' hDs hℓ0 hfl
    (k := k) (by omega) (n := n) (by omega) hJ0 hJnb hA0 hL4 hΛ hκp hcell _ d.u hrow hcolb hv5'
    hWt
  refine hsum.trans ?_
  have hWsum : ∑ x, variationPair_Wt d T k x ≤
      C2 * d.β * (L : ℝ) ^ 2 * (1 + ctJ k d T) := by
    simp only [hWe]
    refine le_trans ?_ hJ'
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (pow_nonneg (add_nonneg zero_le_one (detect_rho_nonneg _ b x)) _) (sq_nonneg _))
  have hℓ2 : (1 / Real.sqrt d.h) ^ 2 / d.m = 1 / d.β := by
    rw [div_pow, one_pow, Real.sq_sqrt hh0.le, ← hmh]
    field_simp
  rw [hℓ2]
  calc 1 / d.β * (Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) *
        ∑ x, variationPair_Wt d T k x =
      (Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) *
        ((∑ x, variationPair_Wt d T k x) / d.β) := by ring
    _ ≤ (Real.sqrt R * variationPair_K Jn Jn A Cp κp + 14 * C1) *
        (C2 * (L : ℝ) ^ 2 * (1 + ctJ k d T)) := by
        gcongr
        rw [div_le_iff₀ hβ0]
        exact hWsum.trans (le_of_eq (by ring))
    _ = _ := by ring

/-- (40.14) [ct:variation] and the estimates of the variations: where the tests hold,
`𝔇𝓔_f ≤ C_*V(1 + J)` for every `f` that is `1`-Lipschitz for the torus distance. -/
theorem ct_variation (q : ℝ) (k n : ℕ) (C₀ Cn κm κp : ℝ) (hq : 0 ≤ q ∧ q < 1)
    (hk : Even k ∧ 12 ≤ k) (hn : k + 20 ≤ n) (hC : 0 < C₀ ∧ 0 < Cn) (hκ : 0 < κm ∧ κm ≤ κp) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (L : ℕ) [NeZero L] (Y E δ γ env : ℝ) (v₀ a : Site L → ℝ)
      (G : CellGrid L) (Z : Site L → ℝ) (s : ℝ), 0 < Y → 0 < δ → 0 < γ → γ ≤ 1 → 0 ≤ s →
      (∀ x, 0 ≤ a x) →
      CtRegTests (ctSt Y E δ γ v₀ a s Z) q env C₀ Cn n G →
      G.Comparable κm κp (ellOf (ctSt Y E δ γ v₀ a s Z)) →
      1 / (ctSt Y E δ γ v₀ a s Z).h ≤ (L : ℝ) ^ 2 →
      ∀ f : Site L → ℝ, (∀ x y, |f x - f y| ≤ torusDist x y) →
        ctGen Y E δ γ v₀ a (fun d => ctEnergy (ctTwo Y δ a d) f) Z s ≤
          Cst * (L : ℝ) ^ 2 *
            (1 + ctJ k (ctSt Y E δ γ v₀ a s Z) (ctTwo Y δ a (ctSt Y E δ γ v₀ a s Z))) := by
  obtain ⟨C1, hC1, H1⟩ := variation_reduce q k n C₀ Cn κm κp hq hk hn hC hκ
  obtain ⟨C2, hC2, H2⟩ := variationPair_bound q k n C₀ Cn κm κp hq hk hn hC hκ
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro L _ Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  have h1 := H1 L Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  have h2 := H2 L Y E δ γ env v₀ a G Z s hY hδ hγ hγ1 hs ha hT hG hL f hf
  linarith

end Anderson2D.Native
