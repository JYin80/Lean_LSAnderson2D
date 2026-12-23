module

public import Anderson2D.Evol.Root
public import Anderson2D.Evol.Inverse
public import Anderson2D.Grid.Tools
public import Anderson2D.Fourier.Torus

/-!
# The continuation step as a branch

The continuation step with explicit constants, the continuation as a `C³` branch on an explicit
ball without a gap assumption, and the transfer of the inverse cap between the two units.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Euclidean operator norms of matrices -/

section L2

open scoped Matrix.Norms.L2Operator ContDiff

local notation "l2n " v:max => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖

/-- The real module structure of complex matrices carried by the Euclidean operator norm. -/
abbrev rootBranch_matModule : Module ℝ (Matrix (Site l) (Site l) ℂ) := NormedSpace.toModule

attribute [local instance 2000] rootBranch_matModule

private theorem rootBranch_l2_sq (v : Site l → ℂ) : (l2n v) ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private theorem rootBranch_mulVec_le (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    l2n (A *ᵥ v) ≤ ‖A‖ * l2n v := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

private theorem rootBranch_opNormLe_of_norm {A : Matrix (Site l) (Site l) ℂ} {c : ℝ}
    (h : ‖A‖ ≤ c) : OpNormLe A c := by
  intro v
  have h1 : l2n (A *ᵥ v) ≤ c * l2n v :=
    (rootBranch_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← rootBranch_l2_sq, ← rootBranch_l2_sq]
  calc (l2n (A *ᵥ v)) ^ 2 ≤ (c * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c ^ 2 * (l2n v) ^ 2 := by ring

private theorem rootBranch_norm_of_opNormLe {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  have e1 : Matrix.toEuclideanCLM (n := Site l) (𝕜 := ℂ) A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ (Site l)) = x := rfl
  rw [← rootBranch_l2_sq, ← rootBranch_l2_sq, e2] at h1
  rw [e1]
  have h2 : (l2n (A *ᵥ x.ofLp)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

private theorem rootBranch_col_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A z x‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := rootBranch_mulVec_le A (Pi.single x 1)
  have h1 : l2n (Pi.single x (1 : ℂ)) = 1 := by simp
  rw [h1, mul_one] at h
  have e : A *ᵥ Pi.single x 1 = fun z => A z x := by
    funext z
    simp [mulVec_single]
  rw [e] at h
  rw [← rootBranch_l2_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem rootBranch_row_sq (A : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, ‖A x z‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := rootBranch_col_sq Aᴴ x
  rw [Matrix.l2_opNorm_conjTranspose] at h
  simpa [conjTranspose_apply] using h

private theorem rootBranch_entry_le (A : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ‖A x z‖ ≤ ‖A‖ := by
  have h1 : ‖A x z‖ ^ 2 ≤ ∑ z', ‖A x z'‖ ^ 2 :=
    Finset.single_le_sum (f := fun z' => ‖A x z'‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (h1.trans (rootBranch_row_sq A x))

/-- If `K G = 1` and `a ‖v‖ ≤ ‖K v‖` for all `v`, then `‖G‖ ≤ 1/a`. -/
private theorem rootBranch_inv_norm {K G : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hKG : K * G = 1) (hlow : ∀ v, a * l2n v ≤ l2n (K *ᵥ v)) : ‖G‖ ≤ 1 / a := by
  refine rootBranch_norm_of_opNormLe (by positivity) fun v => ?_
  have h1 := hlow (G *ᵥ v)
  rw [mulVec_mulVec, hKG, one_mulVec] at h1
  have h2 : l2n (G *ᵥ v) ≤ 1 / a * l2n v := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  rw [← rootBranch_l2_sq, ← rootBranch_l2_sq]
  calc (l2n (G *ᵥ v)) ^ 2 ≤ (1 / a * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (1 / a) ^ 2 * (l2n v) ^ 2 := by ring

/-- A lower bound `a ‖v‖ ≤ ‖M v‖` with `a > 0` makes `M` invertible. -/
private theorem rootBranch_det_of_low {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ v, a * l2n v ≤ l2n (M *ᵥ v)) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hlow v
  rw [hv] at h1
  have h2 : l2n v = 0 := by
    have : a * l2n v ≤ 0 := by simpa using h1
    have hn := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
    nlinarith
  apply hv0
  have := (norm_eq_zero.mp h2)
  simpa using congrArg WithLp.ofLp this

/-- Schur test: row and column sums of absolute values at most `a` give `‖M‖ ≤ a`. -/
private theorem rootBranch_schur (M : Matrix (Site l) (Site l) ℂ) {a : ℝ}
    (hr : ∀ x, ∑ z, ‖M x z‖ ≤ a) (hc : ∀ z, ∑ x, ‖M x z‖ ≤ a) : ‖M‖ ≤ a := by
  have ha : 0 ≤ a := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hr 0)
  refine rootBranch_norm_of_opNormLe ha fun v => ?_
  have hx : ∀ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := fun x => by
    have h1 : ‖(M *ᵥ v) x‖ ≤ ∑ z, ‖M x z‖ * ‖v z‖ := by
      simp only [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun z _ => norm_mul _ _
    have h2 : (∑ z, ‖M x z‖ * ‖v z‖) ^ 2 ≤
        (∑ z, ‖M x z‖) * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => Real.sqrt ‖M x z‖)
        (fun z => Real.sqrt ‖M x z‖ * ‖v z‖)
      have e1 : ∀ z, Real.sqrt ‖M x z‖ * (Real.sqrt ‖M x z‖ * ‖v z‖) = ‖M x z‖ * ‖v z‖ :=
        fun z => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ z, Real.sqrt ‖M x z‖ ^ 2 = ‖M x z‖ := fun z => Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ z, (Real.sqrt ‖M x z‖ * ‖v z‖) ^ 2 = ‖M x z‖ * ‖v z‖ ^ 2 := fun z => by
        rw [mul_pow, e2]
      simp only [e1, e2, e3] at this
      exact this
    have h3 : 0 ≤ ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    calc ‖(M *ᵥ v) x‖ ^ 2 ≤ (∑ z, ‖M x z‖ * ‖v z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ z, ‖M x z‖) * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := h2
      _ ≤ a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 := mul_le_mul_of_nonneg_right (hr x) h3
  calc ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ ∑ x, a * ∑ z, ‖M x z‖ * ‖v z‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => hx x
    _ = a * ∑ z, (∑ x, ‖M x z‖) * ‖v z‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ a * ∑ z, a * ‖v z‖ ^ 2 := by
        gcongr with z
        exact hc z
    _ = a ^ 2 * ∑ x, ‖v x‖ ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The entrywise product obeys `‖A ∘ B‖ ≤ ‖A‖ ‖B‖`. -/
private theorem rootBranch_hadamard (A B : Matrix (Site l) (Site l) ℂ) :
    ‖Matrix.of fun x z => A x z * B x z‖ ≤ ‖A‖ * ‖B‖ := by
  have key : ∀ (f g : Site l → ℂ), ∑ z, ‖f z‖ ^ 2 ≤ ‖A‖ ^ 2 → ∑ z, ‖g z‖ ^ 2 ≤ ‖B‖ ^ 2 →
      ∑ z, ‖f z * g z‖ ≤ ‖A‖ * ‖B‖ := fun f g hf hg => by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖f z‖) (fun z => ‖g z‖)
    simp only [← norm_mul] at this
    refine this.trans ?_
    gcongr
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hf⟩
    · exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hg⟩
  refine rootBranch_schur _ (fun x => ?_) (fun z => ?_)
  · simpa using key (fun z => A x z) (fun z => B x z) (rootBranch_row_sq A x)
      (rootBranch_row_sq B x)
  · simpa using key (fun x => A x z) (fun x => B x z) (rootBranch_col_sq A z)
      (rootBranch_col_sq B z)

/-- `‖Q(G', b') − Q(G, b)‖ ≤ |b'| ‖G' − G‖ (‖G'‖ + ‖G‖) + |b' − b| ‖G‖²`. -/
private theorem rootBranch_Q_sub (G G' : Matrix (Site l) (Site l) ℂ) (b b' : ℝ) :
    ‖analyticQ G' b' - analyticQ G b‖ ≤
      |b'| * (‖G' - G‖ * (‖G'‖ + ‖G‖)) + |b' - b| * (‖G‖ * ‖G‖) := by
  have e : analyticQ G' b' - analyticQ G b =
      (b' : ℂ) • (Matrix.of fun x z => (G' - G) x z * (G' + G) x z) +
        ((b' - b : ℝ) : ℂ) • (Matrix.of fun x z => G x z * G x z) := by
    ext x z
    simp only [analyticQ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (rootBranch_hadamard _ _).trans (by gcongr; exact norm_add_le _ _)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact rootBranch_hadamard _ _

/-- `η ‖v‖ ≤ ‖(H − E − b[w]) v‖` when `η ≤ b Im w` coordinatewise and `H` is Hermitian. -/
private theorem rootBranch_pencil_low {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E b η : ℝ} {w : Site l → ℂ} (hη : ∀ z, η ≤ b * (w z).im) (v : Site l → ℂ) :
    η * l2n v ≤ l2n (fieldPencil H E b w *ᵥ v) := by
  set K := fieldPencil H E b w with hK
  have hHv : (star v ⬝ᵥ H *ᵥ v).im = 0 := Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH v
  have hdv : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (b : ℂ) * w z) *ᵥ v)).im =
      ∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
    ring
  have him : (star v ⬝ᵥ K *ᵥ v).im = -∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    rw [hK, root_pencil_eq, sub_mulVec, dotProduct_sub, Complex.sub_im, hHv, hdv, zero_sub]
  have hinner : ‖star v ⬝ᵥ K *ᵥ v‖ ≤ l2n v * l2n (K *ᵥ v) := by
    have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
      (WithLp.toLp 2 (K *ᵥ v))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have hsum : η * (l2n v) ^ 2 ≤ ∑ i, b * (w i).im * ‖v i‖ ^ 2 := by
    rw [rootBranch_l2_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hη i) (sq_nonneg _)
  have h2 : η * (l2n v) ^ 2 ≤ l2n v * l2n (K *ᵥ v) := by
    refine hsum.trans ?_
    have := Complex.abs_im_le_norm (star v ⬝ᵥ K *ᵥ v)
    rw [him, abs_neg] at this
    exact (le_abs_self _).trans (this.trans hinner)
  rcases (norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have : l2n v * (η * l2n v) ≤ l2n v * l2n (K *ᵥ v) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- The resolvent bound `‖(H − E − b[w])⁻¹‖ ≤ 1/η` when `0 < η ≤ b Im w`. -/
private theorem rootBranch_resolvent_le {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    {E b η : ℝ} {w : Site l → ℂ} (hη0 : 0 < η) (hη : ∀ z, η ≤ b * (w z).im)
    (hdet : IsUnit (fieldPencil H E b w).det) : ‖(fieldPencil H E b w)⁻¹‖ ≤ 1 / η :=
  rootBranch_inv_norm hη0 (mul_nonsing_inv _ hdet) (rootBranch_pencil_low hH hη)

private theorem rootBranch_inv_sub {K K' : Matrix (Site l) (Site l) ℂ} (hK : IsUnit K.det)
    (hK' : IsUnit K'.det) : K⁻¹ - K'⁻¹ = K⁻¹ * (K' - K) * K'⁻¹ := by
  rw [mul_sub, sub_mul, nonsing_inv_mul _ hK, one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hK',
    mul_one]

private theorem rootBranch_pencil_sub (Y Y' : Site l → ℝ) (E b b' : ℝ) (w w' : Site l → ℂ) :
    fieldPencil (respHam Y) E b w - fieldPencil (respHam Y') E b' w' =
      diagonal (fun z => ((Y z - Y' z : ℝ) : ℂ) - ((b : ℂ) * w z - (b' : ℂ) * w' z)) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, diagonal_apply_ne _ h, one_apply_ne h]

private theorem rootBranch_pencil_sub_norm (Y Y' : Site l → ℝ) (E b b' : ℝ) (w w' : Site l → ℂ)
    {c : ℝ} (h : ∀ z, |Y z - Y' z| + ‖(b : ℂ) * w z - (b' : ℂ) * w' z‖ ≤ c) :
    ‖fieldPencil (respHam Y) E b w - fieldPencil (respHam Y') E b' w'‖ ≤ c := by
  have hc : 0 ≤ c := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans (h 0)
  rw [rootBranch_pencil_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun z => ?_
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h z

omit [NeZero l] in
private theorem rootBranch_smul_sub (b b' : ℝ) (a a' : ℂ) :
    ‖(b : ℂ) * a - (b' : ℂ) * a'‖ ≤ |b| * ‖a - a'‖ + |b - b'| * ‖a'‖ := by
  have e : (b : ℂ) * a - (b' : ℂ) * a' = (b : ℂ) * (a - a') + ((b - b' : ℝ) : ℂ) * a' := by
    push_cast
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- The diagonal of a matrix has sup norm at most its operator norm. -/
private theorem rootBranch_diag_le (M : Matrix (Site l) (Site l) ℂ) :
    ‖fun x => M x x‖ ≤ ‖M‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => rootBranch_entry_le M x x

/-- For symmetric `G`, `(β G∘G) v = diag (β G diag(v) G)`. -/
private theorem rootBranch_Q_mulVec {G : Matrix (Site l) (Site l) ℂ}
    (hsym : ∀ x z, G z x = G x z) (b : ℝ) (v : Site l → ℂ) :
    analyticQ G b *ᵥ v = fun x => ((b : ℂ) • (G * diagonal v * G)) x x := by
  funext x
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [mulVec, dotProduct, analyticQ, Matrix.of_apply, smul_eq_mul, Matrix.mul_diagonal,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hsym z x]
  ring

omit [NeZero l] in
private theorem rootBranch_remVar_sub {γ s t : ℝ} (hγ : 0 < γ) (ht : |t - s| ≤ 1) :
    |remVar γ t - remVar γ s| ≤ 2 * remVar γ s * |t - s| := by
  have e : remVar γ t - remVar γ s = remVar γ s * (Real.exp (-(t - s)) - 1) := by
    simp only [remVar]
    rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
    ring_nf
  have h0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  rw [e, abs_mul, abs_of_pos h0]
  have h1 : |-(t - s)| ≤ 1 := by rwa [abs_neg]
  have := Real.abs_exp_sub_one_le h1
  rw [abs_neg] at this
  nlinarith

/-- The hopping matrix is Hermitian. -/
private theorem rootBranch_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- `A + diag Z` is Hermitian. -/
private theorem rootBranch_herm (Z : Site l → ℝ) : (respHam Z).IsHermitian :=
  rootBranch_hopping_herm.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

/-- `A + diag Z` has real entries. -/
private theorem rootBranch_real (Z : Site l → ℝ) : ∀ x z, (respHam Z x z).im = 0 := by
  intro x z
  rw [respHam, Matrix.add_apply, Complex.add_im]
  have h1 : (hopping l x z).im = 0 := by
    simp only [hopping, Matrix.of_apply]
    split_ifs <;> simp
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [h1, h2, add_zero]

/-- The number of sites is `l²`. -/
private theorem rootBranch_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The sup norm is at most the Euclidean norm, which is at most `√(number of sites)` times the
sup norm. -/
private theorem rootBranch_sup_l2 (v : Site l → ℂ) : ‖v‖ ≤ l2n v := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
  have h1 : ‖v x‖ ^ 2 ≤ (l2n v) ^ 2 := by
    rw [rootBranch_l2_sq]
    exact Finset.single_le_sum (f := fun z => ‖v z‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

private theorem rootBranch_l2_sup {V : ℝ} (hV : (Fintype.card (Site l) : ℝ) ≤ V) (hV1 : 1 ≤ V)
    (v : Site l → ℂ) : l2n v ≤ V * ‖v‖ := by
  have h1 : (l2n v) ^ 2 ≤ (V * ‖v‖) ^ 2 := by
    rw [rootBranch_l2_sq]
    calc ∑ x, ‖v x‖ ^ 2 ≤ ∑ _x : Site l, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v x) 2
      _ = (Fintype.card (Site l) : ℝ) * ‖v‖ ^ 2 := by simp
      _ ≤ V * ‖v‖ ^ 2 := by gcongr
      _ ≤ V ^ 2 * ‖v‖ ^ 2 := by gcongr; nlinarith
      _ = (V * ‖v‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1

/-! ### The inverse cap in the two units -/

/-- `L²(c)`-cap of `𝒮` versus the counting cap of `(I − Q)⁻¹`, through `𝒬 = diag(y)⁻¹Qdiag(y)`. -/
private theorem rootBranch_invBound_iff (d : RespData l) (C : ℝ) (hh : 0 < d.h)
    (hy : ∀ x, 0 < d.y x) :
    InvBound d C ↔ IsUnit (1 - analyticQ d.G d.β).det ∧ OpNormLe (1 - analyticQ d.G d.β)⁻¹ C := by
  set Y : Matrix (Site l) (Site l) ℂ := diagonal fun a => ((d.y a : ℝ) : ℂ) with hY
  set Yi : Matrix (Site l) (Site l) ℂ := diagonal fun a => (((d.y a)⁻¹ : ℝ) : ℂ) with hYi
  set M := 1 - analyticQ d.G d.β with hM
  have hy0 : ∀ a, ((d.y a : ℝ) : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hy a).ne'
  have hYY : Y * Yi = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hy a).ne', Complex.ofReal_one]
  have hYiY : Yi * Y = 1 := by
    rw [hY, hYi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hy a).ne', Complex.ofReal_one]
  have hcomm : 1 - d.Qd = Yi * M * Y := by
    ext a b
    rw [hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hYiY, Matrix.sub_apply,
      Matrix.sub_apply, hYi, hY, mul_diagonal, diagonal_mul]
    simp only [analyticQ, RespData.Qd, of_apply, Complex.ofReal_div, Complex.ofReal_inv]
    field_simp [hy0 a]
  have hdet : (1 - d.Qd).det = M.det := by
    rw [hcomm, det_mul, det_mul, mul_comm (det Yi), mul_assoc, ← det_mul, hYiY, det_one,
      mul_one]
  have hYinv : Y⁻¹ = Yi := Matrix.inv_eq_right_inv hYY
  have hYiinv : Yi⁻¹ = Y := Matrix.inv_eq_right_inv hYiY
  have hS : d.S = Yi * M⁻¹ * Y := by
    rw [RespData.S, hcomm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hYinv, hYiinv,
      Matrix.mul_assoc]
  have hmassYi : ∀ (v : Site l → ℂ) a, d.mass a * ‖(Yi *ᵥ v) a‖ ^ 2 = d.h * ‖v a‖ ^ 2 :=
    fun v a => by
      rw [hYi, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hy a)), RespData.mass]
      field_simp [(hy a).ne']
  have hmassY : ∀ (f : Site l → ℂ) a, d.mass a * ‖f a‖ ^ 2 = d.h * ‖(Y *ᵥ f) a‖ ^ 2 :=
    fun f a => by
      rw [hY, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hy a), RespData.mass]
      ring
  have key : L2cLe d.mass d.S C ↔ OpNormLe M⁻¹ C := by
    constructor
    · intro h g
      have h1 := h (Yi *ᵥ g)
      have hYg : Y *ᵥ (Yi *ᵥ g) = g := by rw [mulVec_mulVec, hYY, one_mulVec]
      have e1 : d.S *ᵥ (Yi *ᵥ g) = Yi *ᵥ (M⁻¹ *ᵥ g) := by
        rw [hS, ← mulVec_mulVec, ← mulVec_mulVec, hYg]
      rw [e1] at h1
      simp only [hmassYi, ← Finset.mul_sum] at h1
      have h2 : d.h * ∑ a, ‖(M⁻¹ *ᵥ g) a‖ ^ 2 ≤ d.h * (C ^ 2 * ∑ a, ‖g a‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left h2 hh
    · intro h f
      have h1 := h (Y *ᵥ f)
      have e1 : d.S *ᵥ f = Yi *ᵥ (M⁻¹ *ᵥ (Y *ᵥ f)) := by
        rw [hS, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [e1]
      simp only [hmassYi, hmassY, ← Finset.mul_sum]
      nlinarith
  rw [InvBound, hdet, key]

/-! ### Operators along a branch -/

/-- The inclusion of real vectors into complex vectors on the torus. -/
def rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ) :=
  ContinuousLinearMap.pi fun z => Complex.ofRealCLM.comp (ContinuousLinearMap.proj z)

omit [NeZero l] in
private theorem rootBranch_incl_apply (k : Site l → ℝ) (z : Site l) :
    rootBranch_incl k z = (k z : ℂ) := rfl

private theorem rootBranch_incl_le (k : Site l → ℝ) : ‖rootBranch_incl k‖ ≤ ‖k‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun z => ?_
  rw [rootBranch_incl_apply, Complex.norm_real]
  exact norm_le_pi_norm k z

/-- The diagonal of a complex matrix. -/
def rootBranch_diag : Matrix (Site l) (Site l) ℂ →L[ℝ] (Site l → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun M x => M x x
      map_add' := fun M M' => rfl
      map_smul' := fun c M => rfl }
    1 fun M => by rw [one_mul]; exact rootBranch_diag_le M

private theorem rootBranch_diag_norm : ‖(rootBranch_diag : Matrix (Site l) (Site l) ℂ →L[ℝ]
    (Site l → ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
    rw [one_mul]; exact rootBranch_diag_le M

/-- The entry `(a, b)` of a complex matrix. -/
def rootBranch_entry (a b : Site l) : Matrix (Site l) (Site l) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => M a b
      map_add' := fun M M' => rfl
      map_smul' := fun c M => rfl }
    1 fun M => by rw [one_mul]; exact rootBranch_entry_le M a b

private theorem rootBranch_entry_norm (a b : Site l) : ‖rootBranch_entry a b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => by
    rw [one_mul]; exact rootBranch_entry_le M a b

/-- The diagonal matrix of a complex vector. -/
def rootBranch_dg : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
  LinearMap.mkContinuous
    { toFun := diagonal
      map_add' := fun v v' => (diagonal_add v v').symm
      map_smul' := fun c v => by simp only [RingHom.id_apply, diagonal_smul] }
    1 fun v => by simp [Matrix.l2_opNorm_diagonal]

private theorem rootBranch_dg_apply (v : Site l → ℂ) : rootBranch_dg v = diagonal v := rfl

private theorem rootBranch_dg_le (v : Site l → ℂ) : ‖rootBranch_dg v‖ ≤ ‖v‖ := by
  rw [rootBranch_dg_apply, Matrix.l2_opNorm_diagonal]

/-- The sandwich `(A, B) ↦ (v ↦ diag (A diag(v) B))`, as a bounded bilinear map. -/
def rootBranch_sandL : Matrix (Site l) (Site l) ℂ →L[ℝ] Matrix (Site l) (Site l) ℂ →L[ℝ]
    ((Site l → ℂ) →L[ℝ] (Site l → ℂ)) :=
  (ContinuousLinearMap.compL ℝ (Matrix (Site l) (Site l) ℂ)
      (Matrix (Site l) (Site l) ℂ →L[ℝ] Matrix (Site l) (Site l) ℂ)
      ((Site l → ℂ) →L[ℝ] (Site l → ℂ))
      ((ContinuousLinearMap.compL ℝ (Site l → ℂ) (Matrix (Site l) (Site l) ℂ) (Site l → ℂ)
          rootBranch_diag).comp
        ((ContinuousLinearMap.compL ℝ (Site l → ℂ) (Matrix (Site l) (Site l) ℂ)
          (Matrix (Site l) (Site l) ℂ)).flip rootBranch_dg))).comp
    (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ))

private theorem rootBranch_sandL_apply (A B : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    rootBranch_sandL A B v = fun x => (A * diagonal v * B) x x := rfl

private theorem rootBranch_sandL_le (A B : Matrix (Site l) (Site l) ℂ) :
    ‖rootBranch_sandL A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [rootBranch_sandL_apply]
  refine (rootBranch_diag_le _).trans (((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (le_of_eq ?_))
  rw [Matrix.l2_opNorm_diagonal]
  ring

private theorem rootBranch_S_apply {G : Matrix (Site l) (Site l) ℂ}
    (hsym : ∀ x z, G z x = G x z) (b : ℝ) (v : Site l → ℂ) :
    (1 - b • rootBranch_sandL G G) v = (1 - analyticQ G b) *ᵥ v := by
  rw [sub_mulVec, one_mulVec, rootBranch_Q_mulVec hsym]
  funext x
  simp [rootBranch_sandL_apply, Complex.real_smul]

private theorem rootBranch_unit {G : Matrix (Site l) (Site l) ℂ} (hsym : ∀ x z, G z x = G x z)
    (b : ℝ) (hdet : IsUnit (1 - analyticQ G b).det) :
    IsUnit (1 - b • rootBranch_sandL G G) ∧
      ∀ v, Ring.inverse (1 - b • rootBranch_sandL G G) v = (1 - analyticQ G b)⁻¹ *ᵥ v := by
  set T : (Site l → ℂ) →L[ℝ] (Site l → ℂ) := LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin (1 - analyticQ G b)⁻¹).restrictScalars ℝ)
  have hT : ∀ v, T v = (1 - analyticQ G b)⁻¹ *ᵥ v := fun v => rfl
  have h1 : (1 - b • rootBranch_sandL G G) * T = 1 := by
    ext1 v
    rw [mul_apply_eq_comp, rootBranch_S_apply hsym, hT, mulVec_mulVec,
      mul_nonsing_inv _ hdet, one_mulVec, one_apply_eq_self]
  have h2 : T * (1 - b • rootBranch_sandL G G) = 1 := by
    ext1 v
    rw [mul_apply_eq_comp, rootBranch_S_apply hsym, hT, mulVec_mulVec,
      nonsing_inv_mul _ hdet, one_mulVec, one_apply_eq_self]
  set u : ((Site l → ℂ) →L[ℝ] (Site l → ℂ))ˣ := ⟨_, T, h1, h2⟩
  refine ⟨⟨u, rfl⟩, fun v => ?_⟩
  have : Ring.inverse (1 - b • rootBranch_sandL G G) = T := by
    rw [show (1 - b • rootBranch_sandL G G) = (u : (Site l → ℂ) →L[ℝ] (Site l → ℂ)) from rfl,
      Ring.inverse_unit]
    rfl
  rw [this, hT]

private theorem rootBranch_l2_sub (a b : Site l → ℂ) : l2n a - l2n b ≤ l2n (a - b) := by
  rw [WithLp.toLp_sub]
  exact norm_sub_norm_le _ _

/-! ### The data along the continued root -/

/-- The resolvent `G = (H − E − β[ν])⁻¹` along a field `ν` at the state `q = (Z, s)`,
`H = A + diag Z`, `β = γe^{−s}`. -/
def rootBranch_G (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q))⁻¹

/-- The operator `S = diag (G diag(·) G)` along `ν`. -/
def rootBranch_S (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℂ) →L[ℝ] (Site l → ℂ) :=
  rootBranch_sandL (rootBranch_G E γ ν q) (rootBranch_G E γ ν q)

/-- The operator `R = (I − βS)⁻¹` along `ν`. -/
def rootBranch_R (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℂ) →L[ℝ] (Site l → ℂ) :=
  Ring.inverse (1 - remVar γ q.2 • rootBranch_S E γ ν q)

/-- The source `u(k, σ) = k + σβν` of a state direction `(k, σ)`. -/
def rootBranch_u (γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ) :=
  rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ) +
    (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).smulRight (remVar γ q.2 • ν q)

/-- `X = R u`. -/
def rootBranch_X (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ) :=
  (rootBranch_R E γ ν q).comp (rootBranch_u γ ν q)

/-- The first derivative `−S X` of the root along the branch. -/
def rootBranch_L1 (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ) :=
  -((rootBranch_S E γ ν q).comp (rootBranch_X E γ ν q))

/-- The first derivative `−G diag(X ·) G` of the resolvent along the branch. -/
def rootBranch_DG (E γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    (Site l → ℝ) × ℝ →L[ℝ] Matrix (Site l) (Site l) ℂ :=
  -((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ) (rootBranch_G E γ ν q)
    (rootBranch_G E γ ν q)).comp (rootBranch_dg.comp (rootBranch_X E γ ν q)))

/-- The hypotheses of the continuation branch at the state `p` and the root `ν₀`, with
`ρ ≤ (1000 C₀ V¹⁸)⁻¹`. -/
def rootBranch_Hyp (C₀ E γ V ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) : Prop :=
  1 ≤ C₀ ∧ 0 < γ ∧ (l : ℝ) ^ 2 ≤ V ∧ (remVar γ p.2)⁻¹ ≤ V ∧
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ ∧
    InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) C₀ ∧
    FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) V ∧ 0 < ρ ∧
    ρ * (1000 * C₀ * V ^ 18) ≤ 1

/-- The open step ball `{q | (‖Z_q − Z_p‖ + |s_q − s_p|) · 1000C₀V¹⁸ < ρ}`. -/
def rootBranch_U (C₀ V ρ : ℝ) (p : (Site l → ℝ) × ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {q | (‖q.1 - p.1‖ + |q.2 - p.2|) * (1000 * C₀ * V ^ 18) < ρ}

/-- The continued root of one step from `ν₀`, `0` where the step fails. -/
def rootBranch_ν (E γ ρ : ℝ) (ν₀ : Site l → ℂ) : (Site l → ℝ) × ℝ → Site l → ℂ :=
  fun q => (contStep E γ ρ q ν₀).getD 0

/-- Normalized facts at the centre of the step ball. -/
private theorem rootBranch_base {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) :
    1 ≤ V ∧ (Fintype.card (Site l) : ℝ) ≤ V ∧ 0 < remVar γ p.2 ∧ remVar γ p.2 ≤ V ^ 2 ∧
      V⁻¹ ≤ remVar γ p.2 ∧ (∀ x, V⁻¹ ≤ (ν₀ x).im) ∧ ‖ν₀‖ ≤ V ∧
      ‖(fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹‖ ≤ V ^ 2 ∧
      IsUnit (1 - analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹
        (remVar γ p.2)).det ∧
      ‖(1 - analyticQ (fieldPencil (respHam p.1) E (remVar γ p.2) ν₀)⁻¹
        (remVar γ p.2))⁻¹‖ ≤ C₀ := by
  obtain ⟨hC₀, hγ, hV, hβV, hroot, hinv, hcap, hρ, hρN⟩ := h
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := le_trans (by nlinarith) hV
  have hV0 : 0 < V := by linarith
  have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
    rw [rootBranch_card]; exact hV
  set b := remVar γ p.2 with hb
  have hb0 : 0 < b := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ x, 0 < (ν₀ x).im := hroot.2.2
  have hcap' : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := fun x => hcap x
  have hyV : ∀ x, V⁻¹ ≤ (ν₀ x).im := fun x => by
    have h1 := hcap' x
    have h2 : 1 / (ν₀ x).im ≤ V := by linarith [norm_nonneg (ν₀ x)]
    rw [one_div] at h2
    calc V⁻¹ ≤ ((ν₀ x).im⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hy x)) h2
      _ = _ := inv_inv _
  have hνV : ‖ν₀‖ ≤ V := (pi_norm_le_iff_of_nonneg hV0.le).mpr fun x => by
    have := hcap' x
    have : 0 < 1 / (ν₀ x).im := one_div_pos.mpr (hy x)
    linarith
  have hbV : V⁻¹ ≤ b := by
    calc V⁻¹ ≤ (b⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hb0) hβV
      _ = b := inv_inv b
  have hG : ‖(fieldPencil (respHam p.1) E b ν₀)⁻¹‖ ≤ V / b := by
    have := rootBranch_resolvent_le (rootBranch_herm p.1) (E := E) (b := b) (η := b / V)
      (w := ν₀) (by positivity) (fun z => by
        calc b / V = b * V⁻¹ := div_eq_mul_inv b V
          _ ≤ b * (ν₀ z).im := by gcongr; exact hyV z) hroot.1
    rwa [one_div_div] at this
  have hbV2 : b ≤ V ^ 2 := by
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 : ‖ν₀ x‖ ≤ V / b := by
      rw [hroot.2.1 x]
      exact (rootBranch_entry_le _ x x).trans hG
    have h2 : V⁻¹ ≤ ‖ν₀ x‖ := (hyV x).trans (Complex.im_le_norm _)
    have h3 : V⁻¹ * b ≤ V := by
      have := h2.trans h1
      rwa [le_div_iff₀ hb0] at this
    have h4 : b ≤ V * V := by
      have := mul_le_mul_of_nonneg_left h3 hV0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul] at this
    nlinarith
  have hG2 : ‖(fieldPencil (respHam p.1) E b ν₀)⁻¹‖ ≤ V ^ 2 := by
    refine hG.trans ?_
    rw [div_le_iff₀ hb0]
    calc V = V ^ 2 * V⁻¹ := by field_simp
      _ ≤ V ^ 2 * b := by gcongr
  have hh : 0 < (branchData (1 / γ) E γ (fun _ => ν₀) p).h := by
    simp only [RespData.h, branchData]
    positivity
  have hyd : ∀ x, 0 < (branchData (1 / γ) E γ (fun _ => ν₀) p).y x := fun x => hy x
  obtain ⟨hdet, hop⟩ := (rootBranch_invBound_iff _ C₀ hh hyd).mp hinv
  exact ⟨hV1, hcard, hb0, hbV2, hbV, hyV, hνV, hG2, hdet,
    rootBranch_norm_of_opNormLe (by linarith) hop⟩

/-- A successful step returns the unique positive root of the `ρ`-ball. -/
private theorem rootBranch_spec {E γ ρ : ℝ} {q : (Site l → ℝ) × ℝ} {ν₀ ν' : Site l → ℂ}
    (h : contStep E γ ρ q ν₀ = some ν') :
    (IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν' ∧ ∀ x, ‖ν' x - ν₀ x‖ ≤ ρ) ∧
      ∀ μ, IsPositiveRoot (respHam q.1) E (remVar γ q.2) μ → (∀ x, ‖μ x - ν₀ x‖ ≤ ρ) →
        μ = ν' := by
  classical
  unfold contStep at h
  split_ifs at h with hex
  cases h
  exact ⟨hex.exists.choose_spec, fun μ hμ hμ' => hex.unique ⟨hμ, hμ'⟩ hex.exists.choose_spec⟩

/-- Facts at a state of the step ball: the continued root, its uniqueness, the bounds on `β`,
`Im ν`, `ν`, `G`, and the inverse cap `‖(I − Q)⁻¹‖ ≤ 2C₀`. -/
private theorem rootBranch_pt {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) :
    contStep E γ ρ q ν₀ = some (rootBranch_ν E γ ρ ν₀ q) ∧
      IsPositiveRoot (respHam q.1) E (remVar γ q.2) (rootBranch_ν E γ ρ ν₀ q) ∧
      (∀ x, ‖rootBranch_ν E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2) ∧
      (∀ μ, IsPositiveRoot (respHam q.1) E (remVar γ q.2) μ → (∀ x, ‖μ x - ν₀ x‖ ≤ ρ) →
        μ = rootBranch_ν E γ ρ ν₀ q) ∧
      (0 < remVar γ q.2 ∧ remVar γ q.2 ≤ 2 * V ^ 2) ∧
      (∀ x, (2 * V)⁻¹ ≤ (rootBranch_ν E γ ρ ν₀ q x).im) ∧
      ‖rootBranch_ν E γ ρ ν₀ q‖ ≤ 2 * V ∧
      ‖rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q‖ ≤ 4 * V ^ 2 ∧
      (∀ x z, rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q z x =
        rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q x z) ∧
      IsUnit (1 - analyticQ (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q) (remVar γ q.2)).det ∧
      ‖(1 - analyticQ (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q) (remVar γ q.2))⁻¹‖ ≤
        2 * C₀ := by
  obtain ⟨hV1, hcard, hb0, hbV2, hbV, hyV, hνV, hG0, hdet0, hR0⟩ := rootBranch_base h
  obtain ⟨hC₀, hγ, hV, hβV, hroot, hinv, hcap, hρ, hρN⟩ := h
  set ν := rootBranch_ν E γ ρ ν₀ with hνdef
  set N := 1000 * C₀ * V ^ 18 with hNdef
  set δ := ‖q.1 - p.1‖ + |q.2 - p.2| with hδ
  have hqU : δ * N < ρ := hq
  obtain ⟨ν', hν'1, hν'2⟩ := evol_step hC₀ hγ hV hβV hroot hinv hcap hρ hρN hqU.le
  have hνq : ν q = ν' := by simp [hνdef, rootBranch_ν, hν'1]
  obtain ⟨⟨hr, -⟩, huniq⟩ := rootBranch_spec hν'1
  rw [← hνq] at hν'1 hν'2 hr huniq
  -- scalar facts
  have hV0 : 0 < V := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hV18 : 1 ≤ V ^ 18 := one_le_pow₀ hV1
  have hV3 : V ^ 3 ≤ V ^ 18 := pow_le_pow_right₀ hV1 (by norm_num)
  have hV10 : V ^ 10 ≤ V ^ 18 := pow_le_pow_right₀ hV1 (by norm_num)
  have hV1' : V ≤ V ^ 18 := le_self_pow₀ hV1 (by norm_num)
  have hN1 : 1000 * V ^ 18 ≤ N := by rw [hNdef]; nlinarith
  have hδρ : δ * (1000 * V ^ 18) ≤ ρ := by nlinarith
  have hρV18 : ρ * (1000 * V ^ 18) ≤ 1 := by nlinarith
  have hδ1 : δ * 1000 ≤ ρ := by nlinarith
  have hρ1 : ρ * 1000 ≤ 1 := by nlinarith
  have hρV : ρ * V * 1000 ≤ 1 := by nlinarith
  have hδV3 : δ * V ^ 3 * 1000 ≤ ρ := by nlinarith
  have hρC : ρ * C₀ * V ^ 10 * 1000 ≤ 1 := by
    have : ρ * C₀ * V ^ 10 * 1000 ≤ ρ * C₀ * V ^ 18 * 1000 := by
      have : 0 ≤ ρ * C₀ := by positivity
      nlinarith
    nlinarith
  have hZ : ‖q.1 - p.1‖ ≤ δ := le_add_of_nonneg_right (abs_nonneg _)
  have hs : |q.2 - p.2| ≤ δ := le_add_of_nonneg_left (norm_nonneg _)
  set b := remVar γ p.2 with hb
  set b' := remVar γ q.2 with hb'
  have hbb : |b' - b| ≤ 2 * b * δ :=
    (rootBranch_remVar_sub hγ (hs.trans (by linarith))).trans (by gcongr)
  have hb'0 : 0 < b' := mul_pos hγ (Real.exp_pos _)
  have hb'lo : b / 2 ≤ b' := by
    have := (abs_le.mp hbb).1
    nlinarith
  have hb'hi : b' ≤ 2 * V ^ 2 := by
    have := (abs_le.mp hbb).2
    nlinarith
  -- the root at `q`
  have hdiff : ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2 := hν'2
  have hyq : ∀ x, (2 * V)⁻¹ ≤ (ν q x).im := fun x => by
    have h1 : |(ν q x).im - (ν₀ x).im| ≤ ρ / 2 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hdiff x)
    have h2 : ρ / 2 ≤ V⁻¹ / 2 := by
      rw [div_le_div_iff_of_pos_right (by norm_num), le_inv_comm₀ hρ hV0]
      · calc V ≤ V * 1000 := by linarith
          _ ≤ ρ⁻¹ := by rw [le_inv_comm₀ (by positivity) hρ]; field_simp; linarith
    have h3 : (2 * V)⁻¹ = V⁻¹ / 2 := by rw [mul_inv, mul_comm]; ring
    linarith [(abs_le.mp h1).1, hyV x]
  have hνqV : ‖ν q‖ ≤ 2 * V := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => by
    have h1 : ‖ν q x‖ ≤ ‖ν₀ x‖ + ‖ν q x - ν₀ x‖ := by
      calc ‖ν q x‖ = ‖ν₀ x + (ν q x - ν₀ x)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2 := norm_le_pi_norm ν₀ x
    linarith [hdiff x]
  -- the resolvent at `q`
  have hη : ∀ z, (4 * V ^ 2)⁻¹ ≤ b' * (ν q z).im := fun z => by
    have h1 : (2 * V)⁻¹ ≤ b' := by
      calc (2 * V)⁻¹ = V⁻¹ / 2 := by rw [mul_inv, mul_comm]; ring
        _ ≤ b / 2 := by gcongr
        _ ≤ b' := hb'lo
    calc (4 * V ^ 2)⁻¹ = (2 * V)⁻¹ * (2 * V)⁻¹ := by rw [← mul_inv]; ring
      _ ≤ b' * (ν q z).im := mul_le_mul h1 (hyq z) (by positivity) hb'0.le
  have hGq : ‖rootBranch_G E γ ν q‖ ≤ 4 * V ^ 2 := by
    have := rootBranch_resolvent_le (rootBranch_herm q.1) (by positivity) hη hr.1
    rwa [one_div, inv_inv] at this
  have hsym : ∀ x z, rootBranch_G E γ ν q z x = rootBranch_G E γ ν q x z :=
    root_resolvent_symm (rootBranch_herm q.1) (rootBranch_real q.1) hr.1
  -- the pencil and resolvent differences
  set G₀ := (fieldPencil (respHam p.1) E b ν₀)⁻¹ with hG₀
  have hP : ‖fieldPencil (respHam p.1) E b ν₀ - fieldPencil (respHam q.1) E b' (ν q)‖ ≤
      V ^ 2 * ρ := by
    refine rootBranch_pencil_sub_norm _ _ _ _ _ _ _ fun z => ?_
    have h1 : |p.1 z - q.1 z| ≤ δ := by
      rw [abs_sub_comm]
      exact (norm_le_pi_norm (q.1 - p.1) z).trans hZ
    have h2 := rootBranch_smul_sub b b' (ν₀ z) (ν q z)
    have h3 : ‖ν₀ z - ν q z‖ ≤ ρ / 2 := by rw [norm_sub_rev]; exact hdiff z
    have h4 : |b| * ‖ν₀ z - ν q z‖ ≤ V ^ 2 * (ρ / 2) := by
      rw [abs_of_pos hb0]
      exact mul_le_mul hbV2 h3 (norm_nonneg _) (by positivity)
    have h5 : |b - b'| * ‖ν q z‖ ≤ 2 * V ^ 2 * δ * (2 * V) := by
      rw [abs_sub_comm]
      refine mul_le_mul (hbb.trans ?_) ((norm_le_pi_norm (ν q) z).trans hνqV) (norm_nonneg _)
        (by positivity)
      gcongr
    have h6 : 2 * V ^ 2 * δ * (2 * V) = 4 * (δ * V ^ 3) := by ring
    have h7 : ρ ≤ V ^ 2 * ρ := le_mul_of_one_le_left hρ.le (one_le_pow₀ hV1)
    have h8 : δ ≤ δ * V ^ 3 := le_mul_of_one_le_right hδ0 (one_le_pow₀ hV1)
    linarith
  have hGd : ‖rootBranch_G E γ ν q - G₀‖ ≤ 4 * V ^ 6 * ρ := by
    have eG : rootBranch_G E γ ν q = (fieldPencil (respHam q.1) E b' (ν q))⁻¹ := rfl
    have e := rootBranch_inv_sub hr.1 hroot.1
    rw [← eG, ← hG₀] at e
    rw [e]
    calc _ ≤ ‖rootBranch_G E γ ν q‖ *
          ‖fieldPencil (respHam p.1) E b ν₀ - fieldPencil (respHam q.1) E b' (ν q)‖ * ‖G₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 4 * V ^ 2 * (V ^ 2 * ρ) * V ^ 2 := by gcongr
      _ = 4 * V ^ 6 * ρ := by ring
  have hQd : ‖analyticQ (rootBranch_G E γ ν q) b' - analyticQ G₀ b‖ ≤ (10 * C₀)⁻¹ := by
    refine (rootBranch_Q_sub G₀ _ b b').trans ?_
    rw [abs_of_pos hb'0]
    have h1 : b' * (‖rootBranch_G E γ ν q - G₀‖ * (‖rootBranch_G E γ ν q‖ + ‖G₀‖)) ≤
        2 * V ^ 2 * (4 * V ^ 6 * ρ * (4 * V ^ 2 + V ^ 2)) := by gcongr
    have h2 : |b' - b| * (‖G₀‖ * ‖G₀‖) ≤ 2 * V ^ 2 * δ * (V ^ 2 * V ^ 2) := by
      refine mul_le_mul (hbb.trans ?_) (mul_le_mul hG0 hG0 (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
      gcongr
    have h3 : 2 * V ^ 2 * δ * (V ^ 2 * V ^ 2) ≤ 2 * V ^ 10 * ρ := by
      have : δ ≤ ρ := by linarith
      have : V ^ 6 ≤ V ^ 10 := pow_le_pow_right₀ hV1 (by norm_num)
      calc 2 * V ^ 2 * δ * (V ^ 2 * V ^ 2) = 2 * V ^ 6 * δ := by ring
        _ ≤ 2 * V ^ 10 * ρ := by gcongr
    have h4 : 2 * V ^ 2 * (4 * V ^ 6 * ρ * (4 * V ^ 2 + V ^ 2)) = 40 * V ^ 10 * ρ := by ring
    have h5 : 42 * V ^ 10 * ρ ≤ (10 * C₀)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      have e : 42 * V ^ 10 * ρ * (10 * C₀) = 420 * (ρ * C₀ * V ^ 10) := by ring
      have : 0 ≤ ρ * C₀ * V ^ 10 := by positivity
      linarith
    linarith
  -- the inverse cap at `q` by a Neumann bound
  set Q₀ := analyticQ G₀ b with hQ₀
  set Qq := analyticQ (rootBranch_G E γ ν q) b' with hQq
  have hC0 : 0 < C₀ := by linarith
  have hlow : ∀ v, (2 * C₀)⁻¹ * l2n v ≤ l2n ((1 - Qq) *ᵥ v) := by
    intro v
    have h1 : l2n v ≤ C₀ * l2n ((1 - Q₀) *ᵥ v) := by
      have e : (1 - Q₀)⁻¹ *ᵥ ((1 - Q₀) *ᵥ v) = v := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hdet0, one_mulVec]
      calc l2n v = l2n ((1 - Q₀)⁻¹ *ᵥ ((1 - Q₀) *ᵥ v)) := by rw [e]
        _ ≤ ‖(1 - Q₀)⁻¹‖ * l2n ((1 - Q₀) *ᵥ v) := rootBranch_mulVec_le _ _
        _ ≤ C₀ * l2n ((1 - Q₀) *ᵥ v) := by gcongr
    have h2 : l2n ((Qq - Q₀) *ᵥ v) ≤ (10 * C₀)⁻¹ * l2n v :=
      (rootBranch_mulVec_le _ _).trans (by gcongr)
    have e2 : (1 - Qq) *ᵥ v = (1 - Q₀) *ᵥ v - (Qq - Q₀) *ᵥ v := by
      rw [← sub_mulVec]
      congr 1
      abel
    have h3 := rootBranch_l2_sub ((1 - Q₀) *ᵥ v) ((Qq - Q₀) *ᵥ v)
    rw [← e2] at h3
    have hCd : C₀ * l2n ((Qq - Q₀) *ᵥ v) ≤ l2n v / 10 := by
      calc C₀ * l2n ((Qq - Q₀) *ᵥ v) ≤ C₀ * ((10 * C₀)⁻¹ * l2n v) := by gcongr
        _ = l2n v / 10 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h3 hC0.le
    rw [mul_sub] at h4
    have ha : 0 ≤ l2n v := norm_nonneg _
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hdetq : IsUnit (1 - Qq).det := rootBranch_det_of_low (by positivity) hlow
  have hnq : ‖(1 - Qq)⁻¹‖ ≤ 2 * C₀ := by
    have := rootBranch_inv_norm (by positivity) (mul_nonsing_inv _ hdetq) hlow
    rwa [one_div, inv_inv] at this
  exact ⟨hν'1, hr, hdiff, huniq, ⟨hb'0, hb'hi⟩, hyq, hνqV, hGq, hsym, hdetq, hnq⟩

/-- At a state of the step ball, `I − βS` is invertible, `R v = (I − Q)⁻¹ v`, and
`‖R‖_{∞→∞} ≤ 2C₀V`. -/
private theorem rootBranch_R_facts {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) :
    IsUnit (1 - remVar γ q.2 • rootBranch_S E γ (rootBranch_ν E γ ρ ν₀) q) ∧
      (∀ v, rootBranch_R E γ (rootBranch_ν E γ ρ ν₀) q v =
        (1 - analyticQ (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q) (remVar γ q.2))⁻¹ *ᵥ v) ∧
      ‖rootBranch_R E γ (rootBranch_ν E γ ρ ν₀) q‖ ≤ 2 * C₀ * V := by
  obtain ⟨hV1, hcard, -⟩ := rootBranch_base h
  obtain ⟨-, -, -, -, -, -, -, -, hsym, hdet, hn⟩ := rootBranch_pt h hq
  obtain ⟨hu, hinv⟩ := rootBranch_unit hsym (remVar γ q.2) hdet
  refine ⟨hu, hinv, ?_⟩
  have hC0 : 0 ≤ 2 * C₀ := (norm_nonneg _).trans hn
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have e : rootBranch_R E γ (rootBranch_ν E γ ρ ν₀) q v =
      (1 - analyticQ (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q) (remVar γ q.2))⁻¹ *ᵥ v :=
    hinv v
  rw [e]
  calc _ ≤ l2n ((1 - analyticQ (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q)
        (remVar γ q.2))⁻¹ *ᵥ v) := rootBranch_sup_l2 _
    _ ≤ ‖(1 - analyticQ (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q) (remVar γ q.2))⁻¹‖ *
        l2n v := rootBranch_mulVec_le _ _
    _ ≤ 2 * C₀ * (V * ‖v‖) := by
        gcongr
        exact rootBranch_l2_sup hcard hV1 v
    _ = 2 * C₀ * V * ‖v‖ := by ring

/-- The step ball is open and convex. -/
private theorem rootBranch_U_open_convex (C₀ V ρ : ℝ) (p : (Site l → ℝ) × ℝ)
    (hN : 0 ≤ 1000 * C₀ * V ^ 18) :
    IsOpen (rootBranch_U C₀ V ρ p) ∧ Convex ℝ (rootBranch_U C₀ V ρ p) := by
  refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [rootBranch_U, Set.mem_ofPred_eq] at hx hy ⊢
  have e1 : (a • x + b • y).1 - p.1 = a • (x.1 - p.1) + b • (y.1 - p.1) := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
    nth_rewrite 1 [show p.1 = (a + b) • p.1 by rw [hab, one_smul]]
    rw [add_smul, smul_sub, smul_sub]
    abel
  have e2 : (a • x + b • y).2 - p.2 = a * (x.2 - p.2) + b * (y.2 - p.2) := by
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    nth_rewrite 1 [show p.2 = (a + b) * p.2 by rw [hab, one_mul]]
    ring
  have h1 : ‖(a • x + b • y).1 - p.1‖ ≤ a * ‖x.1 - p.1‖ + b * ‖y.1 - p.1‖ := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have h2 : |(a • x + b • y).2 - p.2| ≤ a * |x.2 - p.2| + b * |y.2 - p.2| := by
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h3 : (‖(a • x + b • y).1 - p.1‖ + |(a • x + b • y).2 - p.2|) * (1000 * C₀ * V ^ 18) ≤
      a * ((‖x.1 - p.1‖ + |x.2 - p.2|) * (1000 * C₀ * V ^ 18)) +
        b * ((‖y.1 - p.1‖ + |y.2 - p.2|) * (1000 * C₀ * V ^ 18)) := by
    have := add_le_add h1 h2
    nlinarith
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have h4 : a * ((‖x.1 - p.1‖ + |x.2 - p.2|) * (1000 * C₀ * V ^ 18)) < a * ρ :=
      mul_lt_mul_of_pos_left hx ha0
    have h5 : b * ((‖y.1 - p.1‖ + |y.2 - p.2|) * (1000 * C₀ * V ^ 18)) ≤ b * ρ :=
      mul_le_mul_of_nonneg_left hy.le hb
    have h6 : a * ρ + b * ρ = ρ := by rw [← add_mul, hab, one_mul]
    linarith

/-- The smooth local branch through a positive root at which `I − Q` is invertible, in a real
diagonal shift of `H` and the width `β` (the implicit function theorem with Jacobian `I − Q`). -/
private theorem rootBranch_localBranch {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E β : ℝ} (hβ : 0 < β) {ν : Site l → ℂ}
    (hν : IsPositiveRoot H E β ν)
    (hdetQ : IsUnit (1 - analyticQ (fieldPencil H E β ν)⁻¹ β).det) :
    ∃ U ∈ nhds ((0 : Site l → ℝ), β), ∃ f : (Site l → ℝ) × ℝ → (Site l → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ f (0, β) = ν ∧
      ∀ p ∈ U, IsPositiveRoot (H + diagonal fun x => ((p.1 x : ℝ) : ℂ)) E p.2 (f p) := by
  classical
  set R : ((Site l → ℝ) × ℝ) × (Site l → ℂ) → (Site l → ℂ) := fun pw =>
    pw.2 - root_field (H + diagonal fun x => ((pw.1.1 x : ℝ) : ℂ)) E pw.1.2 pw.2 with hR_def
  set u₀ : ((Site l → ℝ) × ℝ) × (Site l → ℂ) := (((0 : Site l → ℝ), β), ν) with hu₀
  have hH0 : (H + diagonal fun x => (((0 : Site l → ℝ) x : ℝ) : ℂ)) = H := by simp
  have hfix : root_field H E β ν = ν := funext fun x => (hν.2.1 x).symm
  have hRu : R u₀ = 0 := by
    simp only [hR_def, hu₀, hH0, hfix, sub_self]
  have hdet0 : (fieldPencil (H + diagonal fun x => (((u₀.1.1 x : ℝ)) : ℂ)) E u₀.1.2 u₀.2).det
      ≠ 0 := by
    simp only [hu₀, hH0]
    exact isUnit_iff_ne_zero.mp hν.1
  have hRc : ContDiffAt ℝ ω R u₀ := contDiffAt_snd.sub (root_field_contDiffAt hdet0)
  obtain ⟨L, hL, hLQ⟩ := root_field_hasFDerivAt hH hHr hν.1
  have hRw : HasFDerivAt (fun w => R (u₀.1, w))
      (ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ) ν := by
    have hfun : (fun w => R (u₀.1, w)) = fun w => w - root_field H E β w := by
      funext w
      simp only [hR_def, hu₀, hH0]
    rw [hfun]
    exact (hasFDerivAt_id ν).sub (hL.restrictScalars ℝ)
  have hRw' : HasFDerivAt (fun w => R (u₀.1, w))
      ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)) ν :=
    (hRc.differentiableAt (by simp)).hasFDerivAt.comp ν (hasFDerivAt_prodMk_right u₀.1 ν)
  have hEq := hRw'.unique hRw
  set M := ContinuousLinearMap.id ℝ (Site l → ℂ) - L.restrictScalars ℝ with hM
  have hinj : Function.Injective M := by
    intro v₁ v₂ hv
    set v := v₁ - v₂
    have hv0 : M v = 0 := by rw [map_sub, hv, sub_self]
    have hvQ : analyticQ (fieldPencil H E β ν)⁻¹ β *ᵥ v = v := by
      rw [← hLQ]
      have : v - L v = 0 := hv0
      exact (sub_eq_zero.mp this).symm
    have h1 : (1 - analyticQ (fieldPencil H E β ν)⁻¹ β) *ᵥ v = 0 := by
      rw [sub_mulVec, one_mulVec, hvQ, sub_self]
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hdetQ) h1)
  have hinv : ((fderiv ℝ R u₀).comp (ContinuousLinearMap.inr ℝ _ _)).IsInvertible := by
    rw [hEq]
    refine ⟨(LinearEquiv.ofInjectiveEndo (M : (Site l → ℂ) →ₗ[ℝ] (Site l → ℂ))
      hinj).toContinuousLinearEquiv, ?_⟩
    ext v
    simp
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set f := hRc.implicitFunction pn hinv with hf_def
  have hf0 : f u₀.1 = u₀.2 := hRc.implicitFunction_apply_self pn hinv
  have hfc : ContDiffAt ℝ ω f u₀.1 := hRc.contDiffAt_implicitFunction pn hinv
  have h1 := hRc.eventually_apply_implicitFunction pn hinv
  have h2 : ∀ᶠ p in nhds u₀.1, ContDiffAt ℝ ω f p := hfc.eventually (by simp)
  have h3 : ∀ᶠ p in nhds u₀.1, 0 < p.2 :=
    (continuous_snd.tendsto u₀.1).eventually (lt_mem_nhds hβ)
  have h4 : ∀ᶠ p in nhds u₀.1, ∀ x, 0 < (f p x).im := by
    rw [Filter.eventually_all]
    intro x
    have ht : Filter.Tendsto (fun p => (f p x).im) (nhds u₀.1) (nhds (ν x).im) := by
      have := (Complex.continuous_im.tendsto _).comp
        (((continuous_apply x).tendsto _).comp hfc.continuousAt.tendsto)
      rwa [Function.comp_def, Function.comp_def, hf0] at this
    exact ht.eventually (lt_mem_nhds (hν.2.2 x))
  refine ⟨{p | R (p, f p) = R u₀ ∧ ContDiffAt ℝ ω f p ∧ 0 < p.2 ∧ ∀ x, 0 < (f p x).im},
    h1.and (h2.and (h3.and h4)), f, ?_, hf0, ?_⟩
  · intro p hp
    exact (hp.2.1.of_le le_top).contDiffWithinAt
  · rintro p ⟨hp1, -, hp3, hp4⟩
    have hHp : (H + diagonal fun x => ((p.1 x : ℝ) : ℂ)).IsHermitian :=
      hH.add (isHermitian_diagonal_of_self_adjoint _
        (funext fun x => Complex.conj_ofReal (p.1 x)))
    refine ⟨isUnit_iff_ne_zero.mpr (root_det_ne_zero hHp hp3 hp4), fun x => ?_, hp4⟩
    rw [hRu] at hp1
    exact congrFun (sub_eq_zero.mp hp1) x

/-- On the step ball the continued root is smooth: near each state it is the implicit
function of (4.2). -/
private theorem rootBranch_contDiffAt {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rootBranch_ν E γ ρ ν₀) q := by
  have hρ : 0 < ρ := h.2.2.2.2.2.2.2.1
  have hγ : 0 < γ := h.2.1
  have hN : 0 ≤ 1000 * C₀ * V ^ 18 := by
    have hC := h.1
    obtain ⟨hV1, -⟩ := rootBranch_base h
    positivity
  obtain ⟨-, hr, hdiff, -, ⟨hb0, -⟩, -, -, -, -, hdet, -⟩ := rootBranch_pt h hq
  set ν := rootBranch_ν E γ ρ ν₀ with hνdef
  obtain ⟨U', hU', f, hf, hf0, hfr⟩ :=
    rootBranch_localBranch (rootBranch_herm q.1) (rootBranch_real q.1) hb0 hr hdet
  set Ψ : (Site l → ℝ) × ℝ → (Site l → ℝ) × ℝ := fun q' => (q'.1 - q.1, remVar γ q'.2)
    with hΨdef
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_fst.sub contDiff_const).prodMk
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  have hΨ0 : Ψ q = (0, remVar γ q.2) := by simp [hΨdef]
  have hU'' : U' ∈ nhds (Ψ q) := by rwa [hΨ0]
  have hUΨ : ∀ᶠ q' in nhds q, Ψ q' ∈ U' := hΨ.continuous.continuousAt.preimage_mem_nhds hU''
  have hgc : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' => f (Ψ q')) q :=
    (hf.contDiffAt hU'').comp q hΨ.contDiffAt
  have hg0 : f (Ψ q) = ν q := by rw [hΨ0, hf0]
  have hH : ∀ q' : (Site l → ℝ) × ℝ,
      respHam q.1 + diagonal (fun x => (((Ψ q').1 x : ℝ) : ℂ)) = respHam q'.1 := fun q' => by
    ext x z
    by_cases hxz : x = z
    · subst hxz
      simp [respHam, hΨdef]
    · simp [respHam, hΨdef, diagonal_apply_ne _ hxz]
  have hroot' : ∀ᶠ q' in nhds q,
      IsPositiveRoot (respHam q'.1) E (remVar γ q'.2) (f (Ψ q')) :=
    hUΨ.mono fun q' hq' => by
      have := hfr _ hq'
      rwa [hH] at this
  have hball : ∀ᶠ q' in nhds q, dist (f (Ψ q')) (ν q) < ρ / 2 := by
    have := hgc.continuousAt.tendsto
    rw [hg0] at this
    exact this.eventually (Metric.ball_mem_nhds _ (half_pos hρ))
  have hUo : ∀ᶠ q' in nhds q, q' ∈ rootBranch_U C₀ V ρ p :=
    (rootBranch_U_open_convex C₀ V ρ p hN).1.mem_nhds hq
  have heq : (fun q' => f (Ψ q')) =ᶠ[nhds q] ν := by
    filter_upwards [hroot', hball, hUo] with q' h1 h2 h3
    obtain ⟨-, -, -, huniq, -⟩ := rootBranch_pt h h3
    refine huniq _ h1 fun x => ?_
    rw [dist_eq_norm] at h2
    calc ‖f (Ψ q') x - ν₀ x‖ = ‖(f (Ψ q') - ν q) x + (ν q x - ν₀ x)‖ := by
          rw [Pi.sub_apply]; ring_nf
      _ ≤ ‖f (Ψ q') - ν q‖ + ρ / 2 :=
          (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm _ x) (hdiff x))
      _ ≤ ρ := by linarith
  exact hgc.congr_of_eventuallyEq heq.symm

private theorem rootBranch_pencil_eq (Y : Site l → ℝ) (E b : ℝ) (w : Site l → ℂ) :
    fieldPencil (respHam Y) E b w = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      rootBranch_dg (rootBranch_incl Y - b • w) := by
  ext i j
  simp only [fieldPencil, respHam, rootBranch_dg_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, diagonal_apply]
  split_ifs with hij
  · subst hij
    simp [rootBranch_incl_apply, Complex.real_smul]
    ring
  · simp

private theorem rootBranch_hasFDeriv_b (γ : ℝ) (q : (Site l → ℝ) × ℝ) :
    HasFDerivAt (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2)
      (-(remVar γ q.2) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) q := by
  have h1 : HasDerivAt (fun s : ℝ => γ * Real.exp (-s)) (γ * (Real.exp (-q.2) * -1)) q.2 :=
    ((Real.hasDerivAt_exp (-q.2)).comp q.2 (hasDerivAt_neg q.2)).const_mul γ
  have hs : HasFDerivAt (Prod.snd : (Site l → ℝ) × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) q := hasFDerivAt_snd
  have h2 := h1.comp_hasFDerivAt q hs
  have e1 : (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) =
      (fun s : ℝ => γ * Real.exp (-s)) ∘ Prod.snd := rfl
  have e2 : -(remVar γ q.2) = γ * (Real.exp (-q.2) * -1) := by simp only [remVar]; ring
  rw [e1, e2]
  exact h2

private theorem rootBranch_N_nonneg {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) : 0 ≤ 1000 * C₀ * V ^ 18 := by
  have hC := h.1
  obtain ⟨hV1, -⟩ := rootBranch_base h
  have : 0 ≤ C₀ := by linarith
  have : 0 ≤ V := by linarith
  positivity

/-- First derivatives on the step ball: `Dν = −S X` and `DG = −G diag(X ·) G`. -/
private theorem rootBranch_hasFDeriv_νG {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) :
    HasFDerivAt (rootBranch_ν E γ ρ ν₀) (rootBranch_L1 E γ (rootBranch_ν E γ ρ ν₀) q) q ∧
      HasFDerivAt (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀))
        (rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀) q) q := by
  have hN := rootBranch_N_nonneg h
  obtain ⟨-, hr, -⟩ := rootBranch_pt h hq
  obtain ⟨hu, -, -⟩ := rootBranch_R_facts h hq
  set ν := rootBranch_ν E γ ρ ν₀ with hνdef
  have hd : DifferentiableAt ℝ ν q := (rootBranch_contDiffAt h hq).differentiableAt (by simp)
  have hf := hd.hasFDerivAt
  generalize fderiv ℝ ν q = D at hf
  set b := remVar γ q.2 with hb
  set fs := ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ
  set sn := ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ
  have hbd := rootBranch_hasFDeriv_b (l := l) γ q
  set P' := rootBranch_incl.comp fs - (b • D + (-b • sn).smulRight (ν q)) with hP'def
  have hP : HasFDerivAt (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q'))
      (rootBranch_dg.comp P') q := by
    have e : (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) = fun q' =>
        (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
          rootBranch_dg ((rootBranch_incl.comp fs) q' - remVar γ q'.2 • ν q') := by
      funext q'
      exact rootBranch_pencil_eq q'.1 E _ _
    rw [e]
    exact ((rootBranch_dg.hasFDerivAt).comp q
      (((rootBranch_incl.comp fs).hasFDerivAt).sub (hbd.smul hf))).const_add _
  have hU : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (ν q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr.1
  have hG1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit).comp q hP
  have e1 : ((hU.unit⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
      rootBranch_G E γ ν q := by
    rw [Matrix.coe_units_inv, IsUnit.unit_spec]
    rfl
  have e2 : (Ring.inverse ∘ fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (ν q')) =
      rootBranch_G E γ ν := by
    funext q'
    exact (Matrix.nonsing_inv_eq_ringInverse _).symm
  rw [e1, e2] at hG1
  set G := rootBranch_G E γ ν q with hGdef
  have heq : ν =ᶠ[nhds q] fun q' => rootBranch_diag (rootBranch_G E γ ν q') := by
    filter_upwards [(rootBranch_U_open_convex C₀ V ρ p hN).1.mem_nhds hq] with q' hq'
    obtain ⟨-, hr', -⟩ := rootBranch_pt h hq'
    funext x
    exact hr'.2.1 x
  have h2 := ((rootBranch_diag.hasFDerivAt).comp q hG1).congr_of_eventuallyEq heq
  have hDeq := hf.unique h2
  have hP'h : ∀ k, P' k = rootBranch_u γ ν q k - b • D k := by
    intro k
    funext x
    simp [hP'def, rootBranch_u, fs, sn, rootBranch_incl_apply, Complex.real_smul]
    ring
  have key : ∀ k, D k = -(rootBranch_S E γ ν q (P' k)) := by
    intro k
    conv_lhs => rw [hDeq]
    funext x
    simp [rootBranch_S, rootBranch_sandL_apply, rootBranch_dg_apply,
      ContinuousLinearMap.mulLeftRight_apply, hGdef]
    rfl
  have hR1 : rootBranch_R E γ ν q * (1 - b • rootBranch_S E γ ν q) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hY : ∀ k, P' k = rootBranch_X E γ ν q k := by
    intro k
    set Y := P' k with hYdef
    have hSY : rootBranch_S E γ ν q Y = -(D k) := by rw [key k, neg_neg]
    have h3 : (1 - b • rootBranch_S E γ ν q) Y = rootBranch_u γ ν q k := by
      change Y - b • rootBranch_S E γ ν q Y = _
      rw [hSY, hYdef, hP'h k, smul_neg, sub_neg_eq_add, sub_add_cancel]
    calc Y = (rootBranch_R E γ ν q * (1 - b • rootBranch_S E γ ν q)) Y := by
          rw [hR1, one_apply_eq_self]
      _ = rootBranch_R E γ ν q ((1 - b • rootBranch_S E γ ν q) Y) := rfl
      _ = rootBranch_R E γ ν q (rootBranch_u γ ν q k) := by rw [h3]
  have hDL : D = rootBranch_L1 E γ ν q := by
    refine ContinuousLinearMap.ext fun k => ?_
    rw [key k, hY k]
    rfl
  refine ⟨hDL ▸ hf, ?_⟩
  convert hG1 using 1
  refine ContinuousLinearMap.ext fun k => ?_
  change _ = -(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ) G G
    (rootBranch_dg (P' k)))
  rw [hY k]
  rfl

/-! ### Bounded Lipschitz functions and their derivatives on a set -/

/-- `f` is bounded by `a` and `a`-Lipschitz on `U`. -/
def rootBranch_TP {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (U : Set E) (f : E → F) (a : ℝ) : Prop :=
  (∀ q ∈ U, ‖f q‖ ≤ a) ∧ ∀ q ∈ U, ∀ q' ∈ U, ‖f q - f q'‖ ≤ a * ‖q - q'‖

/-- `f` has the derivative `f'` on `U`, and `f`, `f'` are bounded by `T^k` and
`T^k`-Lipschitz on `U`. -/
def rootBranch_Good {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (T : ℝ) (k : ℕ) (f : E → F)
    (f' : E → E →L[ℝ] F) : Prop :=
  (∀ q ∈ U, HasFDerivAt f (f' q) q) ∧ rootBranch_TP U f (T ^ k) ∧ rootBranch_TP U f' (T ^ k)

section TP

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {U : Set E}

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tp_mono {f : E → F₁} {a b : ℝ} (hab : a ≤ b)
    (hf : rootBranch_TP U f a) : rootBranch_TP U f b :=
  ⟨fun q hq => (hf.1 q hq).trans hab, fun q hq q' hq' =>
    (hf.2 q hq q' hq').trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

omit [NormedSpace ℝ E] in
private theorem rootBranch_tp_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB' : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {f : E → F₁}
    {g : E → F₂} {a b : ℝ} (hf : rootBranch_TP U f a) (hg : rootBranch_TP U g b) :
    rootBranch_TP U (fun q => B (f q) (g q)) (2 * a * b) := by
  refine ⟨fun q hq => ?_, fun q hq q' hq' => ?_⟩
  · have ha := (norm_nonneg _).trans (hf.1 q hq)
    have hb := (norm_nonneg _).trans (hg.1 q hq)
    calc ‖B (f q) (g q)‖ ≤ ‖f q‖ * ‖g q‖ := hB' _ _
      _ ≤ a * b := mul_le_mul (hf.1 q hq) (hg.1 q hq) (norm_nonneg _) ha
      _ ≤ 2 * a * b := by nlinarith [mul_nonneg ha hb]
  · have ha := (norm_nonneg _).trans (hf.1 q hq)
    have hb := (norm_nonneg _).trans (hg.1 q hq)
    have hd := norm_nonneg (q - q')
    have e : B (f q) (g q) - B (f q') (g q') =
        B (f q - f q') (g q) + B (f q') (g q - g q') := by
      rw [map_sub, map_sub, sub_apply]
      abel
    rw [e]
    calc _ ≤ ‖f q - f q'‖ * ‖g q‖ + ‖f q'‖ * ‖g q - g q'‖ :=
          (norm_add_le _ _).trans (add_le_add (hB' _ _) (hB' _ _))
      _ ≤ (a * ‖q - q'‖) * b + a * (b * ‖q - q'‖) := add_le_add
          (mul_le_mul (hf.2 q hq q' hq') (hg.1 q hq) (norm_nonneg _) (by positivity))
          (mul_le_mul (hf.1 q' hq') (hg.2 q hq q' hq') (norm_nonneg _) ha)
      _ = 2 * a * b * ‖q - q'‖ := by ring

omit [NormedSpace ℝ E] in
private theorem rootBranch_tp_clm (L : F₁ →L[ℝ] F₂) (hL' : ∀ x, ‖L x‖ ≤ ‖x‖) {f : E → F₁}
    {a : ℝ} (hf : rootBranch_TP U f a) : rootBranch_TP U (fun q => L (f q)) a := by
  refine ⟨fun q hq => (hL' _).trans (hf.1 q hq), fun q hq q' hq' => ?_⟩
  rw [← map_sub]
  exact (hL' _).trans (hf.2 q hq q' hq')

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tp_add {f g : E → F₁} {a b : ℝ} (hf : rootBranch_TP U f a)
    (hg : rootBranch_TP U g b) : rootBranch_TP U (fun q => f q + g q) (a + b) :=
  ⟨fun q hq => (norm_add_le _ _).trans (add_le_add (hf.1 q hq) (hg.1 q hq)),
    fun q hq q' hq' => by
      rw [add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hf.2 q hq q' hq') (hg.2 q hq q' hq'))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tp_sub {f g : E → F₁} {a b : ℝ} (hf : rootBranch_TP U f a)
    (hg : rootBranch_TP U g b) : rootBranch_TP U (fun q => f q - g q) (a + b) :=
  ⟨fun q hq => (norm_sub_le _ _).trans (add_le_add (hf.1 q hq) (hg.1 q hq)),
    fun q hq q' hq' => by
      rw [sub_sub_sub_comm, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hf.2 q hq q' hq') (hg.2 q hq q' hq'))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tp_neg {f : E → F₁} {a : ℝ} (hf : rootBranch_TP U f a) :
    rootBranch_TP U (fun q => -f q) a :=
  ⟨fun q hq => by rw [norm_neg]; exact hf.1 q hq, fun q hq q' hq' => by
    rw [neg_sub_neg, norm_sub_rev]; exact hf.2 q hq q' hq'⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tp_const (c : F₁) {a : ℝ} (hc : ‖c‖ ≤ a) :
    rootBranch_TP U (fun _ => c) a :=
  ⟨fun _ _ => hc, fun _ _ _ _ => by
    rw [sub_self, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans hc) (norm_nonneg _)⟩

private theorem rootBranch_tp_of_deriv (hU : Convex ℝ U) {f : E → F₁} {f' : E → E →L[ℝ] F₁}
    {a : ℝ} (hd : ∀ q ∈ U, HasFDerivAt f (f' q) q) (hb : ∀ q ∈ U, ‖f q‖ ≤ a)
    (hb' : ∀ q ∈ U, ‖f' q‖ ≤ a) : rootBranch_TP U f a :=
  ⟨hb, fun _ hq _ hq' => hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hd x hx).hasFDerivWithinAt) hb' hq' hq⟩

private theorem rootBranch_pow_le {T : ℝ} (hT : 2 ≤ T) {i k : ℕ} (h : i ≤ k) :
    T ^ i ≤ T ^ k :=
  pow_le_pow_right₀ (by linarith) h

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tpT_mono {T : ℝ} (hT : 2 ≤ T) {i k : ℕ} (h : i ≤ k) {f : E → F₁}
    (hf : rootBranch_TP U f (T ^ i)) : rootBranch_TP U f (T ^ k) :=
  rootBranch_tp_mono (rootBranch_pow_le hT h) hf

omit [NormedSpace ℝ E] in
private theorem rootBranch_tpT_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {T : ℝ}
    (hT : 2 ≤ T) {i j k : ℕ} (hk : i + j + 1 ≤ k) {f : E → F₁} {g : E → F₂}
    (hf : rootBranch_TP U f (T ^ i)) (hg : rootBranch_TP U g (T ^ j)) :
    rootBranch_TP U (fun q => B (f q) (g q)) (T ^ k) := by
  refine rootBranch_tp_mono ?_ (rootBranch_tp_bil B hB hf hg)
  have hT0 : 0 ≤ T := by linarith
  calc 2 * T ^ i * T ^ j ≤ T * T ^ i * T ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (pow_nonneg hT0 i))
          (pow_nonneg hT0 j)
    _ = T ^ (i + j + 1) := by ring
    _ ≤ T ^ k := rootBranch_pow_le hT hk

private theorem rootBranch_powT_add {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k) :
    T ^ i + T ^ j ≤ T ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hT0 : 0 ≤ T := by linarith
  have h1 := rootBranch_pow_le hT (show i ≤ m by omega)
  have h2 := rootBranch_pow_le hT (show j ≤ m by omega)
  have h3 : 2 * T ^ m ≤ T * T ^ m := mul_le_mul_of_nonneg_right hT (pow_nonneg hT0 m)
  rw [pow_succ]
  linarith

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tpT_add {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} (hf : rootBranch_TP U f (T ^ i)) (hg : rootBranch_TP U g (T ^ j)) :
    rootBranch_TP U (fun q => f q + g q) (T ^ k) :=
  rootBranch_tp_mono (rootBranch_powT_add hT hi hj) (rootBranch_tp_add hf hg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F₁] in
private theorem rootBranch_tpT_sub {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} (hf : rootBranch_TP U f (T ^ i)) (hg : rootBranch_TP U g (T ^ j)) :
    rootBranch_TP U (fun q => f q - g q) (T ^ k) :=
  rootBranch_tp_mono (rootBranch_powT_add hT hi hj) (rootBranch_tp_sub hf hg)

private theorem rootBranch_compL_le (L : F₁ →L[ℝ] F₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (M : E →L[ℝ] F₁) : ‖ContinuousLinearMap.compL ℝ E F₁ F₂ L M‖ ≤ ‖M‖ := by
  rw [ContinuousLinearMap.compL_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  exact (hL _).trans (M.le_opNorm g)

private theorem rootBranch_bil_R (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (x : F₁) (y : E →L[ℝ] F₂) :
    ‖B.precompR E x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hx : ‖B x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (hB x)
  calc ‖B.precompR E x y‖ = ‖(B x).comp y‖ := rfl
    _ ≤ ‖B x‖ * ‖y‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem rootBranch_bil_L (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) (u : E →L[ℝ] F₁) (y : F₂) :
    ‖B.precompL E u y‖ ≤ ‖u‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  rw [ContinuousLinearMap.precompL_apply]
  calc ‖B (u g) y‖ ≤ ‖u g‖ * ‖y‖ := hB _ _
    _ ≤ ‖u‖ * ‖g‖ * ‖y‖ := mul_le_mul_of_nonneg_right (u.le_opNorm g) (norm_nonneg _)
    _ = ‖u‖ * ‖y‖ * ‖g‖ := by ring

private theorem rootBranch_good_bil (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {T : ℝ}
    (hT : 2 ≤ T) {i j k : ℕ} (hk : i + j + 2 ≤ k) {f : E → F₁} {g : E → F₂}
    {f' : E → E →L[ℝ] F₁} {g' : E → E →L[ℝ] F₂}
    (hf : rootBranch_Good U T i f f') (hg : rootBranch_Good U T j g g') :
    rootBranch_Good U T k (fun q => B (f q) (g q))
      (fun q => B.precompR E (f q) (g' q) + B.precompL E (f' q) (g q)) :=
  ⟨fun q hq => B.hasFDerivAt_of_bilinear (hf.1 q hq) (hg.1 q hq),
    rootBranch_tpT_bil B hB hT (by omega) hf.2.1 hg.2.1,
    rootBranch_tpT_add hT (i := i + j + 1) (j := i + j + 1) (by omega) (by omega)
      (rootBranch_tpT_bil _ (rootBranch_bil_R B hB) hT le_rfl hf.2.1 hg.2.2)
      (rootBranch_tpT_bil _ (rootBranch_bil_L B hB) hT le_rfl hf.2.2 hg.2.1)⟩

private theorem rootBranch_good_clm (L : F₁ →L[ℝ] F₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) {T : ℝ} {k : ℕ}
    {f : E → F₁} {f' : E → E →L[ℝ] F₁} (hf : rootBranch_Good U T k f f') :
    rootBranch_Good U T k (fun q => L (f q)) (fun q => L.comp (f' q)) :=
  ⟨fun q hq => L.hasFDerivAt.comp q (hf.1 q hq), rootBranch_tp_clm L hL hf.2.1,
    rootBranch_tp_clm _ (rootBranch_compL_le L hL) hf.2.2⟩

private theorem rootBranch_good_add {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} {f' g' : E → E →L[ℝ] F₁} (hf : rootBranch_Good U T i f f')
    (hg : rootBranch_Good U T j g g') :
    rootBranch_Good U T k (fun q => f q + g q) (fun q => f' q + g' q) :=
  ⟨fun q hq => (hf.1 q hq).add (hg.1 q hq), rootBranch_tpT_add hT hi hj hf.2.1 hg.2.1,
    rootBranch_tpT_add hT hi hj hf.2.2 hg.2.2⟩

private theorem rootBranch_good_sub {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {f g : E → F₁} {f' g' : E → E →L[ℝ] F₁} (hf : rootBranch_Good U T i f f')
    (hg : rootBranch_Good U T j g g') :
    rootBranch_Good U T k (fun q => f q - g q) (fun q => f' q - g' q) :=
  ⟨fun q hq => (hf.1 q hq).sub (hg.1 q hq), rootBranch_tpT_sub hT hi hj hf.2.1 hg.2.1,
    rootBranch_tpT_sub hT hi hj hf.2.2 hg.2.2⟩

private theorem rootBranch_good_neg {T : ℝ} {k : ℕ} {f : E → F₁} {f' : E → E →L[ℝ] F₁}
    (hf : rootBranch_Good U T k f f') :
    rootBranch_Good U T k (fun q => -f q) (fun q => -f' q) :=
  ⟨fun q hq => (hf.1 q hq).neg, rootBranch_tp_neg hf.2.1, rootBranch_tp_neg hf.2.2⟩

private theorem rootBranch_good_const (c : F₁) {T : ℝ} {k : ℕ} (hc : ‖c‖ ≤ T ^ k) :
    rootBranch_Good U T k (fun _ => c) (fun _ => 0) :=
  ⟨fun q _ => hasFDerivAt_const c q, rootBranch_tp_const c hc,
    rootBranch_tp_const 0 (by rw [norm_zero]; exact (norm_nonneg _).trans hc)⟩

private theorem rootBranch_good_inv {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] {T : ℝ} (hT : 2 ≤ T) {i j k : ℕ} (hk : 2 * j + i + 2 ≤ k)
    {A : E → R} {A' : E → E →L[ℝ] R} (hA : rootBranch_Good U T i A A')
    (hu : ∀ q ∈ U, IsUnit (A q)) (hR : rootBranch_TP U (fun q => Ring.inverse (A q)) (T ^ j)) :
    rootBranch_Good U T k (fun q => Ring.inverse (A q))
      (fun q => -(ContinuousLinearMap.compL ℝ E R R (ContinuousLinearMap.mulLeftRight ℝ R
        (Ring.inverse (A q)) (Ring.inverse (A q))) (A' q))) := by
  refine ⟨fun q hq => ?_, rootBranch_tpT_mono (k := k) hT (by omega) hR, ?_⟩
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (hu q hq).unit
    rw [← Ring.inverse_unit, IsUnit.unit_spec] at h1
    have h2 := h1.comp q (hA.1 q hq)
    rw [ContinuousLinearMap.neg_comp] at h2
    exact h2
  · have h3 : rootBranch_TP U (fun q => ContinuousLinearMap.mulLeftRight ℝ R
        (Ring.inverse (A q)) (Ring.inverse (A q))) (T ^ (2 * j + 1)) :=
      rootBranch_tpT_bil _ (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ R) hT
        (by omega) hR hR
    have h4 := rootBranch_tpT_bil (ContinuousLinearMap.compL ℝ E R R)
      (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := k) (by omega) h3 hA.2.2
    exact rootBranch_tp_neg h4

end TP

/-! ### Bounds along the continued root -/


private theorem rootBranch_fst_norm :
    ‖ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_fst_le x

private theorem rootBranch_snd_norm :
    ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_snd_le x

private theorem rootBranch_incl_norm :
    ‖(rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun k => by
    rw [one_mul]; exact rootBranch_incl_le k

private theorem rootBranch_dg_norm :
    ‖(rootBranch_dg : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact rootBranch_dg_le v

/-- The map `w ↦ ((k, σ) ↦ σw)` does not increase norms. -/
private theorem rootBranch_Lu_norm (w : Site l → ℂ) :
    ‖ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
      (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) w‖ ≤ ‖w‖ := by
    change ‖(ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).smulRight w‖ ≤ ‖w‖
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right rootBranch_snd_norm (norm_nonneg _)
      _ = ‖w‖ := one_mul _

omit [NeZero l] in
private theorem rootBranch_u_eq' (γ : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
    (q : (Site l → ℝ) × ℝ) :
    rootBranch_u γ ν q = rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ) +
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
        (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) (remVar γ q.2 • ν q) := rfl

private theorem rootBranch_T_ge {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) : 2 ≤ 200 * C₀ * V ^ 8 := by
  have hC := h.1
  obtain ⟨hV1, -⟩ := rootBranch_base h
  have : 1 ≤ V ^ 8 := one_le_pow₀ hV1
  nlinarith

/-- Pointwise bounds on the step ball by `T = 200C₀V⁸`. -/
private theorem rootBranch_ptb {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) :
    ‖rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖rootBranch_ν E γ ρ ν₀ q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖remVar γ q.2‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖rootBranch_R E γ (rootBranch_ν E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖rootBranch_L1 E γ (rootBranch_ν E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀) q‖ ≤ 200 * C₀ * V ^ 8 ∧
      ‖-(remVar γ q.2) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 200 * C₀ * V ^ 8 := by
  obtain ⟨hV1, -⟩ := rootBranch_base h
  have hC := h.1
  obtain ⟨-, -, -, -, ⟨hb0, hb⟩, -, hν, hG, -⟩ := rootBranch_pt h hq
  obtain ⟨-, -, hR⟩ := rootBranch_R_facts h hq
  set ν := rootBranch_ν E γ ρ ν₀ with hνdef
  set b := remVar γ q.2 with hbdef
  set G := rootBranch_G E γ ν q with hGdef
  have hV0 : 0 ≤ V := by linarith
  have hC0 : 0 ≤ C₀ := by linarith
  have p2 : V ^ 2 ≤ V ^ 8 := pow_le_pow_right₀ hV1 (by norm_num)
  have p1 : V ≤ V ^ 8 := le_self_pow₀ hV1 (by norm_num)
  have p3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
  have hCV : 1 ≤ C₀ * V ^ 8 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hV1)
  have hb' : ‖b‖ ≤ 2 * V ^ 2 := by rw [Real.norm_eq_abs, abs_of_pos hb0]; exact hb
  have hu : ‖rootBranch_u γ ν q‖ ≤ 5 * V ^ 3 := by
    have h1 : ‖rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)‖ ≤ 1 :=
      calc _ ≤ ‖(rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ))‖ *
            ‖ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul rootBranch_incl_norm rootBranch_fst_norm (norm_nonneg _)
            zero_le_one
        _ = 1 := one_mul 1
    have h2 : ‖(ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).smulRight (b • ν q)‖ ≤ 4 * V ^ 3 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      calc _ ≤ 1 * (2 * V ^ 2 * (2 * V)) := mul_le_mul rootBranch_snd_norm
            (mul_le_mul hb' hν (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
        _ = 4 * V ^ 3 := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 1 + 4 * V ^ 3 := add_le_add h1 h2
      _ ≤ 5 * V ^ 3 := by linarith
  have hX : ‖rootBranch_X E γ ν q‖ ≤ 10 * C₀ * V ^ 4 :=
    calc _ ≤ ‖rootBranch_R E γ ν q‖ * ‖rootBranch_u γ ν q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * C₀ * V * (5 * V ^ 3) := mul_le_mul hR hu (norm_nonneg _) (by positivity)
      _ = 10 * C₀ * V ^ 4 := by ring
  have hGG : ‖G‖ * ‖G‖ ≤ 16 * V ^ 4 :=
    calc _ ≤ 4 * V ^ 2 * (4 * V ^ 2) := mul_le_mul hG hG (norm_nonneg _) (by positivity)
      _ = 16 * V ^ 4 := by ring
  have hS : ‖rootBranch_S E γ ν q‖ ≤ 16 * V ^ 4 := (rootBranch_sandL_le G G).trans hGG
  have hL1 : ‖rootBranch_L1 E γ ν q‖ ≤ 160 * C₀ * V ^ 8 := by
    rw [rootBranch_L1, norm_neg]
    calc _ ≤ ‖rootBranch_S E γ ν q‖ * ‖rootBranch_X E γ ν q‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 16 * V ^ 4 * (10 * C₀ * V ^ 4) := mul_le_mul hS hX (norm_nonneg _) (by positivity)
      _ = 160 * C₀ * V ^ 8 := by ring
  have hDG : ‖rootBranch_DG E γ ν q‖ ≤ 160 * C₀ * V ^ 8 := by
    rw [rootBranch_DG, norm_neg]
    calc _ ≤ ‖ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ) G G‖ *
          ‖rootBranch_dg.comp (rootBranch_X E γ ν q)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖G‖ * ‖G‖) * (1 * ‖rootBranch_X E γ ν q‖) := mul_le_mul
          (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _ G G)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right rootBranch_dg_norm (norm_nonneg _)))
          (norm_nonneg _) (by positivity)
      _ ≤ 16 * V ^ 4 * (1 * (10 * C₀ * V ^ 4)) := mul_le_mul hGG
          (mul_le_mul_of_nonneg_left hX zero_le_one) (by positivity) (by positivity)
      _ = 160 * C₀ * V ^ 8 := by ring
  have hsn : ‖-b • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 2 * V ^ 2 := by
    rw [norm_smul, norm_neg]
    calc _ ≤ 2 * V ^ 2 * 1 := mul_le_mul hb' rootBranch_snd_norm (norm_nonneg _) (by positivity)
      _ = 2 * V ^ 2 := mul_one _
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith⟩

/-- On the step ball `G`, `ν`, `β` are bounded by `T` and `T`-Lipschitz, `T = 200C₀V⁸`. -/
private theorem rootBranch_tp_base {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) :
    rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 1) ∧
      rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_ν E γ ρ ν₀) ((200 * C₀ * V ^ 8) ^ 1) ∧
      rootBranch_TP (rootBranch_U C₀ V ρ p) (fun q : (Site l → ℝ) × ℝ => remVar γ q.2)
        ((200 * C₀ * V ^ 8) ^ 1) := by
  have hcv := (rootBranch_U_open_convex C₀ V ρ p (rootBranch_N_nonneg h)).2
  rw [pow_one]
  refine ⟨rootBranch_tp_of_deriv hcv (fun q hq => (rootBranch_hasFDeriv_νG h hq).2)
      (fun q hq => (rootBranch_ptb h hq).1) (fun q hq => (rootBranch_ptb h hq).2.2.2.2.2.1),
    rootBranch_tp_of_deriv hcv (fun q hq => (rootBranch_hasFDeriv_νG h hq).1)
      (fun q hq => (rootBranch_ptb h hq).2.1) (fun q hq => (rootBranch_ptb h hq).2.2.2.2.1),
    rootBranch_tp_of_deriv hcv (fun q _ => rootBranch_hasFDeriv_b γ q)
      (fun q hq => (rootBranch_ptb h hq).2.2.1) (fun q hq => (rootBranch_ptb h hq).2.2.2.2.2.2)⟩

private theorem rootBranch_ring_inv_sub {R : Type*} [Ring R] {a b : R} (ha : IsUnit a)
    (hb : IsUnit b) :
    Ring.inverse a - Ring.inverse b = Ring.inverse a * (b - a) * Ring.inverse b := by
  rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel b hb, mul_one,
    Ring.inverse_mul_cancel a ha, one_mul]

/-- On the step ball `S` and `βS` are bounded by `T³`, `T⁵` and Lipschitz. -/
private theorem rootBranch_tp_S {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) :
    rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_S E γ (rootBranch_ν E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 3) ∧
      rootBranch_TP (rootBranch_U C₀ V ρ p)
        (fun q => remVar γ q.2 • rootBranch_S E γ (rootBranch_ν E γ ρ ν₀) q)
        ((200 * C₀ * V ^ 8) ^ 5) := by
  have hT := rootBranch_T_ge h
  obtain ⟨hG, -, hb⟩ := rootBranch_tp_base h
  have hS := rootBranch_tpT_bil rootBranch_sandL rootBranch_sandL_le hT (k := 3) (by norm_num)
    hG hG
  refine ⟨hS, ?_⟩
  have := rootBranch_tpT_bil (ContinuousLinearMap.lsmul ℝ ℝ) (fun c x => (norm_smul c x).le) hT
    (k := 5) (by norm_num) hb hS
  simp only [ContinuousLinearMap.lsmul_apply] at this
  exact this

/-- On the step ball `R = (I − βS)⁻¹` is bounded by `T⁷` and `T⁷`-Lipschitz. -/
private theorem rootBranch_tp_R {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) :
    rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_R E γ (rootBranch_ν E γ ρ ν₀))
      ((200 * C₀ * V ^ 8) ^ 7) := by
  have hT := rootBranch_T_ge h
  have hT0 : 0 ≤ 200 * C₀ * V ^ 8 := by linarith
  have hbS := (rootBranch_tp_S h).2
  refine ⟨fun q hq => ((rootBranch_ptb h hq).2.2.2.1).trans
    (le_self_pow₀ (by linarith) (by norm_num)), fun q hq q' hq' => ?_⟩
  obtain ⟨hu, -, -⟩ := rootBranch_R_facts h hq
  obtain ⟨hu', -, -⟩ := rootBranch_R_facts h hq'
  have e := rootBranch_ring_inv_sub hu hu'
  have e2 : (1 - remVar γ q'.2 • rootBranch_S E γ (rootBranch_ν E γ ρ ν₀) q') -
      (1 - remVar γ q.2 • rootBranch_S E γ (rootBranch_ν E γ ρ ν₀) q) =
      remVar γ q.2 • rootBranch_S E γ (rootBranch_ν E γ ρ ν₀) q -
        remVar γ q'.2 • rootBranch_S E γ (rootBranch_ν E γ ρ ν₀) q' := by abel
  rw [e2] at e
  have hd := hbS.2 q hq q' hq'
  have hRq := (rootBranch_ptb h hq).2.2.2.1
  have hRq' := (rootBranch_ptb h hq').2.2.2.1
  simp only [rootBranch_R] at hRq hRq' ⊢
  rw [e]
  calc _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))
    _ ≤ (200 * C₀ * V ^ 8) * ((200 * C₀ * V ^ 8) ^ 5 * ‖q - q'‖) * (200 * C₀ * V ^ 8) :=
        mul_le_mul (mul_le_mul hRq hd (norm_nonneg _) hT0) hRq' (norm_nonneg _)
          (mul_nonneg hT0 (mul_nonneg (pow_nonneg hT0 5) (norm_nonneg _)))
    _ = (200 * C₀ * V ^ 8) ^ 7 * ‖q - q'‖ := by ring

private theorem rootBranch_c0_norm :
    ‖rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)‖ ≤ 1 :=
  calc _ ≤ ‖(rootBranch_incl : (Site l → ℝ) →L[ℝ] (Site l → ℂ))‖ *
        ‖ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul rootBranch_incl_norm rootBranch_fst_norm (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On the step ball `X`, `Dν`, `DG` are bounded and Lipschitz. -/
private theorem rootBranch_tp_X {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) :
    rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_X E γ (rootBranch_ν E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 12) ∧
      rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_L1 E γ (rootBranch_ν E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 16) ∧
      rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀))
        ((200 * C₀ * V ^ 8) ^ 16) := by
  have hT := rootBranch_T_ge h
  obtain ⟨hG, hν, hb⟩ := rootBranch_tp_base h
  have hS := (rootBranch_tp_S h).1
  have hR := rootBranch_tp_R h
  have hbν := rootBranch_tpT_bil (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun c x => (norm_smul c x).le) hT (k := 3) (by norm_num) hb hν
  have hLu := rootBranch_tp_clm (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ)
    (Site l → ℂ) (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ)) rootBranch_Lu_norm hbν
  have hc := rootBranch_tp_const (U := rootBranch_U C₀ V ρ p)
    (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))
    (a := (200 * C₀ * V ^ 8) ^ 0) (by rw [pow_zero]; exact rootBranch_c0_norm)
  have hu := rootBranch_tpT_add hT (k := 4) (by norm_num) (by norm_num) hc hLu
  have := rootBranch_tpT_bil (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
      (Site l → ℂ)) (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 12)
      (by norm_num) hR hu
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.lsmul_apply,
      ← rootBranch_u_eq'] at this
  have hX : rootBranch_TP (rootBranch_U C₀ V ρ p) (rootBranch_X E γ (rootBranch_ν E γ ρ ν₀))
      ((200 * C₀ * V ^ 8) ^ 12) := by
    exact this
  have hL := rootBranch_tp_neg (rootBranch_tpT_bil (ContinuousLinearMap.compL ℝ
    ((Site l → ℝ) × ℝ) (Site l → ℂ) (Site l → ℂ))
    (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 16) (by norm_num) hS hX)
  have hM := rootBranch_tpT_bil (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ))
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _) hT (k := 3) (by norm_num) hG hG
  have hcl : ∀ x : (Site l → ℝ) × ℝ →L[ℝ] (Site l → ℂ),
      ‖ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
        (Matrix (Site l) (Site l) ℂ) rootBranch_dg x‖ ≤ ‖x‖ := fun x => by
    rw [ContinuousLinearMap.compL_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
    exact (rootBranch_dg_le _).trans (x.le_opNorm g)
  have hdX := rootBranch_tp_clm (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
        (Matrix (Site l) (Site l) ℂ) rootBranch_dg) hcl hX
  have hD := rootBranch_tp_neg (rootBranch_tpT_bil (ContinuousLinearMap.compL ℝ
    ((Site l → ℝ) × ℝ) (Matrix (Site l) (Site l) ℂ) (Matrix (Site l) (Site l) ℂ))
    (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 16) (by norm_num) hM hdX)
  simp only [ContinuousLinearMap.compL_apply] at hL hD
  exact ⟨hX, hL, hD⟩

/-- On the step ball, `G` has the derivative `DG`, and `DG` is differentiable with a bounded
Lipschitz derivative; all bounds are powers of `T = 200C₀V⁸`. -/
private theorem rootBranch_good {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) :
    rootBranch_Good (rootBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 16
        (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) (rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀)) ∧
      ∃ DG2, rootBranch_Good (rootBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 114
        (rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀)) DG2 := by
  have hT := rootBranch_T_ge h
  obtain ⟨hG, hν, hb⟩ := rootBranch_tp_base h
  obtain ⟨-, hL1, hDG⟩ := rootBranch_tp_X h
  have hR := rootBranch_tp_R h
  have gG : rootBranch_Good (rootBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 16
      (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) (rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀)) :=
    ⟨fun q hq => (rootBranch_hasFDeriv_νG h hq).2, rootBranch_tpT_mono hT (by norm_num) hG, hDG⟩
  have gν : rootBranch_Good (rootBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 16
      (rootBranch_ν E γ ρ ν₀) (rootBranch_L1 E γ (rootBranch_ν E γ ρ ν₀)) :=
    ⟨fun q hq => (rootBranch_hasFDeriv_νG h hq).1, rootBranch_tpT_mono hT (by norm_num) hν, hL1⟩
  have gb : rootBranch_Good (rootBranch_U C₀ V ρ p) (200 * C₀ * V ^ 8) 2
      (fun q : (Site l → ℝ) × ℝ => remVar γ q.2)
      (fun q => -(remVar γ q.2) • ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := by
    refine ⟨fun q _ => rootBranch_hasFDeriv_b γ q, rootBranch_tpT_mono hT (by norm_num) hb, ?_⟩
    have h1 := rootBranch_tpT_bil (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun c x => (norm_smul c x).le) hT (k := 2) (by norm_num) (rootBranch_tp_neg hb)
      (rootBranch_tp_const (U := rootBranch_U C₀ V ρ p)
        (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) (a := (200 * C₀ * V ^ 8) ^ 0)
        (by rw [pow_zero]; exact rootBranch_snd_norm))
    simp only [ContinuousLinearMap.lsmul_apply] at h1
    exact h1
  refine ⟨gG, ?_⟩
  have gS := rootBranch_good_bil rootBranch_sandL rootBranch_sandL_le hT (k := 34) (by norm_num)
    gG gG
  have gbS := rootBranch_good_bil (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun c x => (norm_smul c x).le) hT (k := 38) (by norm_num) gb gS
  simp only [ContinuousLinearMap.lsmul_apply] at gbS
  have g1 := rootBranch_good_const (U := rootBranch_U C₀ V ρ p) (T := 200 * C₀ * V ^ 8) (k := 0)
    (1 : (Site l → ℂ) →L[ℝ] (Site l → ℂ))
    (by rw [pow_zero]; exact ContinuousLinearMap.norm_id_le)
  have gA := rootBranch_good_sub hT (k := 39) (by norm_num) (by norm_num) g1 gbS
  have gR := rootBranch_good_inv hT (j := 7) (k := 55) (by norm_num) gA
    (fun q hq => (rootBranch_R_facts h hq).1) hR
  have gbν := rootBranch_good_bil (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun c x => (norm_smul c x).le) hT (k := 20) (by norm_num) gb gν
  simp only [ContinuousLinearMap.lsmul_apply] at gbν
  have gLu := rootBranch_good_clm (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Site l → ℝ) × ℝ)
    (Site l → ℂ) (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ)) rootBranch_Lu_norm gbν
  have gc := rootBranch_good_const (U := rootBranch_U C₀ V ρ p) (T := 200 * C₀ * V ^ 8) (k := 0)
    (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))
    (by rw [pow_zero]; exact rootBranch_c0_norm)
  have gu := rootBranch_good_add hT (k := 21) (by norm_num) (by norm_num) gc gLu
  have gX := rootBranch_good_bil (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
    (Site l → ℂ)) (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 78) (by norm_num)
    gR gu
  have gM := rootBranch_good_bil (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Site l) (Site l) ℂ))
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _) hT (k := 34) (by norm_num) gG gG
  have gdX := rootBranch_good_clm (ContinuousLinearMap.compL ℝ ((Site l → ℝ) × ℝ) (Site l → ℂ)
    (Matrix (Site l) (Site l) ℂ) rootBranch_dg) (rootBranch_compL_le _ rootBranch_dg_le) gX
  have gD := rootBranch_good_neg (rootBranch_good_bil (ContinuousLinearMap.compL ℝ
    ((Site l → ℝ) × ℝ) (Matrix (Site l) (Site l) ℂ) (Matrix (Site l) (Site l) ℂ))
    (fun x y => ContinuousLinearMap.opNorm_comp_le x y) hT (k := 114) (by norm_num) gM gdX)
  simp only [ContinuousLinearMap.compL_apply, ← rootBranch_u_eq'] at gD
  exact ⟨_, gD⟩

/-- On the step ball the resolvent `G` along the continued root is smooth. -/
private theorem rootBranch_G_contDiffAt {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ}
    {ν₀ : Site l → ℂ} (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) q := by
  obtain ⟨-, hr, -⟩ := rootBranch_pt h hq
  have hν := rootBranch_contDiffAt h hq
  have hU : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) (rootBranch_ν E γ ρ ν₀ q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hr.1
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun q' : (Site l → ℝ) × ℝ => remVar γ q'.2) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hP : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2) (rootBranch_ν E γ ρ ν₀ q')) q := by
    have e : (fun q' => fieldPencil (respHam q'.1) E (remVar γ q'.2)
        (rootBranch_ν E γ ρ ν₀ q')) = fun q' =>
        (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
          rootBranch_dg ((rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q' -
            remVar γ q'.2 • rootBranch_ν E γ ρ ν₀ q') := by
      funext q'
      exact rootBranch_pencil_eq q'.1 E _ _
    rw [e]
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' : (Site l → ℝ) × ℝ =>
        (rootBranch_incl.comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) q') q :=
      (ContinuousLinearMap.contDiff _).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' : (Site l → ℝ) × ℝ =>
        remVar γ q'.2 • rootBranch_ν E γ ρ ν₀ q') q := hb.contDiffAt.smul hν
    have h3 := (rootBranch_dg.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt.comp q
      (h1.sub h2)
    exact contDiffAt_const.add h3
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q' => Ring.inverse
      (fieldPencil (respHam q'.1) E (remVar γ q'.2) (rootBranch_ν E γ ρ ν₀ q'))) q := by
    have h4 := contDiffAt_ringInverse ℝ (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hU.unit
    rw [IsUnit.unit_spec] at h4
    exact h4.comp q hP
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q' => ?_)
  exact Matrix.nonsing_inv_eq_ringInverse _

/-- On the step ball the derivatives of order `1` to `3` of `G` are at most `T^114`. -/
private theorem rootBranch_iFD_G {C₀ E γ V ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ}
    (h : rootBranch_Hyp C₀ E γ V ρ p ν₀) {q : (Site l → ℝ) × ℝ}
    (hq : q ∈ rootBranch_U C₀ V ρ p) {j : ℕ} (hj : j ∈ Finset.Icc 1 3) :
    ‖iteratedFDeriv ℝ j (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) q‖ ≤
      (200 * C₀ * V ^ 8) ^ 114 := by
  have hT := rootBranch_T_ge h
  have hT0 : 0 ≤ (200 * C₀ * V ^ 8) ^ 114 := pow_nonneg (by linarith) _
  obtain ⟨gG, DG2, g2⟩ := rootBranch_good h
  have hUo := (rootBranch_U_open_convex C₀ V ρ p (rootBranch_N_nonneg h)).1
  set G := rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) with hGdef
  set DG := rootBranch_DG E γ (rootBranch_ν E γ ρ ν₀) with hDGdef
  have e1 : ∀ x ∈ rootBranch_U C₀ V ρ p, fderiv ℝ G =ᶠ[nhds x] DG := fun x hx => by
    filter_upwards [hUo.mem_nhds hx] with y hy
    exact (gG.1 y hy).fderiv
  have e2 : fderiv ℝ (fderiv ℝ G) =ᶠ[nhds q] DG2 := by
    filter_upwards [hUo.mem_nhds hq] with y hy
    rw [(e1 y hy).fderiv_eq]
    exact (g2.1 y hy).fderiv
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj3⟩ := hj
  interval_cases j
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, (gG.1 q hq).fderiv]
    exact (gG.2.2.1 q hq).trans (rootBranch_pow_le hT (by norm_num))
  · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero,
      (e1 q hq).fderiv_eq, (g2.1 q hq).fderiv]
    exact g2.2.2.1 q hq
  · rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
      ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, e2.fderiv_eq]
    refine norm_fderiv_le_of_lip' ℝ hT0 ?_
    filter_upwards [hUo.mem_nhds hq] with y hy
    exact g2.2.2.2 y hy q hq

private theorem rootBranch_branch (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (E γ V ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    0 < γ → (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) →
    let U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
    IsBranch E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, contStep E γ ρ q ν₀ = some (ν q) ∧ ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2) ∧
      (∀ q ∈ U, InvBound (branchData (1 / γ) E γ ν q) (2 * C₀)) ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
        ∀ a b : Site l,
          ‖iteratedFDeriv ℝ j (fun q' => (branchData (1 / γ) E γ ν q').G a b) q‖ ≤ Cd * V ^ A :=
  by
  refine ⟨(200 * C₀) ^ 114, 912, by positivity, by norm_num, ?_⟩
  intro l _ E γ V ρ p ν₀ hγ hV hβV hroot hinv hcap hρ hρle U ν
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV0 : 0 < V := by nlinarith
  have hA : 0 < 1000 * C₀ * V ^ 18 := by positivity
  have hpow : 1 / (1000 * C₀) * V ^ (-18 : ℝ) = (1000 * C₀ * V ^ 18)⁻¹ := by
    rw [Real.rpow_neg hV0.le, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hρN : ρ * (1000 * C₀ * V ^ 18) ≤ 1 := by
    rw [hpow] at hρle
    calc ρ * (1000 * C₀ * V ^ 18) ≤ (1000 * C₀ * V ^ 18)⁻¹ * (1000 * C₀ * V ^ 18) := by gcongr
      _ = 1 := inv_mul_cancel₀ hA.ne'
  have h : rootBranch_Hyp C₀ E γ V ρ p ν₀ := ⟨hC₀, hγ, hV, hβV, hroot, hinv, hcap, hρ, hρN⟩
  have hUeq : U = rootBranch_U C₀ V ρ p := by
    ext q
    change _ < _ ↔ _ < _
    rw [hpow, lt_inv_mul_iff₀ hA, mul_comm]
  have hνeq : ν = rootBranch_ν E γ ρ ν₀ := rfl
  rw [hUeq, hνeq]
  have hUo := (rootBranch_U_open_convex C₀ V ρ p (rootBranch_N_nonneg h)).1
  have hp : p ∈ rootBranch_U C₀ V ρ p := by
    change _ < _
    simp only [sub_self, norm_zero, abs_zero, add_zero, zero_mul]
    exact hρ
  have hVA : (200 * C₀ * V ^ 8) ^ 114 = (200 * C₀) ^ 114 * V ^ (912 : ℝ) := by
    rw [show (912 : ℝ) = ((912 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine ⟨⟨hUo, fun q hq => ?_, fun q hq => (rootBranch_pt h hq).2.1⟩, hp, ?_,
    fun q hq => ⟨(rootBranch_pt h hq).1, (rootBranch_pt h hq).2.2.1⟩, fun q hq => ?_,
    fun q hq j hj => ?_⟩
  · exact (contDiffAt_infty.mp (rootBranch_contDiffAt h hq) 3).contDiffWithinAt
  · refine ((rootBranch_pt h hp).2.2.2.1 ν₀ hroot fun x => ?_).symm
    rw [sub_self, norm_zero]
    exact hρ.le
  · obtain ⟨-, hr, -, -, ⟨hb0, -⟩, -, -, -, -, hdet, hn⟩ := rootBranch_pt h hq
    have hh : 0 < (branchData (1 / γ) E γ (rootBranch_ν E γ ρ ν₀) q).h := by
      simp only [RespData.h, branchData]
      positivity
    refine (rootBranch_invBound_iff _ (2 * C₀) hh fun x => hr.2.2 x).mpr
      ⟨hdet, rootBranch_opNormLe_of_norm hn⟩
  · have hG := rootBranch_iFD_G h hq hj
    have hGc := contDiffAt_infty.mp (rootBranch_G_contDiffAt h hq) j
    have hjle : ((j : ℕ) : WithTop ℕ∞) ≤ ((j : ℕ) : WithTop ℕ∞) := le_rfl
    rw [← hVA]
    constructor
    · have heq : rootBranch_ν E γ ρ ν₀ =ᶠ[nhds q]
          (rootBranch_diag ∘ rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) := by
        filter_upwards [hUo.mem_nhds hq] with y hy
        funext x
        exact ((rootBranch_pt h hy).2.1).2.1 x
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hGc hjle).trans ?_
      calc _ ≤ 1 * ‖iteratedFDeriv ℝ j (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) q‖ :=
            mul_le_mul_of_nonneg_right rootBranch_diag_norm (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hG
    · intro a b
      have e : (fun q' => (branchData (1 / γ) E γ (rootBranch_ν E γ ρ ν₀) q').G a b) =
          rootBranch_entry a b ∘ rootBranch_G E γ (rootBranch_ν E γ ρ ν₀) := rfl
      rw [e]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hGc hjle).trans ?_
      calc _ ≤ 1 * ‖iteratedFDeriv ℝ j (rootBranch_G E γ (rootBranch_ν E γ ρ ν₀)) q‖ :=
            mul_le_mul_of_nonneg_right (rootBranch_entry_norm a b) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hG

end L2

/-- The continuation step from a positive root `ν₀` at `p` with inverse cap `C₀` and field
cap `V` is a `C³` branch of positive roots on the open step ball
`U = {p' | ‖Z' − Z‖_∞ + |s' − s| < V^{−18}ρ/(1000C₀)}`: it takes the value `ν₀` at `p`, stays
within `ρ/2` of `ν₀`, keeps the inverse cap `2C₀`, and its derivatives of order `1` to `3`
and those of the entries of `G` are at most `C_dV^A` (Proposition 7 [cl:out]: the implicit
function theorem while `y > 0` and `I − Q` is invertible). -/
theorem contStep_branch (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (E γ V ρ : ℝ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    0 < γ → (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) →
    let U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0
    IsBranch E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, contStep E γ ρ q ν₀ = some (ν q) ∧ ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2) ∧
      (∀ q ∈ U, InvBound (branchData (1 / γ) E γ ν q) (2 * C₀)) ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
        ∀ a b : Site l,
          ‖iteratedFDeriv ℝ j (fun q' => (branchData (1 / γ) E γ ν q').G a b) q‖ ≤ Cd * V ^ A :=
  rootBranch_branch C₀ hC₀

/-- The inverse cap in `L²(c)` is the counting operator bound on `(I − Q)⁻¹`: with
`𝒬 = diag(y)⁻¹Qdiag(y)` and `c = hy²` (5.9), for `h > 0` and `y > 0`,
`I − 𝒬` is invertible with `‖𝒮‖_{L²(c)} ≤ C` iff `I − Q` is invertible with
`‖(I − Q)⁻¹‖_{2→2} ≤ C`. -/
theorem invBound_iff_opNormLe (d : RespData l) (C : ℝ) (hh : 0 < d.h) (hy : ∀ x, 0 < d.y x) :
    InvBound d C ↔ IsUnit (1 - analyticQ d.G d.β).det ∧ OpNormLe (1 - analyticQ d.G d.β)⁻¹ C :=
  rootBranch_invBound_iff d C hh hy


end Anderson2D.Evol
