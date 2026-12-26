module

public import AndersonEdge.Curve.Field
public import AndersonEdge.Gap.Patches
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# The derivatives of the intensity kernel

The bound of the derivatives in `v` of (69.4) [disp:limit:4], from the moments of the counts and
Gaussian shells, §69.3 [ss:limit:3].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The value at `v` of (69.4) [disp:limit:4] for a real mark, as the difference of the two
parts. -/
def kernelMean {l : ℕ} [NeZero l] (sg h : ℝ) (G : (Site l → ℝ) → (Site l → ℂ) → ℝ) (v : ℝ) : ℝ :=
  (kernelNu sg h v fun U ψ => ENNReal.ofReal (G U ψ)).toReal -
    (kernelNu sg h v fun U ψ => ENNReal.ofReal (-G U ψ)).toReal

/-! ### Derivatives of the Gaussian density -/

/-- A real polynomial times the Gaussian weight is bounded. -/
private theorem smooth_poly_bound (p : Polynomial ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, |p.eval t| * Real.exp (-(t ^ 2 / 2)) ≤ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, hA, hA'⟩ := hp
    obtain ⟨B, hB, hB'⟩ := hq
    refine ⟨A + B, by positivity, fun t => ?_⟩
    rw [Polynomial.eval_add]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [add_mul]
    exact add_le_add (hA' t) (hB' t)
  | monomial n a =>
    refine ⟨|a| * (n.factorial * Real.exp (1 / 2)), by positivity, fun t => ?_⟩
    rw [Polynomial.eval_monomial, abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := (div_le_iff₀ (by positivity)).1 (Real.pow_div_factorial_le_exp |t| (abs_nonneg t) n)
    have h2 : Real.exp |t| * Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    calc |t| ^ n * Real.exp (-(t ^ 2 / 2))
        ≤ Real.exp |t| * n.factorial * Real.exp (-(t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = n.factorial * (Real.exp |t| * Real.exp (-(t ^ 2 / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The standard normal density as a multiple of the Gaussian weight. -/
private theorem smooth_pdf_eq : gaussianPDFReal 0 1 =
    fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  funext x
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]

/-- The standard normal density is smooth. -/
private theorem smooth_pdf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gaussianPDFReal 0 1) := by
  rw [smooth_pdf_eq]
  fun_prop

/-- All derivatives of the standard normal density decay faster than the third power, the decay of
the shells of §69.3 [ss:limit:3]. -/
private theorem smooth_pdf_decay (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
    |iteratedDeriv m (gaussianPDFReal 0 1) t| * (1 + |t|) ^ 3 ≤ A := by
  set p : Polynomial ℝ := (Polynomial.hermite m).map (algebraMap ℤ ℝ) with hp
  obtain ⟨A, hA, hA'⟩ := smooth_poly_bound (p * (1 + Polynomial.X ^ 2) ^ 3)
  set c := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * (8 * A) + 1, by positivity, fun t => ?_⟩
  have e : iteratedDeriv m (gaussianPDFReal 0 1) t =
      c * ((-1) ^ m * p.eval t * Real.exp (-(t ^ 2 / 2))) := by
    rw [smooth_pdf_eq, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, hp, Polynomial.eval_map_algebraMap]
  have h1 : (1 + |t|) ^ 3 ≤ 8 * (1 + t ^ 2) ^ 3 := by
    have : 1 + |t| ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    calc (1 + |t|) ^ 3 ≤ (2 * (1 + t ^ 2)) ^ 3 := by gcongr
      _ = _ := by ring
  have h2 := hA' t
  rw [Polynomial.eval_mul, abs_mul] at h2
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at h2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + t ^ 2) ^ 3)] at h2
  rw [e, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hc0, abs_of_pos (Real.exp_pos _)]
  calc c * (|p.eval t| * Real.exp (-(t ^ 2 / 2))) * (1 + |t|) ^ 3
      ≤ c * (|p.eval t| * Real.exp (-(t ^ 2 / 2))) * (8 * (1 + t ^ 2) ^ 3) := by gcongr
    _ = c * (8 * (|p.eval t| * (1 + t ^ 2) ^ 3 * Real.exp (-(t ^ 2 / 2)))) := by ring
    _ ≤ c * (8 * A) := by gcongr
    _ ≤ _ := by linarith

/-- The Gaussian weight of width `1/s` centred at `x`, as in (69.4) [disp:limit:4], is smooth. -/
private theorem smooth_weight (s x : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    fun w => s * gaussianPDFReal 0 1 (s * (w - x)) :=
  contDiff_const.mul (smooth_pdf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- The derivatives of the weight of width `1/s`: each one gains a factor `s`. -/
private theorem smooth_weight_deriv (m : ℕ) (s x v : ℝ) :
    iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w - x))) v =
      s ^ (m + 1) * iteratedDeriv m (gaussianPDFReal 0 1) (s * (v - x)) := by
  have h1 := congrFun (iteratedDeriv_comp_sub_const m
    (fun w => gaussianPDFReal 0 1 (s * w)) x) v
  have h2 := congrFun (iteratedDeriv_comp_const_mul (n := m)
    (smooth_pdf.of_le (by exact_mod_cast le_top)) s) (v - x)
  rw [iteratedDeriv_const_mul_field, h1, h2, pow_succ]
  ring

/-- "Gaussian shells", §69.3 [ss:limit:3]: the sum over the eigenvalues of the derivatives of order
`m` of the Gaussian weight of width `1/s` in (69.4) [disp:limit:4]. -/
theorem gauss_shells (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {n : Type} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (s v : ℝ), 1 ≤ s →
      ∑ j, |iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w - hK.eigenvalues j))) v| ≤
        C * s ^ (m + 1) * opWeight hK * (1 + |v|) := by
  obtain ⟨A, hA, hdec⟩ := smooth_pdf_decay m
  have hsum : Summable fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  set S : ℝ := ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  refine ⟨A * (2 * (S + 1)), by positivity, fun {n} _ _ {K} hK s v hs => ?_⟩
  obtain ⟨hW, hcount, -⟩ := opWeight_spec hK
  set W := opWeight hK
  have hs0 : 0 < s := by linarith
  let q : n → ℕ := fun j => ⌊|v - hK.eigenvalues j|⌋₊
  set N : ℕ := Finset.univ.sup q + 1 with hN
  have hq : ∀ j ∈ (Finset.univ : Finset n), q j ∈ Finset.range N := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := q) hj))
  -- One term in the shell number `k`.
  have hterm : ∀ j, |iteratedDeriv m (fun w => s * gaussianPDFReal 0 1
      (s * (w - hK.eigenvalues j))) v| ≤ s ^ (m + 1) * (A * (((q j : ℝ) + 1) ^ 3)⁻¹) := by
    intro j
    rw [smooth_weight_deriv, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hdec _)
    have h1 : (q j : ℝ) ≤ |v - hK.eigenvalues j| := Nat.floor_le (abs_nonneg _)
    have h2 : |v - hK.eigenvalues j| ≤ |s * (v - hK.eigenvalues j)| := by
      rw [abs_mul, abs_of_pos hs0]
      exact le_mul_of_one_le_left (abs_nonneg _) hs
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  -- The number of eigenvalues in the shell number `k`.
  have hcard : ∀ k : ℕ, ((Finset.univ.filter fun j => q j = k).card : ℝ) ≤
      W * ((1 + |v|) * (2 * (k + 1))) := by
    intro k
    have h1 : (Finset.univ.filter fun j => q j = k).card ≤ specCount hK (|v| + k + 1) := by
      unfold specCount
      refine Finset.card_le_card fun j hj => ?_
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h2 : |v - hK.eigenvalues j| < q j + 1 := Nat.lt_floor_add_one _
      rw [hj.2] at h2
      linarith [neg_abs_le (v - hK.eigenvalues j), le_abs_self v]
    refine (Nat.cast_le.2 h1).trans ((hcount _ (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : 0 ≤ |v| * (k : ℝ) := by positivity
    nlinarith [abs_nonneg v, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ∑ j, |iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w - hK.eigenvalues j))) v|
      ≤ ∑ j, s ^ (m + 1) * (A * (((q j : ℝ) + 1) ^ 3)⁻¹) := Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ k ∈ Finset.range N, ∑ j with q j = k, s ^ (m + 1) * (A * (((q j : ℝ) + 1) ^ 3)⁻¹) :=
        (Finset.sum_fiberwise_of_maps_to hq _).symm
    _ ≤ ∑ k ∈ Finset.range N, s ^ (m + 1) * (A * (W * ((1 + |v|) * 2))) *
          (((k : ℝ) + 1) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : ∑ j with q j = k, s ^ (m + 1) * (A * (((q j : ℝ) + 1) ^ 3)⁻¹) =
            ((Finset.univ.filter fun j => q j = k).card : ℝ) *
              (s ^ (m + 1) * (A * (((k : ℝ) + 1) ^ 3)⁻¹)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr (by simp only) fun j hj => ?_
          rw [(Finset.mem_filter.1 hj).2]
        rw [h1]
        refine (mul_le_mul_of_nonneg_right (hcard k) (by positivity)).trans (le_of_eq ?_)
        field_simp
    _ = s ^ (m + 1) * (A * (W * ((1 + |v|) * 2))) *
          ∑ k ∈ Finset.range N, (((k : ℝ) + 1) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ s ^ (m + 1) * (A * (W * ((1 + |v|) * 2))) * (S + 1) := by
        have h1 : ∑ k ∈ Finset.range N, (((k : ℝ) + 1) ^ 2)⁻¹ ≤ S :=
          hsum.sum_le_tsum _ fun k _ => by positivity
        have h2 : 0 ≤ W := by linarith
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-! ### Frames of the matrix with centred field -/

variable {l : ℕ} [NeZero l]

/-- The matrix `K` of the field `V` in terms of the operator with the field `sg V`: the sign of the
bonds is moved to the field. -/
private theorem smooth_bondSign {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (V : Site l → ℝ) :
    torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) V =
      ((invDisorder h : ℝ) : ℂ) • (((shiftedEdge h : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        (sg : ℂ) • hamiltonian (invDisorder h) (sg • V)) := by
  have hs : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have e : torusH sg h V = (sg : ℂ) • hamiltonian (invDisorder h) (sg • V) := by
    rw [hamiltonian_invDisorder hh, smul_add]
    unfold torusH
    refine congrArg _ ?_
    ext x y
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · push_cast
      linear_combination (-(h : ℂ) * V x) * hs
    · rw [mul_zero]
  unfold torusK
  rw [e, mul_zero, sub_zero]

/-- If the operator with the field `sg V` has a simple frame, then the eigenvalues of `K` are
distinct, and the eigenvectors of `K` are a simple frame of the operator at the energies
`sg (B_h - h² λ_j)`. -/
private theorem smooth_frame {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h) (V : Site l → ℝ)
    (hf : ∃ (v : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ),
      simpleFrame (invDisorder h) (sg • V) v U)
    {K : Matrix (Site l) (Site l) ℂ}
    (hKV : K = torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) V) (hK : K.IsHermitian) :
    Function.Injective hK.eigenvalues ∧
      simpleFrame (invDisorder h) (sg • V) (fun j => branchEnergy sg h (hK.eigenvalues j))
        (Matrix.of fun x j => hK.eigenvectorBasis j x) := by
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hs0 : sg ≠ 0 := fun h0 => by rw [h0, zero_mul] at hs; exact zero_ne_one hs
  have hM : invDisorder h ≠ 0 := by unfold invDisorder; positivity
  have hMh : invDisorder h * h ^ 2 = 1 := by unfold invDisorder; field_simp
  obtain ⟨v, U, hv, hU, hHU⟩ := hf
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.1 hU
  have hmat := hKV.trans (smooth_bondSign hsg hh V)
  set H := hamiltonian (invDisorder h) (sg • V) with hH
  -- `K` is diagonal in the given frame, with distinct diagonal entries.
  let w : Site l → ℝ := fun j => branchCoord sg h (v j)
  have hw : Function.Injective w := fun a b hab => hv (by
    have h1 : shiftedEdge h - sg * v a = shiftedEdge h - sg * v b := mul_left_cancel₀ hM hab
    exact mul_left_cancel₀ hs0 (sub_right_injective h1))
  have hKU : K * U = U * Matrix.diagonal fun j => ((w j : ℝ) : ℂ) := by
    rw [hmat, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      hHU]
    ext x j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal, smul_eq_mul, w,
      branchCoord]
    push_cast
    ring
  have hchar : K.charpoly = ∏ j, (Polynomial.X - Polynomial.C ((w j : ℝ) : ℂ)) := by
    have h1 : K = U * ((Matrix.diagonal fun j => ((w j : ℝ) : ℂ)) * U.conjTranspose) := by
      rw [← Matrix.mul_assoc, ← hKU, Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [h1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one,
      Matrix.charpoly_diagonal]
  have hinj : Function.Injective hK.eigenvalues := by
    have h1 := hK.roots_charpoly_eq_eigenvalues
    have h3 : Multiset.map (fun j => Polynomial.X - Polynomial.C ((w j : ℝ) : ℂ))
        Finset.univ.val = Multiset.map (fun a => Polynomial.X - Polynomial.C a)
          (Multiset.map (fun j => ((w j : ℝ) : ℂ)) Finset.univ.val) := by
      simp only [Multiset.map_map, Function.comp_def]
    rw [hchar, Finset.prod_eq_multiset_prod, h3, Polynomial.roots_multiset_prod_X_sub_C] at h1
    have h2 : (Multiset.map (fun j => ((w j : ℝ) : ℂ)) Finset.univ.val).Nodup :=
      Finset.univ.nodup.map (Complex.ofReal_injective.comp hw)
    rw [h1] at h2
    intro a b hab
    exact Multiset.inj_on_of_nodup_map h2 a (Finset.mem_univ a) b (Finset.mem_univ b)
      (by simp only [Function.comp_apply, hab])
  refine ⟨hinj, fun a b hab => hinj ?_, ?_, ?_⟩
  · have h1 : shiftedEdge h - h ^ 2 * hK.eigenvalues a =
      shiftedEdge h - h ^ 2 * hK.eigenvalues b := mul_left_cancel₀ hs0 hab
    exact mul_left_cancel₀ (pow_pos hh 2).ne' (sub_right_injective h1)
  · ext i j
    have h1 := orthonormal_iff_ite.1 hK.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [Matrix.one_apply, ← h1, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr (by simp only) fun x _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, mul_comm]
  · ext x j
    have h1 := congrFun (hK.mulVec_eigenvectorBasis j) x
    have h3 : ∀ f : Site l → ℂ, K.mulVec f = ((invDisorder h : ℝ) : ℂ) •
        (((shiftedEdge h : ℝ) : ℂ) • f - (sg : ℂ) • H.mulVec f) := fun f => by
      rw [hmat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    rw [h3] at h1
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul] at h1
    have h2 : (H * Matrix.of fun x j => hK.eigenvectorBasis j x) x j =
        H.mulVec (hK.eigenvectorBasis j).ofLp x := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [h2, Matrix.mul_diagonal, Matrix.of_apply]
    unfold branchEnergy
    have hs' : (sg : ℂ) * sg = 1 := by exact_mod_cast hs
    have hMh' : ((invDisorder h : ℝ) : ℂ) * (h : ℂ) ^ 2 = 1 := by exact_mod_cast hMh
    push_cast
    linear_combination (-(sg : ℂ) * (h : ℂ) ^ 2) * h1 +
      (-(H.mulVec (hK.eigenvectorBasis j).ofLp x)) * hs' +
      ((sg : ℂ) * (((shiftedEdge h : ℝ) : ℂ) * hK.eigenvectorBasis j x -
        (sg : ℂ) * H.mulVec (hK.eigenvectorBasis j).ofLp x)) * hMh'

/-- The Gaussian law of the field is symmetric. -/
private theorem smooth_symm {sg : ℝ} (hsg : IsEdgeSign sg) :
    MeasurePreserving (fun ω : Site l → ℝ => sg • ω) (noiseLaw l) (noiseLaw l) := by
  have h1 : MeasurePreserving (fun x : ℝ => sg * x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_const_mul sg, ?_⟩
    rcases hsg with rfl | rfl
    · simp only [one_mul, Measure.map_id']
    · simp only [neg_one_mul]
      rw [gaussianReal_map_neg, neg_zero]
  exact measurePreserving_pi (fun _ : Site l => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    fun _ => h1

/-- Centring commutes with the sign, and `residual true` is the centred field. -/
private theorem smooth_centre (sg : ℝ) (ω : Site l → ℝ) :
    centreOn Finset.univ (sg • ω) = sg • residual true ω := by
  have h : (residual true ω : Site l → ℝ) = centreOn Finset.univ ω := by
    simp only [residual, Bool.cond_true]
  rw [h]
  funext x
  simp only [centreOn, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The sum over states with a weight of the coordinate `v`, the field and the state is, for almost
every field, a sum over the eigenvectors of the matrix with centred field; it is measurable, and its
mean is the mean of the sum over states, §69.3 [ss:limit:3]. -/
private theorem smooth_states {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {F : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ}
    (hF : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) => F p.1 p.2.1 p.2.2)
    (hph : ∀ U x ψ (c : ℂ), ‖c‖ = 1 → F U x (c • ψ) = F U x ψ) :
    AEMeasurable (fun ω : Site l → ℝ => ∑ j, ENNReal.ofReal (F (sg • residual true ω)
        ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true ω)).eigenvalues j)
        ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true ω)).eigenvectorBasis j).ofLp)) (noiseLaw l) ∧
      ∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e ψ => ENNReal.ofReal
          (F (centreOn Finset.univ ω) (branchCoord sg h e) ψ)) (centreOn Finset.univ ω)
            ∂noiseLaw l =
        ∫⁻ ω, ∑ j, ENNReal.ofReal (F (sg • residual true ω)
          ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
            (residual true ω)).eigenvalues j)
          ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
            (residual true ω)).eigenvectorBasis j).ofLp) ∂noiseLaw l := by
  classical
  have hM : 0 < invDisorder h := by unfold invDisorder; positivity
  have hs : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hsym := smooth_symm (l := l) hsg
  have hb : Measurable fun e : ℝ => branchCoord sg h e := by unfold branchCoord; fun_prop
  have hmeas := (aemeasurable_torusSum_field (l := l) hM MeasurableSet.univ
    (g := fun U e ψ => ENNReal.ofReal (F U (branchCoord sg h e) ψ))
    (hF.comp (measurable_fst.prodMk ((hb.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)))).ennreal_ofReal
    fun U e ψ c hc => by simp only [hph U _ ψ c hc]).2
  have hae : ∀ᵐ ω ∂noiseLaw l, torusSum (invDisorder h) Set.univ (fun e ψ => ENNReal.ofReal
      (F (centreOn Finset.univ (sg • ω)) (branchCoord sg h e) ψ)) (centreOn Finset.univ (sg • ω)) =
      ∑ j, ENNReal.ofReal (F (sg • residual true ω)
        ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true ω)).eigenvalues j)
        ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true ω)).eigenvectorBasis j).ofLp) := by
    filter_upwards [hsym.quasiMeasurePreserving.ae (ae_frame_centred (l := l) hM)] with ω hω
    have h1 := hω.2
    rw [smooth_centre] at h1 ⊢
    obtain ⟨-, hfr⟩ := smooth_frame hsg hh (residual true ω) h1 rfl
      (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0) (residual true ω))
    rw [torusSum_eq_frame hfr Set.univ fun e ψ c hc => by simp only [hph _ _ ψ c hc]]
    refine Finset.sum_congr (by simp only) fun j _ => ?_
    have h2 : ∀ x, branchCoord sg h (branchEnergy sg h x) = x := fun x => by
      unfold branchCoord branchEnergy invDisorder
      rw [← mul_assoc sg sg, hs]
      field_simp
      ring
    rw [ite_eq_left (Set.mem_univ _), h2]
    simp only [Matrix.of_apply]
  exact ⟨(hmeas.comp_quasiMeasurePreserving hsym.quasiMeasurePreserving).congr hae,
    (hsym.lintegral_comp' hmeas).symm.trans (lintegral_congr_ae hae)⟩

/-- The sum over the eigenvectors of a bounded real weight is integrable, and its mean is the
difference of the means of the sums over states of the two parts, §69.3 [ss:limit:3]. -/
private theorem smooth_integral {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {F : (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ}
    (hF : Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) => F p.1 p.2.1 p.2.2)
    (hph : ∀ U x ψ (c : ℂ), ‖c‖ = 1 → F U x (c • ψ) = F U x ψ)
    {A : ℝ} (hA : ∀ U x ψ, |F U x ψ| ≤ A) :
    Integrable (fun ω : Site l → ℝ => ∑ j, F (sg • residual true ω)
        ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true ω)).eigenvalues j)
        ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
          (residual true ω)).eigenvectorBasis j).ofLp) (noiseLaw l) ∧
      ∫ ω, ∑ j, F (sg • residual true ω)
          ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
            (residual true ω)).eigenvalues j)
          ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
            (residual true ω)).eigenvectorBasis j).ofLp ∂noiseLaw l =
        (∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e ψ => ENNReal.ofReal
          (F (centreOn Finset.univ ω) (branchCoord sg h e) ψ)) (centreOn Finset.univ ω)
            ∂noiseLaw l).toReal -
        (∫⁻ ω, torusSum (invDisorder h) Set.univ (fun e ψ => ENNReal.ofReal
          (-F (centreOn Finset.univ ω) (branchCoord sg h e) ψ)) (centreOn Finset.univ ω)
            ∂noiseLaw l).toReal := by
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  obtain ⟨hm1, he1⟩ := smooth_states hsg hh hF hph
  obtain ⟨hm2, he2⟩ := smooth_states hsg hh (F := fun U x ψ => -F U x ψ) hF.neg
    fun U x ψ c hc => by simp only [hph U x ψ c hc]
  rw [he1, he2]
  set f : (Site l → ℝ) → Site l → ℝ := fun ω j => F (sg • residual true ω)
    ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
      (residual true ω)).eigenvalues j)
    ((torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
      (residual true ω)).eigenvectorBasis j).ofLp with hf
  have hfA : ∀ ω j, |f ω j| ≤ A := fun ω j => hA _ _ _
  -- One part: a finite sum of nonnegative bounded terms.
  have hpart : ∀ g : (Site l → ℝ) → Site l → ℝ, (∀ ω j, g ω j ≤ A) →
      AEMeasurable (fun ω => ∑ j, ENNReal.ofReal (g ω j)) (noiseLaw l) →
      Integrable (fun ω => ∑ j, max (g ω j) 0) (noiseLaw l) ∧
        ∫ ω, ∑ j, max (g ω j) 0 ∂noiseLaw l =
          (∫⁻ ω, ∑ j, ENNReal.ofReal (g ω j) ∂noiseLaw l).toReal := by
    intro g hg hgm
    have e1 : ∀ ω, ENNReal.ofReal (∑ j, max (g ω j) 0) = ∑ j, ENNReal.ofReal (g ω j) := fun ω => by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => le_max_right _ _]
      refine Finset.sum_congr (by simp only) fun j _ => ?_
      rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    have h0 : ∀ ω, 0 ≤ ∑ j, max (g ω j) 0 := fun ω =>
      Finset.sum_nonneg fun j _ => le_max_right _ _
    have hmeas : AEMeasurable (fun ω => ∑ j, max (g ω j) 0) (noiseLaw l) := by
      refine hgm.ennreal_toReal.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← e1, ENNReal.toReal_ofReal (h0 ω)]
    refine ⟨Integrable.of_bound hmeas.aestronglyMeasurable (∑ _j : Site l, max A 0)
      (Filter.Eventually.of_forall fun ω => ?_), ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
      exact Finset.sum_le_sum fun j _ => max_le_max_right 0 (hg ω j)
    · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
        hmeas.aestronglyMeasurable]
      simp only [e1]
  obtain ⟨i1, j1⟩ := hpart f (fun ω j => (le_abs_self _).trans (hfA ω j)) hm1
  obtain ⟨i2, j2⟩ := hpart (fun ω j => -f ω j) (fun ω j => (neg_le_abs _).trans (hfA ω j)) hm2
  have hsub : ∀ ω, ∑ j, f ω j = (∑ j, max (f ω j) 0) - ∑ j, max (-f ω j) 0 := fun ω => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr (by simp only) fun j _ => ?_
    rcases le_total 0 (f ω j) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have key : Integrable (fun ω => ∑ j, f ω j) (noiseLaw l) ∧ ∫ ω, ∑ j, f ω j ∂noiseLaw l =
      (∫⁻ ω, ∑ j, ENNReal.ofReal (f ω j) ∂noiseLaw l).toReal -
        (∫⁻ ω, ∑ j, ENNReal.ofReal (-f ω j) ∂noiseLaw l).toReal := by
    rw [funext hsub]
    exact ⟨i1.sub i2, by rw [integral_sub i1 i2, j1, j2]⟩
  exact key

/-- (69.4) [disp:limit:4] for a bounded real mark is smooth in `v`, and all derivatives in `v` are
taken under the expectation and the sum over the eigenvalues of the matrix with centred field. The
number `b ω j` is the value of the mark at the eigenvector number `j`. -/
theorem kernelMean_frame {l : ℕ} [NeZero l] {sg h : ℝ} (hsg : IsEdgeSign sg) (hh : 0 < h)
    {G : (Site l → ℝ) → (Site l → ℂ) → ℝ} (hG : IsMark G) {B : ℝ} (hB : ∀ U ψ, |G U ψ| ≤ B) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kernelMean sg h G) ∧
      ∃ b : (Site l → ℝ) → Site l → ℝ, (∀ ω j, |b ω j| ≤ B) ∧ ∀ (m : ℕ) (v : ℝ),
        iteratedDeriv m (kernelMean sg h G) v = ((l * h) ^ 2)⁻¹ * ∫ ω, ∑ j,
          iteratedDeriv m (fun w => l * h * gaussianPDFReal 0 1 (l * h * (w -
            (torusK_isHermitian sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0)
              (residual true ω)).eigenvalues j))) v * b ω j ∂noiseLaw l := by
  classical
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hs : (0 : ℝ) < l * h := mul_pos (by exact_mod_cast NeZero.pos l) hh
  set s : ℝ := l * h with hsdef
  let hK := fun ω : Site l → ℝ => torusK_isHermitian sg h (invDisorder h)
    (shiftedEdge h - h ^ 2 * 0) (residual true ω)
  let b : (Site l → ℝ) → Site l → ℝ := fun ω j =>
    G (sg • residual true ω) ((hK ω).eigenvectorBasis j).ofLp
  -- The weight of order `m` at `v`, as a function of the coordinate, the field and the state.
  let F : ℕ → ℝ → (Site l → ℝ) → ℝ → (Site l → ℂ) → ℝ := fun m v U x ψ =>
    iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w - x))) v * G U ψ
  have hFm : ∀ m v, Measurable fun p : (Site l → ℝ) × ℝ × (Site l → ℂ) =>
      F m v p.1 p.2.1 p.2.2 := by
    intro m v
    have h1 : Measurable (iteratedDeriv m (gaussianPDFReal 0 1)) :=
      (smooth_pdf.continuous_iteratedDeriv m (by exact_mod_cast le_top)).measurable
    simp only [F, smooth_weight_deriv]
    exact (measurable_const.mul (h1.comp (by fun_prop))).mul
      (hG.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hFp : ∀ m v U x ψ (c : ℂ), ‖c‖ = 1 → F m v U x (c • ψ) = F m v U x ψ :=
    fun m v U x ψ c hc => by simp only [F, hG.phase U ψ c hc]
  have hFb : ∀ m, ∃ A : ℝ, 0 ≤ A ∧ ∀ v U x ψ, |F m v U x ψ| ≤ A := by
    intro m
    obtain ⟨A, hA, hdec⟩ := smooth_pdf_decay m
    refine ⟨s ^ (m + 1) * A * B, by positivity, fun v U x ψ => ?_⟩
    simp only [F, smooth_weight_deriv]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ (m + 1))]
    have h1 : |iteratedDeriv m (gaussianPDFReal 0 1) (s * (v - x))| ≤ A :=
      (le_mul_of_one_le_right (abs_nonneg _)
        (one_le_pow₀ (by linarith [abs_nonneg (s * (v - x))]))).trans (hdec _)
    gcongr
    exact hB U ψ
  let I : ℕ → ℝ → ℝ := fun m v => ∫ ω, ∑ j,
    iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w - (hK ω).eigenvalues j))) v *
      b ω j ∂noiseLaw l
  have hint : ∀ m v, Integrable (fun ω => ∑ j, iteratedDeriv m (fun w =>
      s * gaussianPDFReal 0 1 (s * (w - (hK ω).eigenvalues j))) v * b ω j) (noiseLaw l) :=
    fun m v => by
      obtain ⟨A, -, hA⟩ := hFb m
      exact (smooth_integral hsg hh (hFm m v) (hFp m v) (hA v)).1
  -- The derivative passes under the expectation at every order.
  have hder : ∀ m v, HasDerivAt (I m) (I (m + 1) v) v := by
    intro m v
    obtain ⟨A, hA0, hA⟩ := hFb (m + 1)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => ∑ _j : Site l, A)
      (F' := fun w ω => ∑ j, iteratedDeriv (m + 1) (fun w => s * gaussianPDFReal 0 1
        (s * (w - (hK ω).eigenvalues j))) w * b ω j)
      Filter.univ_mem (Filter.Eventually.of_forall fun w => (hint m w).aestronglyMeasurable)
      (hint m v) (hint (m + 1) v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω w _ => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun ω w _ => ?_)).2
    · rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hA w _ _ _)
    · refine HasDerivAt.fun_sum fun j _ => HasDerivAt.mul_const ?_ _
      rw [iteratedDeriv_succ]
      exact ((smooth_weight s _).differentiable_iteratedDeriv m
        (by exact_mod_cast ENat.natCast_lt_top m) w).hasDerivAt
  -- The formula at order zero.
  have hzero : kernelMean sg h G = fun v => (s ^ 2)⁻¹ * I 0 v := by
    funext v
    obtain ⟨A, -, hA⟩ := hFb 0
    have h1 := (smooth_integral hsg hh (hFm 0 v) (hFp 0 v) (hA v)).2
    have hw : ∀ x, 0 ≤ s * gaussianPDFReal 0 1 (s * (v - x)) := fun x =>
      mul_nonneg hs.le (gaussianPDFReal_nonneg _ _ _)
    have h2 : I 0 v = _ := h1
    rw [h2]
    simp only [F, iteratedDeriv_zero, ← mul_neg, ENNReal.ofReal_mul (hw _)]
    unfold kernelMean kernelNu
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_sub]
  have hiter : ∀ m, iteratedDeriv m (kernelMean sg h G) = fun v => (s ^ 2)⁻¹ * I m v := by
    intro m
    induction m with
    | zero => rw [iteratedDeriv_zero, hzero]
    | succ m ih =>
      funext v
      rw [iteratedDeriv_succ, ih]
      exact ((hder m v).const_mul _).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun m _ => ?_, b, fun ω j => hB _ _,
    fun m v => ?_⟩
  · rw [hiter]
    exact fun v => ((hder m v).const_mul _).differentiableAt
  · rw [hiter]

/-- **The derivatives of (69.4) [disp:limit:4].** For `|v| ≤ R/2` and `R/2 ≤ s ≤ 4R` the derivative
of order `m` in `v` is at most `C_m R^{m+2} ‖G‖_∞`, for every bounded mark of the state and of the
centred field, in particular for a test of the curve or of `h r(f)`, §69.3 [ss:limit:3]. -/
theorem kernelMean_deriv (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (h R : ℝ) (l : ℕ) [NeZero l],
    GapRange h R R l → ∀ sg, IsEdgeSign sg → ∀ (G : (Site l → ℝ) → (Site l → ℂ) → ℝ), IsMark G →
      ∀ B : ℝ, (∀ U ψ, |G U ψ| ≤ B) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kernelMean sg h G) ∧
        ∀ v : ℝ, |v| ≤ R / 2 →
          |iteratedDeriv m (kernelMean sg h G) v| ≤ C * R ^ (m + 2) * B := by
  obtain ⟨C₁, h1, hsh⟩ := gauss_shells m
  obtain ⟨C₂, hop⟩ := opWeight_moment
  refine ⟨C₁ * 4 ^ (m + 1) * 4 * max (C₂ 1) 1, by positivity, ?_⟩
  intro h R l _ hR sg hsg G hG B hB
  have : IsProbabilityMeasure (noiseLaw l) := by unfold noiseLaw; infer_instance
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  obtain ⟨hc, b, hb, hfr⟩ := kernelMean_frame hsg hR.h_pos hG hB
  refine ⟨hc, fun v hv => ?_⟩
  have hR20 := hR.R_ge
  have hs1 := hR.side_ge
  have hs2 := hR.side_le
  set s : ℝ := l * h with hs
  have hs0 : 1 ≤ s := by linarith
  let hK := fun ω : Site l → ℝ => torusK_isHermitian sg h (invDisorder h)
    (shiftedEdge h - h ^ 2 * 0) (residual true ω)
  -- The first moment of the weight of the counts for the centred field.
  have hmom := hop h R l hR sg hsg true 1
  simp only [pow_one, mul_one] at hmom
  set A : ℝ := C₁ * s ^ (m + 1) * (1 + |v|) * B with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ ω, |∑ j, iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w -
      (hK ω).eigenvalues j))) v * b ω j| ≤ A * opWeight (hK ω) := by
    intro ω
    calc _ ≤ ∑ j, |iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w -
          (hK ω).eigenvalues j))) v| * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hb ω j) (abs_nonneg _)
      _ ≤ (C₁ * s ^ (m + 1) * opWeight (hK ω) * (1 + |v|)) * B := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hsh (hK ω) s v hs0) hB0
      _ = _ := by rw [hA]; ring
  have hint : ‖∫ ω, ∑ j, iteratedDeriv m (fun w => s * gaussianPDFReal 0 1 (s * (w -
      (hK ω).eigenvalues j))) v * b ω j ∂noiseLaw l‖ ≤ A * (max (C₂ 1) 1 * R ^ 2) := by
    refine (norm_integral_le_lintegral_norm _).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      ((Real.norm_eq_abs _).trans_le (hpt ω))).trans ?_
    simp only [ENNReal.ofReal_mul hA0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (hmom.trans (ENNReal.ofReal_le_ofReal ?_)) _
    gcongr; exact le_max_left _ _
  rw [hfr m v, abs_mul, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs] at hint
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans ?_
  have hR0 : 0 < R := by linarith
  have e1 : (s ^ 2)⁻¹ ≤ 4 * (R ^ 2)⁻¹ := by
    have : R ^ 2 / 4 ≤ s ^ 2 := by nlinarith
    calc (s ^ 2)⁻¹ ≤ (R ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) this
      _ = _ := by field_simp
  calc (s ^ 2)⁻¹ * (A * (max (C₂ 1) 1 * R ^ 2))
      ≤ (4 * (R ^ 2)⁻¹) * ((C₁ * (4 * R) ^ (m + 1) * R * B) * (max (C₂ 1) 1 * R ^ 2)) := by
        rw [hA]; gcongr; linarith
    _ = _ := by rw [mul_pow]; field_simp; ring

end AndersonEdge
