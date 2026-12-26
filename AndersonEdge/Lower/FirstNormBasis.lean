module

public import AndersonEdge.Lower.CenteredWitness
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Star.Real

/-!
# The added columns (§40) and a point of the determinant comparison

The basis of `ran D_S` with columns and coordinate functionals of norm one in the counting first
norm, the norms of `C_+` and `B_+`, and one point of `DetHyp`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-- §40: a real space of vectors has a basis with columns and coordinate functionals of norm at most
one in the counting first norm; a basis of maximal volume in the unit ball. -/
theorem firstNorm_basis {V : Type*} [Fintype V] (E : Submodule ℝ (V → ℝ)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, (∀ i, ∑ x, |(b i : V → ℝ) x| ≤ 1) ∧
      ∀ (v : E) (i), |b.repr v i| ≤ ∑ x, |(v : V → ℝ) x| := by
  classical
  set e := Module.finBasis ℝ E with he
  set K : Set E := {v | ∑ x, |(v : V → ℝ) x| ≤ 1} with hKdef
  have hcont : Continuous fun v : E => ∑ x, |(v : V → ℝ) x| :=
    continuous_finsetSum _ fun x _ => ((continuous_apply x).comp continuous_subtypeVal).abs
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, ← Submodule.norm_coe]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun y => |(v : V → ℝ) y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)).trans hv
  have hdet : Continuous fun v : Fin (Module.finrank ℝ E) → E => e.det v := by
    simp only [Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Module.Basis.toMatrix_apply]
    exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have hne : (Set.univ.pi fun _ : Fin (Module.finrank ℝ E) => K).Nonempty :=
    ⟨fun _ => 0, fun _ _ => by simp [hKdef]⟩
  obtain ⟨w, hwK, hmax⟩ :=
    (isCompact_univ_pi fun _ => hK).exists_isMaxOn hne hdet.abs.continuousOn
  have hdet0 : e.det w ≠ 0 := by
    set c : Fin (Module.finrank ℝ E) → ℝ := fun j => (1 + ∑ x, |(e j : V → ℝ) x|)⁻¹ with hc
    have hpos : ∀ j : Fin (Module.finrank ℝ E), 0 < 1 + ∑ x, |(e j : V → ℝ) x| := fun j => by
      have : 0 ≤ ∑ x, |(e j : V → ℝ) x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hc0 : ∀ j, 0 < c j := fun j => inv_pos.2 (hpos j)
    have hu : (fun j => c j • e j) ∈ Set.univ.pi fun _ : Fin (Module.finrank ℝ E) => K := by
      intro j _
      have h1 : ∑ x, |((c j • e j : E) : V → ℝ) x| = c j * ∑ x, |(e j : V → ℝ) x| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hc0 j)]
      refine le_of_eq_of_le h1 ?_
      rw [hc, inv_mul_le_iff₀ (hpos j)]
      linarith
    have h1 : e.det (fun j => c j • e j) = ∏ j, c j := by
      rw [AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
    have h2 : |e.det (fun j => c j • e j)| ≤ |e.det w| := isMaxOn_iff.1 hmax _ hu
    rw [h1] at h2
    have h3 : 0 < |∏ j, c j| := abs_pos.2 (Finset.prod_pos fun j _ => hc0 j).ne'
    exact abs_pos.1 (h3.trans_le h2)
  have hb := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hdet0)
  set b := Module.Basis.mk hb.1 hb.2.ge with hbdef
  have hbw : ⇑b = w := Module.Basis.coe_mk _ _
  refine ⟨b, fun i => ?_, fun v i => ?_⟩
  · rw [hbw]
    exact hwK i (Set.mem_univ _)
  set N := ∑ x, |(v : V → ℝ) x| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · have hv : v = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0.symm x
        (Finset.mem_univ _)
      simpa using this
    rw [hv, map_zero, Finsupp.zero_apply, abs_zero]
    exact hN0
  set u : E := N⁻¹ • v with hu
  have huK : u ∈ K := by
    have h1 : ∑ x, |(u : V → ℝ) x| = N⁻¹ * N := by
      rw [hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hu, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.2 h0)]
    exact le_of_eq_of_le h1 (inv_mul_cancel₀ h0.ne').le
  have hupd : Function.update w i u ∈ Set.univ.pi fun _ : Fin (Module.finrank ℝ E) => K := by
    intro j _
    by_cases h : j = i
    · subst h
      rw [Function.update_self]
      exact huK
    · rw [Function.update_of_ne h]
      exact hwK j (Set.mem_univ _)
  have hrep : e.det (Function.update w i u) = b.repr u i * e.det w := by
    have hsum : ∑ k, b.repr u k • w k = u := by
      have h := b.sum_repr u
      rwa [hbw] at h
    conv_lhs => rw [← hsum]
    rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i]
    · rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
    · intro k _ hk
      rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hk.symm, smul_zero]
    · simp
  have h1 : |e.det (Function.update w i u)| ≤ |e.det w| := isMaxOn_iff.1 hmax _ hupd
  rw [hrep, abs_mul] at h1
  have h2 : |b.repr u i| ≤ 1 :=
    le_of_mul_le_mul_right (by rwa [one_mul]) (abs_pos.2 hdet0)
  rw [hu, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h0),
    inv_mul_le_iff₀ h0, mul_one] at h2
  exact h2

/-- §40, complex inputs: a complex vector whose real and imaginary parts lie in the space has
complex coordinates of modulus at most twice its first norm. -/
theorem firstNorm_complex {V : Type*} [Fintype V] {r : ℕ} (E : Submodule ℝ (V → ℝ))
    (b : Module.Basis (Fin r) ℝ E) (hb : ∀ (v : E) (i), |b.repr v i| ≤ ∑ x, |(v : V → ℝ) x|)
    (f : V → ℂ) (hre : (fun x => (f x).re) ∈ E) (him : (fun x => (f x).im) ∈ E) :
    ∃ c : Fin r → ℂ, (∀ i, ‖c i‖ ≤ 2 * ∑ x, ‖f x‖) ∧
      ∀ x, f x = ∑ i, c i * ((b i : V → ℝ) x : ℂ) := by
  refine ⟨fun i => (b.repr ⟨_, hre⟩ i : ℂ) + (b.repr ⟨_, him⟩ i : ℂ) * Complex.I,
    fun i => ?_, fun x => ?_⟩
  · have h1 : |b.repr ⟨_, hre⟩ i| ≤ ∑ x, ‖f x‖ :=
      (hb _ i).trans (Finset.sum_le_sum fun x _ => Complex.abs_re_le_norm _)
    have h2 : |b.repr ⟨_, him⟩ i| ≤ ∑ x, ‖f x‖ :=
      (hb _ i).trans (Finset.sum_le_sum fun x _ => Complex.abs_im_le_norm _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  · have key : ∀ (g : V → ℝ) (hg : g ∈ E), g x = ∑ i, b.repr ⟨g, hg⟩ i * (b i : V → ℝ) x := by
      intro g hg
      have h : ((∑ i, b.repr ⟨g, hg⟩ i • b i : E) : V → ℝ) x = g x :=
        congrArg (fun v : E => (v : V → ℝ) x) (b.sum_repr ⟨g, hg⟩)
      rw [← h, Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im (f x), key _ hre, key _ him]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A square matrix of order `r` with entries of modulus at most `g₀` has norm at most `r g₀`. -/
private theorem firstNormBasis_norm_le_of_entry {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) {g₀ : ℝ}
    (hg₀ : 0 ≤ g₀) (h : ∀ i j, ‖M i j‖ ≤ g₀) : ‖M‖ ≤ r * g₀ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
  have hrow : ∀ i, ‖(toEuclideanLin M v) i‖ ≤ g₀ * ∑ j, ‖v j‖ := fun i => by
    have e : (toEuclideanLin M v) i = ∑ j, M i j * v j := by
      simp [toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [e, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
  have hcs : (∑ j, ‖v j‖) ^ 2 ≤ r * ‖v‖ ^ 2 := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun j => ‖v j‖)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← EuclideanSpace.norm_sq_eq] using h2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖(toEuclideanLin M v) i‖ ^ 2 ≤ ∑ _i : Fin r, g₀ ^ 2 * (r * ‖v‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (r * g₀ * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- §40: with columns of first norm at most one the entries of `C_+ = P_+ᵀGP_+` are at most
`max|G|`, and `B_+*B_+ = Im C_+` bounds `B_+`; so (40.1) [eq:D12] persists for the augmented maps.
-/
theorem augmented_norms {V : Type*} [Fintype V] {r m : ℕ} (G : Matrix V V ℂ)
    (Pp : Matrix V (Fin r) ℝ)
    {g₀ : ℝ} (hg₀ : 0 ≤ g₀) (hG : ∀ x z, ‖G x z‖ ≤ g₀) (hP : ∀ i, ∑ x, |Pp x i| ≤ 1)
    (Bp : Matrix (Fin m) (Fin r) ℂ)
    (hB : Bpᴴ * Bp = (2 * Complex.I)⁻¹ • (((Pp.map Complex.ofReal)ᵀ * G * Pp.map Complex.ofReal) -
      ((Pp.map Complex.ofReal)ᵀ * G * Pp.map Complex.ofReal)ᴴ)) :
    ‖(Pp.map Complex.ofReal)ᵀ * G * Pp.map Complex.ofReal‖ ≤ r * g₀ ∧ ‖Bp‖ ^ 2 ≤ r * g₀ := by
  set P := Pp.map Complex.ofReal with hPdef
  have hPn : ∀ x i, ‖P x i‖ = |Pp x i| := fun x i => by simp [hPdef]
  have hentry : ∀ i j, ‖(Pᵀ * G * P) i j‖ ≤ g₀ := by
    intro i j
    have e : (Pᵀ * G * P) i j = ∑ z, (∑ x, P x i * G x z) * P z j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [e]
    calc ‖∑ z, (∑ x, P x i * G x z) * P z j‖ ≤ ∑ z, g₀ * |Pp z j| := by
          refine norm_sum_le_of_le _ fun z _ => ?_
          rw [norm_mul, hPn]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc ‖∑ x, P x i * G x z‖ ≤ ∑ x, |Pp x i| * g₀ :=
                norm_sum_le_of_le _ fun x _ => by
                  rw [norm_mul, hPn]
                  exact mul_le_mul_of_nonneg_left (hG x z) (abs_nonneg _)
            _ = (∑ x, |Pp x i|) * g₀ := (Finset.sum_mul _ _ _).symm
            _ ≤ g₀ := mul_le_of_le_one_left hg₀ (hP i)
      _ = g₀ * ∑ z, |Pp z j| := (Finset.mul_sum _ _ _).symm
      _ ≤ g₀ := mul_le_of_le_one_right hg₀ (hP j)
  have hC := firstNormBasis_norm_le_of_entry _ hg₀ hentry
  refine ⟨hC, le_trans ?_ hC⟩
  have h2 : ‖(2 * Complex.I)⁻¹‖ = 1 / 2 := by
    rw [norm_inv, norm_mul, Complex.norm_I]
    norm_num
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, hB, norm_smul, h2]
  have h3 := norm_sub_le (Pᵀ * G * P) (Pᵀ * G * P)ᴴ
  rw [l2_opNorm_conjTranspose] at h3
  linarith

end AndersonEdge.Lower
