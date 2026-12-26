module

public import AndersonEdge.Schur.Trace
public import AndersonEdge.Schur.WeakBound
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Conditional moments under a common Gaussian shift

The estimates (4.6) [fmm:two] and (4.7) [fmm:one] of §4.3 [ext:3.3] for a self-adjoint matrix `S`
and the shift `S + t`, with `t` centred Gaussian of standard deviation `σ ≤ σ₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace AndersonEdge

/-- The Hilbert–Schmidt norm `‖P_X G P_Y‖₂`, §4.1 [ext:3.1]. -/
def hsOn {n k : Type*} (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) : ℝ :=
  Real.sqrt (∑ x ∈ X, ∑ y ∈ Y, ‖G x y‖ ^ 2)

/-- `A_B = ‖(1 + |S|)⁻¹ B‖₂`, (4.7) [fmm:one]. -/
def regNorm {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) (B : Matrix n k ℂ) : ℝ :=
  Real.sqrt (∑ i, ((1 + |hS.eigenvalues i|) ^ 2)⁻¹ *
    ∑ y, ‖∑ x, star (hS.eigenvectorBasis i x) * B x y‖ ^ 2)

/-! ### The spectral formula -/

/-- The inverse of `S + t` as the sum of its simple poles, as a right inverse. -/
private lemma shift_resolvent {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) {t : ℝ} (ht : ∀ i, hS.eigenvalues i + t ≠ 0) :
    (S + (t : ℂ) • (1 : Matrix n n ℂ)) * (Matrix.of fun x y => ∑ i,
      ((hS.eigenvalues i + t : ℝ) : ℂ)⁻¹ *
        (hS.eigenvectorBasis i x * star (hS.eigenvectorBasis i y))) = 1 := by
  ext x y
  have hcomp : ∑ i, hS.eigenvectorBasis i x * star (hS.eigenvectorBasis i y) =
      (1 : Matrix n n ℂ) x y := by
    have h := congrFun (congrFun (Unitary.coe_mul_star_self hS.eigenvectorUnitary) x) y
    simpa [Matrix.mul_apply, Matrix.star_apply] using h
  have heig : ∀ i, ∑ z, (S + (t : ℂ) • (1 : Matrix n n ℂ)) x z * hS.eigenvectorBasis i z =
      ((hS.eigenvalues i + t : ℝ) : ℂ) * hS.eigenvectorBasis i x := by
    intro i
    have h : (S + (t : ℂ) • (1 : Matrix n n ℂ)).mulVec (hS.eigenvectorBasis i) =
        ((hS.eigenvalues i + t : ℝ) : ℂ) • ⇑(hS.eigenvectorBasis i) := by
      rw [Matrix.add_mulVec, hS.mulVec_eigenvectorBasis, Matrix.smul_mulVec, Matrix.one_mulVec]
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_add,
        add_mul]
    exact congrFun h x
  rw [Matrix.mul_apply, ← hcomp]
  simp only [Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : ((hS.eigenvalues i + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht i)
  calc ∑ z, (S + (t : ℂ) • (1 : Matrix n n ℂ)) x z * (((hS.eigenvalues i + t : ℝ) : ℂ)⁻¹ *
        (hS.eigenvectorBasis i z * star (hS.eigenvectorBasis i y)))
      = (∑ z, (S + (t : ℂ) • (1 : Matrix n n ℂ)) x z * hS.eigenvectorBasis i z) *
          (((hS.eigenvalues i + t : ℝ) : ℂ)⁻¹ * star (hS.eigenvectorBasis i y)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = hS.eigenvectorBasis i x * star (hS.eigenvectorBasis i y) := by
        rw [heig]
        field_simp

/-- The resolvent as a finite sum of simple poles in the shift, §4.3 [ext:3.3]. -/
theorem shift_inv_apply {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) {t : ℝ} (ht : ∀ i, hS.eigenvalues i + t ≠ 0) (x y : n) :
    IsUnit (S + (t : ℂ) • (1 : Matrix n n ℂ)).det ∧
      (S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ x y =
        ∑ i, ((hS.eigenvalues i + t : ℝ) : ℂ)⁻¹ *
          (hS.eigenvectorBasis i x * star (hS.eigenvectorBasis i y)) := by
  have h := shift_resolvent hS ht
  refine ⟨Matrix.isUnit_det_of_right_inverse h, ?_⟩
  rw [Matrix.inv_eq_right_inv h]
  rfl

/-- Lebesgue almost every shift avoids finitely many poles. -/
private lemma shift_ae_ne {ι : Type*} [Finite ι] (v : ι → ℝ) : ∀ᵐ t : ℝ, ∀ i, v i + t ≠ 0 := by
  rw [ae_all_iff]
  intro i
  filter_upwards [volume.ae_ne (-v i)] with t ht h
  exact ht (by linarith)

/-! ### Shells and the Gaussian density -/

/-- One shell `m ≤ |t| < m + 1`: the near poles by the weak bound, the far poles by a uniform
bound, §4.3 [ext:3.3]. -/
private lemma shift_shell_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q k C : ℝ} (hq : 0 < q) (hq' : q < 1) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hpoles : ∀ (a : ι → E) (u : ι → ℝ) (I : Set ℝ) (ℓ : ℝ), MeasurableSet I → 0 ≤ ℓ →
      volume I ≤ ENNReal.ofReal ℓ → ∫⁻ t in I, ENNReal.ofReal (‖∑ j, (t - u j)⁻¹ • a j‖ ^ q) ≤
        ENNReal.ofReal (C * ℓ ^ (1 - q) * (∑ j, ‖a j‖) ^ q))
    (a : ι → E) (v : ι → ℝ) (m : ℕ) {A F : ℝ}
    (hnear : ∑ i with |v i| ≤ 2 * ((m : ℝ) + 1), ‖a i‖ ≤ A) (hF : 0 ≤ F)
    (hfar : ∀ t : ℝ, |t| < m + 1 →
      ‖∑ i with ¬|v i| ≤ 2 * ((m : ℝ) + 1), (v i + t)⁻¹ • a i‖ ≤ F)
    (g : ℝ → ℝ) (hg : ∀ t, (∀ i, v i + t ≠ 0) → g t = ‖∑ i, (v i + t)⁻¹ • a i‖) :
    ∫⁻ t in (fun t : ℝ => |t|) ⁻¹' Set.Ico (m : ℝ) (m + 1),
      ENNReal.ofReal ((1 + |t|) ^ k * g t ^ q) ≤
      ENNReal.ofReal (((m : ℝ) + 2) ^ k * (C * 2 ^ (1 - q) * A ^ q + 2 * F ^ q)) := by
  set I : Set ℝ := (fun t : ℝ => |t|) ⁻¹' Set.Ico (m : ℝ) (m + 1) with hI
  have hmem : ∀ t ∈ I, (m : ℝ) ≤ |t| ∧ |t| < m + 1 := fun t ht => ht
  have hmeas : MeasurableSet I := measurable_norm measurableSet_Ico
  have hvol : volume I ≤ ENNReal.ofReal 2 := by
    have hsub : I ⊆ Set.Icc (-((m : ℝ) + 1)) (-m) ∪ Set.Icc (m : ℝ) (m + 1) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hmem t ht
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h] at h1 h2
        exact Or.inr ⟨h1, h2.le⟩
      · rw [abs_of_nonpos h] at h1 h2
        exact Or.inl ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set b : ι → E := fun i => if |v i| ≤ 2 * ((m : ℝ) + 1) then a i else 0 with hb
  have hbsum : ∑ i, ‖b i‖ ≤ A := by
    refine le_of_eq_of_le ?_ hnear
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb]
    split_ifs <;> simp
  have hbnear : ∀ t : ℝ, ∑ i, (t - -v i)⁻¹ • b i =
      ∑ i with |v i| ≤ 2 * ((m : ℝ) + 1), (v i + t)⁻¹ • a i := by
    intro t
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb]
    split_ifs
    · rw [sub_neg_eq_add, add_comm]
    · rw [smul_zero]
  have hpt : ∀ᵐ t : ℝ, t ∈ I → ENNReal.ofReal ((1 + |t|) ^ k * g t ^ q) ≤
      ENNReal.ofReal (((m : ℝ) + 2) ^ k) *
        (ENNReal.ofReal (‖∑ i, (t - -v i)⁻¹ • b i‖ ^ q) + ENNReal.ofReal (F ^ q)) := by
    filter_upwards [shift_ae_ne v] with t ht htI
    obtain ⟨-, h2⟩ := hmem t htI
    rw [hg t ht, hbnear,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hF _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul
      (Real.rpow_le_rpow (by positivity) (by linarith) hk) ?_
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => |v i| ≤ 2 * ((m : ℝ) + 1))]
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq.le).trans ?_
    refine (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.le hq'.le).trans ?_
    exact add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) (hfar t h2) hq.le)
  refine (lintegral_mono_ae ((ae_restrict_iff' hmeas).2 hpt)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
    setLIntegral_const]
  have hA : 0 ≤ A := (Finset.sum_nonneg fun i _ => norm_nonneg (b i)).trans hbsum
  have hnear' : ∫⁻ t in I, ENNReal.ofReal (‖∑ i, (t - -v i)⁻¹ • b i‖ ^ q) ≤
      ENNReal.ofReal (C * 2 ^ (1 - q) * A ^ q) := by
    refine (hpoles b (fun i => -v i) I 2 hmeas zero_le_two hvol).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => norm_nonneg _) hbsum hq.le)
      (mul_nonneg hC (by positivity))
  have hFq : 0 ≤ F ^ q := Real.rpow_nonneg hF _
  have hAq : 0 ≤ C * 2 ^ (1 - q) * A ^ q :=
    mul_nonneg (mul_nonneg hC (by positivity)) (Real.rpow_nonneg hA _)
  refine (mul_le_mul' le_rfl (add_le_add hnear' (mul_le_mul' le_rfl hvol))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hFq, ← ENNReal.ofReal_add hAq (mul_nonneg hFq zero_le_two),
    ← ENNReal.ofReal_mul (by positivity), mul_comm (F ^ q)]

/-- The series over the shells converges. -/
private lemma shift_series (K : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    Summable fun m : ℕ => ((m : ℝ) + 2) ^ K * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2))) := by
  set r := (2 * σ₀ ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have h := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul K hr0)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (h.mul_left (Real.exp (2 * r)))
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
  rw [div_eq_mul_inv, ← hr]
  nlinarith

/-- Summation of the shells against the density bound `σ⁻¹ exp(-m² / (2σ₀²))`, §4.3
[ext:3.3]. -/
private lemma shift_gauss_sum {σ : ℝ≥0} (hσ : 0 < σ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hσσ₀ : (σ : ℝ) ≤ σ₀)
    (f : ℝ → ENNReal) {M : ℝ} (hM : 0 ≤ M) (K : ℕ)
    (h : ∀ m : ℕ, ∫⁻ t in (fun t : ℝ => |t|) ⁻¹' Set.Ico (m : ℝ) (m + 1), f t ≤
      ENNReal.ofReal (M * ((m : ℝ) + 2) ^ K)) :
    ∫⁻ t, f t ∂gaussianReal 0 (σ ^ 2) ≤ ENNReal.ofReal ((σ : ℝ)⁻¹ * M *
      ∑' m : ℕ, ((m : ℝ) + 2) ^ K * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2)))) := by
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  set I : ℕ → Set ℝ := fun m => (fun t : ℝ => |t|) ⁻¹' Set.Ico (m : ℝ) (m + 1) with hI
  have hmeas : ∀ m, MeasurableSet (I m) := fun m => measurable_norm measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t hi hj => hij ?_
    exact ((Nat.floor_eq_iff (abs_nonneg t)).2 hi).symm.trans
      ((Nat.floor_eq_iff (abs_nonneg t)).2 hj)
  have hcover : ⋃ m, I m = Set.univ :=
    Set.eq_univ_of_forall fun t => Set.mem_iUnion.2
      ⟨⌊|t|⌋₊, Nat.floor_le (abs_nonneg t), Nat.lt_floor_add_one _⟩
  have hpdf : ∀ (m : ℕ) (t : ℝ), t ∈ I m → gaussianPDFReal 0 (σ ^ 2) t ≤
      (σ : ℝ)⁻¹ * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2))) := by
    intro m t ht
    have hmt : (m : ℝ) ≤ |t| := ht.1
    have hmt2 : (m : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hmt 2
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_pow, sub_zero, neg_div]
    refine mul_le_mul (inv_anti₀ hσ' ?_) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_nonneg _) (inv_nonneg.2 hσ'.le)
    · rw [Real.le_sqrt hσ'.le (by positivity)]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.two_le_pi])
    · exact div_le_div₀ (sq_nonneg t) hmt2 (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ'.le hσσ₀ 2) zero_le_two)
  have hshell : ∀ m, ∫⁻ t in I m, f t ∂gaussianReal 0 (σ ^ 2) ≤
      ENNReal.ofReal ((σ : ℝ)⁻¹ * M *
        (((m : ℝ) + 2) ^ K * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2))))) := by
    intro m
    set c : ENNReal :=
      ENNReal.ofReal ((σ : ℝ)⁻¹ * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2)))) with hc
    have hle : (gaussianReal 0 (σ ^ 2)).restrict (I m) ≤ c • volume.restrict (I m) := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs,
        gaussianReal_apply 0 (pow_ne_zero 2 hσ.ne'), smul_eq_mul, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun t ht =>
        ENNReal.ofReal_le_ofReal (hpdf m t ht.2)
    refine (lintegral_mono' hle le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul' le_rfl (h m)).trans (le_of_eq ?_)
    rw [hc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsum := (shift_series K hσ₀).mul_left ((σ : ℝ)⁻¹ * M)
  rw [← setLIntegral_univ, ← hcover, lintegral_iUnion hmeas hdisj, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun m => ?_) hsum]
  · exact tsum_le_tsum hshell
  · exact mul_nonneg (mul_nonneg (inv_nonneg.2 hσ'.le) hM) (by positivity)

/-! ### Residues -/

/-- `‖P_X G P_Y‖₂` as the norm of a vector. -/
private lemma shift_hsOn_eq {n k : Type*} (G : Matrix n k ℂ) (X : Finset n) (Y : Finset k) :
    hsOn G X Y = ‖(WithLp.toLp 2 fun p : X × Y => G p.1 p.2)‖ := by
  rw [hsOn, EuclideanSpace.norm_eq, Fintype.sum_prod_type, ← Finset.sum_coe_sort X]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  exact (Finset.sum_coe_sort Y fun y => ‖G x y‖ ^ 2).symm

/-- The norm of a product vector. -/
private lemma shift_norm_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → ℂ) (g : β → ℂ) :
    ‖(WithLp.toLp 2 fun p : α × β => f p.1 * g p.2)‖ =
      Real.sqrt (∑ x, ‖f x‖ ^ 2) * Real.sqrt (∑ y, ‖g y‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg _),
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  rw [PiLp.toLp_apply, norm_mul, mul_pow]

/-- Orthogonality of the eigenvectors, in coordinates. -/
private lemma shift_sum_sq {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) (c : n → ℂ) :
    ∑ x, ‖∑ i, c i * hS.eigenvectorBasis i x‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have h := hS.eigenvectorBasis.repr.symm.norm_map (WithLp.toLp 2 c)
  rw [← hS.eigenvectorBasis.sum_repr_symm] at h
  have h2 := congrArg (fun r : ℝ => r ^ 2) h
  simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul] at h2
  exact h2

/-- The projection on the side of an eigenvector is dropped, and the sum is evaluated by
orthogonality, §4.3 [ext:3.3]. -/
private lemma shift_drop {n β : Type*} [Fintype n] [DecidableEq n] [Fintype β] {S : Matrix n n ℂ}
    (hS : S.IsHermitian) (X : Finset n) (c : n → β → ℂ) :
    ∑ x ∈ X, ∑ y, ‖∑ i, c i y * hS.eigenvectorBasis i x‖ ^ 2 ≤ ∑ i, ∑ y, ‖c i y‖ ^ 2 := by
  refine (Finset.sum_le_univ_sum_of_nonneg fun x =>
    Finset.sum_nonneg fun y _ => sq_nonneg _).trans_eq ?_
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i y => ‖c i y‖ ^ 2)]
  exact Finset.sum_congr rfl fun y _ => shift_sum_sq hS fun i => c i y

/-- A far pole stays at distance `|v| / 2` from the shell. -/
private lemma shift_far_pole {v t : ℝ} {m : ℕ} (hv : ¬|v| ≤ 2 * ((m : ℝ) + 1))
    (ht : |t| < m + 1) : |v| / 2 ≤ |v + t| ∧ 2 ≤ |v| := by
  have h := abs_sub_abs_le_abs_sub v (-t)
  rw [abs_neg, sub_neg_eq_add] at h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [not_le] at hv
  exact ⟨by linarith, by linarith⟩

/-- The dyadic summation of the far poles by the growth of the trace, §4.3 [ext:3.3]. -/
private lemma shift_dyadic {ι : Type*} [Fintype ι] (v w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {U : ℝ}
    (hU : 0 ≤ U) (h : ∀ T : ℝ, 0 ≤ T → ∑ i with |v i| ≤ T, w i ≤ U * (1 + T)) {T : ℝ}
    (hT : 1 ≤ T) : ∑ i with ¬|v i| ≤ T, w i / v i ^ 2 ≤ 6 * U := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have key : ∀ (M : ℕ) (x : ℝ), T < x → x ≤ 2 ^ M * T → (x ^ 2)⁻¹ ≤
      ∑ m ∈ Finset.range M, if x ≤ 2 ^ (m + 1) * T then ((2 ^ m * T) ^ 2)⁻¹ else 0 := by
    intro M
    induction M with
    | zero =>
      intro x h1 h2
      rw [pow_zero, one_mul] at h2
      exact absurd h1 (not_lt.2 h2)
    | succ M ih =>
      intro x h1 h2
      rw [Finset.sum_range_succ, ite_eq_left h2]
      by_cases hx : x ≤ 2 ^ M * T
      · exact (ih x h1 hx).trans (le_add_of_nonneg_right (by positivity))
      · rw [not_le] at hx
        refine le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun m _ => by split_ifs <;> positivity) ?_
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx.le 2)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (∑ i, |v i|) (one_lt_two (α := ℝ))
  have hbig : ∀ i, |v i| ≤ 2 ^ M * T := fun i =>
    (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
      (hM.le.trans (le_mul_of_one_le_right (by positivity) hT))
  have hterm : ∀ m : ℕ, ∑ i with ¬|v i| ≤ T,
      w i * (if |v i| ≤ 2 ^ (m + 1) * T then ((2 ^ m * T) ^ 2)⁻¹ else 0) ≤
      3 * U * (1 / 2) ^ m := by
    intro m
    have h1 : ∑ i with ¬|v i| ≤ T,
        w i * (if |v i| ≤ 2 ^ (m + 1) * T then ((2 ^ m * T) ^ 2)⁻¹ else 0) ≤
        (∑ i with |v i| ≤ 2 ^ (m + 1) * T, w i) * ((2 ^ m * T) ^ 2)⁻¹ := by
      rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 : 0 ≤ w i * ((2 ^ m * T) ^ 2)⁻¹ := mul_nonneg (hw i) (by positivity)
      split_ifs <;> simp [h0]
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_right (h _ (by positivity)) (by positivity)).trans ?_
    have hP : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
    have hPT : (1 : ℝ) ≤ 2 ^ m * T := one_le_mul_of_one_le_of_one_le hP hT
    have h2 : 1 + 2 ^ (m + 1) * T ≤ 3 * (2 ^ m * T) * T := by
      have := mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ 3 * (2 ^ m * T) by positivity)
      rw [pow_succ]
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 hU).trans_eq ?_
    rw [div_pow, one_pow]
    field_simp
  calc ∑ i with ¬|v i| ≤ T, w i / v i ^ 2
      ≤ ∑ i with ¬|v i| ≤ T, ∑ m ∈ Finset.range M,
          w i * (if |v i| ≤ 2 ^ (m + 1) * T then ((2 ^ m * T) ^ 2)⁻¹ else 0) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.mul_sum, div_eq_mul_inv, ← sq_abs (v i)]
        exact mul_le_mul_of_nonneg_left
          (key M |v i| (not_le.1 (Finset.mem_filter.1 hi).2) (hbig i)) (hw i)
    _ ≤ ∑ m ∈ Finset.range M, 3 * U * (1 / 2) ^ m := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun m _ => hterm m
    _ ≤ 6 * U := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (sum_geometric_two_le M)
          (show 0 ≤ 3 * U by positivity)
        linarith

/-! ### The two moment bounds -/

/-- (4.6) [fmm:two] for every exponent `q < 1` and every `σ ≤ σ₀`. -/
theorem shift_moment_two {q k σ₀ : ℝ} (hq : 0 < q) (hq' : q < 1) (hk : 0 ≤ k) (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
      (hS : S.IsHermitian) (X : Finset n) (U : ℝ), 1 ≤ U → TraceGrowth hS X U →
      ∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ σ₀ →
        ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ k *
            hsOn (S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ X X ^ q) ∂gaussianReal 0 (σ ^ 2) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * U ^ q) := by
  obtain ⟨Cq, hCq, hpoles⟩ := poles_moment_le.{u_1, u_1} hq hq'
  set K : ℕ := ⌈k⌉₊ + 1 with hK
  set Z : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ K * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2))) with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun m => by positivity
  set A : ℝ := 4 * Cq + 24 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * Z + 1, by positivity, ?_⟩
  intro n _ _ S hS X U hU hX σ hσ hσσ₀
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hUq : 0 ≤ U ^ q := Real.rpow_nonneg hU0 _
  set e := hS.eigenvectorBasis with he
  set u := hS.eigenvalues with hu
  set w : n → ℝ := fun i => ∑ x ∈ X, ‖e i x‖ ^ 2 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun x _ => sq_nonneg _
  set a : n → EuclideanSpace ℂ (X × X) :=
    fun i => WithLp.toLp 2 fun p => e i p.1 * star (e i p.2) with ha
  have hanorm : ∀ i, ‖a i‖ = w i := by
    intro i
    simp only [ha]
    rw [shift_norm_prod (fun x : X => e i x) (fun y : X => star (e i y))]
    simp only [norm_star]
    rw [Finset.sum_coe_sort X fun x => ‖e i x‖ ^ 2, Real.mul_self_sqrt (hw0 i)]
  have hsum : ∀ t : ℝ, (∀ i, u i + t ≠ 0) →
      hsOn (S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ X X = ‖∑ i, (u i + t)⁻¹ • a i‖ := by
    intro t ht
    rw [shift_hsOn_eq]
    congr 1
    refine PiLp.ext fun p => ?_
    rw [PiLp.toLp_apply, (shift_inv_apply hS ht p.1 p.2).2, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
  have hshell : ∀ m : ℕ, ∫⁻ t in (fun t : ℝ => |t|) ⁻¹' Set.Ico (m : ℝ) (m + 1),
      ENNReal.ofReal ((1 + |t|) ^ k *
      hsOn (S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ X X ^ q) ≤
      ENNReal.ofReal (A * U ^ q * ((m : ℝ) + 2) ^ K) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hT : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by linarith
    refine (shift_shell_bound hq hq' hk hCq.le hpoles a u m
      (A := U * (1 + 2 * ((m : ℝ) + 1))) (F := 24 * U) ?_ (by positivity) ?_ _ hsum).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · simp only [hanorm]
      exact hX _ (by positivity)
    · intro t ht
      set d : n → ℂ := fun i =>
        if ¬|u i| ≤ 2 * ((m : ℝ) + 1) then (((u i + t)⁻¹ : ℝ) : ℂ) else 0 with hd
      have hcoord : ∀ p : X × X,
          (∑ i with ¬|u i| ≤ 2 * ((m : ℝ) + 1), (u i + t)⁻¹ • a i) p =
            ∑ i, d i * (e i p.1 * star (e i p.2)) := by
        intro p
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hd]
        split_ifs
        · rw [zero_mul]
        · rw [PiLp.smul_apply, Complex.real_smul]
      have hsq : ‖∑ i with ¬|u i| ≤ 2 * ((m : ℝ) + 1), (u i + t)⁻¹ • a i‖ ^ 2 ≤ 24 * U := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [hcoord]
        rw [Fintype.sum_prod_type, Finset.sum_comm,
          Finset.sum_coe_sort X fun y => ∑ x : X, ‖∑ i, d i * (e i x * star (e i y))‖ ^ 2]
        have hstar : ∀ (x : X) (y : n), ‖∑ i, d i * (e i x * star (e i y))‖ =
            ‖∑ i, star (d i * e i x) * e i y‖ := by
          intro x y
          rw [← norm_star, star_sum]
          refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
          rw [← mul_assoc, star_mul', star_star]
        simp only [hstar]
        refine (shift_drop hS X fun i (x : X) => star (d i * e i x)).trans ?_
        have h1 : ∀ i, ∑ x : X, ‖star (d i * e i x)‖ ^ 2 = ‖d i‖ ^ 2 * w i := by
          intro i
          simp only [norm_star, norm_mul, mul_pow]
          rw [← Finset.mul_sum, Finset.sum_coe_sort X fun x => ‖e i x‖ ^ 2]
        have h2 : ∀ i, ‖d i‖ ^ 2 * w i ≤
            if ¬|u i| ≤ 2 * ((m : ℝ) + 1) then 4 * (w i / u i ^ 2) else 0 := by
          intro i
          simp only [hd]
          split_ifs with hfar
          · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
          · obtain ⟨h1, h2⟩ := shift_far_pole hfar ht
            have h3 : ‖(((u i + t)⁻¹ : ℝ) : ℂ)‖ ≤ (|u i| / 2)⁻¹ := by
              rw [Complex.norm_real, norm_inv, Real.norm_eq_abs]
              exact inv_anti₀ (by linarith) h1
            refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2)
              (hw0 i)).trans_eq ?_
            rw [inv_pow, div_pow, sq_abs, inv_div]
            ring
        simp only [h1]
        refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have := shift_dyadic u w hw0 hU0 hX hT
        linarith
      have h24 : (1 : ℝ) ≤ 24 * U := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
        (hsq.trans (le_self_pow₀ h24 two_ne_zero))
    · have h1 : (U * (1 + 2 * ((m : ℝ) + 1))) ^ q ≤ U ^ q * (2 * ((m : ℝ) + 2)) := by
        rw [Real.mul_rpow hU0 (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ hUq
        have := Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ 1 + 2 * ((m : ℝ) + 1) by linarith) hq'.le
        rw [Real.rpow_one] at this
        linarith
      have h2 : (24 * U) ^ q ≤ 24 * U ^ q := by
        rw [Real.mul_rpow (by norm_num) hU0]
        refine mul_le_mul_of_nonneg_right ?_ hUq
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 24 by norm_num) hq'.le
        rwa [Real.rpow_one] at this
      have h3 : (2 : ℝ) ^ (1 - q) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show 1 - q ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      have h4 : ((m : ℝ) + 2) ^ k ≤ ((m : ℝ) + 2) ^ ⌈k⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil k)
      have h5 : Cq * 2 ^ (1 - q) * (U * (1 + 2 * ((m : ℝ) + 1))) ^ q + 2 * (24 * U) ^ q ≤
          A * U ^ q * ((m : ℝ) + 2) := by
        have h6 : Cq * 2 ^ (1 - q) * (U * (1 + 2 * ((m : ℝ) + 1))) ^ q ≤
            Cq * 2 * (U ^ q * (2 * ((m : ℝ) + 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hCq.le) h1
            (Real.rpow_nonneg (mul_nonneg hU0 (by positivity)) _) (by positivity)
        have h7 : 48 * U ^ q ≤ 24 * U ^ q * ((m : ℝ) + 2) := by
          have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ m + 2 by linarith)
            (show 0 ≤ 24 * U ^ q by positivity)
          linarith
        rw [hA]
        linarith
      refine (mul_le_mul h4 h5 (add_nonneg (mul_nonneg (mul_nonneg hCq.le (by positivity))
        (Real.rpow_nonneg (mul_nonneg hU0 (by positivity)) _))
        (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)))
        (by positivity)).trans_eq ?_
      rw [hK, pow_succ]
      ring
  refine (shift_gauss_sum hσ hσ₀ hσσ₀ _ (mul_nonneg hA0 hUq) K hshell).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hσ' : (0 : ℝ) ≤ (σ : ℝ)⁻¹ := inv_nonneg.2 σ.coe_nonneg
  rw [← hZ]
  have := mul_nonneg hσ' hUq
  linarith

/-- (4.7) [fmm:one], upper bound, for every exponent `q < 1` and every `σ ≤ σ₀`. -/
theorem shift_moment_one {q k σ₀ : ℝ} (hq : 0 < q) (hq' : q < 1) (hk : 0 ≤ k) (hσ₀ : 0 < σ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j : Type*} [Fintype n] [DecidableEq n] [Fintype j] {S : Matrix n n ℂ}
      (hS : S.IsHermitian) (X : Finset n) (U : ℝ), 1 ≤ U → TraceGrowth hS X U →
      ∀ (B : Matrix n j ℂ) (σ : ℝ≥0), 0 < σ → (σ : ℝ) ≤ σ₀ →
        ∫⁻ t, ENNReal.ofReal ((1 + |t|) ^ k *
            hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) X Finset.univ ^ q)
              ∂gaussianReal 0 (σ ^ 2) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * U ^ (q / 2) * regNorm hS B ^ q) := by
  obtain ⟨Cq, hCq, hpoles⟩ := poles_moment_le.{u_1, max u_1 u_2} hq hq'
  set K : ℕ := ⌈k⌉₊ + 2 with hK
  set Z : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ K * Real.exp (-((m : ℝ) ^ 2 / (2 * σ₀ ^ 2))) with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun m => by positivity
  set A : ℝ := 8 * Cq + 6 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * Z + 1, by positivity, ?_⟩
  intro n j _ _ _ S hS X U hU hX B σ hσ hσσ₀
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  set e := hS.eigenvectorBasis with he
  set u := hS.eigenvalues with hu
  set w : n → ℝ := fun i => ∑ x ∈ X, ‖e i x‖ ^ 2 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun x _ => sq_nonneg _
  set β : n → j → ℂ := fun i y => ∑ z, star (e i z) * B z y with hβ
  set b : n → ℝ := fun i => ∑ y, ‖β i y‖ ^ 2 with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => Finset.sum_nonneg fun y _ => sq_nonneg _
  set R : ℝ := regNorm hS B with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ∑ i, ((1 + |u i|) ^ 2)⁻¹ * b i :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hb0 i))
  have hUR : 0 ≤ U ^ (q / 2) * R ^ q :=
    mul_nonneg (Real.rpow_nonneg hU0 _) (Real.rpow_nonneg hR0 _)
  set a : n → EuclideanSpace ℂ (X × (Finset.univ : Finset j)) :=
    fun i => WithLp.toLp 2 fun p => e i p.1 * β i p.2 with ha
  have hanorm : ∀ i, ‖a i‖ = Real.sqrt (w i) * Real.sqrt (b i) := by
    intro i
    simp only [ha]
    rw [shift_norm_prod (fun x : X => e i x) (fun y : (Finset.univ : Finset j) => β i y),
      Finset.sum_coe_sort X fun x => ‖e i x‖ ^ 2,
      Finset.sum_coe_sort Finset.univ fun y => ‖β i y‖ ^ 2]
  have hsum : ∀ t : ℝ, (∀ i, u i + t ≠ 0) →
      hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) X Finset.univ =
        ‖∑ i, (u i + t)⁻¹ • a i‖ := by
    intro t ht
    rw [shift_hsOn_eq]
    congr 1
    refine PiLp.ext fun p => ?_
    rw [PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply]
    simp only [(shift_inv_apply hS ht _ _).2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
    simp only [ha, hβ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hshell : ∀ m : ℕ, ∫⁻ t in (fun t : ℝ => |t|) ⁻¹' Set.Ico (m : ℝ) (m + 1),
      ENNReal.ofReal ((1 + |t|) ^ k *
      hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) X Finset.univ ^ q) ≤
      ENNReal.ofReal (A * (U ^ (q / 2) * R ^ q) * ((m : ℝ) + 2) ^ K) := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set T : ℝ := 2 * ((m : ℝ) + 1) with hT
    have hT1 : (1 : ℝ) ≤ 1 + T := by linarith
    refine (shift_shell_bound hq hq' hk hCq.le hpoles a u m
      (A := Real.sqrt (U * (1 + T)) * (1 + T) * R) (F := 3 * R) ?_ (by positivity) ?_ _
      hsum).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [← hT]
      set c : n → ℝ := fun i => Real.sqrt (b i) / (1 + |u i|) with hc
      have h1 : ∀ i ∈ Finset.univ.filter (fun i => |u i| ≤ T),
          ‖a i‖ ≤ (1 + T) * (Real.sqrt (w i) * c i) := by
        intro i hi
        have hi' : |u i| ≤ T := (Finset.mem_filter.1 hi).2
        have h2 : Real.sqrt (b i) = (1 + |u i|) * c i := by
          simp only [hc]
          rw [mul_div_cancel₀]
          positivity
        rw [hanorm, h2, mul_left_comm]
        exact mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (by positivity)))
      have h3 : ∑ i with |u i| ≤ T, Real.sqrt (w i) * c i ≤ Real.sqrt (U * (1 + T)) * R := by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
          (mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        · simp only [Real.sq_sqrt (hw0 _)]
          exact hX T (by positivity)
        · refine (Real.sqrt_le_left hR0).2 ?_
          rw [hRsq]
          refine (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans_eq
            (Finset.sum_congr rfl fun i _ => ?_)
          simp only [hc]
          rw [div_pow, Real.sq_sqrt (hb0 i), div_eq_inv_mul]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      ring
    · intro t ht
      set d : n → ℂ := fun i =>
        if ¬|u i| ≤ 2 * ((m : ℝ) + 1) then (((u i + t)⁻¹ : ℝ) : ℂ) else 0 with hd
      have hcoord : ∀ p : X × (Finset.univ : Finset j),
          (∑ i with ¬|u i| ≤ 2 * ((m : ℝ) + 1), (u i + t)⁻¹ • a i) p =
            ∑ i, (d i * β i p.2) * e i p.1 := by
        intro p
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hd]
        split_ifs
        · rw [zero_mul, zero_mul]
        · rw [PiLp.smul_apply, Complex.real_smul, mul_assoc, mul_comm (β i p.2)]
      have hsq : ‖∑ i with ¬|u i| ≤ 2 * ((m : ℝ) + 1), (u i + t)⁻¹ • a i‖ ^ 2 ≤
          (3 * R) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [hcoord]
        rw [Fintype.sum_prod_type,
          Finset.sum_coe_sort X fun x => ∑ y : (Finset.univ : Finset j),
            ‖∑ i, (d i * β i y) * e i x‖ ^ 2]
        refine (shift_drop hS X fun i (y : (Finset.univ : Finset j)) => d i * β i y).trans ?_
        have h1 : ∀ i, ∑ y : (Finset.univ : Finset j), ‖d i * β i y‖ ^ 2 = ‖d i‖ ^ 2 * b i := by
          intro i
          simp only [norm_mul, mul_pow]
          rw [← Finset.mul_sum, Finset.sum_coe_sort Finset.univ fun y => ‖β i y‖ ^ 2]
        have h2 : ∀ i, ‖d i‖ ^ 2 * b i ≤ 9 * (((1 + |u i|) ^ 2)⁻¹ * b i) := by
          intro i
          have h0 : 0 ≤ 9 * (((1 + |u i|) ^ 2)⁻¹ * b i) :=
            mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hb0 i))
          simp only [hd]
          split_ifs with hfar
          · rw [norm_zero, zero_pow two_ne_zero, zero_mul]
            exact h0
          · obtain ⟨h1, h2⟩ := shift_far_pole hfar ht
            have h3 : ‖(((u i + t)⁻¹ : ℝ) : ℂ)‖ ≤ 3 / (1 + |u i|) := by
              rw [Complex.norm_real, norm_inv, Real.norm_eq_abs, ← inv_div]
              exact inv_anti₀ (by positivity) (by linarith)
            refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2)
              (hb0 i)).trans_eq ?_
            rw [div_pow]
            ring
        simp only [h1]
        refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
        rw [← Finset.mul_sum, ← hRsq]
        ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    · have hRq : 0 ≤ R ^ q := Real.rpow_nonneg hR0 _
      have hUq : 0 ≤ U ^ (q / 2) := Real.rpow_nonneg hU0 _
      have h1 : (Real.sqrt (U * (1 + T)) * (1 + T) * R) ^ q ≤
          U ^ (q / 2) * R ^ q * (4 * ((m : ℝ) + 2) ^ 2) := by
        have h2 : (Real.sqrt (U * (1 + T))) ^ q = U ^ (q / 2) * (Real.sqrt (1 + T)) ^ q := by
          rw [Real.sqrt_mul hU0, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
            Real.sqrt_eq_rpow U, ← Real.rpow_mul hU0, one_div_mul_eq_div]
        have h3 : (Real.sqrt (1 + T)) ^ q * (1 + T) ^ q ≤ 4 * ((m : ℝ) + 2) ^ 2 := by
          have h4 : (Real.sqrt (1 + T)) ^ q ≤ 1 + T := by
            have h5 : Real.sqrt (1 + T) ≤ 1 + T :=
              (Real.sqrt_le_left (by positivity)).2 (le_self_pow₀ hT1 two_ne_zero)
            refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) h5 hq.le).trans ?_
            have := Real.rpow_le_rpow_of_exponent_le hT1 hq'.le
            rwa [Real.rpow_one] at this
          have h6 : (1 + T) ^ q ≤ 1 + T := by
            have := Real.rpow_le_rpow_of_exponent_le hT1 hq'.le
            rwa [Real.rpow_one] at this
          have h7 : 1 + T ≤ 2 * ((m : ℝ) + 2) := by linarith
          refine (mul_le_mul (h4.trans h7) (h6.trans h7)
            (Real.rpow_nonneg (by positivity) _) (by positivity)).trans_eq ?_
          ring
        rw [Real.mul_rpow (by positivity) hR0,
          Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), h2]
        calc U ^ (q / 2) * (Real.sqrt (1 + T)) ^ q * (1 + T) ^ q * R ^ q
            = U ^ (q / 2) * R ^ q * ((Real.sqrt (1 + T)) ^ q * (1 + T) ^ q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 hUR
      have h8 : (3 * R) ^ q ≤ 3 * (U ^ (q / 2) * R ^ q) := by
        rw [Real.mul_rpow (by norm_num) hR0]
        have h9 : (3 : ℝ) ^ q ≤ 3 := by
          have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) hq'.le
          rwa [Real.rpow_one] at this
        refine mul_le_mul h9 ?_ hRq (by norm_num)
        exact le_mul_of_one_le_left hRq (Real.one_le_rpow hU (by positivity))
      have h10 : (2 : ℝ) ^ (1 - q) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show 1 - q ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      have h11 : ((m : ℝ) + 2) ^ k ≤ ((m : ℝ) + 2) ^ ⌈k⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil k)
      have hnear0 : 0 ≤ (Real.sqrt (U * (1 + T)) * (1 + T) * R) ^ q :=
        Real.rpow_nonneg (mul_nonneg (by positivity) hR0) _
      have h12 : Cq * 2 ^ (1 - q) * (Real.sqrt (U * (1 + T)) * (1 + T) * R) ^ q +
          2 * (3 * R) ^ q ≤ A * (U ^ (q / 2) * R ^ q) * ((m : ℝ) + 2) ^ 2 := by
        have h13 : Cq * 2 ^ (1 - q) * (Real.sqrt (U * (1 + T)) * (1 + T) * R) ^ q ≤
            Cq * 2 * (U ^ (q / 2) * R ^ q * (4 * ((m : ℝ) + 2) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h10 hCq.le) h1 hnear0 (by positivity)
        have h14 : 6 * (U ^ (q / 2) * R ^ q) ≤
            6 * (U ^ (q / 2) * R ^ q) * ((m : ℝ) + 2) ^ 2 :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num) hUR) (one_le_pow₀ (by linarith))
        rw [hA]
        linarith
      refine (mul_le_mul h11 h12 (add_nonneg (mul_nonneg (mul_nonneg hCq.le (by positivity))
        hnear0) (mul_nonneg zero_le_two (Real.rpow_nonneg (by positivity) _)))
        (by positivity)).trans_eq ?_
      rw [hK, pow_add]
      ring
  refine (shift_gauss_sum hσ hσ₀ hσσ₀ _ (mul_nonneg hA0 hUR) K hshell).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hσ' : (0 : ℝ) ≤ (σ : ℝ)⁻¹ := inv_nonneg.2 σ.coe_nonneg
  rw [← hZ]
  have := mul_nonneg hσ' hUR
  linarith

/-! ### The lower bound -/

/-- (4.7) [fmm:one], lower bound, with output on the whole set. -/
theorem shift_moment_lower {p σ₀ : ℝ} (hp : 0 < p) (hσ₀ : 0 < σ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n j : Type*} [Fintype n] [DecidableEq n] [Fintype j] {S : Matrix n n ℂ}
      (hS : S.IsHermitian) (B : Matrix n j ℂ) (σ : ℝ≥0), 0 < σ → (σ : ℝ) ≤ σ₀ →
        ENNReal.ofReal (c * regNorm hS B ^ p) ≤
          ∫⁻ t, ENNReal.ofReal (hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B)
            Finset.univ Finset.univ ^ p) ∂gaussianReal 0 (σ ^ 2) := by
  set c : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) * min 1 σ₀⁻¹ with hc
  have hc0 : 0 < c := by
    have h1 : 0 < min 1 σ₀⁻¹ := lt_min one_pos (inv_pos.2 hσ₀)
    positivity
  refine ⟨c, hc0, ?_⟩
  intro n j _ _ _ S hS B σ hσ hσσ₀
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  set μ : ℝ := min 1 (σ : ℝ) with hμ
  have hμ0 : 0 < μ := lt_min one_pos hσ'
  have hpt : ∀ t : ℝ, (∀ i, hS.eigenvalues i + t ≠ 0) → |t| ≤ 1 →
      regNorm hS B ≤ hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) Finset.univ Finset.univ := by
    intro t ht ht1
    refine Real.sqrt_le_sqrt ?_
    set r : n → ℂ := fun i => ((hS.eigenvalues i + t : ℝ) : ℂ)⁻¹ with hr
    set β : n → j → ℂ := fun i y => ∑ z, star (hS.eigenvectorBasis i z) * B z y with hβ
    have hent : ∀ x y, ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) x y =
        ∑ i, (r i * β i y) * hS.eigenvectorBasis i x := by
      intro x y
      rw [Matrix.mul_apply]
      simp only [(shift_inv_apply hS ht _ _).2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hr, hβ, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring
    have heq : ∑ x, ∑ y, ‖((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) x y‖ ^ 2 =
        ∑ i, ∑ y, ‖r i * β i y‖ ^ 2 := by
      simp only [hent]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun i y => ‖r i * β i y‖ ^ 2)]
      exact Finset.sum_congr rfl fun y _ => shift_sum_sq hS fun i => r i * β i y
    rw [heq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : ‖r i‖ = |hS.eigenvalues i + t|⁻¹ := by
      simp only [hr]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    refine inv_anti₀ (abs_pos.2 (ht i)) ((abs_add_le _ _).trans ?_)
    linarith
  have hmass : ENNReal.ofReal c ≤ gaussianReal 0 (σ ^ 2) (Set.Icc (-μ) μ) := by
    set L : ℝ := (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(1 / 2)) with hL
    have hpdf : ∀ t ∈ Set.Icc (-μ) μ, L ≤ gaussianPDFReal 0 (σ ^ 2) t := by
      intro t ht
      have htσ : t ^ 2 ≤ (σ : ℝ) ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ((abs_le.2 ht).trans (min_le_right _ _)) 2
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_pow, sub_zero, neg_div]
      rw [hL, Real.sqrt_mul (by positivity) ((σ : ℝ) ^ 2), Real.sqrt_sq hσ'.le]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [gaussianReal_apply 0 hv]
    refine le_trans ?_ (setLIntegral_mono (measurable_gaussianPDF 0 (σ ^ 2)) fun t ht =>
      ENNReal.ofReal_le_ofReal (hpdf t ht))
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : min 1 σ₀⁻¹ ≤ μ / σ := by
      rw [le_div_iff₀ hσ', hμ]
      refine le_min ?_ ?_
      · have h2 : min 1 σ₀⁻¹ * σ ≤ σ₀⁻¹ * σ₀ :=
          mul_le_mul (min_le_right _ _) hσσ₀ hσ'.le (inv_nonneg.2 hσ₀.le)
        rwa [inv_mul_cancel₀ hσ₀.ne'] at h2
      · exact mul_le_of_le_one_left hσ'.le (min_le_left _ _)
    have h3 : L * (μ - -μ) =
        2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) * (μ / σ) := by
      rw [hL, mul_inv]
      ring
    rw [h3, hc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hRp : 0 ≤ regNorm hS B ^ p := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hae : ∀ᵐ t : ℝ ∂gaussianReal 0 (σ ^ 2), t ∈ Set.Icc (-μ) μ →
      ENNReal.ofReal (regNorm hS B ^ p) ≤
        ENNReal.ofReal (hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B)
          Finset.univ Finset.univ ^ p) := by
    refine (gaussianReal_absolutelyContinuous 0 hv).ae_le ?_
    filter_upwards [shift_ae_ne hS.eigenvalues] with t ht htI
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (hpt t ht ((abs_le.2 htI).trans (min_le_left _ _))) hp.le)
  calc ENNReal.ofReal (c * regNorm hS B ^ p)
      = ENNReal.ofReal (regNorm hS B ^ p) * ENNReal.ofReal c := by
        rw [mul_comm c, ENNReal.ofReal_mul hRp]
    _ ≤ ENNReal.ofReal (regNorm hS B ^ p) * gaussianReal 0 (σ ^ 2) (Set.Icc (-μ) μ) :=
        mul_le_mul' le_rfl hmass
    _ = ∫⁻ _ in Set.Icc (-μ) μ, ENNReal.ofReal (regNorm hS B ^ p) ∂gaussianReal 0 (σ ^ 2) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ t in Set.Icc (-μ) μ, ENNReal.ofReal
          (hsOn ((S + (t : ℂ) • (1 : Matrix n n ℂ))⁻¹ * B) Finset.univ Finset.univ ^ p)
          ∂gaussianReal 0 (σ ^ 2) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).2 hae)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end AndersonEdge
