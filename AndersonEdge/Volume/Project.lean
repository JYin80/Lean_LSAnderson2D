module

public import AndersonEdge.Across.Cutoff
public import AndersonEdge.Period.Test

/-!
# The matching of a localized vector with an eigenvector

The projection argument of §69.4 [ss:limit:4] for one self-adjoint matrix, and its form on a torus
of any side for a vector that solves the equation in a ball. The error parameter, the radii, the
side of the patches and the centre are free, for the uses in §§69.4, 70.2 and 71.4.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

/-! ### Norms -/

/-- The norm on all indices is the `ℓ²` norm. -/
private theorem project_vec {n : Type*} [Fintype n] (ψ : n → ℂ) :
    vecOn ψ Finset.univ = ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq, vecOn]

/-- The same for the coordinates of a vector of the Euclidean space. -/
private theorem project_norm {n : Type*} [Fintype n] (ψ : EuclideanSpace ℂ n) :
    vecOn ψ.ofLp Finset.univ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, vecOn]

/-- The triangle inequality for the `ℓ²` norm. -/
private theorem project_tri {n : Type*} [Fintype n] (ψ φ χ : n → ℂ) :
    vecOn (ψ - χ) Finset.univ ≤ vecOn (ψ - φ) Finset.univ + vecOn (φ - χ) Finset.univ := by
  simp only [project_vec, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- The norm on a set grows with the set. -/
private theorem project_mono {n : Type*} (ψ : n → ℂ) {S T : Finset n} (h : S ⊆ T) :
    vecOn ψ S ≤ vecOn ψ T :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity)

/-! ### One self-adjoint matrix -/

/-- "By duality the norm of the part outside the window is small", §69.4 [ss:limit:4]: a vector
whose defect at `a` is at most `ε (‖y‖ + ‖(K - a) y‖)` against every `y` is close to an eigenvector
of `K`, when at most one eigenvalue, with multiplicity, lies within `δ` of `a`. -/
theorem eigen_match {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {a δ ε τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 ≤ ε) {φ : n → ℂ}
    (h1 : vecOn φ Finset.univ ≤ 1) (h2 : 1 - τ ≤ vecOn φ Finset.univ)
    (hf : ∀ y : n → ℂ, ‖∑ x, star (y x) * (K *ᵥ φ - (a : ℂ) • φ) x‖ ≤
      ε * (vecOn y Finset.univ + vecOn (K *ᵥ y - (a : ℂ) • y) Finset.univ))
    (hs : 2 * ε / δ + τ < 1)
    (hu : ∀ i j, |hK.eigenvalues i - a| ≤ δ → |hK.eigenvalues j - a| ≤ δ → i = j) :
    ∃ (i : n) (g : n → ℂ), |hK.eigenvalues i - a| ≤ δ ∧ ∑ x, ‖g x‖ ^ 2 = 1 ∧
      K *ᵥ g = (hK.eigenvalues i : ℂ) • g ∧ vecOn (φ - g) Finset.univ ≤ τ + 4 * ε / δ := by
  classical
  set b := hK.eigenvectorBasis with hb
  set lam := hK.eigenvalues with hlam
  set Φ : EuclideanSpace ℂ n := WithLp.toLp 2 φ with hΦ
  set c : n → ℂ := fun i => inner ℂ (b i) Φ with hc
  set S : Finset n := Finset.univ.filter fun i => |lam i - a| ≤ δ with hS
  have hSi : ∀ i, i ∈ Sᶜ → δ < |lam i - a| := fun i hi => by
    simpa [hS] using hi
  have hsum : ∀ (d d' : n → ℂ) (T : Finset n),
      inner ℂ (∑ i ∈ T, d i • b i) (∑ i ∈ T, d' i • b i) = ∑ i ∈ T, star (d i) * d' i :=
    fun d d' T => b.orthonormal.inner_sum d d' T
  have hsq : ∀ (d : n → ℂ) (T : Finset n), ‖∑ i ∈ T, d i • b i‖ ^ 2 = ∑ i ∈ T, ‖d i‖ ^ 2 := by
    intro d T
    have e : ∑ i ∈ T, star (d i) * d i = ((∑ i ∈ T, ‖d i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
    refine Complex.ofReal_injective ?_
    rw [← e, ← hsum, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  -- the part outside the window and its image under the inverse
  set Z : EuclideanSpace ℂ n := ∑ i ∈ Sᶜ, c i • b i with hZ
  set Y : EuclideanSpace ℂ n := ∑ i ∈ Sᶜ, (((lam i - a)⁻¹ : ℝ) * c i : ℂ) • b i with hY
  have hv : ∀ i, K *ᵥ (b i).ofLp = (lam i : ℂ) • (b i).ofLp := fun i => by
    simpa using hK.mulVec_eigenvectorBasis i
  have hdec : Φ = (∑ i ∈ S, c i • b i) + Z := by
    rw [hZ, Finset.sum_add_sum_compl]
    exact (b.sum_repr Φ).symm.trans (Finset.sum_congr rfl fun i _ => by rw [b.repr_apply_apply])
  have hKY : K *ᵥ Y.ofLp - (a : ℂ) • Y.ofLp = Z.ofLp := by
    rw [hY, hZ]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, hv,
      Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h0 : lam i - a ≠ 0 := fun h => by
      have := hSi i hi
      rw [h, abs_zero] at this
      exact lt_asymm hδ this
    have h1 : (((lam i - a)⁻¹ : ℝ) : ℂ) * ((lam i - a : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h0, Complex.ofReal_one]
    congr 1
    push_cast at h1 ⊢
    linear_combination c i * h1
  have hpair : ∑ x, star (Y.ofLp x) * (K *ᵥ φ - (a : ℂ) • φ) x = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : ∑ x, star (Y.ofLp x) * (K *ᵥ φ - (a : ℂ) • φ) x =
        star (K *ᵥ Y.ofLp - (a : ℂ) • Y.ofLp) ⬝ᵥ φ := by
      have e2 : star (K *ᵥ Y.ofLp) ⬝ᵥ φ = star Y.ofLp ⬝ᵥ K *ᵥ φ := by
        rw [Matrix.star_mulVec, hK.eq, ← Matrix.dotProduct_mulVec]
      rw [star_sub, sub_dotProduct, e2, star_smul, smul_dotProduct, Complex.star_def,
        Complex.conj_ofReal, ← dotProduct_smul, ← dotProduct_sub]
      simp only [dotProduct, Pi.star_apply]
    have e3 : star Z.ofLp ⬝ᵥ φ = inner ℂ Z Φ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [e1, hKY, e3]
    have e4 : inner ℂ Z Φ = ∑ i ∈ Sᶜ, star (c i) * c i := by
      rw [hZ, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left, hc, Complex.star_def]
    rw [e4, hZ, hsq]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']
  have hYn : ‖Y‖ ≤ ‖Z‖ / δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, hY, hsq, hZ, hsq, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_pow, inv_mul_eq_div]
    have := hSi i hi
    gcongr
  have hZn : ‖Z‖ ≤ 2 * ε / δ := by
    have h := hf Y.ofLp
    rw [hpair, hKY, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      project_norm, project_norm] at h
    have h' : ‖Z‖ ^ 2 ≤ 2 * ε / δ * ‖Z‖ := by
      have h3 : ‖Z‖ ≤ ‖Z‖ / δ := le_div_self (norm_nonneg _) hδ hδ'
      calc ‖Z‖ ^ 2 ≤ ε * (‖Y‖ + ‖Z‖) := h
        _ ≤ ε * (‖Z‖ / δ + ‖Z‖ / δ) := mul_le_mul_of_nonneg_left (add_le_add hYn h3) hε
        _ = _ := by ring
    rcases eq_or_lt_of_le (norm_nonneg Z) with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  have h1' : ‖Φ‖ ≤ 1 := by rwa [project_vec] at h1
  have h2' : 1 - τ ≤ ‖Φ‖ := by rwa [project_vec] at h2
  -- the window holds exactly one eigenvalue
  obtain ⟨i, hi⟩ : S.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.1 fun h0 => ?_
    rw [h0, Finset.sum_empty, zero_add] at hdec
    rw [hdec] at h2'
    linarith
  have hiS : |lam i - a| ≤ δ := by simpa [hS] using hi
  have hS1 : S = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => hu j i ?_ hiS⟩
    simpa [hS] using hj
  rw [hS1, Finset.sum_singleton] at hdec
  have hbi : ‖b i‖ = 1 := b.norm_eq_one i
  have hc1 : ‖c i‖ ≤ 1 := by
    refine (norm_inner_le_norm (b i) Φ).trans ?_
    rwa [hbi, one_mul]
  have hc2 : ‖Φ‖ ≤ ‖c i‖ + ‖Z‖ := by
    rw [hdec]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, hbi, mul_one]
  have hc0 : 0 < ‖c i‖ := by linarith
  set θ : ℂ := c i * ((‖c i‖⁻¹ : ℝ) : ℂ) with hθ
  have hθ1 : ‖θ‖ = 1 := by
    rw [hθ, norm_mul, Complex.norm_real, norm_inv, norm_norm, mul_inv_cancel₀ hc0.ne']
  refine ⟨i, (θ • b i).ofLp, hiS, ?_, ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, norm_smul, hθ1, hbi]
    norm_num
  · rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hv, smul_comm]
  · have e : φ - (θ • b i).ofLp = (Φ - θ • b i).ofLp := by rw [WithLp.ofLp_sub]
    have e2 : Φ - θ • b i = (c i * ((1 - ‖c i‖⁻¹ : ℝ) : ℂ)) • b i + Z := by
      have e3 : c i * ((1 - ‖c i‖⁻¹ : ℝ) : ℂ) = c i - θ := by
        rw [hθ]; push_cast; ring
      rw [e3, sub_smul, sub_add_eq_add_sub, ← hdec]
    have e4 : ‖(c i * ((1 - ‖c i‖⁻¹ : ℝ) : ℂ)) • b i‖ = 1 - ‖c i‖ := by
      have h5 : 1 ≤ ‖c i‖⁻¹ := one_le_inv_iff₀.2 ⟨hc0, hc1⟩
      rw [norm_smul, hbi, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      field_simp
      ring
    rw [e, project_norm, e2]
    refine (norm_add_le _ _).trans ?_
    rw [e4]
    have e5 : 4 * ε / δ = 2 * (2 * ε / δ) := by ring
    rw [e5]
    linarith

/-- The matrix applied to a cut vector: the cut image plus the commutator of (68.4)
[disp:lower:3]. -/
theorem mulVec_cut {n : Type*} [Fintype n] (K : Matrix n n ℂ) (χ : n → ℝ) (φ : n → ℂ) :
    K *ᵥ (fun x => (χ x : ℂ) * φ x) =
      fun x => (χ x : ℂ) * (K *ᵥ φ) x + (cutComm K χ *ᵥ φ) x := by
  funext x
  simp only [Matrix.mulVec, dotProduct, cutComm, Matrix.of_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-! ### The cutoff on the torus -/

section

variable {l : ℕ} [NeZero l]

/-- The periodic distance as the absolute value of the least representative. -/
private theorem project_cyc (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

omit [NeZero l] in
/-- The max distance of the torus is symmetric. -/
private theorem project_dist_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the max distance of the torus. -/
private theorem project_dist_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [project_cyc]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- A step of the hopping has length at most one in the max distance. -/
private theorem project_hop {x y : Site l} (h : hopping l x y ≠ 0) : torusDist y x ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have hp : ∀ a : ZMod l, cyclicDist (a + 1) a ≤ 1 := fun a =>
    (min_le_left _ _).trans (by rwa [add_sub_cancel_left])
  have hm : ∀ a : ZMod l, cyclicDist (a - 1) a ≤ 1 := fun a =>
    (min_le_right _ _).trans (by rwa [sub_sub_cancel])
  have h0 : ∀ a : ZMod l, cyclicDist a a ≤ 1 := fun a => by simp [cyclicDist]
  have hy : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    exact h (by simp [hopping, c1, c2, c3, c4])
  rcases hy with rfl | rfl | rfl | rfl <;> refine max_le ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
      hp, hm, h0]

/-- The cutoff of §69.4 [ss:limit:4]: one up to the radius `r₁`, zero from `r₂` on, linear
between. -/
def project_ramp (p : Site l) (r₁ r₂ : ℕ) (x : Site l) : ℝ :=
  max 0 (min 1 (((r₂ : ℝ) - torusDist x p) / (r₂ - r₁)))

omit [NeZero l] in
/-- The cutoff is one on the ball of radius `r₁`. -/
private theorem project_ramp_one {p x : Site l} {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (h : torusDist x p ≤ r₁) :
    project_ramp p r₁ r₂ x = 1 := by
  have h1 : (r₁ : ℝ) < r₂ := by exact_mod_cast hr
  have h2 : (torusDist x p : ℝ) ≤ r₁ := by exact_mod_cast h
  unfold project_ramp
  rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]

omit [NeZero l] in
/-- The cutoff vanishes from the radius `r₂` on. -/
private theorem project_ramp_zero {p x : Site l} {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (h : r₂ ≤ torusDist x p) :
    project_ramp p r₁ r₂ x = 0 := by
  have h1 : (r₁ : ℝ) < r₂ := by exact_mod_cast hr
  have h2 : (r₂ : ℝ) ≤ torusDist x p := by exact_mod_cast h
  unfold project_ramp
  refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ ?_)) <;> linarith

omit [NeZero l] in
/-- The cutoff has values in `[0, 1]`. -/
private theorem project_ramp_mem (p x : Site l) (r₁ r₂ : ℕ) :
    0 ≤ project_ramp p r₁ r₂ x ∧ project_ramp p r₁ r₂ x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The increment of the cutoff along a bond, "with slope `O(1/R)`" in §69.4 [ss:limit:4]. -/
private theorem project_ramp_slope {p x y : Site l} {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (h : hopping l x y ≠ 0) :
    |project_ramp p r₁ r₂ x - project_ramp p r₁ r₂ y| ≤ 1 / ((r₂ : ℝ) - r₁) := by
  have h1 : (0 : ℝ) < r₂ - r₁ := by
    have : (r₁ : ℝ) < r₂ := by exact_mod_cast hr
    linarith
  have d1 := project_hop h
  have d2 := project_dist_tri x y p
  have d3 := project_dist_tri y x p
  rw [project_dist_symm x y] at d2
  have a1 : (torusDist x p : ℝ) ≤ torusDist y p + 1 := by
    exact_mod_cast (by omega : torusDist x p ≤ torusDist y p + 1)
  have a2 : (torusDist y p : ℝ) ≤ torusDist x p + 1 := by
    exact_mod_cast (by omega : torusDist y p ≤ torusDist x p + 1)
  have lip : LipschitzWith 1 fun t : ℝ => max 0 (min 1 t) :=
    (LipschitzWith.id.const_min 1).const_max 0
  have := lip.dist_le_mul (((r₂ : ℝ) - torusDist x p) / (r₂ - r₁))
    (((r₂ : ℝ) - torusDist y p) / (r₂ - r₁))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos h1] at this
  refine this.trans (div_le_div_of_nonneg_right ?_ h1.le)
  rw [abs_le]; constructor <;> linarith

/-- The cutoff varies only at the sites between the radii. -/
private theorem project_ramp_edge {p x y : Site l} {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    (h : hopping l x y ≠ 0)
    (hne : project_ramp p r₁ r₂ x ≠ project_ramp p r₁ r₂ y) :
    r₁ ≤ torusDist x p ∧ torusDist x p ≤ r₂ := by
  have d1 := project_hop h
  have d2 := project_dist_tri x y p
  have d3 := project_dist_tri y x p
  rw [project_dist_symm x y] at d2
  constructor
  · by_contra hc
    exact hne (by rw [project_ramp_one hr (by omega), project_ramp_one hr (by omega)])
  · by_contra hc
    exact hne (by rw [project_ramp_zero hr (by omega), project_ramp_zero hr (by omega)])

/-- The matrix `K - a` as the matrix of the cutoff estimate with another energy. -/
private theorem project_shift (sg h a : ℝ) (hh : 0 < h) (V : Site l → ℝ) :
    torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0 - h ^ 2 * a) V =
      scaledK sg h 0 V - (a : ℂ) • 1 := by
  have e : (invDisorder h : ℂ) * ((h ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, invDisorder, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  unfold scaledK torusK
  push_cast at e ⊢
  have : (invDisorder h : ℂ) • (((h : ℂ) ^ 2 * a) • (1 : Matrix (Site l) (Site l) ℂ)) =
      (a : ℂ) • 1 := by rw [smul_smul, ← mul_assoc, e, one_mul]
  rw [← this, ← smul_sub]
  congr 1
  rw [sub_smul _ ((h : ℂ) ^ 2 * a)]
  abel

end

/-! ### The matching on a torus -/

/-- The error of the matching in §69.4 [ss:limit:4]: form bound `W`, slope `1 / (h (r₂ - r₁))` of
the cutoff, side `s` of the patches, window `δ`, and norm `τ` of the vector outside the small
ball. -/
def matchErr (h s W δ τ : ℝ) (r₁ r₂ : ℕ) : ℝ := (W / (h * (r₂ - r₁) * s * δ) + 1) * τ

/-- **The matching of states, deterministic.** A vector `φ` on the torus of norm at most one that
has norm at most `τ` outside the ball of radius `r₀` and solves `K φ = a φ` inside the ball of
radius `r₃` is close to an eigenvector of `K` whose eigenvalue is within `δ` of `a`. The cutoff
varies between `r₁` and `r₂`; the form of `K` is bounded below by `-W` on the patches that meet its
gradient, and `K` has at most one eigenvalue in the window. From (68.4) [disp:lower:3] as in
§69.4 [ss:limit:4]. The field `V` may contain a deterministic diagonal. -/
theorem torus_match : ∃ C : ℝ, 0 < C ∧ ∀ sg h s W a δ τ : ℝ, IsEdgeSign sg → 0 < h → 20 * h ≤ s →
    s ≤ 1 → 1 ≤ W → a ≤ W → 0 < δ → δ ≤ 1 → ∀ r₀ r₁ r₂ r₃ : ℕ, r₀ + ⌈s / h⌉₊ < r₁ → r₁ < r₂ →
    r₂ + ⌈s / h⌉₊ < r₃ → ∀ (l : ℕ) [NeZero l], 4 * ⌈s / h⌉₊ + 2 ≤ l →
    ∀ (p : Site l) (V : Site l → ℝ) (φ : Site l → ℂ), vecOn φ Finset.univ ≤ 1 →
    1 - τ ≤ vecOn φ (tball p r₁) → vecOn φ (tball p r₀)ᶜ ≤ τ →
    (∀ x, torusDist x p < r₃ → (scaledK sg h 0 V *ᵥ φ) x = (a : ℂ) * φ x) →
    (∀ x, r₁ ≤ torusDist x p → torusDist x p ≤ r₂ →
      FormGE (scaledK sg h 0 V) W (tball x ⌈s / h⌉₊)) →
    ∀ hK : (scaledK sg h 0 V).IsHermitian,
    (∀ i j, |hK.eigenvalues i - a| ≤ δ → |hK.eigenvalues j - a| ≤ δ → i = j) →
    C * matchErr h s W δ τ r₁ r₂ ≤ 1 →
      ∃ (i : Site l) (g : Site l → ℂ), |hK.eigenvalues i - a| ≤ δ ∧ ∑ x, ‖g x‖ ^ 2 = 1 ∧
        scaledK sg h 0 V *ᵥ g = (hK.eigenvalues i : ℂ) • g ∧
        vecOn (φ - g) Finset.univ ≤ C * matchErr h s W δ τ r₁ r₂ := by
  obtain ⟨C, hC, HC⟩ := cutoff_comm_le
  refine ⟨8 * C + 8, by positivity, ?_⟩
  intro sg h s W a δ τ hsg hh hs hs1 hW haW hδ hδ1 r₀ r₁ r₂ r₃ hr1 hr2 hr3 l _ hl p V φ n1 n2 n3 heq
    hF hK hu hsm
  have hs0 : 0 < s := by linarith
  have hτ : 0 ≤ τ := (Real.sqrt_nonneg _).trans n3
  set ρ := ⌈s / h⌉₊ with hρ
  have hrr : (0 : ℝ) < (r₂ : ℝ) - r₁ := by
    have : (r₁ : ℝ) < r₂ := by exact_mod_cast hr2
    linarith
  set X := W / (h * (r₂ - r₁) * s * δ) with hX
  have hX0 : 0 ≤ X := by positivity
  have herr : matchErr h s W δ τ r₁ r₂ = (X + 1) * τ := by rw [matchErr, hX]
  rw [herr] at hsm ⊢
  set b := 1 / (h * ((r₂ : ℝ) - r₁)) with hb
  have hbh : b * h = 1 / ((r₂ : ℝ) - r₁) := by rw [hb]; field_simp
  set K := scaledK sg h 0 V with hKd
  set K' := torusK sg h (invDisorder h) (shiftedEdge h - h ^ 2 * 0 - h ^ 2 * a) V with hK'
  have eK : K' = K - (a : ℂ) • 1 := project_shift sg h a hh V
  have eKv : ∀ y : Site l → ℂ, K' *ᵥ y = K *ᵥ y - (a : ℂ) • y := fun y => by
    rw [eK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  set χ := project_ramp p r₁ r₂ with hχ
  classical
  set P : Finset (Site l) := Finset.univ.filter fun x => ∃ z, r₁ ≤ torusDist z p ∧
    torusDist z p ≤ r₂ ∧ x ∈ tball z ρ with hP
  have hPd : ∀ x ∈ P, r₀ < torusDist x p ∧ torusDist x p < r₃ := by
    intro x hx
    obtain ⟨z, z1, z2, z3⟩ := (Finset.mem_filter.1 hx).2
    have z4 : torusDist x z ≤ ρ := by simpa [tball] using z3
    have t1 := project_dist_tri x z p
    have t2 := project_dist_tri z x p
    rw [project_dist_symm z x] at t2
    omega
  have hF' : ∀ x, r₁ ≤ torusDist x p → torusDist x p ≤ r₂ → FormGE K' (2 * W) (tball x ρ) := by
    intro x x1 x2 w hw
    have := hF x x1 x2 w hw
    rw [eKv]
    have e : (∑ x, star (w x) * (K *ᵥ w - (a : ℂ) • w) x).re =
        (∑ x, star (w x) * (K *ᵥ w) x).re - a * ∑ x, ‖w x‖ ^ 2 := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re, Pi.smul_apply,
        smul_eq_mul]
      congr 1
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : star (w x) * ((a : ℂ) * w x) = ((a * ‖w x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [e]
    have h0 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := by positivity
    nlinarith
  have comm := HC sg h s b (2 * W) (shiftedEdge h - h ^ 2 * 0 - h ^ 2 * a) hsg hh hs hs1
    (by positivity) (by linarith) l hl V χ P
    (fun x y hxy => by rw [hbh]; exact project_ramp_slope hr2 hxy)
    (fun x y hxy hne => by
      obtain ⟨x1, x2⟩ := project_ramp_edge hr2 hxy hne
      exact ⟨fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, x1, x2, hz⟩, hF' x x1 x2⟩)
  set f : Site l → ℂ := fun x => (χ x : ℂ) * φ x with hf
  have forcing : K *ᵥ f - (a : ℂ) • f = cutComm K' χ *ᵥ φ := by
    rw [← eKv, hf, mulVec_cut K' χ φ]
    funext x
    have : (χ x : ℂ) * (K' *ᵥ φ) x = 0 := by
      by_cases hx : torusDist x p < r₃
      · have := heq x hx
        rw [eKv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this, sub_self, mul_zero]
      · rw [hχ, project_ramp_zero hr2 (by omega)]; simp
    simp [this]
  have vz : vecOn (K' *ᵥ φ) P = 0 := by
    unfold vecOn
    rw [Real.sqrt_eq_zero (by positivity)]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := heq x (hPd x hx).2
    rw [eKv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this, sub_self]; simp
  have vφ : vecOn φ P ≤ τ := by
    refine (project_mono φ fun x hx => ?_).trans n3
    have := (hPd x hx).1
    simp [tball, this]
  set ε := C * (b / s) * (2 * W) * τ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεX : ε / δ = 2 * C * (X * τ) := by rw [hε, hX, hb]; field_simp
  have hf1 : ∀ x, ‖f x‖ ≤ ‖φ x‖ := fun x => by
    have := project_ramp_mem p x r₁ r₂
    rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this.1]
    exact mul_le_of_le_one_left (norm_nonneg _) this.2
  have hball : ∀ x ∈ tball p r₁, f x = φ x := fun x hx => by
    have : torusDist x p ≤ r₁ := by simpa [tball] using hx
    simp only [hf, hχ, project_ramp_one hr2 this]; simp
  have hbn : vecOn f (tball p r₁) = vecOn φ (tball p r₁) := by
    rw [vecOn, vecOn, Finset.sum_congr rfl fun x hx => by rw [hball x hx]]
  have hXτ : 0 ≤ X * τ := by positivity
  obtain ⟨i, g, g1, g2, g3, g4⟩ := eigen_match hK (a := a) (δ := δ) (ε := ε) (τ := τ) hδ hδ1 hε0
    (φ := f)
    (le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => by gcongr; exact hf1 x)) n1)
    (n2.trans (hbn.symm.trans_le (project_mono f (Finset.subset_univ _))))
    (fun y => by
      rw [forcing]
      refine (comm φ y).trans ?_
      rw [vz, add_zero, eKv]
      have m1 := project_mono y (Finset.subset_univ P)
      have m2 := project_mono (K *ᵥ y - (a : ℂ) • y) (Finset.subset_univ P)
      have m0 : 0 ≤ vecOn y P := Real.sqrt_nonneg _
      have m0' : 0 ≤ vecOn (K *ᵥ y - (a : ℂ) • y) P := Real.sqrt_nonneg _
      have m3 : 0 ≤ C * (b / s) * (2 * W) := by positivity
      have m4 : 0 ≤ vecOn y Finset.univ + vecOn (K *ᵥ y - (a : ℂ) • y) Finset.univ :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc C * (b / s) * (2 * W) * (vecOn y P + vecOn (K *ᵥ y - (a : ℂ) • y) P) * vecOn φ P
          ≤ C * (b / s) * (2 * W) * (vecOn y Finset.univ +
              vecOn (K *ᵥ y - (a : ℂ) • y) Finset.univ) * τ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add m1 m2) m3) vφ (Real.sqrt_nonneg _)
              (mul_nonneg m3 m4)
        _ = _ := by rw [hε]; ring)
    (by rw [mul_div_assoc, hεX]; nlinarith) hu
  refine ⟨i, g, g1, g2, g3, ?_⟩
  have hout : vecOn (φ - f) Finset.univ ≤ τ := by
    refine le_trans ?_ n3
    refine Real.sqrt_le_sqrt ?_
    rw [← Finset.sum_subset (Finset.subset_univ (tball p r₀)ᶜ)]
    · refine Finset.sum_le_sum fun x _ => ?_
      have := project_ramp_mem p x r₁ r₂
      have e : (φ - f) x = ((1 - χ x : ℝ) : ℂ) * φ x := by simp [hf]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) 2
    · intro x _ hx
      have hx' : torusDist x p ≤ r₀ := by simpa [tball] using hx
      have : f x = φ x := hball x (by simp [tball]; omega)
      simp [this]
  have key := project_tri φ f g
  have g4' : vecOn (f - g) Finset.univ ≤ τ + 4 * (2 * C * (X * τ)) := by
    rw [← hεX, ← mul_div_assoc]; exact g4
  nlinarith

end AndersonEdge
