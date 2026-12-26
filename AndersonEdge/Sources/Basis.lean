module

public import AndersonEdge.Sources.Metric

/-!
# From a norm of the coefficients to the Euclidean norm

Proposition 18 [pr:sources] allows every norm `n` with `‖Dξ‖₁ ≤ n(ξ)`. A measurable change of basis
turns the size `‖Dξ‖₁` into the Euclidean norm at the cost of a factor `2n` in the norm of the map.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### An Auerbach basis -/

/-- A finite dimensional complex normed space has a basis of vectors of norm at most one in which
every coordinate of a vector is at most its norm: the basis maximizes the determinant. -/
private theorem basis_auerbach (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E, (∀ i, ‖b i‖ ≤ 1) ∧
      ∀ (v : E) (i : Fin (Module.finrank ℂ E)), ‖b.repr v i‖ ≤ ‖v‖ := by
  obtain ⟨β, -⟩ : ∃ _ : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E, True :=
    ⟨Module.finBasis ℂ E, trivial⟩
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hcont : Continuous fun c : Fin (Module.finrank ℂ E) → E => ‖β.det c‖ := by
    simp only [Module.Basis.det_apply]
    refine (Continuous.matrix_det (continuous_matrix fun i j => ?_)).norm
    simp only [Module.Basis.toMatrix_apply]
    exact ((β.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)
  obtain ⟨c, hc, hmax⟩ := (isCompact_univ_pi fun _ : Fin (Module.finrank ℂ E) =>
    isCompact_closedBall (0 : E) 1).exists_isMaxOn ⟨0, by simp⟩ hcont.continuousOn
  have h0 : β.det c ≠ 0 := by
    have hw : ∀ i, ((‖β i‖ : ℂ))⁻¹ ≠ 0 := fun i =>
      inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (β.ne_zero i)))
    obtain ⟨β', hβ'⟩ : ∃ β' : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
        ∀ i, β' i = ((‖β i‖ : ℂ))⁻¹ • β i :=
      ⟨β.unitsSMul fun i => Units.mk0 _ (hw i), fun i => by
        rw [Module.Basis.unitsSMul_apply, Units.smul_mk0]⟩
    have h1 : (⇑β') ∈ Set.univ.pi fun _ => Metric.closedBall (0 : E) 1 := fun i _ => by
      rw [mem_closedBall_zero_iff, hβ', norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (β.ne_zero i))]
    intro h
    have h2 := isMaxOn_iff.1 hmax _ h1
    rw [h, norm_zero] at h2
    exact (β.isUnit_det β').ne_zero (norm_le_zero_iff.1 h2)
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det β).2 (isUnit_iff_ne_zero.2 h0)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E, ⇑b = c :=
    ⟨Module.Basis.mk hli hsp.ge, Module.Basis.coe_mk _ _⟩
  -- replacing a basis vector by `v` multiplies the determinant by the coordinate of `v`
  have hex : ∀ (v : E) (i), β.det (Function.update c i v) = b.repr v i * β.det c := by
    intro v i
    conv_lhs => rw [← b.sum_repr v]
    rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [AlternatingMap.map_update_smul, hb, Function.update_eq_self, smul_eq_mul]
    · rw [AlternatingMap.map_update_smul, hb, AlternatingMap.map_update_self _ _ hj.symm,
        smul_zero]
  have hunit : ∀ v : E, ‖v‖ ≤ 1 → ∀ i, ‖b.repr v i‖ ≤ 1 := by
    intro v hv i
    have h1 : Function.update c i v ∈ Set.univ.pi fun _ => Metric.closedBall (0 : E) 1 :=
      fun k _ => by
        rcases eq_or_ne k i with rfl | h
        · rw [Function.update_self]
          exact mem_closedBall_zero_iff.2 hv
        · rw [Function.update_of_ne h]
          exact hc k trivial
    have h2 := isMaxOn_iff.1 hmax _ h1
    rw [hex, norm_mul] at h2
    exact (mul_le_iff_le_one_left (norm_pos_iff.2 h0)).1 h2
  refine ⟨b, fun i => by rw [hb]; exact mem_closedBall_zero_iff.1 (hc i trivial), fun v i => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' := norm_pos_iff.2 hv
  have h := hunit (((‖v‖ : ℂ))⁻¹ • v) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ hv'.ne']) i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, inv_mul_le_iff₀ hv', mul_one] at h
  exact h

/-! ### Coefficients with bounds to spare, and their stability -/

/-- Coefficients for a linear map `L` of `n ≥ 1` complex variables with the bounds `3n/2` and `3/4`,
and a linear right inverse on the range: an Auerbach basis of the range, scaled by `√(2n)`. -/
private theorem basis_exact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (hn : 0 < n) (L : (Fin n → ℂ) →ₗ[ℂ] X) :
    ∃ (C : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (R : LinearMap.range L →ₗ[ℂ] (Fin n → ℂ)),
      (∀ f, ‖L (C f)‖ ≤ 3 / 2 * n * ‖WithLp.toLp 2 f‖) ∧
      ∀ v, L (C (R v)) = v ∧ ‖WithLp.toLp 2 (R v)‖ ≤ 3 / 4 * ‖(v : X)‖ := by
  obtain ⟨b, hb1, hb2⟩ := basis_auerbach (LinearMap.range L)
  have hr : Module.finrank ℂ (LinearMap.range L) ≤ n :=
    (LinearMap.finrank_range_le L).trans_eq (Module.finrank_fin_fun ℂ)
  choose p hp using fun i => LinearMap.mem_range.1 (b i).property
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (2 * n) := ⟨_, rfl⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs2 : s ^ 2 = 2 * n := by rw [hs, Real.sq_sqrt (by positivity)]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  obtain ⟨e, he⟩ : ∃ e : Fin (Module.finrank ℂ (LinearMap.range L)) → Fin n,
      Function.Injective e := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      ∀ f, C f = ∑ i, ((s : ℂ) * f (e i)) • p i := by
    refine ⟨∑ i, ((s : ℂ) • LinearMap.proj (e i)).smulRight (p i), fun f => ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
  obtain ⟨R, hR⟩ : ∃ R : LinearMap.range L →ₗ[ℂ] (Fin n → ℂ),
      ∀ v, R v = Function.extend e (fun i => (s : ℂ)⁻¹ * b.repr v i) 0 := by
    refine ⟨Function.ExtendByZero.linearMap ℂ ℂ e ∘ₗ ((s : ℂ)⁻¹ • b.equivFun.toLinearMap),
      fun v => ?_⟩
    exact congrArg (fun g => Function.extend e g 0) (funext fun i => by simp)
  have hrn : ((Module.finrank ℂ (LinearMap.range L) : ℕ) : ℝ) ≤ n := by exact_mod_cast hr
  refine ⟨C, R, fun f => ?_, fun v => ⟨?_, ?_⟩⟩
  · have h1 : ‖L (C f)‖ ≤ s * ∑ i, ‖f (e i)‖ := by
      rw [hC, map_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, hp, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      exact mul_le_of_le_one_right (by positivity) (hb1 i)
    have h2 : ∑ i, ‖f (e i)‖ ^ 2 ≤ ‖WithLp.toLp 2 f‖ ^ 2 := by
      have h : ∑ i, ‖f (e i)‖ ^ 2 = ∑ j ∈ Finset.univ.map ⟨e, he⟩, ‖f j‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [h, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f (e i)‖)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have h4 : (∑ i, ‖f (e i)‖) ^ 2 ≤ n * ‖WithLp.toLp 2 f‖ ^ 2 :=
      h3.trans (mul_le_mul hrn h2 (by positivity) hn'.le)
    refine h1.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_)
    rw [mul_pow, hs2]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    have h5 : 0 ≤ (n : ℝ) ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2 := by positivity
    nlinarith
  · have h1 : C (R v) = ∑ i, b.repr v i • p i := by
      rw [hC]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hR, he.extend_apply, ← mul_assoc, mul_inv_cancel₀ hsC, one_mul]
    rw [h1, map_sum]
    simp only [map_smul, hp]
    have h2 := congrArg Subtype.val (b.sum_repr v)
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h2
  · have h1 : ∑ j, ‖R v j‖ ^ 2 = ∑ i, ‖(s : ℂ)⁻¹ * b.repr v i‖ ^ 2 := by
      refine (Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun i => ?_).symm
      · rw [hR, Function.extend_apply' _ _ _ hj]
        simp
      · rw [hR, he.extend_apply]
    have h2 : ∀ i, ‖(s : ℂ)⁻¹ * b.repr v i‖ ^ 2 ≤ (s ^ 2)⁻¹ * ‖v‖ ^ 2 := fun i => by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, mul_pow,
        inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb2 v i) 2)
        (by positivity)
    have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [EuclideanSpace.norm_sq_eq, h1, mul_pow, Submodule.norm_coe]
    refine h3.trans ((mul_le_mul_of_nonneg_right hrn (by positivity)).trans ?_)
    rw [hs2, ← mul_assoc, mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hn'.ne', one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The bounds of `basis_exact` give the bounds `2n` and `1` for every map that differs from the
coefficients by at most `1/4` after `L`. -/
private theorem basis_perturb {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (hn : 0 < n) (L : (Fin n → ℂ) →ₗ[ℂ] X) (C C' : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (R : LinearMap.range L →ₗ[ℂ] (Fin n → ℂ))
    (h1 : ∀ f, ‖L (C f)‖ ≤ 3 / 2 * n * ‖WithLp.toLp 2 f‖)
    (h2 : ∀ v, L (C (R v)) = v ∧ ‖WithLp.toLp 2 (R v)‖ ≤ 3 / 4 * ‖(v : X)‖)
    (h3 : ∀ f, ‖L ((C' - C) f)‖ ≤ 1 / 4 * ‖WithLp.toLp 2 f‖) :
    (∀ f, ‖L (C' f)‖ ≤ 2 * n * ‖WithLp.toLp 2 f‖) ∧
      ∀ v : LinearMap.range L, ∃ f, L (C' f) = v ∧ ‖WithLp.toLp 2 f‖ ≤ ‖(v : X)‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : ∀ f, L (C' f) = L (C f) + L ((C' - C) f) := fun f => by
    rw [← map_add, LinearMap.sub_apply, add_sub_cancel]
  refine ⟨fun f => ?_, fun v => ?_⟩
  · rw [hsum]
    refine (norm_add_le _ _).trans ((add_le_add (h1 f) (h3 f)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hn' (norm_nonneg (WithLp.toLp 2 f)),
      norm_nonneg (WithLp.toLp 2 f)]
  obtain ⟨E, hE⟩ : ∃ E : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
      ∀ f, E f = R ⟨L ((C' - C) f), LinearMap.mem_range_self L _⟩ :=
    ⟨R ∘ₗ LinearMap.codRestrict (LinearMap.range L) (L ∘ₗ (C' - C))
      (fun f => LinearMap.mem_range_self L _), fun f => rfl⟩
  have hEb : ∀ f, ‖WithLp.toLp 2 (E f)‖ ≤ 3 / 16 * ‖WithLp.toLp 2 f‖ := fun f => by
    rw [hE]
    refine (h2 _).2.trans ?_
    linarith [h3 f]
  have hinj : Function.Injective (LinearMap.id + E : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    rw [LinearMap.add_apply, LinearMap.id_apply] at hf
    have h4 := hEb f
    rw [eq_neg_of_add_eq_zero_right hf, WithLp.toLp_neg, norm_neg] at h4
    have h5 : ‖WithLp.toLp 2 f‖ = 0 := by
      linarith [norm_nonneg (WithLp.toLp 2 f)]
    exact (WithLp.toLp_eq_zero 2).1 (norm_eq_zero.1 h5)
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 hinj (R v)
  rw [LinearMap.add_apply, LinearMap.id_apply] at hf
  refine ⟨f, ?_, ?_⟩
  · have h4 : L ((C' - C) f) = L (C (E f)) := by
      rw [hE, (h2 _).1]
    rw [hsum, h4, ← map_add, ← map_add, hf]
    exact (h2 v).1
  · have h4 : ‖WithLp.toLp 2 f‖ ≤ ‖WithLp.toLp 2 (R v)‖ + ‖WithLp.toLp 2 (E f)‖ := by
      rw [← hf, WithLp.toLp_add]
      have h := norm_sub_le (WithLp.toLp 2 f + WithLp.toLp 2 (E f)) (WithLp.toLp 2 (E f))
      rwa [add_sub_cancel_right] at h
    linarith [(h2 v).2, hEb f, norm_nonneg (v : X)]

/-! ### The change of basis -/

/-- An approximate Auerbach basis of the range of `W` for the first norm, Borel in `W`: the map
`W T(W)` has norm at most `2n` from the Euclidean to the first norm, and every `Wz` is the image of
coefficients of Euclidean norm at most `‖Wz‖₁`; the columns of `W` may be dependent. -/
theorem firstBasis_exists (n : ℕ) :
    ∃ T : Matrix (Site l) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ, Measurable T ∧
      ∀ W : Matrix (Site l) (Fin n) ℂ,
        (∀ f, ∑ y, ‖((W * T W) *ᵥ f) y‖ ≤ 2 * n * Real.sqrt (∑ i, ‖f i‖ ^ 2)) ∧
        ∀ z, ∃ f, (W * T W) *ᵥ f = W *ᵥ z ∧
          Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ y, ‖(W *ᵥ z) y‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, measurable_const, fun W => ⟨fun f => by simp, fun z => ⟨z, ?_, ?_⟩⟩⟩
    · rw [Subsingleton.elim z 0]
      simp
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
      positivity
  classical
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin n) (Fin n) ℂ → Matrix (Site l) (Fin n) ℂ → Prop,
      P = fun C W => (∀ f : Fin n → ℂ,
          ∑ y, ‖((W * C) *ᵥ f) y‖ ≤ 2 * n * Real.sqrt (∑ i, ‖f i‖ ^ 2)) ∧
        ∀ z : Fin n → ℂ, ∃ f : Fin n → ℂ, (W * C) *ᵥ f = W *ᵥ z ∧
          Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ y, ‖(W *ᵥ z) y‖ := ⟨_, rfl⟩
  have hnorm : ∀ f : Fin n → ℂ, Real.sqrt (∑ i, ‖f i‖ ^ 2) = ‖WithLp.toLp 2 f‖ := fun f => by
    rw [EuclideanSpace.norm_eq]
  have hN1 : Continuous fun x : Site l → ℂ => ∑ y, ‖x y‖ :=
    continuous_finsetSum _ fun y _ => (continuous_apply y).norm
  -- for a fixed `C` the set of good `W` is closed
  have hclosed : ∀ C, IsClosed {W | P C W} := by
    intro C
    have hz : ∀ z : Fin n → ℂ, Continuous fun W : Matrix (Site l) (Fin n) ℂ => W *ᵥ z :=
      fun z => continuous_id.matrix_mulVec continuous_const
    have h1 : IsClosed {W : Matrix (Site l) (Fin n) ℂ | ∀ f : Fin n → ℂ,
        ∑ y, ‖((W * C) *ᵥ f) y‖ ≤ 2 * n * Real.sqrt (∑ i, ‖f i‖ ^ 2)} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun f => isClosed_le (hN1.comp
        ((continuous_id.matrix_mul continuous_const).matrix_mulVec continuous_const))
        continuous_const
    have h2 : ∀ z : Fin n → ℂ, IsClosed {W : Matrix (Site l) (Fin n) ℂ | ∃ f : Fin n → ℂ,
        (W * C) *ᵥ f = W *ᵥ z ∧ Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ y, ‖(W *ᵥ z) y‖} := by
      intro z
      have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      -- the preimage is `‖Wz‖₁` times a point of the unit ball
      have hS : IsClosed {p : Matrix (Site l) (Fin n) ℂ ×
          Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 |
          (p.1 * C) *ᵥ ((((∑ y, ‖(p.1 *ᵥ z) y‖ : ℝ)) : ℂ) • WithLp.ofLp p.2.val) = p.1 *ᵥ z} := by
        refine isClosed_eq ?_ ((hz z).comp continuous_fst)
        refine (continuous_fst.matrix_mul continuous_const).matrix_mulVec ?_
        exact (Complex.continuous_ofReal.comp (hN1.comp ((hz z).comp continuous_fst))).smul
          ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd))
      have he : {W : Matrix (Site l) (Fin n) ℂ | ∃ f : Fin n → ℂ,
          (W * C) *ᵥ f = W *ᵥ z ∧ Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ y, ‖(W *ᵥ z) y‖} =
          Prod.fst '' {p : Matrix (Site l) (Fin n) ℂ ×
            Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 |
            (p.1 * C) *ᵥ ((((∑ y, ‖(p.1 *ᵥ z) y‖ : ℝ)) : ℂ) • WithLp.ofLp p.2.val) =
              p.1 *ᵥ z} := by
        ext W
        obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ y, ‖(W *ᵥ z) y‖ := ⟨_, rfl⟩
        have hρ0 : 0 ≤ ρ := hρ ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
        simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
          exists_eq_right]
        constructor
        · rintro ⟨f, hf, hle⟩
          rw [← hρ, hnorm] at hle
          have h1 : ‖((ρ⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 f‖ ≤ 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.2 hρ0)]
            exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hρ0)).trans inv_mul_le_one
          have h2 : (ρ : ℂ) • WithLp.ofLp (((ρ⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 f) = f := by
            rcases eq_or_ne ρ 0 with h0 | h0
            · have : f = 0 := (WithLp.toLp_eq_zero 2).1 (norm_le_zero_iff.1 (h0 ▸ hle))
              simp [this]
            · rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_smul, ← Complex.ofReal_mul,
                mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
          refine ⟨⟨_, mem_closedBall_zero_iff.2 h1⟩, ?_⟩
          rw [← hρ]
          dsimp only
          rw [h2]
          exact hf
        · rintro ⟨h, hh⟩
          refine ⟨_, hh, ?_⟩
          have h1 : ‖h.val‖ ≤ 1 := mem_closedBall_zero_iff.1 h.property
          rw [← hρ, hnorm, WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hρ0]
          exact mul_le_of_le_one_right hρ0 h1
      rw [he]
      exact isClosedMap_fst_of_compactSpace _ hS
    have h3 : {W | P C W} = {W : Matrix (Site l) (Fin n) ℂ | ∀ f : Fin n → ℂ,
          ∑ y, ‖((W * C) *ᵥ f) y‖ ≤ 2 * n * Real.sqrt (∑ i, ‖f i‖ ^ 2)} ∩
        ⋂ z : Fin n → ℂ, {W : Matrix (Site l) (Fin n) ℂ | ∃ f : Fin n → ℂ,
          (W * C) *ᵥ f = W *ᵥ z ∧ Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ y, ‖(W *ᵥ z) y‖} := by
      ext W
      simp only [hP, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [h3]
    exact h1.inter (isClosed_iInter h2)
  -- every `W` has a good member of a fixed dense sequence
  have hex : ∀ W, ∃ m, P (Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℂ) m)) W := by
    intro W
    obtain ⟨L, hL⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] PiLp 1 (fun _ : Site l => ℂ),
        ∀ x, L x = WithLp.toLp 1 (W *ᵥ x) :=
      ⟨(WithLp.linearEquiv 1 ℂ (Site l → ℂ)).symm.toLinearMap ∘ₗ W.mulVecLin, fun x => by
        simp⟩
    have hLn : ∀ x : Fin n → ℂ, ‖L x‖ = ∑ y, ‖(W *ᵥ x) y‖ := fun x => by
      rw [PiLp.norm_eq_of_L1, hL]
    obtain ⟨C, R, h1, h2⟩ := basis_exact hn L
    obtain ⟨C0, hC0⟩ : ∃ C0 : Matrix (Fin n) (Fin n) ℂ, ∀ f, C0 *ᵥ f = C f :=
      ⟨LinearMap.toMatrix' C, fun f => LinearMap.toMatrix'_mulVec C f⟩
    obtain ⟨g, hg⟩ : ∃ g : (Fin n → Fin n → ℂ) → ℝ,
        g = fun c => ∑ i, ‖L ((Matrix.of c - C0) *ᵥ Pi.single i 1)‖ := ⟨_, rfl⟩
    have hgc : Continuous g := by
      rw [hg]
      refine continuous_finsetSum _ fun i _ => ?_
      refine (L.continuous_of_finiteDimensional.comp ?_).norm
      refine Continuous.matrix_mulVec ?_ continuous_const
      exact (continuous_matrix fun a b => (continuous_apply b).comp (continuous_apply a)).sub
        continuous_const
    have hg0 : g (Matrix.of.symm C0) < 1 / 4 := by
      simp only [hg, Equiv.apply_symm_apply, sub_self, zero_mulVec, map_zero, norm_zero,
        Finset.sum_const_zero]
      norm_num
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (Fin n → Fin n → ℂ)).exists_mem_open
      (isOpen_lt hgc continuous_const) ⟨_, hg0⟩
    refine ⟨m, ?_⟩
    obtain ⟨C', hC'⟩ : ∃ C' : Matrix (Fin n) (Fin n) ℂ,
        C' = Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℂ) m) := ⟨_, rfl⟩
    have h3 : ∀ f, ‖L ((C'.mulVecLin - C) f)‖ ≤ 1 / 4 * ‖WithLp.toLp 2 f‖ := by
      intro f
      have e1 : (C'.mulVecLin - C) f = ∑ i, f i • ((C' - C0) *ᵥ Pi.single i 1) := by
        rw [LinearMap.sub_apply, mulVecLin_apply, ← hC0, ← sub_mulVec]
        conv_lhs => rw [pi_eq_sum_univ' f]
        rw [mulVec_sum]
        simp only [mulVec_smul]
      have h4 : ∀ i, ‖f i‖ ≤ ‖WithLp.toLp 2 f‖ := fun i => PiLp.norm_apply_le (WithLp.toLp 2 f) i
      rw [e1, map_sum]
      refine (norm_sum_le _ _).trans ?_
      have h5 : g (TopologicalSpace.denseSeq (Fin n → Fin n → ℂ) m) =
          ∑ i, ‖L ((C' - C0) *ᵥ Pi.single i 1)‖ := by
        rw [hg, hC']
      have h6 : ∑ i, ‖L (f i • ((C' - C0) *ᵥ Pi.single i 1))‖ ≤
          ‖WithLp.toLp 2 f‖ * ∑ i, ‖L ((C' - C0) *ᵥ Pi.single i 1)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (h4 i) (norm_nonneg _)
      refine h6.trans ?_
      rw [← h5, mul_comm (1 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hm) (norm_nonneg _)
    obtain ⟨h4, h5⟩ := basis_perturb hn L C C'.mulVecLin R h1 h2 h3
    rw [← hC']
    simp only [hP]
    refine ⟨fun f => ?_, fun z => ?_⟩
    · rw [← mulVec_mulVec, hnorm, ← hLn]
      exact h4 f
    · obtain ⟨f, hf, hle⟩ := h5 ⟨L z, LinearMap.mem_range_self L z⟩
      refine ⟨f, ?_, ?_⟩
      · have hf' : L (C' *ᵥ f) = L z := hf
        rw [hL, hL] at hf'
        rw [← mulVec_mulVec]
        exact WithLp.toLp_injective 1 hf'
      · rw [hnorm, ← hLn]
        exact hle
  refine ⟨fun W => Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℂ) (Nat.find (hex W))),
    ?_, fun W => ?_⟩
  · exact Measurable.find (f := fun m (_ : Matrix (Site l) (Fin n) ℂ) =>
      Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℂ) m))
      (p := fun m W => P (Matrix.of (TopologicalSpace.denseSeq (Fin n → Fin n → ℂ) m)) W)
      (fun _ => measurable_const) (fun m => (hclosed _).measurableSet) hex
  · have h := Nat.find_spec (hex W)
    simp only [hP] at h ⊢
    exact h

/-- (16.1) [eq:F58] for a map `D'` with the Euclidean form gives it for a map `D` with every size
`r` of its coefficients, if every `Dz` is the image under `D'` of coefficients of Euclidean norm
at most `r(z)`, Proposition 18 [pr:sources]. -/
theorem OutBounds.of_basis {d : RespData l} {φ : Site l → ℝ} {m : ℕ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j) {κ : ℝ} (hκ : 0 ≤ κ) {n n' : ℕ} {D' : Matrix (Site l) (Fin n') ℂ}
    {D : Matrix (Site l) (Fin n) ℂ} {r : (Fin n → ℂ) → ℝ}
    (hr : ∀ z, ∃ f, D' *ᵥ f = D *ᵥ z ∧ Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ r z)
    (h : OutBounds d φ m C D' (mapForm d κ D')) : OutBounds d φ m C D (normForm d κ D r) := by
  choose f hf1 hf2 using hr
  have hs : ∀ z, Real.sqrt (mapForm d κ D' (f z)) ≤ Real.sqrt (normForm d κ D r z) := by
    intro z
    refine Real.sqrt_le_sqrt ?_
    unfold mapForm normForm
    rw [hf1]
    have h0 : 0 ≤ ∑ i, ‖f z i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ i, ‖f z i‖ ^ 2 ≤ r z ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hf2 z) 2
      rwa [Real.sq_sqrt h0] at h2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hκ)
  intro rev z
  refine ⟨fun j hj => ?_, fun j hj hj' g => ?_⟩
  · rw [← hf1 z]
    exact ((h rev (f z)).1 j hj).trans (mul_le_mul_of_nonneg_left (hs z) (hC j))
  · rw [← hf1 z, ← hf1 g]
    exact ((h rev (f z)).2 j hj hj' (f g)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hs g) (hC j)) (hs z) (Real.sqrt_nonneg _)
        (mul_nonneg (hC j) (Real.sqrt_nonneg _)))

omit [NeZero l] in
/-- `(W, e_x)z` is `Wz'` plus the last coefficient at `x`. -/
private theorem basis_join {n : ℕ} (W : Matrix (Site l) (Fin n) ℂ) (x : Site l)
    (g : Fin (n + 1) → ℂ) :
    joinCol W x *ᵥ g = W *ᵥ (fun i => g i.castSucc) + Pi.single x (g (Fin.last n)) := by
  funext y
  simp only [joinCol, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Pi.add_apply, Pi.single_apply, ite_mul, one_mul, zero_mul]

/-- The map `(z, a) ↦ WT z + ae_x` with the Euclidean form controls `(z, a) ↦ Wz + ae_x` with the
size `‖Wz‖₁ + |a|` of (24.6) [eq:G62]. -/
theorem OutBounds.first_join {d : RespData l} {φ : Site l → ℝ} {m : ℕ} {C : ℕ → ℝ}
    (hC : ∀ j, 0 ≤ C j) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {W : Matrix (Site l) (Fin n) ℂ}
    {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ z, ∃ f, (W * T) *ᵥ f = W *ᵥ z ∧
      Real.sqrt (∑ i, ‖f i‖ ^ 2) ≤ ∑ y, ‖(W *ᵥ z) y‖) {x : Site l}
    (h : OutBounds d φ m C (joinCol (W * T) x) (mapForm d κ (joinCol (W * T) x))) :
    OutBounds d φ m C (joinCol W x) (normForm d κ (joinCol W x)
      fun f => (∑ y, ‖(W *ᵥ fun i => f i.castSucc) y‖) + ‖f (Fin.last n)‖) := by
  refine OutBounds.of_basis hC hκ (fun z => ?_) h
  obtain ⟨f, hf, hle⟩ := hT fun i => z i.castSucc
  refine ⟨Fin.snoc f (z (Fin.last n)), ?_, ?_⟩
  · rw [basis_join, basis_join]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hf]
  · have h0 : 0 ≤ ∑ i, ‖f i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : Real.sqrt (∑ i, ‖(Fin.snoc f (z (Fin.last n)) : Fin (n + 1) → ℂ) i‖ ^ 2) ≤
        Real.sqrt (∑ i, ‖f i‖ ^ 2) + ‖z (Fin.last n)‖ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt h0]
      have h2 : 0 ≤ 2 * Real.sqrt (∑ i, ‖f i‖ ^ 2) * ‖z (Fin.last n)‖ := by positivity
      linarith
    exact h1.trans (add_le_add hle le_rfl)

end AndersonEdge
