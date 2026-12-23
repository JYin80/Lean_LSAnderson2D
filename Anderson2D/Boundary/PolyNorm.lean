module

public import Anderson2D.Boundary.Elementary
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial sup–average bounds, §38.1.2

Vector polynomials of bounded degree in several real variables, the bound of the supremum of
`‖U‖²` on a box by its average, and the one-variable bound for `‖U‖²/|s - e|²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A vector polynomial of degree at most `D` in each of `n` real variables. -/
def polyVec {n D : ℕ} (cf : (Fin n → Fin (D + 1)) → ι → ℂ) (s : Fin n → ℝ) : ι → ℂ :=
  ∑ α, ((∏ i, s i ^ (α i : ℕ) : ℝ) : ℂ) • cf α

end Generic

/-- The scalar polynomial of degree at most `D` in each of `n` real variables with coefficients `c`:
the one-component case of `polyVec`. -/
def polyNorm_eval {n D : ℕ} (c : (Fin n → Fin (D + 1)) → ℂ) (s : Fin n → ℝ) : ℂ :=
  ∑ α, ((∏ i, s i ^ (α i : ℕ) : ℝ) : ℂ) * c α

/-- The scalar polynomial depends continuously on its coefficients and on the point. -/
private theorem polyNorm_continuous_scalar (n D : ℕ) :
    Continuous (fun p : ((Fin n → Fin (D + 1)) → ℂ) × (Fin n → ℝ) => polyNorm_eval p.1 p.2) := by
  unfold polyNorm_eval
  fun_prop

/-- A scalar polynomial that vanishes on the unit box has all coefficients zero. -/
private theorem polyNorm_coeff_eq_zero {n D : ℕ} (c : (Fin n → Fin (D + 1)) → ℂ)
    (h : ∀ t ∈ Set.Icc (0 : Fin n → ℝ) 1, polyNorm_eval c t = 0) : c = 0 := by
  classical
  let e : (Fin n → Fin (D + 1)) → (Fin n →₀ ℕ) := fun α => Finsupp.equivFunOnFinite.symm
    (fun i => (α i : ℕ))
  have he : Function.Injective e := by
    intro α β hαβ
    funext i
    have := congrArg (fun f : Fin n →₀ ℕ => f i) hαβ
    simpa [e, Fin.ext_iff] using this
  let q : MvPolynomial (Fin n) ℂ := ∑ α, MvPolynomial.monomial (e α) (c α)
  have hq : ∀ x : Fin n → ℂ, MvPolynomial.eval x q = ∑ α, c α * ∏ i, x i ^ (α i : ℕ) := by
    intro x
    simp only [q, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [e]
  have hq0 : q = 0 := by
    refine MvPolynomial.funext_set (fun _ => Complex.ofReal '' Set.Icc (0 : ℝ) 1) (fun _ => ?_) ?_
    · exact (Set.Icc_infinite (by norm_num)).image Complex.ofReal_injective.injOn
    · intro x hx
      have hx' : ∀ i, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ (r : ℂ) = x i := fun i => hx i trivial
      choose r hr hrx using hx'
      have hxr : x = fun i => ((r i : ℝ) : ℂ) := funext fun i => (hrx i).symm
      have := h r ⟨fun i => (hr i).1, fun i => (hr i).2⟩
      rw [hq, hxr, map_zero]
      simpa [polyNorm_eval, mul_comm] using this
  funext α
  have := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff (e α)) hq0
  simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
  rw [Finset.sum_eq_single α] at this
  · simpa using this
  · intro β _ hβ
    simp [he.eq_iff, hβ]
  · simp

/-- The scalar polynomial is linear in its coefficients. -/
private theorem polyNorm_scalar_smul {n D : ℕ} (a : ℂ) (c : (Fin n → Fin (D + 1)) → ℂ)
    (s : Fin n → ℝ) : polyNorm_eval (a • c) s = a * polyNorm_eval c s := by
  unfold polyNorm_eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- On the unit box the scalar polynomial is bounded by the number of coefficients times the
largest coefficient. -/
private theorem polyNorm_scalar_bound {n D : ℕ} (c : (Fin n → Fin (D + 1)) → ℂ)
    (t : Fin n → ℝ) (ht : t ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    ‖polyNorm_eval c t‖ ≤ Fintype.card (Fin n → Fin (D + 1)) * ‖c‖ := by
  unfold polyNorm_eval
  refine (norm_sum_le _ _).trans ?_
  have : ∀ α ∈ (Finset.univ : Finset (Fin n → Fin (D + 1))),
      ‖((∏ i, t i ^ (α i : ℕ) : ℝ) : ℂ) * c α‖ ≤ ‖c‖ := by
    intro α _
    rw [norm_mul, Complex.norm_real]
    have h1 : ‖∏ i, t i ^ (α i : ℕ)‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
      exact pow_le_one₀ (ht.1 i) (ht.2 i)
    calc ‖∏ i, t i ^ (α i : ℕ)‖ * ‖c α‖ ≤ 1 * ‖c‖ :=
          mul_le_mul h1 (norm_le_pi_norm c α) (norm_nonneg _) zero_le_one
      _ = ‖c‖ := one_mul _
  calc ∑ α, ‖((∏ i, t i ^ (α i : ℕ) : ℝ) : ℂ) * c α‖ ≤ ∑ _α : Fin n → Fin (D + 1), ‖c‖ :=
        Finset.sum_le_sum this
    _ = Fintype.card (Fin n → Fin (D + 1)) * ‖c‖ := by simp

/-- Quadratic lower bound of the average of `|P|²` on the unit box by the coefficient norm. -/
private theorem polyNorm_unit_lower (n D : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : (Fin n → Fin (D + 1)) → ℂ,
      m * ‖c‖ ^ 2 ≤ ∫ t in Set.Icc (0 : Fin n → ℝ) 1, ‖polyNorm_eval c t‖ ^ 2 := by
  set K : Set (Fin n → ℝ) := Set.Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc
  let F : ((Fin n → Fin (D + 1)) → ℂ) → ℝ := fun c => ∫ t in K, ‖polyNorm_eval c t‖ ^ 2
  have hcont : ∀ c : (Fin n → Fin (D + 1)) → ℂ, Continuous (fun t => ‖polyNorm_eval c t‖ ^ 2) := by
    intro c
    have h := (polyNorm_continuous_scalar n D).comp
      (continuous_const.prodMk continuous_id : Continuous fun t : Fin n → ℝ => (c, t))
    exact (continuous_norm.comp h).pow 2
  have hKm : MeasurableSet K := measurableSet_Icc
  have hF_cont : Continuous F := by
    refine continuous_parametric_integral_of_continuous
      (μ := volume) (f := fun c t => ‖polyNorm_eval c t‖ ^ 2) ?_ hKc
    exact (continuous_norm.comp (polyNorm_continuous_scalar n D)).pow 2
  have hF_nonneg : ∀ c, 0 ≤ F c := fun c =>
    setIntegral_nonneg hKm fun t _ => sq_nonneg _
  have hF_smul : ∀ (a : ℂ) c, F (a • c) = ‖a‖ ^ 2 * F c := by
    intro a c
    simp only [F, polyNorm_scalar_smul, norm_mul, mul_pow]
    rw [integral_const_mul]
  have hint : closure (interior K) = K := by
    have h1 : K = Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
      (Set.pi_univ_Icc (0 : Fin n → ℝ) 1).symm
    rw [h1, interior_pi_set Set.finite_univ, closure_pi_set]
    simp [interior_Icc, closure_Ioo]
  have hF_pos : ∀ c, c ≠ 0 → 0 < F c := by
    intro c hc
    refine lt_of_le_of_ne (hF_nonneg c) fun h0 => hc ?_
    have hint' : Integrable (fun t => ‖polyNorm_eval c t‖ ^ 2) (volume.restrict K) :=
      (hcont c).integrableOn_Icc
    have hae := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hint').1 h0.symm
    have hon := Measure.eqOn_of_ae_eq hae (hcont c).continuousOn continuousOn_const hint.ge
    refine polyNorm_coeff_eq_zero c fun t ht => ?_
    have := hon ht
    simpa using this
  have hne : (Metric.sphere (0 : (Fin n → Fin (D + 1)) → ℂ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨c₀, hc₀, hmin⟩ := (isCompact_sphere (0 : (Fin n → Fin (D + 1)) → ℂ) 1).exists_isMinOn
    hne hF_cont.continuousOn
  have hc₀1 : ‖c₀‖ = 1 := by simpa using hc₀
  have hc₀ne : c₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc₀1
    exact zero_ne_one hc₀1
  refine ⟨F c₀, hF_pos c₀ hc₀ne, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    simpa using hF_nonneg 0
  · have hr : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hu : ((‖c‖⁻¹ : ℝ) : ℂ) • c ∈ Metric.sphere (0 : (Fin n → Fin (D + 1)) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    have h1 : F c₀ ≤ F (((‖c‖⁻¹ : ℝ) : ℂ) • c) := hmin hu
    rw [hF_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)] at h1
    have h2 : F c₀ * ‖c‖ ^ 2 ≤ (‖c‖⁻¹) ^ 2 * F c * ‖c‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    calc F c₀ * ‖c‖ ^ 2 ≤ (‖c‖⁻¹) ^ 2 * F c * ‖c‖ ^ 2 := h2
      _ = F c := by field_simp

/-- On the unit box the supremum of `|P|²` is bounded by a constant, depending only on `n` and
`D`, times its average. -/
private theorem polyNorm_unit_sup (n D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : (Fin n → Fin (D + 1)) → ℂ) (t : Fin n → ℝ),
      t ∈ Set.Icc (0 : Fin n → ℝ) 1 →
      ‖polyNorm_eval c t‖ ^ 2 ≤
        C * ∫ t' in Set.Icc (0 : Fin n → ℝ) 1, ‖polyNorm_eval c t'‖ ^ 2 := by
  obtain ⟨m, hm, hlow⟩ := polyNorm_unit_lower n D
  have hN : (0 : ℝ) < Fintype.card (Fin n → Fin (D + 1)) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card (Fin n → Fin (D + 1)) : ℝ) ^ 2 / m, by positivity, fun c t ht => ?_⟩
  have h1 := polyNorm_scalar_bound c t ht
  have h2 : ‖polyNorm_eval c t‖ ^ 2 ≤ ((Fintype.card (Fin n → Fin (D + 1)) : ℝ) * ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖polyNorm_eval c t‖ ^ 2 ≤ ((Fintype.card (Fin n → Fin (D + 1)) : ℝ) * ‖c‖) ^ 2 := h2
    _ = (Fintype.card (Fin n → Fin (D + 1)) : ℝ) ^ 2 / m * (m * ‖c‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow c) (by positivity)

/-- A power `k ≤ D` of an affine function of one variable is a polynomial of degree at most `D`. -/
private theorem polyNorm_affine_pow (D : ℕ) (a b : ℝ) (k : ℕ) (hk : k ≤ D) :
    ∃ e : Fin (D + 1) → ℝ, ∀ x : ℝ, (a + b * x) ^ k = ∑ j, e j * x ^ (j : ℕ) := by
  let p : Polynomial ℝ := (Polynomial.C b * Polynomial.X + Polynomial.C a) ^ k
  have hdeg : p.natDegree < D + 1 := by
    have h1 : p.natDegree ≤ k * 1 :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k Polynomial.natDegree_linear_le)
    omega
  refine ⟨fun j => p.coeff j, fun x => ?_⟩
  have h := Polynomial.eval_eq_sum_range' hdeg x
  simp only [p, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j * x ^ j) (D + 1), ← h]
  ring

/-- A monomial of degree at most `D` in each variable, composed with a coordinatewise affine map,
is a polynomial of degree at most `D` in each variable. -/
private theorem polyNorm_affine_monomial {n D : ℕ} (a b : Fin n → ℝ) (α : Fin n → Fin (D + 1)) :
    ∃ M : (Fin n → Fin (D + 1)) → ℝ, ∀ t : Fin n → ℝ,
      ∏ i, (a i + b i * t i) ^ (α i : ℕ) = ∑ β, M β * ∏ i, t i ^ (β i : ℕ) := by
  choose e he using fun i =>
    polyNorm_affine_pow D (a i) (b i) (α i : ℕ) (Nat.lt_succ_iff.1 (α i).isLt)
  refine ⟨fun β => ∏ i, e i (β i), fun t => ?_⟩
  calc ∏ i, (a i + b i * t i) ^ (α i : ℕ) = ∏ i, ∑ j, e i j * t i ^ (j : ℕ) :=
        Finset.prod_congr rfl fun i _ => he i (t i)
    _ = ∑ β : Fin n → Fin (D + 1), ∏ i, e i (β i) * t i ^ (β i : ℕ) := by
        rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin (D + 1))))
          (fun i j => e i j * t i ^ (j : ℕ)), Fintype.piFinset_univ]
    _ = ∑ β : Fin n → Fin (D + 1), (∏ i, e i (β i)) * ∏ i, t i ^ (β i : ℕ) := by
        simp only [Finset.prod_mul_distrib]

/-- The scalar polynomial composed with a coordinatewise affine map is again a scalar polynomial
of the same degree bound. -/
private theorem polyNorm_scalar_affine {n D : ℕ} (c : (Fin n → Fin (D + 1)) → ℂ)
    (a b : Fin n → ℝ) :
    ∃ c' : (Fin n → Fin (D + 1)) → ℂ, ∀ t : Fin n → ℝ,
      polyNorm_eval c (fun i => a i + b i * t i) = polyNorm_eval c' t := by
  choose M hM using fun α : Fin n → Fin (D + 1) => polyNorm_affine_monomial a b α
  refine ⟨fun β => ∑ α, c α * (M α β : ℂ), fun t => ?_⟩
  unfold polyNorm_eval
  calc ∑ α, ((∏ i, (a i + b i * t i) ^ (α i : ℕ) : ℝ) : ℂ) * c α
      = ∑ α, ∑ β, ((∏ i, t i ^ (β i : ℕ) : ℝ) : ℂ) * (c α * (M α β : ℂ)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hM α t]
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ β, ∑ α, ((∏ i, t i ^ (β i : ℕ) : ℝ) : ℂ) * (c α * (M α β : ℂ)) := Finset.sum_comm
    _ = ∑ β, ((∏ i, t i ^ (β i : ℕ) : ℝ) : ℂ) * ∑ α, c α * (M α β : ℂ) := by
        simp only [Finset.mul_sum]

/-- Change of variables from the unit box to the box `[lo, hi]` by the coordinatewise map
`t ↦ lo + (hi - lo) t`. -/
private theorem polyNorm_integral_affine {n : ℕ} (lo hi : Fin n → ℝ) (h : ∀ i, lo i < hi i)
    (g : (Fin n → ℝ) → ℝ) :
    ∫ s in Set.Icc lo hi, g s =
      (∏ i, (hi i - lo i)) *
        ∫ t in Set.Icc (0 : Fin n → ℝ) 1, g (fun i => lo i + (hi i - lo i) * t i) := by
  classical
  set w : Fin n → ℝ := fun i => hi i - lo i with hw
  have hwpos : ∀ i, 0 < w i := fun i => sub_pos.2 (h i)
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal w))
  have hL : ∀ (t : Fin n → ℝ) (i : Fin n), L t i = w i * t i := by
    intro t i
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdet : L.det = ∏ i, w i := by
    change LinearMap.det _ = _
    simp [L, LinearMap.det_toLin', Matrix.det_diagonal]
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun t => lo + L t
  have hφ : ∀ (t : Fin n → ℝ) (i : Fin n), φ t i = lo i + w i * t i := by
    intro t i
    simp [φ, hL]
  have himg : φ '' Set.Icc (0 : Fin n → ℝ) 1 = Set.Icc lo hi := by
    ext s
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [hφ]
        have := mul_nonneg (hwpos i).le (ht0 i)
        linarith
      · rw [hφ]
        have := mul_le_mul_of_nonneg_left (ht1 i) (hwpos i).le
        have e : w i = hi i - lo i := rfl
        simp only [Pi.one_apply, mul_one] at this
        linarith
    · rintro ⟨hs0, hs1⟩
      refine ⟨fun i => (s i - lo i) / w i, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · exact div_nonneg (sub_nonneg.2 (hs0 i)) (hwpos i).le
      · exact (div_le_one (hwpos i)).2 (by simp only [w]; linarith [hs1 i])
      · funext i
        rw [hφ]
        field_simp [(hwpos i).ne']
        ring
  have hderiv : ∀ t ∈ Set.Icc (0 : Fin n → ℝ) 1, HasFDerivWithinAt φ L (Set.Icc 0 1) t :=
    fun t _ => (L.hasFDerivAt.const_add lo).hasFDerivWithinAt
  have hinj : Set.InjOn φ (Set.Icc (0 : Fin n → ℝ) 1) := by
    intro t _ t' _ htt'
    funext i
    have := congrFun htt' i
    rw [hφ, hφ] at this
    have h2 : w i * t i = w i * t' i := by linarith
    exact mul_left_cancel₀ (hwpos i).ne' h2
  have key := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin n → ℝ))
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : Fin n → ℝ) 1)) hderiv hinj g
  rw [himg] at key
  rw [key, hdet, abs_of_pos (Finset.prod_pos fun i _ => hwpos i)]
  simp only [smul_eq_mul]
  rw [integral_const_mul]
  congr 3
  funext t
  congr 1
  funext i
  rw [hφ]

/-- The supremum of `|P|²` on a box is bounded by a constant, depending only on `n` and `D`,
times the average of `|P|²` over the box, for a scalar polynomial `P`. -/
private theorem polyNorm_scalar_box (n D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : (Fin n → Fin (D + 1)) → ℂ) (lo hi : Fin n → ℝ),
      (∀ i, lo i < hi i) → ∀ s ∈ Set.Icc lo hi,
        ‖polyNorm_eval c s‖ ^ 2 * ∏ i, (hi i - lo i) ≤
          C * ∫ s' in Set.Icc lo hi, ‖polyNorm_eval c s'‖ ^ 2 := by
  obtain ⟨C, hC, hsup⟩ := polyNorm_unit_sup n D
  refine ⟨C, hC, fun c lo hi h s hs => ?_⟩
  obtain ⟨c', hc'⟩ := polyNorm_scalar_affine c lo (fun i => hi i - lo i)
  have hwpos : ∀ i, 0 < hi i - lo i := fun i => sub_pos.2 (h i)
  have hvol : 0 < ∏ i, (hi i - lo i) := Finset.prod_pos fun i _ => hwpos i
  set t₀ : Fin n → ℝ := fun i => (s i - lo i) / (hi i - lo i) with ht₀def
  have ht₀ : t₀ ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
    refine ⟨fun i => div_nonneg (sub_nonneg.2 (hs.1 i)) (hwpos i).le, fun i => ?_⟩
    exact (div_le_one (hwpos i)).2 (by linarith [hs.2 i])
  have hs_eq : (fun i => lo i + (hi i - lo i) * t₀ i) = s := by
    funext i
    simp only [ht₀def]
    field_simp [(hwpos i).ne']
    ring
  have h1 := hsup c' t₀ ht₀
  rw [← hc' t₀, hs_eq] at h1
  have h2 : ∫ t in Set.Icc (0 : Fin n → ℝ) 1, ‖polyNorm_eval c' t‖ ^ 2 =
      ∫ t in Set.Icc (0 : Fin n → ℝ) 1,
        (fun s' => ‖polyNorm_eval c s'‖ ^ 2) (fun i => lo i + (hi i - lo i) * t i) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [hc']
  have h3 := polyNorm_integral_affine lo hi h (fun s' => ‖polyNorm_eval c s'‖ ^ 2)
  rw [h2] at h1
  calc ‖polyNorm_eval c s‖ ^ 2 * ∏ i, (hi i - lo i)
      ≤ (C * ∫ t in Set.Icc (0 : Fin n → ℝ) 1,
        (fun s' => ‖polyNorm_eval c s'‖ ^ 2) (fun i => lo i + (hi i - lo i) * t i)) *
          ∏ i, (hi i - lo i) := mul_le_mul_of_nonneg_right h1 hvol.le
    _ = C * ((∏ i, (hi i - lo i)) * ∫ t in Set.Icc (0 : Fin n → ℝ) 1,
        (fun s' => ‖polyNorm_eval c s'‖ ^ 2) (fun i => lo i + (hi i - lo i) * t i)) := by ring
    _ = C * ∫ s' in Set.Icc lo hi, ‖polyNorm_eval c s'‖ ^ 2 := by rw [h3]

/-- The components of the vector polynomial. -/
private theorem polyNorm_polyVec_apply {ι : Type*} {n D : ℕ}
    (cf : (Fin n → Fin (D + 1)) → ι → ℂ) (s : Fin n → ℝ) (j : ι) :
    polyVec cf s j = ∑ α, ((∏ i, s i ^ (α i : ℕ) : ℝ) : ℂ) * cf α j := by
  simp [polyVec, Finset.sum_apply]

/-- The vector polynomial is continuous. -/
private theorem polyNorm_continuous_polyVec {ι : Type*} {n D : ℕ}
    (cf : (Fin n → Fin (D + 1)) → ι → ℂ) : Continuous (polyVec cf) := by
  unfold polyVec
  fun_prop

/-- The squared norm of the vector polynomial is continuous. -/
private theorem polyNorm_continuous_vecSq {ι : Type*} [Fintype ι] {n D : ℕ}
    (cf : (Fin n → Fin (D + 1)) → ι → ℂ) :
    Continuous (fun s => vecSq (polyVec cf s)) := by
  unfold vecSq
  have := polyNorm_continuous_polyVec cf
  fun_prop

/-- (38.4): on a box, the supremum of `‖U‖²` for a vector polynomial `U` of bounded
degree is at most a constant times its average; the constant depends only on the number of
variables and the degree. -/
theorem poly_sup_le_avg (n D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (cf : (Fin n → Fin (D + 1)) → ι → ℂ)
      (lo hi : Fin n → ℝ), (∀ i, lo i < hi i) → ∀ s ∈ Set.Icc lo hi,
        vecSq (polyVec cf s) * ∏ i, (hi i - lo i) ≤
          C * ∫ s' in Set.Icc lo hi, vecSq (polyVec cf s') := by
  obtain ⟨C, hC, hbox⟩ := polyNorm_scalar_box n D
  refine ⟨C, hC, fun ι _ cf lo hi h s hs => ?_⟩
  set v : ι → ℂ := polyVec cf s with hv
  let c : (Fin n → Fin (D + 1)) → ℂ := fun α => ∑ j, (starRingEnd ℂ) (v j) * cf α j
  have hq : ∀ s', polyNorm_eval c s' = ∑ j, (starRingEnd ℂ) (v j) * polyVec cf s' j := by
    intro s'
    unfold polyNorm_eval
    simp only [c, polyNorm_polyVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => by ring
  have hqs : polyNorm_eval c s = (vecSq v : ℂ) := by
    rw [hq, vecSq]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hv, Complex.conj_mul']
  have hCS : ∀ s', ‖polyNorm_eval c s'‖ ^ 2 ≤ vecSq v * vecSq (polyVec cf s') := by
    intro s'
    rw [hq]
    have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * polyVec cf s' j‖ ≤
        ∑ j, ‖v j‖ * ‖polyVec cf s' j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Complex.norm_conj]
    calc ‖∑ j, (starRingEnd ℂ) (v j) * polyVec cf s' j‖ ^ 2
        ≤ (∑ j, ‖v j‖ * ‖polyVec cf s' j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ j, ‖v j‖ ^ 2) * ∑ j, ‖polyVec cf s' j‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = vecSq v * vecSq (polyVec cf s') := rfl
  have hUi : IntegrableOn (fun s' => vecSq (polyVec cf s')) (Set.Icc lo hi) :=
    (polyNorm_continuous_vecSq cf).integrableOn_Icc
  have hqi : IntegrableOn (fun s' => ‖polyNorm_eval c s'‖ ^ 2) (Set.Icc lo hi) := by
    have hcont : Continuous (fun s' => ‖polyNorm_eval c s'‖ ^ 2) := by
      have h0 := (polyNorm_continuous_scalar n D).comp
        (continuous_const.prodMk continuous_id : Continuous fun t : Fin n → ℝ => (c, t))
      exact (continuous_norm.comp h0).pow 2
    exact hcont.integrableOn_Icc
  have h1 := hbox c lo hi h s hs
  rw [hqs, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 : ∫ s' in Set.Icc lo hi, ‖polyNorm_eval c s'‖ ^ 2 ≤
      vecSq v * ∫ s' in Set.Icc lo hi, vecSq (polyVec cf s') := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hqi (hUi.const_mul _) measurableSet_Icc fun s' _ => hCS s'
  have hnn : 0 ≤ ∫ s' in Set.Icc lo hi, vecSq (polyVec cf s') :=
    setIntegral_nonneg measurableSet_Icc fun s' _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hvol : 0 < ∏ i, (hi i - lo i) := Finset.prod_pos fun i _ => sub_pos.2 (h i)
  by_cases hv0 : vecSq v = 0
  · rw [hv, hv0, zero_mul]
    exact mul_nonneg hC.le hnn
  · have hvpos : 0 < vecSq v := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Ne.symm hv0)
    have h3 : vecSq v * (vecSq v * ∏ i, (hi i - lo i)) ≤
        vecSq v * (C * ∫ s' in Set.Icc lo hi, vecSq (polyVec cf s')) := by
      calc vecSq v * (vecSq v * ∏ i, (hi i - lo i)) = vecSq v ^ 2 * ∏ i, (hi i - lo i) := by ring
        _ ≤ C * ∫ s' in Set.Icc lo hi, ‖polyNorm_eval c s'‖ ^ 2 := h1
        _ ≤ C * (vecSq v * ∫ s' in Set.Icc lo hi, vecSq (polyVec cf s')) :=
            mul_le_mul_of_nonneg_left h2 hC.le
        _ = vecSq v * (C * ∫ s' in Set.Icc lo hi, vecSq (polyVec cf s')) := by ring
    exact le_of_mul_le_mul_left h3 hvpos

/-- The integral over a box in one variable is the integral over the interval. -/
private theorem polyNorm_integral_fin_one (g : ℝ → ℝ) (x y : ℝ) :
    ∫ s' in Set.Icc (fun _ : Fin 1 => x) (fun _ => y), g (s' 0) = ∫ r in Set.Icc x y, g r := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g (Set.Icc x y)
  have hset : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc x y =
      Set.Icc (fun _ : Fin 1 => x) (fun _ => y) := by
    ext f
    simp [Pi.le_def, Fin.forall_fin_one]
  rw [hset] at h
  exact h

/-- A real point is at distance at least `a` from a complex number of imaginary part at least
`a`. -/
private theorem polyNorm_dist_ge {e : ℂ} {a : ℝ} (ha : 0 < a) (hae : a ≤ e.im) (r : ℝ) :
    a ≤ ‖(r : ℂ) - e‖ := by
  have h := Complex.abs_im_le_norm ((r : ℂ) - e)
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- The distance from a real point within `m ≤ a` of `s` to `e` is at most twice the distance
from `s` to `e`. -/
private theorem polyNorm_dist_le {e : ℂ} {a m r s : ℝ} (ha : 0 < a) (hae : a ≤ e.im)
    (hma : m ≤ a) (hrs : |r - s| ≤ m) : ‖(r : ℂ) - e‖ ≤ 2 * ‖(s : ℂ) - e‖ := by
  have h1 := polyNorm_dist_ge ha hae s
  have h2 : ‖(r : ℂ) - e‖ ≤ ‖(r : ℂ) - s‖ + ‖(s : ℂ) - e‖ := by
    calc ‖(r : ℂ) - e‖ = ‖((r : ℂ) - s) + ((s : ℂ) - e)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h3 : ‖(r : ℂ) - s‖ = |r - s| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- (38.5): for a vector polynomial `U` of bounded degree in one variable and a scalar
`e` with `Im e ≥ a > 0`, on an interval of length at least `2h`,
`sup ‖U‖²/|s-e|² ≤ C/min(h,a) ∫ ‖U‖²/|s-e|²`. -/
theorem poly_ratio_sup (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (cf : (Fin 1 → Fin (D + 1)) → ι → ℂ)
      (e : ℂ) (a h lo hi : ℝ), 0 < a → a ≤ e.im → 0 < h → 2 * h ≤ hi - lo →
      ∀ s ∈ Set.Icc lo hi,
        vecSq (polyVec cf (fun _ => s)) / ‖(s : ℂ) - e‖ ^ 2 ≤
          C / min h a * ∫ s' in Set.Icc lo hi,
            vecSq (polyVec cf (fun _ => s')) / ‖(s' : ℂ) - e‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hsup⟩ := poly_sup_le_avg 1 D
  refine ⟨4 * C₁, by positivity, fun ι _ cf e a h lo hi ha hae hh h2h s hs => ?_⟩
  set m := min h a with hm
  have hmpos : 0 < m := lt_min hh ha
  have hmh : m ≤ h := min_le_left _ _
  have hma : m ≤ a := min_le_right _ _
  have hmlen : m ≤ hi - lo := by linarith
  obtain ⟨x, hxlo, hxhi, hxs, hsx⟩ : ∃ x, lo ≤ x ∧ x + m ≤ hi ∧ x ≤ s ∧ s ≤ x + m := by
    by_cases hc : s + m ≤ hi
    · exact ⟨s, hs.1, hc, le_rfl, by linarith⟩
    · exact ⟨hi - m, by linarith, by linarith, by linarith, by linarith [hs.2]⟩
  set U : ℝ → ℝ := fun r => vecSq (polyVec cf (fun _ => r)) with hU
  have hUnn : ∀ r, 0 ≤ U r := fun r => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hUcont : Continuous U :=
    (polyNorm_continuous_vecSq cf).comp (continuous_pi fun _ => continuous_id)
  set A : ℝ → ℝ := fun r => ‖(r : ℂ) - e‖ ^ 2 with hA
  have hApos : ∀ r, 0 < A r := fun r =>
    pow_pos (lt_of_lt_of_le ha (polyNorm_dist_ge ha hae r)) 2
  have hAcont : Continuous A := by
    simp only [hA]
    exact (continuous_norm.comp (Complex.continuous_ofReal.sub continuous_const)).pow 2
  have hWcont : Continuous (fun r => U r / A r) := hUcont.div hAcont fun r => (hApos r).ne'
  -- the supremum-average bound on the window
  have h1 := hsup ι cf (fun _ => x) (fun _ => x + m) (fun _ => by linarith) (fun _ => s)
    ⟨fun _ => hxs, fun _ => hsx⟩
  have hprod : ∏ i : Fin 1, ((fun _ : Fin 1 => x + m) i - (fun _ : Fin 1 => x) i) = m := by
    simp
  rw [hprod] at h1
  have hint1 : ∫ s' in Set.Icc (fun _ : Fin 1 => x) (fun _ => x + m), vecSq (polyVec cf s') =
      ∫ r in Set.Icc x (x + m), U r := by
    rw [← polyNorm_integral_fin_one U x (x + m)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
    simp only [hU]
    congr 2
    funext i
    exact congrArg s' (Subsingleton.elim _ _)
  rw [hint1] at h1
  -- the weight on the window is at most four times its value at `s`
  have hJ : ∀ r ∈ Set.Icc x (x + m), A r ≤ 4 * A s := by
    intro r hr
    have hrs : |r - s| ≤ m := by
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2]
    have := polyNorm_dist_le ha hae hma hrs
    calc A r = ‖(r : ℂ) - e‖ ^ 2 := rfl
      _ ≤ (2 * ‖(s : ℂ) - e‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = 4 * A s := by simp only [hA]; ring
  have h2 : (∫ r in Set.Icc x (x + m), U r) / (4 * A s) ≤
      ∫ r in Set.Icc x (x + m), U r / A r := by
    rw [← integral_div]
    refine setIntegral_mono_on (hUcont.integrableOn_Icc.div_const _)
      hWcont.integrableOn_Icc measurableSet_Icc fun r hr => ?_
    exact div_le_div_of_nonneg_left (hUnn r) (hApos r) (hJ r hr)
  -- enlarging the window to the whole interval
  have h3 : ∫ r in Set.Icc x (x + m), U r / A r ≤ ∫ r in Set.Icc lo hi, U r / A r := by
    refine setIntegral_mono_set hWcont.integrableOn_Icc
      (Filter.Eventually.of_forall fun r => div_nonneg (hUnn r) (hApos r).le) ?_
    exact Filter.Eventually.of_forall fun r hr => Set.Icc_subset_Icc hxlo hxhi hr
  -- combining the three bounds
  have hAs := hApos s
  have h4 : (∫ r in Set.Icc x (x + m), U r) ≤ 4 * A s * ∫ r in Set.Icc lo hi, U r / A r := by
    have := h2.trans h3
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h5 : U s * m ≤ 4 * C₁ * (∫ r in Set.Icc lo hi, U r / A r) * A s := by
    calc U s * m ≤ C₁ * ∫ r in Set.Icc x (x + m), U r := h1
      _ ≤ C₁ * (4 * A s * ∫ r in Set.Icc lo hi, U r / A r) :=
          mul_le_mul_of_nonneg_left h4 hC₁.le
      _ = 4 * C₁ * (∫ r in Set.Icc lo hi, U r / A r) * A s := by ring
  change U s / A s ≤ 4 * C₁ / m * ∫ r in Set.Icc lo hi, U r / A r
  rw [div_le_iff₀ hAs, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmpos]
  linarith

end Anderson2D.Boundary
