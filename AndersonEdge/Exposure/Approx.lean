module

public import AndersonEdge.Exposure.Circle
public import AndersonEdge.Exposure.Weights
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Accuracy of the interpolation

The derivative bound (46.6) [eq:P40] of the output densities along a rotation and the first half of
(46.5) [eq:P39].
-/

@[expose] public section

open MeasureTheory Anderson2D.Grid

noncomputable section

namespace AndersonEdge.Exposure

variable {S : Type} [Fintype S] [DecidableEq S]

/-- `Q = Σ_{j < J} c_j P_{s 2^j}` (§46.3). -/
def interp (J : ℕ) (s : ℝ) (f : (S → ℝ) → ℝ) (x : S → ℝ) : ℝ :=
  ∑ j : Fin J, nodeC J j * semi (s * 2 ^ j.val) f x

/-! ### Jets of a composition -/

section Jet

open Filter Topology
open scoped ContDiff

/-- The norm of a multilinear form on a Euclidean space is at most the Hilbert–Schmidt norm. -/
private theorem approx_hs {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ ι) ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ κ : Fin m → ι, A (fun k => EuclideanSpace.single (κ k) 1) ^ 2) := by
  refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  have h1 : A v = ∑ κ : Fin m → ι, (∏ k, v k (κ k)) *
      A (fun k => EuclideanSpace.single (κ k) 1) := by
    have e : v = fun k => ∑ i, v k i • EuclideanSpace.single i (1 : ℝ) := by
      funext k
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [e]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  have h2 : ∏ k, ‖v k‖ = Real.sqrt (∑ κ : Fin m → ι, (∏ k, v k (κ k)) ^ 2) := by
    have : ∑ κ : Fin m → ι, (∏ k, v k (κ k)) ^ 2 = (∏ k, ‖v k‖) ^ 2 := by
      simp_rw [← Finset.prod_pow, EuclideanSpace.norm_sq_eq]
      rw [Finset.prod_univ_sum]
      simp
    rw [this, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
  rw [h2, h1, Real.norm_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (mul_comm _ _)

/-- A sum over the components of a derivative, by the last direction. -/
private theorem approx_peel {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι → E) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (m : ℕ) (T : (E → ℝ) → ℝ) :
    ∑ κ : Fin (m + 1) → ι, T (fun x => iteratedFDeriv ℝ (m + 1) φ x (fun k => e (κ k))) =
      ∑ i, ∑ κ : Fin m → ι,
        T (fun x => iteratedFDeriv ℝ m (fun y => fderiv ℝ φ y (e i)) x (fun k => e (κ k))) := by
  have h : ∀ (κ : Fin (m + 1) → ι) (x : E), iteratedFDeriv ℝ (m + 1) φ x (fun k => e (κ k)) =
      iteratedFDeriv ℝ m (fun y => fderiv ℝ φ y (e (κ (Fin.last m)))) x
        (fun k => e (κ (Fin.castSucc k))) := by
    intro κ x
    rw [iteratedFDeriv_succ_apply_right]
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (e (κ (Fin.last m)))).iteratedFDeriv_comp_left
      (f := fun y => fderiv ℝ φ y) (x := x) (i := m) (n := ∞)
      (hφ.fderiv_right (m := ∞) (by simp)).contDiffAt (by exact_mod_cast le_top)
    have h2 := congrArg (fun B => B (fun k => e (κ (Fin.castSucc k)))) h1
    exact h2.symm
  simp_rw [h]
  rw [← Fintype.sum_prod_type', ← (Fin.snocEquiv fun _ => ι).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Fin.snocEquiv]

private theorem approx_smooth_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : E) : ContDiff ℝ ∞ fun y => fderiv ℝ φ y e :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem approx_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (e e' x : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y e) x e' = fderiv ℝ (fun y => fderiv ℝ φ y e') x e := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h : ∀ v w, fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h, h]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) e' e

/-- The squared Hilbert–Schmidt norm of the `a`-th derivative in the coordinates of `S`, followed by
`b` derivatives in the remaining coordinate, at the origin. -/
def approx_tensor (b : ℕ) : ℕ → (EuclideanSpace ℝ (Option S) → ℝ) → ℝ
  | 0, φ => iteratedDeriv b (fun t => φ (EuclideanSpace.single none t)) 0 ^ 2
  | a + 1, φ => ∑ i : S, approx_tensor b a
      fun w => fderiv ℝ φ w (EuclideanSpace.single (some i) 1)

private theorem approx_tensor_nonneg (b : ℕ) :
    ∀ (a : ℕ) (φ : EuclideanSpace ℝ (Option S) → ℝ), 0 ≤ approx_tensor b a φ
  | 0, _ => sq_nonneg _
  | a + 1, _ => Finset.sum_nonneg fun _ _ => approx_tensor_nonneg b a _

private theorem approx_line {φ : EuclideanSpace ℝ (Option S) → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    HasDerivAt (fun t => φ (EuclideanSpace.single none t))
      (fderiv ℝ φ (EuclideanSpace.single none t) (EuclideanSpace.single none 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (EuclideanSpace.single none t : EuclideanSpace ℝ (Option S)))
      (EuclideanSpace.single none 1) t := by
    have h2 := (hasDerivAt_id t).smul_const (EuclideanSpace.single (none : Option S) (1 : ℝ))
    rw [one_smul] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    ext o
    simp
  exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1

private theorem approx_tensor_none (b : ℕ) : ∀ (a : ℕ) {φ : EuclideanSpace ℝ (Option S) → ℝ},
    ContDiff ℝ ∞ φ → approx_tensor b a (fun w => fderiv ℝ φ w (EuclideanSpace.single none 1)) =
      approx_tensor (b + 1) a φ
  | 0, φ, hφ => by
    rw [approx_tensor, approx_tensor, iteratedDeriv_succ']
    have : deriv (fun t => φ (EuclideanSpace.single none t)) = fun t =>
        fderiv ℝ φ (EuclideanSpace.single none t) (EuclideanSpace.single none 1) :=
      funext fun t => (approx_line hφ t).deriv
    rw [this]
  | a + 1, φ, hφ => by
    rw [approx_tensor, approx_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← approx_tensor_none b a (approx_smooth_dir hφ _)]
    congr 1
    funext w
    exact approx_comm hφ _ _ _

private theorem approx_sum_le (m : ℕ) : ∀ {φ : EuclideanSpace ℝ (Option S) → ℝ}, ContDiff ℝ ∞ φ →
    ∑ κ : Fin m → Option S,
      iteratedFDeriv ℝ m φ 0 (fun k => EuclideanSpace.single (κ k) 1) ^ 2 ≤
        2 ^ m * ∑ p ∈ Finset.antidiagonal m, approx_tensor p.1 p.2 φ := by
  induction m with
  | zero =>
    intro φ _
    have h0 : (EuclideanSpace.single none 0 : EuclideanSpace ℝ (Option S)) = 0 := by ext; simp
    simp [approx_tensor, h0]
  | succ m ih =>
    intro φ hφ
    have h := approx_peel (fun o : Option S => EuclideanSpace.single o (1 : ℝ)) hφ m
      fun ψ => ψ 0 ^ 2
    rw [h, Fintype.sum_option]
    have h1 := ih (approx_smooth_dir hφ (EuclideanSpace.single none 1))
    have h2 := Finset.sum_le_sum fun (i : S) (_ : i ∈ Finset.univ) =>
      ih (approx_smooth_dir hφ (EuclideanSpace.single (some i) 1))
    refine (add_le_add h1 h2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, ← mul_add, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [two_mul]
    refine add_le_add ?_ ?_
    · rw [Finset.Nat.sum_antidiagonal_succ]
      refine le_add_of_nonneg_of_le (approx_tensor_nonneg _ _ _) (Finset.sum_le_sum fun p _ => ?_)
      exact (approx_tensor_none p.1 p.2 hφ).le
    · rw [Finset.Nat.sum_antidiagonal_succ']
      exact le_add_of_nonneg_of_le (approx_tensor_nonneg _ _ _) le_rfl

/-- `g` at the rotated point `Y cos t + V sin t` displaced by `x`, as a function of `(t, x)`. -/
def approx_lift (g : (S → ℝ) → ℝ) (Y V : S → ℝ) (w : EuclideanSpace ℝ (Option S)) : ℝ :=
  g fun i => rotPt (Y, V) (w none) i + w (some i)

omit [DecidableEq S] in
private theorem approx_coord (o : Option S) :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Option S) => w o :=
  (EuclideanSpace.proj o : EuclideanSpace ℝ (Option S) →L[ℝ] ℝ).contDiff

omit [DecidableEq S] in
private theorem approx_arg_smooth (Y V : S → ℝ) : ContDiff ℝ ∞
    fun (w : EuclideanSpace ℝ (Option S)) (i : S) => rotPt (Y, V) (w none) i + w (some i) := by
  refine contDiff_pi.2 fun i => ?_
  have h := approx_coord (none : Option S)
  exact ((contDiff_const.mul (Real.contDiff_cos.comp h)).add
    (contDiff_const.mul (Real.contDiff_sin.comp h))).add (approx_coord (some i))

omit [DecidableEq S] in
private theorem approx_lift_smooth {g : (S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (Y V : S → ℝ) :
    ContDiff ℝ ∞ (approx_lift g Y V) := hg.comp (approx_arg_smooth Y V)

private theorem approx_lift_dir {g : (S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (Y V : S → ℝ) (i : S) :
    (fun w => fderiv ℝ (approx_lift g Y V) w (EuclideanSpace.single (some i) 1)) =
      approx_lift (fun y => fderiv ℝ g y (Pi.single i 1)) Y V := by
  funext w
  have h0 : DifferentiableAt ℝ (approx_lift g Y V) w :=
    (approx_lift_smooth hg Y V).differentiable (by simp) w
  have h1 : HasDerivAt (fun s : ℝ => w + s • EuclideanSpace.single (some i) (1 : ℝ))
      (EuclideanSpace.single (some i) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (some i) (1 : ℝ))).const_add w
  have h2 : HasDerivAt (fun s : ℝ => approx_lift g Y V (w + s • EuclideanSpace.single (some i) 1))
      (fderiv ℝ (approx_lift g Y V) w (EuclideanSpace.single (some i) 1)) 0 := by
    have h5 : HasFDerivAt (approx_lift g Y V) (fderiv ℝ (approx_lift g Y V) w)
        (w + (0 : ℝ) • EuclideanSpace.single (some i) (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact h0.hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h1
  set x : S → ℝ := fun i => rotPt (Y, V) (w none) i + w (some i) with hx
  have h3 : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : S → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : S → ℝ)).const_add x
  have h4 : HasDerivAt (fun s : ℝ => g (x + s • (Pi.single i 1 : S → ℝ)))
      (fderiv ℝ g x (Pi.single i 1)) 0 := by
    have h5 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (Pi.single i 1 : S → ℝ)) := by
      rw [zero_smul, add_zero]; exact ((hg.differentiable (by simp)) x).hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h3
  have e : (fun s : ℝ => approx_lift g Y V (w + s • EuclideanSpace.single (some i) 1)) =
      fun s : ℝ => g (x + s • (Pi.single i 1 : S → ℝ)) := by
    funext s
    refine congrArg g (funext fun j => ?_)
    simp [hx, Pi.single_apply, add_assoc]
  rw [e] at h2
  exact h2.unique h4

private theorem approx_tensor_lift (b : ℕ) : ∀ (a : ℕ) {g : (S → ℝ) → ℝ}, ContDiff ℝ ∞ g →
    ∀ Y V : S → ℝ, approx_tensor b a (approx_lift g Y V) =
      ∑ i : Fin a → S, iteratedDeriv b (fun t => iteratedFDeriv ℝ a g (rotPt (Y, V) t)
        fun k => Pi.single (i k) 1) 0 ^ 2
  | 0, g, _, Y, V => by
    simp [approx_tensor, approx_lift]
  | a + 1, g, hg, Y, V => by
    rw [approx_tensor]
    have h := approx_peel (fun i : S => (Pi.single i 1 : S → ℝ)) hg a
      fun ψ => iteratedDeriv b (fun t => ψ (rotPt (Y, V) t)) 0 ^ 2
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [approx_lift_dir hg, approx_tensor_lift b a (approx_smooth_dir hg _)]

/-- The sum of the squared tensors of `g` at the rotated point, for all orders up to `n`. -/
def approx_jet (g : (S → ℝ) → ℝ) (n : ℕ) (q : (S → ℝ) × (S → ℝ)) : ℝ :=
  ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), ∑ i : Fin p.2 → S,
    iteratedDeriv p.1 (fun t => iteratedFDeriv ℝ p.2 g (rotPt q t) fun k => Pi.single (i k) 1) 0 ^ 2

private theorem approx_lift_jet {g : (S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (Y V : S → ℝ) {m n : ℕ}
    (hmn : m ≤ n) : ‖iteratedFDeriv ℝ m (approx_lift g Y V) 0‖ ≤
      Real.sqrt (2 ^ n * approx_jet g n (Y, V)) := by
  refine (approx_hs _).trans (Real.sqrt_le_sqrt ?_)
  refine (approx_sum_le m (approx_lift_smooth hg Y V)).trans ?_
  have h1 : ∑ p ∈ Finset.antidiagonal m, approx_tensor p.1 p.2 (approx_lift g Y V) ≤
      approx_jet g n (Y, V) := by
    rw [approx_jet]
    simp_rw [approx_tensor_lift _ _ hg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  refine mul_le_mul (pow_le_pow_right₀ one_le_two hmn) h1
    (Finset.sum_nonneg fun _ _ => approx_tensor_nonneg _ _ _) (by positivity)

end Jet

/-! ### Holomorphic coefficients at real angles -/

section Real

open Filter Topology Metric Set
open scoped ContDiff

/-- The derivatives of a holomorphic function along the real line. -/
private theorem approx_real {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {f : ℂ → V} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : ∀ (k : ℕ) (t : ℝ), (t : ℂ) ∈ U →
      iteratedDeriv k (fun s : ℝ => A (f s)) t = A (iteratedDeriv k f t) ∧
        HasDerivAt (fun s : ℝ => A (iteratedDeriv k f s)) (A (iteratedDeriv (k + 1) f t)) t := by
  have hd : ∀ (k : ℕ) (t : ℝ), (t : ℂ) ∈ U →
      HasDerivAt (fun s : ℝ => A (iteratedDeriv k f s)) (A (iteratedDeriv (k + 1) f t)) t := by
    intro k t ht
    have h1 : AnalyticAt ℂ (iteratedDeriv k f) t := by
      rw [iteratedDeriv_eq_iterate]
      exact AnalyticAt.iterated_deriv ((hf.analyticOnNhd hU) t ht) k
    have h2 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      exact h1.differentiableAt.hasDerivAt
    have h3 := h2.scomp t Complex.ofRealCLM.hasDerivAt
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
    exact A.hasFDerivAt.comp_hasDerivAt t h3
  intro k
  induction k with
  | zero => exact fun t ht => ⟨by simp, hd 0 t ht⟩
  | succ k ih =>
    intro t ht
    refine ⟨?_, hd _ t ht⟩
    have h1 : iteratedDeriv k (fun s : ℝ => A (f s)) =ᶠ[𝓝 t]
        fun s : ℝ => A (iteratedDeriv k f s) := by
      filter_upwards [(hU.preimage Complex.continuous_ofReal).mem_nhds ht] with s hs
      exact (ih s hs).1
    rw [iteratedDeriv_succ, h1.deriv_eq]
    exact (hd k t ht).deriv

private theorem approx_real_smooth {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) {f : ℂ → V}
    {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {I : Set ℝ}
    (hI : ∀ t ∈ I, (t : ℂ) ∈ U) : ContDiffOn ℝ ∞ (fun s : ℝ => A (f s)) I := by
  intro t ht
  have h1 : ContDiffAt ℂ ∞ f (t : ℂ) := ((hf.analyticOnNhd hU) t (hI t ht)).contDiffAt
  exact (A.contDiff.contDiffAt.comp t ((h1.restrict_scalars ℝ).comp t
    Complex.ofRealCLM.contDiff.contDiffAt)).contDiffWithinAt

/-- The real parts of the coordinates. -/
private theorem approx_re (ι : Type*) [Fintype ι] :
    ∃ A : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι, ‖A‖ ≤ 1 ∧ ∀ v i, A v i = (v i).re := by
  let A₀ : EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun v => WithLp.toLp 2 fun i => (v i).re
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp }
  have h : ∀ v, ‖A₀ v‖ ≤ 1 * ‖v‖ := fun v => by
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) 2
  exact ⟨A₀.mkContinuous 1 h, A₀.mkContinuous_norm_le zero_le_one h, fun v i => rfl⟩

private theorem approx_cos {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.cos z‖ ≤ 3 := by
  have e0 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖Complex.exp (z * Complex.I)‖ ≤ 3 := fun z hz => by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one]
    exact (Real.exp_le_exp.2 hz).trans Real.exp_one_lt_three.le
  have e1 := e0 z hz
  have e2 := e0 (-z) (by rwa [norm_neg])
  rw [Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith)

omit [DecidableEq S] in
/-- The angle and the displacement as one curve: at the real angles near `θ` the density is a
holomorphic factor times `g` at the rotated point displaced along the curve, and the derivatives of
the curve obey the Cauchy estimates. -/
private theorem approx_curve {ρ θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hθ : |θ| ≤ ρ / 2)
    {E : ℂ → S → ℂ} (hE : DifferentiableOn ℂ E (ball 0 (2 * ρ)))
    (hEb : ∀ z : ℂ, ‖z‖ < 2 * ρ → Chart.vlen (E z) ≤ 2) (p : (S → ℝ) × (S → ℝ)) :
    ∃ c : ℝ → EuclideanSpace ℝ (Option S), c θ = 0 ∧ ContDiffOn ℝ ∞ c (Ioo (-ρ) ρ) ∧
      (∀ k, ‖iteratedDeriv k c θ‖ ≤ k.factorial * 9 / ρ ^ k) ∧
      ∀ (g : (S → ℝ) → ℝ) (s : ℝ), approx_lift g (fun i => rotPt p θ i + (E θ i).re)
        (rotPt p (θ + Real.pi / 2)) (c s) = g fun i => rotPt p s i + (E s i).re := by
  classical
  obtain ⟨A, hA, hAi⟩ := approx_re (Option S)
  let emb : (S → ℂ) →L[ℂ] EuclideanSpace ℂ (Option S) := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun o => o.elim 0 v
      map_add' := fun v w => by ext o; cases o <;> simp
      map_smul' := fun c v => by ext o; cases o <;> simp }
  have hemb : ∀ v : S → ℂ, ‖emb v‖ = Chart.vlen v := by
    intro v
    rw [EuclideanSpace.norm_eq, Fintype.sum_option]
    simp [emb, Chart.vlen]
  have hsn : ∀ (v : S → ℂ), emb v none = 0 := fun v => rfl
  have hss : ∀ (v : S → ℂ) i, emb v (some i) = v i := fun v i => rfl
  let f : ℂ → EuclideanSpace ℂ (Option S) := fun z =>
    (z - θ) • EuclideanSpace.single none 1 + emb (E z) - Complex.cos (z - θ) • emb (E θ)
  have hball : closedBall (θ : ℂ) ρ ⊆ ball 0 (2 * ρ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have h1 : ‖(θ : ℂ)‖ ≤ ρ / 2 := by rwa [Complex.norm_real]
    calc ‖z‖ = ‖(z - θ) + θ‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - θ‖ + ‖(θ : ℂ)‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  have hf : DifferentiableOn ℂ f (ball 0 (2 * ρ)) := by
    refine DifferentiableOn.sub (DifferentiableOn.add ?_ ?_) ?_
    · exact (differentiableOn_id.sub_const _).smul_const _
    · exact emb.differentiable.comp_differentiableOn hE
    · exact ((Complex.differentiable_cos.comp (differentiable_id.sub_const _)).smul_const
        _).differentiableOn
  have hfb : ∀ z ∈ sphere (θ : ℂ) ρ, ‖f z‖ ≤ 9 := by
    intro z hz
    have hz1 : ‖z - θ‖ = ρ := mem_sphere_iff_norm.1 hz
    have hz2 := hEb z (mem_ball_zero_iff.1 (hball (sphere_subset_closedBall hz)))
    have hz3 := hEb θ (mem_ball_zero_iff.1 (hball (mem_closedBall_self hρ.le)))
    have hz4 := approx_cos (z := z - θ) (by linarith)
    have a1 : ‖(z - θ) • (EuclideanSpace.single none 1 : EuclideanSpace ℂ (Option S))‖ ≤ 1 := by
      rw [norm_smul, hz1, PiLp.norm_single, norm_one, mul_one]; linarith
    have a2 : ‖emb (E z)‖ ≤ 2 := by rwa [hemb]
    have a3 : ‖Complex.cos (z - θ) • emb (E θ)‖ ≤ 3 * 2 := by
      rw [norm_smul, hemb]
      exact mul_le_mul hz4 hz3 (by rw [← hemb]; exact norm_nonneg _) (by norm_num)
    calc ‖f z‖ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 9 := by linarith
  have hreal : ∀ t ∈ Ioo (-ρ) ρ, ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) (2 * ρ) := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.2 ht).trans (by linarith)
  have hθI : θ ∈ Ioo (-ρ) ρ := abs_lt.1 (by linarith)
  refine ⟨fun s => A (f s), ?_, approx_real_smooth A isOpen_ball hf hreal, fun k => ?_, ?_⟩
  · have : f θ = 0 := by simp [f]
    simp only [this, map_zero]
  · rw [(approx_real A isOpen_ball hf k θ (hreal θ hθI)).1]
    have h1 : DiffContOnCl ℂ f (ball (θ : ℂ) ρ) :=
      DifferentiableOn.diffContOnCl (hf.mono (closure_ball_subset_closedBall.trans hball))
    refine (A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans ?_)
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ h1 hfb
  · intro g s
    refine congrArg g (funext fun i => ?_)
    have h1 : A (f s) none = s - θ := by
      rw [hAi]
      simp [f, hsn, ← Complex.ofReal_sub]
    have h2 : A (f s) (some i) = (E s i).re - Real.cos (s - θ) * (E θ i).re := by
      rw [hAi]
      simp [f, hss, ← Complex.ofReal_sub, ← Complex.ofReal_cos]
    rw [h1, h2]
    simp only [rotPt]
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have h3 : Real.cos s = Real.cos θ * Real.cos (s - θ) - Real.sin θ * Real.sin (s - θ) := by
      rw [← Real.cos_add]; congr 1; ring
    have h4 : Real.sin s = Real.sin θ * Real.cos (s - θ) + Real.cos θ * Real.sin (s - θ) := by
      rw [← Real.sin_add]; congr 1; ring
    rw [h3, h4]
    ring

/-- The derivative of order `n` of the density along the rotation, at one pair. -/
private theorem approx_point {ρ θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hθ : |θ| ≤ ρ / 2)
    {E : ℂ → S → ℂ} (hE : DifferentiableOn ℂ E (ball 0 (2 * ρ)))
    (hEb : ∀ z : ℂ, ‖z‖ < 2 * ρ → Chart.vlen (E z) ≤ 2)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A (ball 0 (2 * ρ)))
    (hAb : ∀ z : ℂ, ‖z‖ < 2 * ρ → ‖A z‖ ≤ 2) (p : (S → ℝ) × (S → ℝ)) {g : (S → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) {φ : ℝ → ℝ}
    (hφ : ∀ s : ℝ, |s| ≤ ρ → φ s = (A s).re * g fun i => rotPt p s i + (E s i).re) :
    ContDiffOn ℝ ∞ φ (Ioo (-ρ) ρ) ∧ ∀ n : ℕ, |iteratedDeriv n φ θ| ≤
      2 * (18 * (n + 1) ^ 2 / ρ) ^ n * Real.sqrt (2 ^ n * approx_jet g n
        ((fun i => rotPt p θ i + (E θ i).re), rotPt p (θ + Real.pi / 2))) := by
  obtain ⟨c, hc0, hcs, hcd, hc⟩ := approx_curve hρ hρ1 hθ hE hEb p
  set Y : S → ℝ := fun i => rotPt p θ i + (E θ i).re with hY
  set V := rotPt p (θ + Real.pi / 2) with hV
  have hθI : θ ∈ Ioo (-ρ) ρ := abs_lt.1 (by linarith)
  have hO : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have hreal : ∀ t ∈ Ioo (-ρ) ρ, ((t : ℝ) : ℂ) ∈ ball (0 : ℂ) (2 * ρ) := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_lt.2 ht).trans (by linarith)
  have hball : closedBall (θ : ℂ) ρ ⊆ ball 0 (2 * ρ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have h1 : ‖(θ : ℂ)‖ ≤ ρ / 2 := by rwa [Complex.norm_real]
    calc ‖z‖ = ‖(z - θ) + θ‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - θ‖ + ‖(θ : ℂ)‖ := norm_add_le _ _
      _ < 2 * ρ := by linarith
  have hL := approx_real_smooth Complex.reCLM isOpen_ball hA hreal
  have hh := approx_lift_smooth hg Y V
  have hG : ContDiffOn ℝ ∞ (approx_lift g Y V ∘ c) (Ioo (-ρ) ρ) := hh.comp_contDiffOn hcs
  have e : EqOn φ (fun s : ℝ => Complex.reCLM (A s) * (approx_lift g Y V ∘ c) s) (Ioo (-ρ) ρ) := by
    intro s hs
    rw [hφ s (abs_lt.2 hs).le, ← hc g s]
    rfl
  refine ⟨(hL.mul hG).congr e, fun n => ?_⟩
  set N : ℝ := n + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hfac : ∀ k ≤ n, (k.factorial : ℝ) ≤ N ^ k := by
    intro k hk
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k)
    rw [hN]
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  set K := Real.sqrt (2 ^ n * approx_jet g n (Y, V)) with hK
  set D := 9 * N / ρ with hD
  have hD0 : 0 ≤ D := by positivity
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have b1 : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (fun s : ℝ => Complex.reCLM (A s))
      (Ioo (-ρ) ρ) θ‖ ≤ 2 * D ^ k := by
    intro k hk
    rw [iteratedFDerivWithin_of_isOpen k hO hθI, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      (approx_real Complex.reCLM isOpen_ball hA k θ (hreal θ hθI)).1]
    have h1 : DiffContOnCl ℂ A (ball (θ : ℂ) ρ) :=
      DifferentiableOn.diffContOnCl (hA.mono (closure_ball_subset_closedBall.trans hball))
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ h1 fun z hz =>
      hAb z (mem_ball_zero_iff.1 (hball (sphere_subset_closedBall hz)))
    have h3 : ‖Complex.reCLM (iteratedDeriv k A θ)‖ ≤ ‖iteratedDeriv k A θ‖ :=
      Complex.abs_re_le_norm _
    refine h3.trans (h2.trans ?_)
    rw [hD, div_pow, mul_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h4 := hfac k hk
    have h5 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    have h6 : 0 ≤ N ^ k := by positivity
    nlinarith
  have b2 : ∀ m ≤ n, ‖iteratedFDerivWithin ℝ m (approx_lift g Y V ∘ c) (Ioo (-ρ) ρ) θ‖ ≤
      N ^ n * K * D ^ m := by
    intro m hm
    have h1 := norm_iteratedFDerivWithin_comp_le (n := m) (N := ∞) (t := univ) (x := θ) (C := K)
      (D := D) hh.contDiffOn hcs (by exact_mod_cast le_top) uniqueDiffOn_univ hO.uniqueDiffOn
      (mapsTo_univ _ _) hθI (fun i hi => by
        rw [iteratedFDerivWithin_univ, hc0]
        exact approx_lift_jet hg Y V (hi.trans hm)) fun i hi1 hi => by
        rw [iteratedFDerivWithin_of_isOpen i hO hθI, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        refine (hcd i).trans ?_
        rw [hD, div_pow, mul_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [mul_comm]
        exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega)) (hfac i (hi.trans hm))
          (Nat.cast_nonneg _) (by positivity)
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK0) (by positivity)
    exact (hfac m hm).trans (pow_le_pow_right₀ hN1 hm)
  have h1 := norm_iteratedFDerivWithin_mul_le hL hG hO.uniqueDiffOn hθI (n := n)
    (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDerivWithin ℝ n (fun s : ℝ => Complex.reCLM (A s) * (approx_lift g Y V ∘ c) s)
      (Ioo (-ρ) ρ) θ‖ = |iteratedDeriv n φ θ| := by
    rw [← iteratedFDerivWithin_congr e hθI, iteratedFDerivWithin_of_isOpen n hO hθI,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i (fun s : ℝ => Complex.reCLM (A s)) (Ioo (-ρ) ρ) θ‖ *
        ‖iteratedFDerivWithin ℝ (n - i) (approx_lift g Y V ∘ c) (Ioo (-ρ) ρ) θ‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * D ^ n * (N ^ n * K)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (mul_le_mul (b1 i hi') (b2 (n - i) (Nat.sub_le _ _)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [show D ^ n = D ^ i * D ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
    ring
  refine h3.trans_eq ?_
  rw [← Finset.sum_mul]
  have h4 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h4, show 18 * N ^ 2 / ρ = 2 * D * N by rw [hD]; ring, mul_pow, mul_pow]
  ring

end Real

/-! ### The derivative bound -/

section Bound

open Filter Topology Metric Set ProbabilityTheory
open scoped ContDiff ENNReal

omit [DecidableEq S] in
private theorem approx_prob : IsProbabilityMeasure (stdGauss S) := by
  unfold stdGauss; infer_instance

attribute [local instance] approx_prob

/-- The first moment of a square root by the second moment. -/
private theorem approx_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → ℝ} (hK : Integrable K μ) (h0 : ∀ x, 0 ≤ K x) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫ x, K x ∂μ ≤ M ^ 2) : ∫⁻ x, ENNReal.ofReal (Real.sqrt (K x)) ∂μ ≤ ENNReal.ofReal M := by
  have hi : Integrable (fun x => Real.sqrt (K x)) μ := by
    refine ((integrable_const (1 : ℝ)).add hK).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hK.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (K x) ≤ 1 + K x
    nlinarith [Real.sq_sqrt (h0 x), sq_nonneg (Real.sqrt (K x) - 1), Real.sqrt_nonneg (K x)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := ∫ x, Real.sqrt (K x) ∂μ with hm
  have h1 : 0 ≤ ∫ x, (K x - 2 * m * Real.sqrt (K x) + m ^ 2) ∂μ := integral_nonneg fun x => by
    have := Real.sq_sqrt (h0 x)
    change 0 ≤ K x - 2 * m * Real.sqrt (K x) + m ^ 2
    nlinarith [sq_nonneg (Real.sqrt (K x) - m)]
  have h2 : Integrable (fun x => K x - 2 * m * Real.sqrt (K x)) μ := hK.sub (hi.const_mul _)
  rw [integral_add h2 (integrable_const _),
    integral_sub hK (hi.const_mul _), integral_const_mul, ← hm] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  exact le_of_sq_le_sq (by nlinarith) hM

/-- The second moment of the tensors of the smoothed density. -/
private theorem approx_moment {C : ℝ} (hC : 1 ≤ C) (hjet : ∀ (S : Type) [Fintype S] [DecidableEq S]
    (r B : ℝ) (q : (S → ℝ) → ℝ), 0 < r → r ≤ 1 → Measurable q → (∀ x, |q x| ≤ B) →
    ContDiff ℝ ∞ (semi r q) ∧ ∀ (a b : ℕ) (θ : ℝ),
      ∫ p, ∑ i : Fin a → S, iteratedDeriv b (fun θ' => iteratedFDeriv ℝ a (semi r q) (rotPt p θ')
          fun k => Pi.single (i k) 1) θ ^ 2 ∂(stdGauss S).prod (stdGauss S) ≤
        (C * (a + b + 1) / r) ^ (a + 2 * b) * ∫ x, q x ^ 2 ∂stdGauss S)
    {r B : ℝ} {q : (S → ℝ) → ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hq : Measurable q)
    (hB : ∀ x, |q x| ≤ B) (n : ℕ) :
    Integrable (approx_jet (semi r q) n) ((stdGauss S).prod (stdGauss S)) ∧
      ∫ p, approx_jet (semi r q) n p ∂(stdGauss S).prod (stdGauss S) ≤
        ((n + 1) * (2 * C * (n + 1) / r) ^ (2 * n) * B) ^ 2 := by
  have hi := fun p : ℕ × ℕ => semi_jet_integrable hr hr1 hq hB p.2 p.1 0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hq2 : ∫ x, q x ^ 2 ∂stdGauss S ≤ B ^ 2 := by
    have h1 : ∀ x, q x ^ 2 ≤ B ^ 2 := fun x => sq_le_sq.2 ((hB x).trans (le_abs_self B))
    have h2 := integral_mono_of_nonneg (μ := stdGauss S) (f := fun x => q x ^ 2)
      (g := fun _ => B ^ 2) (Eventually.of_forall fun x => sq_nonneg (q x)) (integrable_const _)
      (Eventually.of_forall h1)
    simpa using h2
  refine ⟨integrable_finsetSum _ fun p _ => hi p, ?_⟩
  simp only [approx_jet]
  rw [integral_finsetSum _ fun p _ => hi p]
  set X := 2 * C * (n + 1) / r with hX
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hr]
    nlinarith
  have h1 : ∀ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      ∫ q', ∑ i : Fin p.2 → S, iteratedDeriv p.1 (fun t => iteratedFDeriv ℝ p.2 (semi r q)
        (rotPt q' t) fun k => Pi.single (i k) 1) 0 ^ 2 ∂(stdGauss S).prod (stdGauss S) ≤
        X ^ (4 * n) * B ^ 2 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ((hjet S r B q hr hr1 hq hB).2 p.2 p.1 0).trans ?_
    have c1 : (p.1 : ℝ) ≤ n := by exact_mod_cast (by omega : p.1 ≤ n)
    have c2 : (p.2 : ℝ) ≤ n := by exact_mod_cast (by omega : p.2 ≤ n)
    have h3 : C * (p.2 + p.1 + 1) / r ≤ X := by
      rw [hX]
      refine div_le_div_of_nonneg_right ?_ hr.le
      nlinarith
    have h4 : 0 ≤ C * (p.2 + p.1 + 1) / r := by positivity
    refine mul_le_mul ?_ hq2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ h4 h3 _).trans (pow_le_pow_right₀ hX1 (by omega))
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

omit [DecidableEq S] in
/-- The bound at one label, before the constants are collected. -/
private theorem approx_label {C : ℝ} (hC : 1 ≤ C) (hjet : ∀ (S : Type) [Fintype S] [DecidableEq S]
    (r B : ℝ) (q : (S → ℝ) → ℝ), 0 < r → r ≤ 1 → Measurable q → (∀ x, |q x| ≤ B) →
    ContDiff ℝ ∞ (semi r q) ∧ ∀ (a b : ℕ) (θ : ℝ),
      ∫ p, ∑ i : Fin a → S, iteratedDeriv b (fun θ' => iteratedFDeriv ℝ a (semi r q) (rotPt p θ')
          fun k => Pi.single (i k) 1) θ ^ 2 ∂(stdGauss S).prod (stdGauss S) ≤
        (C * (a + b + 1) / r) ^ (a + 2 * b) * ∫ x, q x ^ 2 ∂stdGauss S)
    {L : Type} [MeasurableSpace L] {u C₁ r Λ₀ : ℝ} {π : Measure L}
    {f F : L → (S → ℝ) → ℝ} {𝒷 : Set (L × ((S → ℝ) × (S → ℝ)))}
    {Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ} {η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ}
    (hC₁ : 0 < C₁) (hu : 2 ≤ u) (hr : 0 < r) (hr1 : r ≤ 1) (h : IsCircle u C₁ r Λ₀ π f F 𝒷 Lf η)
    (n : ℕ) {θ : ℝ} (hθ : |θ| ≤ u ^ (-C₁) / 200) (ℓ : L) :
    ∫⁻ p in {p | (ℓ, p) ∈ 𝒷}, ENNReal.ofReal |iteratedDeriv n (fun θ' => F ℓ (rotPt p θ')) θ|
        ∂(stdGauss S).prod (stdGauss S) ≤
      ENNReal.ofReal (4 * (18 * (n + 1) ^ 2 / (u ^ (-C₁) / 100)) ^ n *
        (2 ^ n * ((n + 1) * (2 * C * (n + 1) / r) ^ (2 * n) * Λ₀))) := by
  classical
  have hR0 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos (by linarith) _
  have hR1 : u ^ (-C₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set ρ := u ^ (-C₁) / 100 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : 2 * ρ = u ^ (-C₁) / 50 := by rw [hρ]; ring
  have hθρ : |θ| ≤ ρ / 2 := hθ.trans_eq (by rw [hρ]; ring)
  have hθ1 : |θ| ≤ u ^ (-C₁) / 100 := hθ.trans (by linarith)
  have hfm : Measurable (f ℓ) := h.meas_dens.comp measurable_prodMk_left
  have hfB : ∀ x, |f ℓ x| ≤ Λ₀ := fun x => by
    rw [abs_of_nonneg (h.dens_le ℓ x).1]; exact (h.dens_le ℓ x).2
  have hΛ : 0 ≤ Λ₀ := (abs_nonneg _).trans (hfB 0)
  have hg := (hjet S r Λ₀ (f ℓ) hr hr1 hfm hfB).1
  set μ := (stdGauss S).prod (stdGauss S) with hμ
  set B : Set ((S → ℝ) × (S → ℝ)) := {p | (ℓ, p) ∈ 𝒷} with hB
  have hBm : MeasurableSet B := measurable_prodMk_left h.meas_set
  let T : (S → ℝ) × (S → ℝ) → (S → ℝ) × (S → ℝ) := fun p =>
    ((fun i => rotPt p θ i + (η (ℓ, p) θ i).re), rotPt p (θ + Real.pi / 2))
  have hrot : ∀ θ : ℝ, Measurable fun p : (S → ℝ) × (S → ℝ) => rotPt p θ := fun θ => by
    unfold rotPt; fun_prop
  have hηm : Measurable fun p => η (ℓ, p) θ := (h.meas_coeff θ).2.comp measurable_prodMk_left
  have hTm : Measurable T := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (hrot _)
    exact ((measurable_pi_apply i).comp (hrot θ)).add
      (Complex.measurable_re.comp ((measurable_pi_apply i).comp hηm))
  obtain ⟨hKi, hKb⟩ := approx_moment (S := S) hC hjet hr hr1 hfm hfB n
  set K := approx_jet (semi r (f ℓ)) n with hK
  have hK0 : ∀ p, 0 ≤ K p := fun p =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set c := 2 * (18 * ((n : ℝ) + 1) ^ 2 / ρ) ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  let G : (S → ℝ) × (S → ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt (2 ^ n * K q))
  have h1 : ∀ p ∈ B, ENNReal.ofReal |iteratedDeriv n (fun θ' => F ℓ (rotPt p θ')) θ| ≤ G (T p) := by
    intro p hp
    have hh := h.hol _ hp
    have hb := h.bound _ hp
    rw [← hρ2] at hh hb
    have h2 := (approx_point hρ0 (by linarith) hθρ hh.2 (fun z hz => (hb z hz).2) hh.1
      (fun z hz => (hb z hz).1) p hg (φ := fun θ' => F ℓ (rotPt p θ'))
      fun s hs => h.rep _ hp s hs).2 n
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    exact ENNReal.ofReal_mul hc0
  have hGm : AEMeasurable G μ := by
    refine AEMeasurable.const_mul ?_ _
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable
      (hKi.aemeasurable.const_mul _)).ennreal_ofReal
  have hdom : (μ.restrict B).map T ≤ (2 : ℝ≥0∞) • μ := h.dominated θ hθ1 ℓ
  have hGm' : AEMeasurable G ((μ.restrict B).map T) :=
    hGm.mono_ac ((Measure.absolutelyContinuous_of_le hdom).trans
      Measure.smul_absolutelyContinuous)
  set M := 2 ^ n * ((n + 1) * (2 * C * (n + 1) / r) ^ (2 * n) * Λ₀) with hM
  have hM0 : 0 ≤ M := by positivity
  have h3 : ∫⁻ q, ENNReal.ofReal (Real.sqrt (2 ^ n * K q)) ∂μ ≤ ENNReal.ofReal M := by
    refine approx_sqrt (hKi.const_mul _) (fun q => mul_nonneg (by positivity) (hK0 q)) hM0 ?_
    rw [integral_const_mul, hM, mul_pow]
    refine mul_le_mul ?_ hKb (integral_nonneg hK0) (by positivity)
    exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
  calc ∫⁻ p in B, ENNReal.ofReal |iteratedDeriv n (fun θ' => F ℓ (rotPt p θ')) θ| ∂μ
      ≤ ∫⁻ p in B, G (T p) ∂μ := setLIntegral_mono' hBm h1
    _ = ∫⁻ q, G q ∂(μ.restrict B).map T := (lintegral_map' hGm' hTm.aemeasurable).symm
    _ ≤ ∫⁻ q, G q ∂((2 : ℝ≥0∞) • μ) := lintegral_mono' hdom le_rfl
    _ = 2 * (ENNReal.ofReal c * ∫⁻ q, ENNReal.ofReal (Real.sqrt (2 ^ n * K q)) ∂μ) := by
        rw [lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul]
    _ ≤ 2 * (ENNReal.ofReal c * ENNReal.ofReal M) := by gcongr
    _ = ENNReal.ofReal (4 * (18 * (n + 1) ^ 2 / ρ) ^ n * M) := by
        rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          hc]
        congr 1; ring

/-- Collecting the constants. -/
private theorem approx_const {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁) : ∃ C' : ℝ, 1 ≤ C' ∧
    ∀ (u r Λ₀ : ℝ) (n : ℕ), 2 ≤ u → 0 < r → r ≤ 1 → 0 ≤ Λ₀ →
      4 * (18 * ((n : ℝ) + 1) ^ 2 / (u ^ (-C₁) / 100)) ^ n *
        (2 ^ n * ((n + 1) * (2 * C * (n + 1) / r) ^ (2 * n) * Λ₀)) ≤
      C' * Λ₀ * (u * (n + 2) / r) ^ (C' * n) := by
  set a := 14400 * C ^ 2 with ha
  have ha1 : 1 ≤ a := by nlinarith
  set c := Real.logb 2 a with hc
  have hc0 : 0 ≤ c := Real.logb_nonneg one_lt_two ha1
  have h2c : (2 : ℝ) ^ c = a := Real.rpow_logb two_pos (by norm_num) (by linarith)
  refine ⟨c + 7 + C₁, by linarith, fun u r Λ₀ n hu hr hr1 hΛ => ?_⟩
  set x := u * (n + 2) / r with hx
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN : (n : ℝ) + 1 ≤ x := by
    rw [hx, le_div_iff₀ hr]; nlinarith
  have hux : u ≤ x := by
    rw [hx, le_div_iff₀ hr]; nlinarith
  have hrx : 1 / r ≤ x := by
    rw [hx]; exact div_le_div_of_nonneg_right (by nlinarith) hr.le
  have hx2 : 2 ≤ x := hu.trans hux
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have e1 : 4 * (18 * ((n : ℝ) + 1) ^ 2 / (u ^ (-C₁) / 100)) ^ n *
        (2 ^ n * ((n + 1) * (2 * C * (n + 1) / r) ^ (2 * n) * Λ₀)) =
      4 * Λ₀ * (((n : ℝ) + 1) * (a * (n + 1) ^ 4 * u ^ C₁ * (1 / r) ^ 2) ^ n) := by
    have : a * ((n : ℝ) + 1) ^ 4 * u ^ C₁ * (1 / r) ^ 2 =
        18 * ((n : ℝ) + 1) ^ 2 / (u ^ (-C₁) / 100) * 2 * (2 * C * (n + 1) / r) ^ 2 := by
      rw [Real.rpow_neg hu0.le, ha]
      field_simp
      ring
    rw [this, mul_pow, mul_pow, pow_mul]
    ring
  have b1 : (n : ℝ) + 1 ≤ x ^ n := by
    have h1 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hx2 n)
  have b2 : a * ((n : ℝ) + 1) ^ 4 * u ^ C₁ * (1 / r) ^ 2 ≤ x ^ (c + 6 + C₁) := by
    have h1 : x ^ (c + 6 + C₁) = x ^ c * x ^ 4 * x ^ C₁ * x ^ 2 := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    rw [h1]
    have h3 : a ≤ x ^ c := by
      rw [← h2c]; exact Real.rpow_le_rpow two_pos.le hx2 hc0
    have h4 : u ^ C₁ ≤ x ^ C₁ := Real.rpow_le_rpow hu0.le hux hC₁.le
    have h5 : 0 ≤ u ^ C₁ := Real.rpow_nonneg hu0.le _
    gcongr
  rw [e1]
  have hr0 : 0 < 1 / r := by positivity
  have h5 : 0 ≤ u ^ C₁ := Real.rpow_nonneg hu0.le _
  have b3 : ((n : ℝ) + 1) * (a * (n + 1) ^ 4 * u ^ C₁ * (1 / r) ^ 2) ^ n ≤
      x ^ ((c + 7 + C₁) * n) := by
    have h1 : x ^ ((c + 7 + C₁) * n) = x ^ n * (x ^ (c + 6 + C₁)) ^ n := by
      rw [← mul_pow, ← Real.rpow_one_add' hx0.le (by positivity), ← Real.rpow_mul_natCast hx0.le]
      congr 2; ring
    rw [h1]
    exact mul_le_mul b1 (pow_le_pow_left₀ (by positivity) b2 n) (by positivity) (by positivity)
  refine mul_le_mul ?_ b3 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) hΛ

end Bound

/-- (46.6) [eq:P40]: the `j`-th derivative of the output density along the rotation, integrated over
the pairs of `𝒷` and the labels, is at most `C Λ₀ (u (j + 2)/r)^{C j}`; the constant depends on `C₁`
only. With `r = e^{-u^{0.4}}` this is the displayed bound. -/
theorem circle_jet (C₁ : ℝ) (hC₁ : 0 < C₁) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type) [Fintype S]
    [DecidableEq S] (L : Type) [MeasurableSpace L] (u r Λ₀ : ℝ) (π : Measure L)
    (f F : L → (S → ℝ) → ℝ) (𝒷 : Set (L × ((S → ℝ) × (S → ℝ))))
    (Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ) (η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ),
    2 ≤ u → 0 < r → r ≤ 1 → IsCircle u C₁ r Λ₀ π f F 𝒷 Lf η → ∀ (j : ℕ) (θ : ℝ),
      |θ| ≤ u ^ (-C₁) / 200 →
      ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ 𝒷},
        ENNReal.ofReal |iteratedDeriv j (fun θ' => F ℓ (rotPt p θ')) θ|
          ∂(stdGauss S).prod (stdGauss S) ∂π ≤
        ENNReal.ofReal (C * Λ₀ * (u * (j + 2) / r) ^ (C * j)) := by
  obtain ⟨C, hC, hjet⟩ := semi_jet
  obtain ⟨C', hC', hc⟩ := approx_const hC hC₁
  refine ⟨C', hC', ?_⟩
  intro S _ _ L _ u r Λ₀ π f F 𝒷 Lf η hu hr hr1 h j θ hθ
  have := h.prior
  have hΛ : 0 ≤ Λ₀ := by
    obtain ⟨ℓ⟩ := nonempty_of_isProbabilityMeasure π
    exact (h.dens_le ℓ 0).1.trans (h.dens_le ℓ 0).2
  refine (lintegral_mono fun ℓ => (approx_label hC hjet hC₁ hu hr hr1 h j hθ ℓ).trans
    (ENNReal.ofReal_le_ofReal (hc u r Λ₀ j hu hr hr1 hΛ))).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### The angle as a function of the time -/

section Angle

open Filter Topology Metric Set

/-- `arccos (e^{-t})²` is analytic at `t = 0`: it is `4 arctan(√q)²` with
`q = (1 - e^{-t})/(1 + e^{-t})`. -/
private theorem approx_angle : ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 (1 / 32)) ∧
    (∀ z ∈ ball (0 : ℂ) (1 / 32), ‖A z‖ ≤ 32 * ‖z‖) ∧
    ∀ t : ℝ, 0 ≤ t → t < 1 / 32 → A t = ((Real.arccos (Real.exp (-t)) ^ 2 : ℝ) : ℂ) := by
  let F : ℕ → ℂ → ℂ := fun n q => (-1) ^ n * q ^ n / ((2 * n + 1 : ℕ) : ℂ)
  have hFb : ∀ (n : ℕ) (q : ℂ), q ∈ ball (0 : ℂ) (1 / 2) → ‖F n q‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n q hq
    rw [mem_ball_zero_iff] at hq
    simp only [F]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast]
    refine (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ 2 * n + 1))).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) hq.le n
  let B : ℂ → ℂ := fun q => ∑' n, F n q
  have hBd : DifferentiableOn ℂ B (ball 0 (1 / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm summable_geometric_two
      (fun n => by simp only [F]; fun_prop) isOpen_ball hFb
  have hBb : ∀ q ∈ ball (0 : ℂ) (1 / 2), ‖B q‖ ≤ 2 := fun q hq =>
    tsum_of_norm_bounded hasSum_geometric_two fun n => hFb n q hq
  let Q : ℂ → ℂ := fun z => (1 - Complex.exp (-z)) / (1 + Complex.exp (-z))
  have hden : ∀ z ∈ ball (0 : ℂ) (1 / 32), 1 ≤ ‖1 + Complex.exp (-z)‖ ∧ ‖Q z‖ ≤ 2 * ‖z‖ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 : ‖Complex.exp (-z) - 1‖ ≤ 2 * ‖z‖ := by
      have := Complex.norm_exp_sub_one_le (x := -z) (by rw [norm_neg]; linarith)
      rwa [norm_neg] at this
    have h2 : 1 ≤ ‖1 + Complex.exp (-z)‖ := by
      have h3 : (2 : ℂ) = (1 + Complex.exp (-z)) - (Complex.exp (-z) - 1) := by ring
      have h4 := norm_sub_le (1 + Complex.exp (-z)) (Complex.exp (-z) - 1)
      rw [← h3, Complex.norm_ofNat] at h4
      linarith
    refine ⟨h2, ?_⟩
    simp only [Q]
    rw [norm_div, norm_sub_rev]
    exact (div_le_self (norm_nonneg _) h2).trans h1
  have hQ : ∀ z ∈ ball (0 : ℂ) (1 / 32), Q z ∈ ball (0 : ℂ) (1 / 2) := by
    intro z hz
    have h1 := (hden z hz).2
    rw [mem_ball_zero_iff] at hz ⊢
    linarith
  have hQd : DifferentiableOn ℂ Q (ball 0 (1 / 32)) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz h0 => ?_
    have := (hden z hz).1
    rw [h0, norm_zero] at this
    linarith
  refine ⟨fun z => 4 * (Q z * B (Q z) ^ 2), ?_, fun z hz => ?_, fun t ht0 ht => ?_⟩
  · exact (hQd.mul ((hBd.comp hQd hQ).pow 2)).const_mul 4
  · have h1 := (hden z hz).2
    have h2 := hBb _ (hQ z hz)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have h3 : ‖B (Q z)‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
    linarith
  · set e := Real.exp (-t) with he
    have he0 : 0 < e := Real.exp_pos _
    have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    set q := (1 - e) / (1 + e) with hq
    have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
    have hQt : Q t = (q : ℂ) := by
      simp only [Q, hq, he]
      push_cast
      rfl
    have hq2 : q < 1 / 2 := by
      have := hQ t (by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht)
      rwa [hQt, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0] at this
    set y := Real.sqrt q with hy
    have hy2 : y ^ 2 = q := Real.sq_sqrt hq0
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hy1 : y < 1 := by nlinarith
    have h1 : Real.arccos e = 2 * Real.arctan y := by
      have h2 : e = Real.cos (2 * Real.arctan y) := by
        rw [Real.cos_two_mul, Real.cos_sq_arctan, hy2, hq]
        field_simp
        ring
      rw [h2]
      refine Real.arccos_cos ?_ ?_
      · have := Real.arctan_nonneg.2 hy0; linarith
      · have := Real.arctan_lt_pi_div_two y; linarith
    have h3 : (y : ℂ) * B q = (Real.arctan y : ℂ) := by
      have h4 := Complex.hasSum_arctan (z := (y : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hy0]; exact hy1)
      rw [← Complex.ofReal_arctan] at h4
      rw [← h4.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [F]
      rw [← hy2]
      push_cast
      ring
    have h5 : (4 : ℂ) * (q * B q ^ 2) = 4 * ((y : ℂ) * B q) ^ 2 := by
      rw [mul_pow, ← hy2]; push_cast; ring
    simp only [hQt]
    rw [h5, h3, h1]
    push_cast
    ring

/-- `arccos (e^{-t})² ≤ 32 t` for small `t`. -/
private theorem approx_angle_le {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1 / 32) :
    Real.arccos (Real.exp (-t)) ^ 2 ≤ 32 * t := by
  obtain ⟨A, -, hA, hAt⟩ := approx_angle
  have h1 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  have h := hA t (by rw [mem_ball_zero_iff, h1]; exact ht)
  rwa [hAt t h0 ht, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), h1] at h

/-- The interpolation deletes the powers of the angle up to the order `J` in the time. -/
private theorem approx_even {C : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hC : ∑ j : Fin J, |nodeC J j| ≤ C) {s : ℝ}
    (hs : 0 < s) (hy : 64 * (s * 2 ^ J) ≤ 1 / 2) {l : ℕ} (hl : 1 ≤ l) :
    |∑ j : Fin J, nodeC J j * Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))) ^ (2 * l)| ≤
      2 * C * (64 * (s * 2 ^ J)) ^ J := by
  obtain ⟨A, hAd, hAb, hAt⟩ := approx_angle
  set y := 64 * (s * 2 ^ J) with hydef
  have hy0 : 0 < y := by positivity
  set t : Fin J → ℝ := fun j => s * (1 + 2 ^ j.val) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => by simp only [ht]; positivity
  have hty : ∀ j, 64 * t j ≤ y := by
    intro j
    simp only [ht, hydef]
    have h1 : (1 : ℝ) + 2 ^ j.val ≤ 2 ^ J := by
      have h2 : (1 : ℝ) ≤ 2 ^ j.val := one_le_pow₀ one_le_two
      have h3 : (2 : ℝ) ^ (j.val + 1) ≤ 2 ^ J := pow_le_pow_right₀ one_le_two j.isLt
      rw [pow_succ] at h3
      linarith
    have := mul_le_mul_of_nonneg_left h1 hs.le
    linarith
  have ht1 : ∀ j, t j < 1 / 32 := fun j => by have := hty j; linarith
  let f : ℂ → ℂ := fun z => A z ^ l
  have hfd : DifferentiableOn ℂ f (ball 0 (1 / 32)) := hAd.pow l
  have hfb : ∀ z ∈ ball (0 : ℂ) (1 / 32), ‖f z‖ ≤ 1 := by
    intro z hz
    have h1 := hAb z hz
    rw [mem_ball_zero_iff] at hz
    simp only [f]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by linarith)
  have hf0 : f 0 = 0 := by
    have h1 := hAb 0 (mem_ball_self (by norm_num))
    rw [norm_zero, mul_zero] at h1
    simp only [f]
    rw [norm_le_zero_iff.1 h1, zero_pow (by omega)]
  have hsub : closedBall (0 : ℂ) (1 / 64) ⊆ ball 0 (1 / 32) :=
    closedBall_subset_ball (by norm_num)
  have hco : ∀ n, ‖iteratedDeriv n f 0‖ ≤ n.factorial * 64 ^ n := by
    intro n
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) n
      (by norm_num : (0 : ℝ) < 1 / 64)
      (DifferentiableOn.diffContOnCl (hfd.mono (closure_ball_subset_closedBall.trans hsub)))
      fun z hz => hfb z (hsub (sphere_subset_closedBall hz))
    refine h1.trans_eq ?_
    rw [one_div, inv_pow, div_inv_eq_mul, mul_one]
  let T : ℕ → ℂ := fun n =>
    ∑ j : Fin J, (nodeC J j : ℂ) * ((n.factorial : ℂ)⁻¹ • ((t j : ℂ) - 0) ^ n • iteratedDeriv n f 0)
  have hT : HasSum T (∑ j : Fin J, (nodeC J j : ℂ) * f (t j)) := by
    refine hasSum_sum fun j _ => HasSum.mul_left _ ?_
    refine Complex.hasSum_taylorSeries_on_ball hfd ?_
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (ht0 j)]
    exact ht1 j
  have hTe : ∀ n, T n = ((∑ j : Fin J, nodeC J j * t j ^ n : ℝ) : ℂ) *
      ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) := by
    intro n
    simp only [T, sub_zero, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hT0 : ∀ n < J, T n = 0 := by
    intro n hn
    rw [hTe]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [iteratedDeriv_zero, hf0, mul_zero, mul_zero]
    · have h1 : ∑ j : Fin J, nodeC J j * t j ^ n = 0 := by
        have h2 := (nodeC_moments hJ).2 n hn0 hn
        have h3 : ∑ j : Fin J, nodeC J j * t j ^ n =
            s ^ n * ∑ j : Fin J, nodeC J j * (1 + (2 : ℝ) ^ j.val) ^ n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [ht, mul_pow]; ring
        rw [h3, h2, mul_zero]
      rw [h1, Complex.ofReal_zero, zero_mul]
  have hTb : ∀ n, ‖T n‖ ≤ C * y ^ n := by
    intro n
    have h1 : |∑ j : Fin J, nodeC J j * t j ^ n| ≤ C * (y / 64) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        ((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
      rw [abs_mul, abs_of_nonneg (pow_nonneg (ht0 j) n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ht0 j) (by linarith [hty j]) n)
        (abs_nonneg _)
    have h2 : ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0‖ ≤ 64 ^ n := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
      exact hco n
    have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hC
    rw [hTe, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_pow]
    field_simp
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hC
  have hsh : HasSum (fun n => T (n + J)) (∑ j : Fin J, (nodeC J j : ℂ) * f (t j)) := by
    have h1 := (hasSum_nat_add_iff' J).2 hT
    rwa [Finset.sum_eq_zero fun n hn => hT0 n (Finset.mem_range.1 hn), sub_zero] at h1
  have hfin := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (C * y ^ J))
    (f := fun n => T (n + J)) fun n => by
      refine (hTb _).trans ?_
      rw [pow_add, mul_comm (y ^ n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hy n) (by positivity)
  rw [hsh.tsum_eq] at hfin
  have e : ∑ j : Fin J, (nodeC J j : ℂ) * f (t j) =
      ((∑ j : Fin J, nodeC J j * Real.arccos (Real.exp (-(t j))) ^ (2 * l) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f]
    rw [hAt _ (ht0 j) (ht1 j), pow_mul]
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hfin
  exact hfin.trans_eq (by ring)

end Angle

/-! ### Taylor's formula at one pair -/

section Taylor

open Filter Topology Set
open scoped ContDiff ENNReal

private theorem approx_taylor {φ : ℝ → ℝ} {ρ m θ : ℝ} (hφ : ContDiffOn ℝ ∞ φ (Ioo (-ρ) ρ))
    (hm : m < ρ) (hθ : |θ| ≤ m) (n : ℕ) :
    ENNReal.ofReal |φ θ - ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k φ 0 / k.factorial * θ ^ k| ≤
      ENNReal.ofReal (m ^ n) *
        ∫⁻ v in Icc (-m) m, ENNReal.ofReal |iteratedDeriv (n + 1) φ v| := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hθ
  rcases eq_or_ne θ 0 with rfl | h0
  · rw [Finset.sum_range_succ']
    simp
  have hθ' := abs_le.1 hθ
  have hsub : uIcc 0 θ ⊆ Icc (-m) m := uIcc_subset_Icc ⟨by linarith, hm0⟩ hθ'
  have hsub' : uIcc 0 θ ⊆ Ioo (-ρ) ρ := hsub.trans fun x hx => ⟨by linarith [hx.1], by
    linarith [hx.2]⟩
  have hu : UniqueDiffOn ℝ (uIcc 0 θ) := uniqueDiffOn_uIcc h0.symm
  have hd : ∀ (k : ℕ), ∀ x ∈ uIcc 0 θ,
      iteratedDerivWithin k φ (uIcc 0 θ) x = iteratedDeriv k φ x := by
    intro k x hx
    refine iteratedDerivWithin_eq_iteratedDeriv hu ?_ hx
    exact ((hφ x (hsub' hx)).contDiffAt (isOpen_Ioo.mem_nhds (hsub' hx))).of_le
      (by exact_mod_cast le_top)
  have h1 := taylor_integral_remainder (x := θ) (x₀ := 0) (n := n)
    ((hφ.mono hsub').of_le (by exact_mod_cast le_top))
  have h2 : taylorWithinEval φ n (uIcc 0 θ) 0 θ =
      ∑ k ∈ Finset.range (n + 1), iteratedDeriv k φ 0 / k.factorial * θ ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd k 0 left_mem_uIcc, sub_zero, smul_eq_mul]
    ring
  rw [← h2, h1, ← Real.eNorm_eq_ofReal_abs, intervalIntegral.intervalIntegral_eq_integral_uIoc,
    eNorm_smul]
  have h3 : ‖(if (0 : ℝ) ≤ θ then (1 : ℝ) else -1)‖ₑ = 1 := by split <;> simp
  rw [h3, one_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_uIoc fun v hv => ?_).trans
    (lintegral_mono_set (uIoc_subset_uIcc.trans hsub))
  have hv' := uIoc_subset_uIcc hv
  rw [hd _ v hv', eNorm_smul, ← Real.eNorm_eq_ofReal_abs]
  refine mul_le_mul_left ?_ _
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_div, Nat.abs_cast, abs_pow]
  refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)).trans ?_
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ n
  refine le_trans ?_ hθ
  rcases le_total 0 θ with h | h
  · rw [uIcc_of_le h] at hv'
    rw [abs_of_nonneg (by linarith [hv'.2]), abs_of_nonneg h]
    linarith [hv'.1]
  · rw [uIcc_of_ge h] at hv'
    rw [abs_of_nonpos (by linarith [hv'.1]), abs_of_nonpos h]
    linarith [hv'.2]

private theorem approx_parity (a : ℕ → ℝ) (θ : ℝ) (J : ℕ) :
    ((∑ k ∈ Finset.range (2 * J), a k * θ ^ k) + ∑ k ∈ Finset.range (2 * J), a k * (-θ) ^ k) / 2 =
      ∑ l ∈ Finset.range J, a (2 * l) * θ ^ (2 * l) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ _ (2 * J + 1), Finset.sum_range_succ _ (2 * J), Finset.sum_range_succ,
      ← ih, Even.neg_pow (by simp), Odd.neg_pow (by simp)]
    ring

/-- The interpolation error at one pair. -/
private theorem approx_pair {C : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hC1 : 1 ≤ C)
    (hC : ∑ j : Fin J, |nodeC J j| ≤ C) {s : ℝ} (hs : 0 < s) (hy : 64 * (s * 2 ^ J) ≤ 1 / 2)
    {φ : ℝ → ℝ} {ρ m : ℝ} (hφ : ContDiffOn ℝ ∞ φ (Ioo (-ρ) ρ)) (hm : m < ρ)
    (hθ : ∀ j : Fin J, Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))) ≤ m) :
    ENNReal.ofReal |(∑ j : Fin J, nodeC J j *
        ((φ (Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val))))) +
          φ (-Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))))) / 2)) - φ 0| ≤
      ENNReal.ofReal (2 * C * (64 * (s * 2 ^ J)) ^ J) *
          ∑ l ∈ Finset.range J, ENNReal.ofReal |iteratedDeriv (2 * l) φ 0| +
        ENNReal.ofReal C * (ENNReal.ofReal (m ^ (2 * J - 1)) *
          ∫⁻ v in Icc (-m) m, ENNReal.ofReal |iteratedDeriv (2 * J) φ v|) := by
  set Z := ENNReal.ofReal (m ^ (2 * J - 1)) *
          ∫⁻ v in Icc (-m) m, ENNReal.ofReal |iteratedDeriv (2 * J) φ v| with hZ
  rcases eq_or_ne Z ⊤ with hZt | hZt
  · rw [hZt, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne', add_top]
    exact le_top
  have hC0 : 0 ≤ C := by linarith
  set θ : Fin J → ℝ := fun j => Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))) with hθd
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => Real.arccos_nonneg _
  set y := 64 * (s * 2 ^ J) with hyd
  set a : ℕ → ℝ := fun k => iteratedDeriv k φ 0 / k.factorial with ha
  let R : ℝ → ℝ := fun x => φ x - ∑ k ∈ Finset.range (2 * J), a k * x ^ k
  have hR : ∀ x, |x| ≤ m → |R x| ≤ Z.toReal := by
    intro x hx
    have h1 := approx_taylor hφ hm hx (2 * J - 1)
    rw [show 2 * J - 1 + 1 = 2 * J by omega] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal hZt).1 h1
  have h1 : (∑ j : Fin J, nodeC J j * ((φ (θ j) + φ (-θ j)) / 2)) - φ 0 =
      (∑ l ∈ Finset.Ico 1 J, a (2 * l) * ∑ j : Fin J, nodeC J j * θ j ^ (2 * l)) +
        ∑ j : Fin J, nodeC J j * ((R (θ j) + R (-θ j)) / 2) := by
    have h2 : ∀ j, nodeC J j * ((φ (θ j) + φ (-θ j)) / 2) =
        (∑ l ∈ Finset.range J, a (2 * l) * (nodeC J j * θ j ^ (2 * l))) +
          nodeC J j * ((R (θ j) + R (-θ j)) / 2) := by
      intro j
      have h3 := approx_parity a (θ j) J
      have h4 : ∑ l ∈ Finset.range J, a (2 * l) * (nodeC J j * θ j ^ (2 * l)) =
          nodeC J j * ∑ l ∈ Finset.range J, a (2 * l) * θ j ^ (2 * l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4, ← h3]
      simp only [R]
      ring
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h5 : a (2 * 0) * ∑ j : Fin J, nodeC J j * θ j ^ (2 * 0) = φ 0 := by
      simp [ha, (nodeC_moments hJ).1]
    rw [h5]
    ring
  have h6 : |(∑ j : Fin J, nodeC J j * ((φ (θ j) + φ (-θ j)) / 2)) - φ 0| ≤
      2 * C * y ^ J * (∑ l ∈ Finset.range J, |iteratedDeriv (2 * l) φ 0|) + C * Z.toReal := by
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.Ico 1 J) (fun l hl => ?_) fun _ _ _ => by positivity)
      · rw [Finset.mem_Ico] at hl
        rw [abs_mul, mul_comm]
        refine mul_le_mul (approx_even hJ hC hs hy hl.1) ?_ (abs_nonneg _) (by positivity)
        simp only [ha]
        rw [abs_div, Nat.abs_cast]
        exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos _)
      · rw [Finset.mem_Ico] at hl; exact Finset.mem_range.2 hl.2
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        ((Finset.sum_mul _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg))
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have b1 := hR (θ j) (by rw [abs_of_nonneg (hθ0 j)]; exact hθ j)
      have b2 := hR (-θ j) (by rw [abs_neg, abs_of_nonneg (hθ0 j)]; exact hθ j)
      rw [abs_div, abs_two]
      have := abs_add_le (R (θ j)) (R (-θ j))
      linarith
  refine (ENNReal.ofReal_le_ofReal h6).trans ?_
  have hyp : 0 ≤ 2 * C * y ^ J := by positivity
  rw [ENNReal.ofReal_add (mul_nonneg hyp (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    (mul_nonneg hC0 ENNReal.toReal_nonneg), ENNReal.ofReal_mul hyp, ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_toReal hZt, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]

end Taylor

/-! ### The scales -/

section Scales

open Filter

private theorem approx_four : (4 : ℝ) ≤ Real.exp 2 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h6 := pow_le_pow_left₀ (by norm_num) h2e 2
  rw [← Real.exp_natCast_mul] at h6
  norm_num at h6 ⊢
  linarith

/-- The exponent of the main term: all errors are at most `K w^{17}`, with `w = u^{0.05}`. -/
private theorem approx_expo {C C' D a K w J ℓ : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hD : 0 < D)
    (ha0 : 0 < a) (hJ0 : 0 ≤ J) (hw1 : 1 ≤ w)
    (hK : K = 2 * C + 7 * a + a ^ 2 + C' + 1 + 2 * C' * a * (23 + 2 * a)) (hKw : K + 2 ≤ w)
    (hJw : J ≤ a * w) (hℓw : ℓ ≤ 20 * w) :
    2 * C + J + (6 * J + J * J - 10 * (D + 1) * w ^ 18) +
      (C' + w ^ 17 + (ℓ + (2 * J + 2) + w ^ 8) * (C' * (2 * J))) + 2 ≤
        -(2 * (D + 1) * w ^ 18) := by
  have hw0 : 0 < w := by linarith
  have hww : w ≤ w ^ 17 := le_self_pow₀ hw1 (by norm_num)
  have hw2 : w * w ≤ w ^ 17 := by rw [← pow_two]; exact pow_le_pow_right₀ hw1 (by norm_num)
  have w1 : (1 : ℝ) ≤ w ^ 17 := one_le_pow₀ hw1
  have f1 : J ≤ a * w ^ 17 := hJw.trans (mul_le_mul_of_nonneg_left hww ha0.le)
  have f2 : J * J ≤ a ^ 2 * w ^ 17 := by
    calc J * J ≤ (a * w) * (a * w) := mul_le_mul hJw hJw hJ0 (by positivity)
      _ = a ^ 2 * (w * w) := by ring
      _ ≤ a ^ 2 * w ^ 17 := mul_le_mul_of_nonneg_left hw2 (by positivity)
  have f3 : ℓ + (2 * J + 2) + w ^ 8 ≤ (23 + 2 * a) * w ^ 8 := by
    have g1 : w ≤ w ^ 8 := le_self_pow₀ hw1 (by norm_num)
    have g2 : a * w ≤ a * w ^ 8 := mul_le_mul_of_nonneg_left g1 ha0.le
    linarith
  have f4 : (ℓ + (2 * J + 2) + w ^ 8) * (C' * (2 * J)) ≤
      2 * C' * a * (23 + 2 * a) * w ^ 17 := by
    calc (ℓ + (2 * J + 2) + w ^ 8) * (C' * (2 * J))
        ≤ ((23 + 2 * a) * w ^ 8) * (C' * (2 * (a * w))) := by gcongr
      _ = 2 * C' * a * (23 + 2 * a) * w ^ 9 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by norm_num)) (by positivity)
  have f5 : (K + 2) * w ^ 17 ≤ w ^ 18 := by
    rw [pow_succ' w 17]
    exact mul_le_mul_of_nonneg_right hKw (by positivity)
  have f6 : 0 ≤ D * w ^ 18 := by positivity
  have f7 : 2 * C ≤ 2 * C * w ^ 17 := le_mul_of_one_le_right (by positivity) w1
  have f8 : C' ≤ C' * w ^ 17 := le_mul_of_one_le_right (by positivity) w1
  have f9 : K * w ^ 17 = 2 * C * w ^ 17 + 7 * (a * w ^ 17) + a ^ 2 * w ^ 17 + C' * w ^ 17 +
      w ^ 17 + 2 * C' * a * (23 + 2 * a) * w ^ 17 := by rw [hK]; ring
  have f10 : 0 < w ^ 18 := by positivity
  linarith

/-- The exponent of the exceptional term. -/
private theorem approx_expo_exc {C D w : ℝ} (hC : 1 ≤ C) (hw1 : 1 ≤ w)
    (hw : 2 * (D + 1) + 2 * C + 3 ≤ w) :
    (2 * C + 1) * Real.exp (-w ^ 40) * 4 ≤ Real.exp (-(2 * (D + 1) * w ^ 18)) := by
  have h1 : (2 * C + 1) * Real.exp (-w ^ 40) * 4 ≤
      Real.exp (2 * C + 1) * Real.exp (-w ^ 40) * Real.exp 2 := by
    have h2 : 2 * C + 1 ≤ Real.exp (2 * C + 1) := by linarith [Real.add_one_le_exp (2 * C + 1)]
    have h3 := approx_four
    gcongr
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have g1 : w * w ^ 18 ≤ w ^ 40 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hw1 (by norm_num)
  have g2 : (2 * (D + 1) + 2 * C + 3) * w ^ 18 ≤ w * w ^ 18 :=
    mul_le_mul_of_nonneg_right hw (by positivity)
  have g3 : 2 * C + 3 ≤ (2 * C + 3) * w ^ 18 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw1)
  linarith

/-- The main term of the error, with `w = u^{0.05}`. -/
private theorem approx_main {C C' D a K w u s : ℝ} {J : ℕ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hD : 0 < D)
    (ha0 : 0 < a) (hw1 : 1 ≤ w)
    (hK : K = 2 * C + 7 * a + a ^ 2 + C' + 1 + 2 * C' * a * (23 + 2 * a)) (hKw : K + 2 ≤ w)
    (hJw : (J : ℝ) ≤ a * w) (hu0 : 0 < u) (hℓw : Real.log u ≤ 20 * w)
    (h85 : u ^ (0.85 : ℝ) = w ^ 17) (h4 : u ^ (0.4 : ℝ) = w ^ 8) (hs : 0 < s)
    (hmain : s ^ J ≤ Real.exp (-(10 * (D + 1) * w ^ 18))) :
    2 * C * (J + 1) * (64 * (s * 2 ^ J)) ^ J *
      (C' * Real.exp (u ^ (0.85 : ℝ)) * (u * (2 * J + 2) / expR u) ^ (C' * (2 * J))) * 4 ≤
        Real.exp (-(2 * (D + 1) * w ^ 18)) := by
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hself : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h64 : (64 : ℝ) ^ J ≤ Real.exp (6 * J) := by
    have h1 : (64 : ℝ) ≤ Real.exp 6 := by
      have h6 := pow_le_pow_left₀ (by norm_num) h2e 6
      rw [← Real.exp_natCast_mul] at h6
      norm_num at h6 ⊢
      linarith
    refine (pow_le_pow_left₀ (by norm_num) h1 J).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have hJJ : ((2 : ℝ) ^ J) ^ J ≤ Real.exp ((J : ℝ) * J) := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) h2e _).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hyJ : (64 * (s * 2 ^ J)) ^ J ≤ Real.exp (6 * J + J * J - 10 * (D + 1) * w ^ 18) := by
    rw [mul_pow, mul_pow, sub_eq_add_neg, Real.exp_add, Real.exp_add]
    have := mul_le_mul h64 (mul_le_mul hmain hJJ (by positivity) (by positivity)) (by positivity)
      (by positivity)
    refine this.trans_eq (by ring)
  have hX : (u * (2 * J + 2) / expR u) ^ (C' * (2 * J)) ≤
      Real.exp ((Real.log u + (2 * J + 2) + w ^ 8) * (C' * (2 * J))) := by
    rw [Real.exp_mul]
    refine Real.rpow_le_rpow (div_nonneg (by positivity) (Real.exp_pos _).le) ?_ (by positivity)
    rw [expR, h4, Real.exp_neg, div_inv_eq_mul, Real.exp_add, Real.exp_add, Real.exp_log hu0]
    have := hself (2 * (J : ℝ) + 2)
    gcongr
  have h1 : 2 * C * (J + 1) * (64 * (s * 2 ^ J)) ^ J *
      (C' * Real.exp (u ^ (0.85 : ℝ)) * (u * (2 * J + 2) / expR u) ^ (C' * (2 * J))) ≤
      Real.exp (2 * C) * Real.exp J * Real.exp (6 * J + J * J - 10 * (D + 1) * w ^ 18) *
        (Real.exp C' * Real.exp (w ^ 17) *
          Real.exp ((Real.log u + (2 * J + 2) + w ^ 8) * (C' * (2 * J)))) := by
    rw [h85]
    have e1 := hself (2 * C)
    have e2 := Real.add_one_le_exp (J : ℝ)
    have e3 := hself C'
    have e4 : 0 ≤ (u * (2 * J + 2) / expR u) ^ (C' * (2 * J)) :=
      Real.rpow_nonneg (div_nonneg (by positivity) (Real.exp_pos _).le) _
    gcongr
  refine (mul_le_mul h1 approx_four (by norm_num) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (approx_expo hC hC' hD ha0 hJ0 hw1 hK hKw hJw hℓw)

/-- The exponents of §46.3 at the scales of §46.1. -/
private theorem approx_scales {C C' D C₁ : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hD : 0 < D)
    (hC₁ : 0 < C₁) : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → 2 ≤ u ∧ 0 < expS u ∧ 1 ≤ expJ D u ∧
      64 * (expS u * 2 ^ expJ D u) ≤ 1 / 2 ∧
      Real.sqrt (64 * (expS u * 2 ^ expJ D u)) ≤ u ^ (-C₁) / 200 ∧
      2 * C * (expJ D u + 1) * (64 * (expS u * 2 ^ expJ D u)) ^ expJ D u *
          (C' * Real.exp (u ^ (0.85 : ℝ)) *
            (u * (2 * expJ D u + 2) / expR u) ^ (C' * (2 * expJ D u))) +
        (2 * C + 1) * Real.exp (-u ^ 2) ≤ Real.exp (-(2 * (D + 1) * expP u)) / 2 := by
  obtain ⟨c, u₁, hc, hsc⟩ := exposure_scales D hD
  set a := 20 * c with ha
  set K := 2 * C + 7 * a + a ^ 2 + C' + 1 + 2 * C' * a * (23 + 2 * a) with hK
  have ha0 : 0 < a := by positivity
  have hK0 : 0 < K := by positivity
  obtain ⟨u₂, hu₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 0.05)).eventually_ge_atTop
      (K + 2 * (D + 1) + 2 * C + 30 + 20 * (c + 2 * C₁)))
  refine ⟨max (max u₁ u₂) 2, fun u hu => ?_⟩
  have hu1 : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu2 : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu3 : 2 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hs, hΛ, hJ, hJl, hsJ⟩ := hsc u hu1
  have hw := hu₂ u hu2
  set w := u ^ (0.05 : ℝ) with hwd
  have hp : ∀ (n : ℕ) (x : ℝ), x = 0.05 * n → u ^ x = w ^ n := by
    intro n x hx
    rw [hx, Real.rpow_mul_natCast hu0.le]
  have hP : expP u = w ^ 18 := hp 18 _ (by norm_num)
  have h85 : u ^ (0.85 : ℝ) = w ^ 17 := hp 17 _ (by norm_num)
  have h4 : u ^ (0.4 : ℝ) = w ^ 8 := hp 8 _ (by norm_num)
  have h2 : u ^ 2 = w ^ 40 := by
    rw [← hp 40 2 (by norm_num)]; norm_num
  set ℓ := Real.log u with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hℓw : ℓ ≤ 20 * w := by
    have h := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 0.05)
    refine h.trans_eq ?_
    rw [← hwd]; ring
  have hw30 : 30 ≤ w := by
    have : 0 < 20 * (c + 2 * C₁) := by positivity
    linarith
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  have hwn : ∀ {m n : ℕ}, m ≤ n → w ^ m ≤ w ^ n := fun h => pow_le_pow_right₀ hw1 h
  set J := expJ D u with hJd
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJw : (J : ℝ) ≤ a * w := hJl.trans (by rw [ha]; nlinarith)
  -- the exponent `i`
  have hi : w ^ 17 ≤ expI u := by
    rw [expI, le_div_iff₀ hℓ0, hP]
    calc w ^ 17 * ℓ ≤ w ^ 17 * (20 * w) := mul_le_mul_of_nonneg_left hℓw (by positivity)
      _ = 20 * w ^ 18 := by ring
      _ ≤ 32 * w ^ 18 := by linarith [pow_pos hw0 18]
  have hw2 : w * w ≤ w ^ 17 := by rw [← pow_two]; exact hwn (by norm_num)
  have hww : w ≤ w ^ 17 := le_self_pow₀ hw1 (by norm_num)
  set y := 64 * (expS u * 2 ^ J) with hy
  have hy0 : 0 < y := by positivity
  have hyb : y ≤ (u ^ (-C₁) / 200) ^ 2 := by
    have h1 : (u ^ (-C₁)) ^ 2 = Real.exp (-(2 * C₁ * ℓ)) := by
      rw [← Real.rpow_mul_natCast hu0.le, Real.rpow_def_of_pos hu0]
      congr 1; push_cast; ring
    have h3 : (2560000 : ℝ) ≤ Real.exp 24 := by
      have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h6 := pow_le_pow_left₀ (by norm_num) h5 24
      rw [← Real.exp_natCast_mul] at h6
      norm_num at h6 ⊢
      linarith
    have h7 : 24 + (-expI u + c * ℓ) ≤ -(2 * C₁ * ℓ) := by
      have h8 : (c + 2 * C₁) * ℓ ≤ (c + 2 * C₁) * (20 * w) :=
        mul_le_mul_of_nonneg_left hℓw (by positivity)
      have h9 : (24 + 20 * (c + 2 * C₁)) * w ≤ w * w :=
        mul_le_mul_of_nonneg_right (by nlinarith) hw0.le
      nlinarith
    have h8 := Real.exp_le_exp.2 h7
    rw [Real.exp_add, ← h1] at h8
    have h9 : 2560000 * (expS u * 2 ^ J) ≤ Real.exp 24 * Real.exp (-expI u + c * ℓ) :=
      mul_le_mul h3 hsJ (by positivity) (by positivity)
    rw [div_pow, hy]
    linarith
  have hR0 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu0 _
  have hR1 : u ^ (-C₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  refine ⟨hu3, hs, hJ, hyb.trans ?_, Real.sqrt_le_iff.2 ⟨by positivity, hyb⟩, ?_⟩
  · rw [div_pow]; nlinarith
  -- the main factor
  have hΛ0 : 0 < Real.log (1 / expS u) := by
    have h1 := (abs_le.1 hΛ).1
    have h3 : c < w := by nlinarith
    linarith
  have hmain : expS u ^ J ≤ Real.exp (-(10 * (D + 1) * w ^ 18)) := by
    have h1 : 10 * (D + 1) * w ^ 18 ≤ J * Real.log (1 / expS u) := by
      rw [← hP, ← div_le_iff₀ hΛ0]; exact Nat.le_ceil _
    have h3 : expS u ^ J = Real.exp (-(J * Real.log (1 / expS u))) := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_natCast_mul, Real.exp_log hs]
    rw [h3]
    exact Real.exp_le_exp.2 (by linarith)
  have hfst : 2 * C * (J + 1) * y ^ J *
      (C' * Real.exp (u ^ (0.85 : ℝ)) * (u * (2 * J + 2) / expR u) ^ (C' * (2 * J))) ≤
      Real.exp (-(2 * (D + 1) * expP u)) / 4 := by
    rw [le_div_iff₀ (by norm_num), hP]
    refine approx_main hC hC' hD ha0 hw1 hK ?_ hJw hu0 hℓw h85 h4 hs hmain
    have : 0 < 20 * (c + 2 * C₁) := by positivity
    linarith
  have hsnd : (2 * C + 1) * Real.exp (-u ^ 2) ≤ Real.exp (-(2 * (D + 1) * expP u)) / 4 := by
    rw [le_div_iff₀ (by norm_num), hP, h2]
    refine approx_expo_exc hC hw1 ?_
    have : 0 < 20 * (c + 2 * C₁) := by positivity
    linarith
  linarith

end Scales

/-! ### Integration of the interpolation error -/

section Error

open Filter Topology Set ProbabilityTheory
open scoped ContDiff ENNReal

attribute [local instance] approx_prob

private theorem approx_diff {ψ : ℝ → ℝ} {v : ℝ} (h : ContDiffAt ℝ ∞ ψ v) (m : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv m ψ) v := by
  have h1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) ψ v := h.of_le (by exact_mod_cast le_top)
  have h2 := h1.differentiableAt_iteratedFDeriv (m := m) (by exact_mod_cast Nat.lt_succ_self m)
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.differentiableAt.comp v h2

/-- The derivatives along the rotation are jointly measurable. -/
private theorem approx_meas {W : Type*} [MeasurableSpace W] {B : Set W} (hB : MeasurableSet B)
    {ρ : ℝ} {Φ : W → ℝ → ℝ} (hΦ : Measurable fun q : W × ℝ => Φ q.1 q.2)
    (hs : ∀ w ∈ B, ContDiffOn ℝ ∞ (Φ w) (Ioo (-ρ) ρ)) (m : ℕ) :
    Measurable ((B ×ˢ Ioo (-ρ) ρ).indicator fun q : W × ℝ => iteratedDeriv m (Φ q.1) q.2) := by
  have hI : MeasurableSet (B ×ˢ Ioo (-ρ) ρ) := hB.prod measurableSet_Ioo
  induction m with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hΦ.indicator hI
  | succ m ih =>
    set G := (B ×ˢ Ioo (-ρ) ρ).indicator fun q : W × ℝ => iteratedDeriv m (Φ q.1) q.2 with hG
    let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hG1 : ∀ n, Measurable ((B ×ˢ Ioo (-ρ) ρ).indicator fun q : W × ℝ =>
        (e n)⁻¹ * (G (q.1, q.2 + e n) - G q)) := fun n =>
      (((ih.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub ih).const_mul
        _).indicator hI
    refine measurable_of_tendsto_metrizable hG1 (tendsto_pi_nhds.2 fun q => ?_)
    by_cases hq : q ∈ B ×ˢ Ioo (-ρ) ρ
    · simp only [indicator_of_mem hq]
      have h1 : ContDiffAt ℝ ∞ (Φ q.1) q.2 :=
        (hs _ hq.1 _ hq.2).contDiffAt (isOpen_Ioo.mem_nhds hq.2)
      have h2 : DifferentiableAt ℝ (iteratedDeriv m (Φ q.1)) q.2 :=
        approx_diff h1 m
      have h3 := h2.hasDerivAt.tendsto_slope_zero
      rw [← iteratedDeriv_succ] at h3
      have h4 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h5 : Tendsto e atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
        ⟨h4, Eventually.of_forall fun n => (by positivity : e n ≠ 0)⟩
      refine (h3.comp h5).congr' ?_
      have h6 : Tendsto (fun n => q.2 + e n) atTop (𝓝 q.2) := by
        simpa using h4.const_add q.2
      filter_upwards [h6.eventually (isOpen_Ioo.mem_nhds hq.2)] with n hn
      have hn' : (q.1, q.2 + e n) ∈ B ×ˢ Ioo (-ρ) ρ := ⟨hq.1, hn⟩
      rw [Function.comp_apply, hG, indicator_of_mem hn', indicator_of_mem hq, smul_eq_mul]
    · simp only [indicator_of_notMem hq]
      exact tendsto_const_nhds

/-- An integral over a set of pairs and labels, label by label. -/
private theorem approx_iter {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {π : Measure X}
    {μ : Measure Y} [SFinite μ] {B : Set (X × Y)} (hB : MeasurableSet B) {g : X × Y → ℝ≥0∞}
    (hg : Measurable (B.indicator g)) :
    ∫⁻ w in B, g w ∂π.prod μ = ∫⁻ x, ∫⁻ y in {y | (x, y) ∈ B}, g (x, y) ∂μ ∂π := by
  rw [← lintegral_indicator hB, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hBx : MeasurableSet {y | (x, y) ∈ B} := measurable_prodMk_left hB
  rw [← lintegral_indicator hBx]
  rfl

omit [DecidableEq S] in
/-- The interpolated density at the time `s` as an average over the second field of a pair. -/
private theorem approx_split {F : (S → ℝ) → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M)
    {s : ℝ} (hs : 0 < s) (J : ℕ) (x : S → ℝ) :
    ENNReal.ofReal |semi s (interp J s F) x - F x| ≤
      ∫⁻ y, ENNReal.ofReal |(∑ j : Fin J, nodeC J j *
        ((F (rotPt (x, y) (Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))))) +
          F (rotPt (x, y) (-Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val))))))) / 2)) -
            F (rotPt (x, y) 0)| ∂stdGauss S := by
  classical
  have hrm : ∀ (θ : ℝ), Measurable fun y : S → ℝ => F (rotPt (x, y) θ) := fun θ =>
    hF.comp (by unfold rotPt; fun_prop)
  have hri : ∀ θ : ℝ, Integrable (fun y : S → ℝ => F (rotPt (x, y) θ)) (stdGauss S) := fun θ =>
    Integrable.of_bound (hrm θ).aestronglyMeasurable M (Eventually.of_forall fun y => hM _)
  have hpos : ∀ j : ℕ, 0 ≤ s * 2 ^ j := fun j => by positivity
  have h1 : semi s (interp J s F) x =
      ∑ j : Fin J, nodeC J j * semi (s * (1 + 2 ^ j.val)) F x := by
    have h2 : ∀ j : Fin J, semi (s * (1 + 2 ^ j.val)) F = semi s (semi (s * 2 ^ j.val) F) := by
      intro j
      rw [(semi_basic hF hF hM hM hs.le (hpos j)).2.2.1]
      congr 1; ring
    simp_rw [h2]
    have hb := fun j : Fin J => semi_basic hF hF hM hM (hpos j) hs.le
    change ∫ z, interp J s F (Real.exp (-s) • x + z) ∂_ = _
    simp only [interp]
    have : IsProbabilityMeasure (Measure.pi fun _ : S =>
        gaussianReal 0 (Real.toNNReal ((1 - Real.exp (-(2 * s))) / 1))) := inferInstance
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      rfl
    · intro j _
      refine Integrable.const_mul (Integrable.of_bound (C := M) ?_ ?_) _
      · exact ((hb j).1.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun z => (hb j).2.1 _
  have h3 : ∀ j : Fin J, semi (s * (1 + 2 ^ j.val)) F x = _ := fun j =>
    semi_rotation hF hM (by positivity) x
  have h4 : F x = ∫ y, F (rotPt (x, y) 0) ∂stdGauss S := by
    have : ∀ y : S → ℝ, rotPt (x, y) 0 = x := fun y => by funext i; simp [rotPt]
    simp [this]
  have h5 : semi s (interp J s F) x - F x = ∫ y, ((∑ j : Fin J, nodeC J j *
        ((F (rotPt (x, y) (Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))))) +
          F (rotPt (x, y) (-Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val))))))) / 2)) -
            F (rotPt (x, y) 0)) ∂stdGauss S := by
    have hii : ∀ j : Fin J, Integrable (fun y => nodeC J j *
        ((F (rotPt (x, y) (Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))))) +
          F (rotPt (x, y) (-Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val))))))) / 2))
          (stdGauss S) := fun j => (((hri _).add (hri _)).div_const 2).const_mul _
    rw [integral_sub (integrable_finsetSum _ fun j _ => hii j) (hri 0), ← h4,
      integral_finsetSum _ fun j _ => hii j, h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h3 j]
  rw [h5, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  simp_rw [Real.eNorm_eq_ofReal_abs]

omit [DecidableEq S] in
/-- The error at the given scales. -/
private theorem approx_error {C C' : ℝ} (hC1 : 1 ≤ C) (hC : ∀ J : ℕ, ∑ j : Fin J, |nodeC J j| ≤ C)
    (hC' : 1 ≤ C') {L : Type} [MeasurableSpace L] {u C₁ r Λ₀ : ℝ} {π : Measure L}
    {f F : L → (S → ℝ) → ℝ} {𝒷 : Set (L × ((S → ℝ) × (S → ℝ)))}
    {Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ} {η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ}
    (hC₁ : 0 < C₁) (hu : 2 ≤ u) (hr : 0 < r) (hr1 : r ≤ 1) (h : IsCircle u C₁ r Λ₀ π f F 𝒷 Lf η)
    (hjet : ∀ (j : ℕ) (θ : ℝ), |θ| ≤ u ^ (-C₁) / 200 → ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ 𝒷},
        ENNReal.ofReal |iteratedDeriv j (fun θ' => F ℓ (rotPt p θ')) θ|
          ∂(stdGauss S).prod (stdGauss S) ∂π ≤
        ENNReal.ofReal (C' * Λ₀ * (u * (j + 2) / r) ^ (C' * j)))
    {J : ℕ} (hJ : 1 ≤ J) {s : ℝ} (hs : 0 < s) (hy : 64 * (s * 2 ^ J) ≤ 1 / 2)
    (hm : Real.sqrt (64 * (s * 2 ^ J)) ≤ u ^ (-C₁) / 200) :
    ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal |semi s (interp J s (F ℓ)) x - F ℓ x| ∂stdGauss S ∂π ≤
      ENNReal.ofReal (2 * C * (J + 1) * (64 * (s * 2 ^ J)) ^ J *
          (C' * Λ₀ * (u * (2 * J + 2) / r) ^ (C' * (2 * J))) +
        (2 * C + 1) * Real.exp (-u ^ 2)) := by
  classical
  have := h.prior
  have hu0 : 0 < u := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hR0 : 0 < u ^ (-C₁) := Real.rpow_pos_of_pos hu0 _
  have hR1 : u ^ (-C₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hΛ : 0 ≤ Λ₀ := by
    obtain ⟨ℓ⟩ := nonempty_of_isProbabilityMeasure π
    exact (h.dens_le ℓ 0).1.trans (h.dens_le ℓ 0).2
  set μ := (stdGauss S).prod (stdGauss S) with hμ
  set y := 64 * (s * 2 ^ J) with hyd
  have hy0 : 0 < y := by positivity
  set m := Real.sqrt y with hmd
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  set ρ := u ^ (-C₁) / 100 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hmρ : m < ρ := by rw [hρ]; linarith
  set θ : Fin J → ℝ := fun j => Real.arccos (Real.exp (-(s * (1 + 2 ^ j.val)))) with hθd
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => Real.arccos_nonneg _
  have hθm : ∀ j, θ j ≤ m := by
    intro j
    have h1 : (1 : ℝ) + 2 ^ j.val ≤ 2 ^ J := by
      have h2 : (1 : ℝ) ≤ 2 ^ j.val := one_le_pow₀ one_le_two
      have h3 : (2 : ℝ) ^ (j.val + 1) ≤ 2 ^ J := pow_le_pow_right₀ one_le_two j.isLt
      rw [pow_succ] at h3
      linarith
    have h2 : 64 * (s * (1 + 2 ^ j.val)) ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 hs.le
      linarith
    have h3 : 0 ≤ s * (1 + 2 ^ j.val) := by positivity
    refine Real.le_sqrt_of_sq_le ((approx_angle_le h3 (by linarith)).trans (by linarith))
  let Φ : L × ((S → ℝ) × (S → ℝ)) → ℝ → ℝ := fun w v => F w.1 (rotPt w.2 v)
  have hrot : ∀ v : ℝ, Measurable fun p : (S → ℝ) × (S → ℝ) => rotPt p v := fun v => by
    unfold rotPt; fun_prop
  have hΦ : Measurable fun q : (L × ((S → ℝ) × (S → ℝ))) × ℝ => Φ q.1 q.2 := by
    have h1 : Measurable fun q : (L × ((S → ℝ) × (S → ℝ))) × ℝ => rotPt q.1.2 q.2 := by
      unfold rotPt; fun_prop
    exact h.meas_out.comp ((measurable_fst.comp measurable_fst).prodMk h1)
  have hΦv : ∀ v, Measurable fun w => Φ w v := fun v =>
    hΦ.comp (measurable_id.prodMk measurable_const)
  have hsm : ∀ w ∈ 𝒷, ContDiffOn ℝ ∞ (Φ w) (Ioo (-ρ) ρ) := by
    intro w hw
    have hfm : Measurable (f w.1) := h.meas_dens.comp measurable_prodMk_left
    have hfB : ∀ x, |f w.1 x| ≤ Λ₀ := fun x => by
      rw [abs_of_nonneg (h.dens_le _ x).1]; exact (h.dens_le _ x).2
    obtain ⟨_, -, hj⟩ := semi_jet
    have hρ2 : 2 * ρ = u ^ (-C₁) / 50 := by rw [hρ]; ring
    have hh := h.hol _ hw
    have hb := h.bound _ hw
    rw [← hρ2] at hh hb
    exact (approx_point (θ := 0) hρ0 (by linarith) (by rw [abs_zero]; positivity) hh.2
      (fun z hz => (hb z hz).2) hh.1 (fun z hz => (hb z hz).1) w.2
      (hj S r Λ₀ (f w.1) hr hr1 hfm hfB).1 (φ := Φ w) fun v hv => h.rep _ hw v hv).1
  let D : ℕ → (L × ((S → ℝ) × (S → ℝ))) × ℝ → ℝ := fun k =>
    (𝒷 ×ˢ Ioo (-ρ) ρ).indicator fun q => iteratedDeriv k (Φ q.1) q.2
  have hDm : ∀ k, Measurable (D k) := fun k => approx_meas h.meas_set hΦ hsm k
  have hDe : ∀ k, ∀ w ∈ 𝒷, ∀ v ∈ Ioo (-ρ) ρ, D k (w, v) = iteratedDeriv k (Φ w) v :=
    fun k w hw v hv => indicator_of_mem (show (w, v) ∈ 𝒷 ×ˢ Ioo (-ρ) ρ from ⟨hw, hv⟩) _
  set X := C' * Λ₀ * (u * (2 * J + 2) / r) ^ (C' * (2 * J)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hint : ∀ k ≤ 2 * J, ∀ v, |v| ≤ m →
      ∫⁻ w in 𝒷, ENNReal.ofReal |D k (w, v)| ∂π.prod μ ≤ ENNReal.ofReal X := by
    intro k hk v hv
    have hvI : v ∈ Ioo (-ρ) ρ := abs_lt.1 (hv.trans_lt hmρ)
    have hgm : Measurable fun w => ENNReal.ofReal |D k (w, v)| :=
      (continuous_abs.measurable.comp
        ((hDm k).comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [approx_iter h.meas_set (hgm.indicator h.meas_set)]
    have h1 : ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ 𝒷}, ENNReal.ofReal |D k ((ℓ, p), v)| ∂μ ∂π =
        ∫⁻ ℓ, ∫⁻ p in {p | (ℓ, p) ∈ 𝒷},
          ENNReal.ofReal |iteratedDeriv k (fun θ' => F ℓ (rotPt p θ')) v| ∂μ ∂π := by
      refine lintegral_congr fun ℓ => setLIntegral_congr_fun
        (measurable_prodMk_left h.meas_set) fun p hp => ?_
      rw [hDe k (ℓ, p) hp v hvI]
    rw [h1]
    refine (hjet k v (hv.trans hm)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hk' : (k : ℝ) ≤ 2 * J := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : u * (k + 2) / r ≤ u * (2 * J + 2) / r := by gcongr
    have h3 : 1 ≤ u * (2 * J + 2) / r := by
      rw [le_div_iff₀ hr]; nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    exact (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le h3 (by gcongr))
  let E : L × ((S → ℝ) × (S → ℝ)) → ℝ := fun w =>
    (∑ j : Fin J, nodeC J j * ((Φ w (θ j) + Φ w (-θ j)) / 2)) - Φ w 0
  have hEm : Measurable E := (Finset.measurable_sum _ fun j _ =>
    (((hΦv _).add (hΦv _)).div_const 2).const_mul _).sub (hΦv 0)
  have hEm' : Measurable fun w => ENNReal.ofReal |E w| :=
    (continuous_abs.measurable.comp hEm).ennreal_ofReal
  -- the average over the pairs
  have hstart : ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal |semi s (interp J s (F ℓ)) x - F ℓ x| ∂stdGauss S ∂π ≤
      ∫⁻ w, ENNReal.ofReal |E w| ∂π.prod μ := by
    rw [lintegral_prod _ hEm'.aemeasurable]
    refine lintegral_mono fun ℓ => ?_
    have hEl : Measurable fun p => ENNReal.ofReal |E (ℓ, p)| := hEm'.comp measurable_prodMk_left
    rw [hμ, lintegral_prod _ hEl.aemeasurable]
    refine lintegral_mono fun x => ?_
    have hFl : Measurable (F ℓ) := h.meas_out.comp measurable_prodMk_left
    exact approx_split hFl (M := 3 * Λ₀)
      (fun x => by rw [abs_of_nonneg (h.out_le ℓ x).1]; exact (h.out_le ℓ x).2) hs J x
  -- on the pairs of `𝒷`
  have hon : ∫⁻ w in 𝒷, ENNReal.ofReal |E w| ∂π.prod μ ≤
      ENNReal.ofReal (2 * C * (J + 1) * y ^ J * X) := by
    have h1 : ∀ w ∈ 𝒷, ENNReal.ofReal |E w| ≤ ENNReal.ofReal (2 * C * y ^ J) *
          ∑ l ∈ Finset.range J, ENNReal.ofReal |D (2 * l) (w, 0)| +
        ENNReal.ofReal C * (ENNReal.ofReal (m ^ (2 * J - 1)) *
          ∫⁻ v in Icc (-m) m, ENNReal.ofReal |D (2 * J) (w, v)|) := by
      intro w hw
      have h2 := approx_pair hJ hC1 (hC J) hs hy (hsm w hw) hmρ hθm
      refine h2.trans_eq ?_
      congr 2
      · exact Finset.sum_congr rfl fun l _ => by
          rw [hDe _ w hw 0 ⟨by linarith, hρ0⟩]
      · congr 1
        exact setLIntegral_congr_fun measurableSet_Icc fun v hv => by
          rw [hDe _ w hw v ⟨by linarith [hv.1], by linarith [hv.2]⟩]
    have hDv : ∀ k v, Measurable fun w => ENNReal.ofReal |D k (w, v)| := fun k v =>
      (continuous_abs.measurable.comp
        ((hDm k).comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    have hD2 : Measurable fun q => ENNReal.ofReal |D (2 * J) q| := 
      (continuous_abs.measurable.comp (hDm _)).ennreal_ofReal
    refine (setLIntegral_mono' h.meas_set h1).trans ?_
    rw [lintegral_add_left ((Finset.measurable_sum _ fun l _ => hDv _ _).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun l _ => hDv _ _,
      lintegral_lintegral_swap hD2.aemeasurable]
    have h3 : ∑ l ∈ Finset.range J, ∫⁻ w in 𝒷, ENNReal.ofReal |D (2 * l) (w, 0)| ∂π.prod μ ≤
        ENNReal.ofReal (J * X) := by
      refine (Finset.sum_le_sum fun l hl => hint (2 * l)
        (by rw [Finset.mem_range] at hl; omega) 0 (by rw [abs_zero]; exact hm0)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    have h4 : ∫⁻ v in Icc (-m) m, ∫⁻ w in 𝒷, ENNReal.ofReal |D (2 * J) (w, v)| ∂π.prod μ ≤
        ENNReal.ofReal (X * (2 * m)) := by
      refine (setLIntegral_mono' measurableSet_Icc fun v hv =>
        hint (2 * J) le_rfl v (abs_le.2 hv)).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hX0]
      congr 1; ring
    refine (add_le_add (mul_le_mul_right h3 _)
      (mul_le_mul_right (mul_le_mul_right h4 _) _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h5 : m ^ (2 * J - 1) * m = y ^ J := by
      rw [← pow_succ, show 2 * J - 1 + 1 = 2 * J by omega, pow_mul, hmd, Real.sq_sqrt hy0.le]
    calc 2 * C * y ^ J * (J * X) + C * (m ^ (2 * J - 1) * (X * (2 * m)))
        = 2 * C * y ^ J * (J * X) + 2 * C * X * (m ^ (2 * J - 1) * m) := by ring
      _ = 2 * C * (J + 1) * y ^ J * X := by rw [h5]; ring
  -- off the pairs of `𝒷`
  have hoff : ∫⁻ w in 𝒷ᶜ, ENNReal.ofReal |E w| ∂π.prod μ ≤
      ENNReal.ofReal ((2 * C + 1) * Real.exp (-u ^ 2)) := by
    set ε := Real.exp (-u ^ 2) with hε
    have hΦ0 : ∀ w v, 0 ≤ Φ w v := fun w v => (h.out_le _ _).1
    have hex : ∀ v, |v| ≤ m → ∫⁻ w in 𝒷ᶜ, ENNReal.ofReal (Φ w v) ∂π.prod μ ≤
        ENNReal.ofReal ε := by
      intro v hv
      rw [approx_iter h.meas_set.compl (((hΦv v).ennreal_ofReal).indicator h.meas_set.compl)]
      exact h.exception v (hv.trans hm)
    have h1 : ∀ w, ENNReal.ofReal |E w| ≤ (∑ j : Fin J, ENNReal.ofReal |nodeC J j| *
        (ENNReal.ofReal (Φ w (θ j)) + ENNReal.ofReal (Φ w (-θ j)))) + ENNReal.ofReal (Φ w 0) := by
      intro w
      have h2 : |E w| ≤ (∑ j : Fin J, |nodeC J j| * (Φ w (θ j) + Φ w (-θ j))) + Φ w 0 := by
        refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (abs_of_nonneg (hΦ0 _ _)).le)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have a1 := hΦ0 w (θ j)
        have a2 := hΦ0 w (-θ j)
        rw [abs_of_nonneg (by linarith)]
        linarith
      refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
      have a3 : ∀ j, 0 ≤ |nodeC J j| * (Φ w (θ j) + Φ w (-θ j)) := fun j =>
        mul_nonneg (abs_nonneg _) (add_nonneg (hΦ0 _ _) (hΦ0 _ _))
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => a3 j) (hΦ0 _ _),
        ENNReal.ofReal_sum_of_nonneg fun j _ => a3 j]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_add (hΦ0 _ _) (hΦ0 _ _)]
    have hme : ∀ v, Measurable fun w => ENNReal.ofReal (Φ w v) := fun v => (hΦv v).ennreal_ofReal
    refine (lintegral_mono h1).trans ?_
    have hme2 : ∀ j : Fin J, Measurable fun w => ENNReal.ofReal |nodeC J j| *
        (ENNReal.ofReal (Φ w (θ j)) + ENNReal.ofReal (Φ w (-θ j))) := fun j =>
      ((hme _).add (hme _)).const_mul _
    rw [lintegral_add_right _ (hme 0), lintegral_finsetSum _ fun j _ => hme2 j]
    have h2 : ∀ j : Fin J, ∫⁻ w in 𝒷ᶜ, ENNReal.ofReal |nodeC J j| *
        (ENNReal.ofReal (Φ w (θ j)) + ENNReal.ofReal (Φ w (-θ j))) ∂π.prod μ ≤
        ENNReal.ofReal (|nodeC J j| * (2 * ε)) := by
      intro j
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hme _),
        ENNReal.ofReal_mul (abs_nonneg _), two_mul, ENNReal.ofReal_add (Real.exp_pos _).le
          (Real.exp_pos _).le]
      have a1 : |θ j| ≤ m := by rw [abs_of_nonneg (hθ0 j)]; exact hθm j
      exact mul_le_mul_right (add_le_add (hex _ a1) (hex _ (by rwa [abs_neg]))) _
    refine (add_le_add (Finset.sum_le_sum fun j _ => h2 j)
      (hex 0 (by rw [abs_zero]; exact hm0))).trans ?_
    have hε0 : 0 ≤ ε := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity, ← Finset.sum_mul,
      ← ENNReal.ofReal_add (by positivity) hε0]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (hC J) (by linarith : 0 ≤ 2 * ε)
    linarith
  refine hstart.trans ?_
  rw [← lintegral_add_compl _ h.meas_set]
  refine (add_le_add hon hoff).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end Error

/-- The first half of (46.5) [eq:P39], averaged over the labels, at the density bound
`e^{u^{0.85}}`. -/
theorem interp_accuracy (C₁ D : ℝ) (hC₁ : 0 < C₁) (hD : 0 < D) : ∃ u₀ : ℝ, ∀ (S : Type)
    [Fintype S] [DecidableEq S] (L : Type) [MeasurableSpace L] (u : ℝ) (π : Measure L)
    (f F : L → (S → ℝ) → ℝ) (𝒷 : Set (L × ((S → ℝ) × (S → ℝ))))
    (Lf : L × ((S → ℝ) × (S → ℝ)) → ℂ → ℂ) (η : L × ((S → ℝ) × (S → ℝ)) → ℂ → S → ℂ), u₀ ≤ u →
    IsCircle u C₁ (expR u) (Real.exp (u ^ (0.85 : ℝ))) π f F 𝒷 Lf η →
      ∫⁻ ℓ, ∫⁻ x, ENNReal.ofReal |semi (expS u) (interp (expJ D u) (expS u) (F ℓ)) x - F ℓ x|
        ∂stdGauss S ∂π ≤ ENNReal.ofReal (Real.exp (-(2 * (D + 1) * expP u)) / 2) := by
  obtain ⟨C', hC', hjet⟩ := circle_jet C₁ hC₁
  obtain ⟨C, hC1, hC⟩ := nodeC_abs
  obtain ⟨u₀, hu₀⟩ := approx_scales hC1 hC' hD hC₁
  refine ⟨u₀, fun S _ _ L _ u π f F 𝒷 Lf η hu h => ?_⟩
  obtain ⟨hu2, hs, hJ, hy, hm, hfin⟩ := hu₀ u hu
  have hr : 0 < expR u := Real.exp_pos _
  have hr1 : expR u ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (by linarith) _))
  exact (approx_error hC1 hC hC' hC₁ hu2 hr hr1 h
    (hjet S L u _ _ π f F 𝒷 Lf η hu2 hr hr1 h) hJ hs hy hm).trans (ENNReal.ofReal_le_ofReal hfin)

end AndersonEdge.Exposure
