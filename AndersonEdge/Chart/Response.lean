module

public import AndersonEdge.Chart.Ridge
public import AndersonEdge.Chart.Sketch

/-!
# The response of the exterior Schur complement, §29.3

The equations of `S = Bᵀ A⁻¹ B` and `v = Bᵀ A⁻¹ e_o` along a path of diagonal perturbations whose
velocity is close to `e_o` on boundary products, the rank-one formula, and the test of the boundary
products at the velocity `H`.
-/

@[expose] public section

open Matrix Filter Topology

noncomputable section

namespace AndersonEdge.Chart

/-! ### Euclidean and operator norms, §29.3 [sub:map-3] -/

private lemma response_vlen_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vlen v :=
  Real.sqrt_nonneg _

private lemma response_vlen_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vlen v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

private lemma response_vlen_sub {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    vlen (v - w) ≤ vlen v + vlen w := by
  simp only [response_vlen_eq, WithLp.toLp_sub]
  exact norm_sub_le _ _

private lemma response_vlen_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen (-v) = vlen v := by
  simp [vlen]

private lemma response_vlen_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    vlen (Pi.single i (1 : ℝ) : ι → ℝ) = 1 := by
  rw [vlen, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private lemma response_abs_le_vlen {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vlen v := by
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  rwa [Real.norm_eq_abs] at this

private lemma response_dot_self {ι : Type*} [Fintype ι] (v : ι → ℝ) : v ⬝ᵥ v = vlen v ^ 2 := by
  rw [vlen, Real.sq_sqrt (by positivity), dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma response_abs_dot_le {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    |v ⬝ᵥ w| ≤ vlen v * vlen w := by
  have h : ∀ v : ι → ℝ, v ⬝ᵥ w ≤ vlen v * vlen w := fun v => by
    simpa only [vlen, dotProduct, Real.norm_eq_abs, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v w
  refine abs_le.2 ⟨?_, h v⟩
  have := h (-v)
  rw [neg_dotProduct, response_vlen_neg] at this
  linarith

/-- A vector is bounded by testing it against all vectors. -/
private lemma response_vlen_le {ι : Type*} [Fintype ι] (w : ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y : ι → ℝ, |y ⬝ᵥ w| ≤ K * vlen y) : vlen w ≤ K := by
  have h1 := (le_abs_self _).trans (h w)
  rw [response_dot_self, sq] at h1
  rcases (response_vlen_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; exact hK
  · exact le_of_mul_le_mul_right h1 h0

private lemma response_opLe_of_dot {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (y : ι → ℝ) (z : κ → ℝ), |y ⬝ᵥ (A *ᵥ z)| ≤ K * vlen y * vlen z) : OpLe A K := by
  intro z
  refine response_vlen_le _ (mul_nonneg hK (response_vlen_nonneg z)) fun y => ?_
  exact (h y z).trans (le_of_eq (by ring))

private lemma response_dot_opLe {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ} {t : ℝ}
    (h : OpLe A t) (y : ι → ℝ) (z : κ → ℝ) : |y ⬝ᵥ (A *ᵥ z)| ≤ vlen y * (t * vlen z) :=
  (response_abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (h z) (response_vlen_nonneg _))

private lemma response_dot_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    (y : κ → ℝ) (u : ι → ℝ) : y ⬝ᵥ (Mᵀ *ᵥ u) = (M *ᵥ y) ⬝ᵥ u := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma response_opLe_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {t : ℝ} (ht : 0 ≤ t) (h : OpLe A t) : OpLe Aᵀ t := by
  refine response_opLe_of_dot _ ht fun y z => ?_
  rw [response_dot_transpose]
  exact (response_abs_dot_le _ _).trans
    (mul_le_mul_of_nonneg_right (h y) (response_vlen_nonneg z))

private lemma response_opLe_mono {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {s t : ℝ} (h : OpLe A s) (hst : s ≤ t) : OpLe A t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right hst (response_vlen_nonneg v))

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
private lemma response_opLe_hs {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    OpLe A (Real.sqrt (∑ i, ∑ k, ‖A i k‖ ^ 2)) := by
  intro v
  unfold vlen
  rw [← Real.sqrt_mul (by positivity), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have h : ‖(A *ᵥ v) i‖ ≤ ∑ k, ‖A i k‖ * ‖v k‖ := by
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
  calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ k, ‖A i k‖ * ‖v k‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma response_opLe_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) {W : ℝ}
    (hW : 0 ≤ W) (h : ∀ x, |w x| ≤ W) : OpLe (diagonal w) W := by
  intro v
  rw [vlen, vlen, ← Real.sqrt_sq hW, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  rw [mulVec_diagonal, norm_mul, mul_pow]
  gcongr
  rw [Real.norm_eq_abs]; exact h x

/-! ### The inverse along a path, §29.3 [sub:map-3] -/

private lemma response_hasDerivAt_inv {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : ℝ → Matrix σ σ ℝ} {D : Matrix σ σ ℝ} {t : ℝ} (hu : IsUnit (A t).det)
    (hd : ∀ x z, HasDerivAt (fun s => A s x z) (D x z) t) (x z : σ) :
    HasDerivAt (fun s => (A s)⁻¹ x z) (-((A t)⁻¹ * D * (A t)⁻¹) x z) t := by
  have hA : ContinuousAt A t :=
    continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (hd a b).continuousAt
  have hdet : ContinuousAt (fun s => (A s).det) t :=
    (continuous_id.matrix_det.continuousAt).comp hA
  have hinv : ContinuousAt (fun s => (A s)⁻¹) t := by
    refine (continuousAt_matrix_inv _ ?_).comp hA
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  have hne : ∀ᶠ s in 𝓝 t, IsUnit (A s).det := by
    filter_upwards [hdet.eventually_ne hu.ne_zero] with s hs using isUnit_iff_ne_zero.2 hs
  rw [hasDerivAt_iff_tendsto_slope]
  have hG : ∀ a b, Tendsto (fun s => (A s)⁻¹ a b) (𝓝[≠] t) (𝓝 ((A t)⁻¹ a b)) := fun a b =>
    ((continuousAt_pi.1 (continuousAt_pi.1 hinv a) b).tendsto).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s => -∑ b, (∑ a, (A s)⁻¹ x a * slope (fun r => A r a b) t s) *
      (A t)⁻¹ b z) (𝓝[≠] t) (𝓝 (-((A t)⁻¹ * D * (A t)⁻¹) x z)) := by
    simp only [Matrix.mul_apply]
    refine (tendsto_finsetSum _ fun b _ => ?_).neg
    refine Tendsto.mul_const _ (tendsto_finsetSum _ fun a _ => ?_)
    exact (hG x a).mul (hasDerivAt_iff_tendsto_slope.1 (hd a b))
  refine hlim.congr' ?_
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with s hs
  have e : (A s)⁻¹ - (A t)⁻¹ = -((A s)⁻¹ * (A s - A t) * (A t)⁻¹) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hs, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hu, Matrix.mul_one, neg_sub]
  have e' := congrFun (congrFun e x) z
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at e'
  rw [slope_def_field, e']
  simp only [slope_def_field]
  rw [neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_div_right_comm, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm

private lemma response_hasDerivAt_mul {ι κ μ ν : Type*} [Fintype κ] [Fintype μ]
    (L : Matrix ι κ ℝ) (R : Matrix μ ν ℝ) {M : ℝ → Matrix κ μ ℝ} {M' : Matrix κ μ ℝ} {t : ℝ}
    (h : ∀ a b, HasDerivAt (fun s => M s a b) (M' a b) t) (i : ι) (j : ν) :
    HasDerivAt (fun s => (L * M s * R) i j) ((L * M' * R) i j) t := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun b _ =>
    (HasDerivAt.fun_sum fun a _ => (h a b).const_mul _).mul_const _

private lemma response_hasDerivAt_form {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M : ℝ → Matrix ι κ ℝ} {M' : Matrix ι κ ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (y : ι → ℝ) (z : κ → ℝ) :
    HasDerivAt (fun s => y ⬝ᵥ (M s *ᵥ z)) (y ⬝ᵥ (M' *ᵥ z)) t := by
  simp only [dotProduct, mulVec]
  exact HasDerivAt.fun_sum fun i _ =>
    (HasDerivAt.fun_sum fun j _ => (h i j).mul_const _).const_mul _

private lemma response_single_mul {ι κ μ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ)
    (N : Matrix κ μ ℝ) (o : κ) (i : ι) (j : μ) :
    (M * single o o (1 : ℝ) * N) i j = M i o * N o j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single o]
  · rw [mul_single_apply_same, mul_one]
  · intro k _ hk
    rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · simp

private lemma response_mul_symm {σ β : Type*} [Fintype σ] [DecidableEq σ] {A : Matrix σ σ ℝ}
    (hs : Aᵀ = A) (B : Matrix σ β ℝ) (o : σ) (j : β) : (A⁻¹ * B) o j = (Bᵀ * A⁻¹) j o := by
  have : (Bᵀ * A⁻¹)ᵀ = A⁻¹ * B := by
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hs]
  rw [← this, transpose_apply]

private lemma response_form_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ] (y a : ι → ℝ)
    (b z : κ → ℝ) : y ⬝ᵥ (vecMulVec a b *ᵥ z) = (y ⬝ᵥ a) * (b ⬝ᵥ z) := by
  simp only [dotProduct, mulVec, vecMulVec_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma response_exp_le_three {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 3 := by
  refine (Real.exp_le_exp.2 hx).trans ?_
  have := Real.exp_bound' zero_le_one le_rfl (n := 2) two_pos
  norm_num [Finset.sum_range_succ] at this
  linarith

/-- Along a path with `A' = diag(H)`: if the products of the boundary columns test `H - e_o` with
error `e₁`, then `S` and `v` follow the solution of `Ṡ = -v vᵀ`, `v̇ = -g v`, §29.3 [sub:map-3]. -/
theorem response_ode {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] (A : ℝ → Matrix σ σ ℝ)
    (H : ℝ → σ → ℝ) (B : Matrix σ β ℝ) (o : σ) {T V g₁ e₁ : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hg₁ : g₁ * T ≤ 1) (he : 0 ≤ e₁) (he1 : e₁ ≤ 1)
    (hsym : ∀ t, |t| ≤ T → (A t)ᵀ = A t) (hunit : ∀ t, |t| ≤ T → IsUnit (A t).det)
    (hder : ∀ t, |t| ≤ T → ∀ x z, HasDerivAt (fun s => A s x z) (if x = z then H t x else 0) t)
    (hg : ∀ t, |t| ≤ T → |(A t)⁻¹ o o| ≤ g₁) (hV : vlen (schurV B (A 0) o) ≤ V)
    (hpair : ∀ t, |t| ≤ T →
      OpLe (Bᵀ * (A t)⁻¹ * (diagonal (H t) - single o o 1) * (A t)⁻¹ * B) e₁)
    (hmix : ∀ t, |t| ≤ T →
      vlen (fun e : β => (Bᵀ * (A t)⁻¹ * (diagonal (H t) - single o o 1) * (A t)⁻¹ :
        Matrix β σ ℝ) e o) ≤ e₁)
    {t : ℝ} (ht : |t| ≤ T) :
    let c := pathC fun s => (A s)⁻¹ o o
    OpLe (schurS B (A t) - (schurS B (A 0) - (∫ s in (0 : ℝ)..t, c s ^ 2) •
      vecMulVec (schurV B (A 0) o) (schurV B (A 0) o))) (20 * (1 + V) * e₁) ∧
    vlen (schurV B (A t) o - c t • schurV B (A 0) o) ≤ 20 * (1 + V) * e₁ := by
  intro c
  have h0 : |(0 : ℝ)| ≤ T := by simpa using hT
  have hg₁0 : 0 ≤ g₁ := (abs_nonneg _).trans (hg 0 h0)
  have hV0 : 0 ≤ V := (response_vlen_nonneg _).trans hV
  -- `g`, extended by its values at the endpoints, and its primitive
  set g : ℝ → ℝ := fun s => (A (max (-T) (min T s)))⁻¹ o o with hgdef
  have hcl : ∀ s, |max (-T) (min T s)| ≤ T := fun s =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclid : ∀ s, |s| ≤ T → max (-T) (min T s) = s := fun s hs => by
    rw [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
  have hG' : ∀ s, |s| ≤ T → ∀ a b, HasDerivAt (fun q => (A q)⁻¹ a b)
      ((-((A s)⁻¹ * diagonal (H s) * (A s)⁻¹)) a b) s := by
    intro s hs a b
    refine response_hasDerivAt_inv (hunit s hs) (fun x z => ?_) a b
    rw [diagonal_apply]
    exact hder s hs x z
  have hg_cont : Continuous g := by
    have : ContinuousOn (fun s => (A s)⁻¹ o o) (Set.Icc (-T) T) := fun s hs =>
      (hG' s (abs_le.2 hs) o o).continuousAt.continuousWithinAt
    exact this.comp_continuous (f := fun s => max (-T) (min T s)) (by fun_prop)
      fun s => abs_le.1 (hcl s)
  set I : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, g r with hIdef
  have hI' : ∀ s, HasDerivAt I (g s) s := fun s =>
    (hg_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.2 fun s => (hI' s).continuousAt
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hI_sub : ∀ a b, |b - a| ≤ T → |I b - I a| ≤ 1 := by
    intro a b hab
    have : I b - I a = ∫ r in a..b, g r :=
      intervalIntegral.integral_interval_sub_left (hg_cont.intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _)
    rw [this, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g₁) fun r _ => ?_).trans ?_
    · rw [Real.norm_eq_abs]; exact hg _ (hcl r)
    · exact (mul_le_mul_of_nonneg_left hab hg₁0).trans hg₁
  have hmem : ∀ a s : ℝ, |a| ≤ T → s ∈ Set.uIcc 0 a → |s| ≤ |a| ∧ |a - s| ≤ |a| := by
    intro a s _ hs
    rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2), abs_of_nonneg (sub_nonneg.2 h2)]
      exact ⟨h2, by linarith⟩
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2), abs_of_nonpos (sub_nonpos.2 h1)]
      exact ⟨by linarith, by linarith⟩
  have hc : ∀ s, |s| ≤ T → c s = Real.exp (-I s) := by
    intro s hs
    change Real.exp (-∫ r in (0 : ℝ)..s, (A r)⁻¹ o o) = _
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : |r| ≤ T := (hmem s r hs hr).1.trans hs
    simp only [hgdef, hclid r hr']
  have hgs : ∀ s, |s| ≤ T → g s = (A s)⁻¹ o o := fun s hs => by simp only [hgdef, hclid s hs]
  -- the data along the path
  set v : ℝ → β → ℝ := fun s => schurV B (A s) o with hvdef
  set E : ℝ → Matrix σ σ ℝ := fun s => diagonal (H s) - single o o 1 with hEdef
  set r : ℝ → β → ℝ := fun s e => (Bᵀ * (A s)⁻¹ * E s * (A s)⁻¹) e o with hrdef
  have hsplit : ∀ s, Bᵀ * ((A s)⁻¹ * diagonal (H s) * (A s)⁻¹) =
      Bᵀ * (A s)⁻¹ * E s * (A s)⁻¹ + Bᵀ * (A s)⁻¹ * single o o (1 : ℝ) * (A s)⁻¹ := by
    intro s
    have : diagonal (H s) = E s + single o o (1 : ℝ) := by simp [hEdef]
    rw [this]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hv' : ∀ s, |s| ≤ T → ∀ y : β → ℝ, HasDerivAt (fun q => y ⬝ᵥ v q)
      (-((A s)⁻¹ o o * (y ⬝ᵥ v s)) - y ⬝ᵥ r s) s := by
    intro s hs y
    have h1 : ∀ e, HasDerivAt (fun q => v q e) (-((A s)⁻¹ o o * v s e) - r s e) s := by
      intro e
      have h2 := response_hasDerivAt_mul Bᵀ (1 : Matrix σ σ ℝ) (hG' s hs) e o
      simp only [Matrix.mul_one] at h2
      refine h2.congr_deriv ?_
      rw [Matrix.mul_neg, Matrix.neg_apply, hsplit, Matrix.add_apply, response_single_mul]
      simp only [hrdef, hvdef, schurV]
      ring
    simp only [dotProduct]
    refine (HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) =>
      (h1 e).const_mul (y e)).congr_deriv ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  set E₁ : ℝ → Matrix β β ℝ := fun s => Bᵀ * (A s)⁻¹ * E s * (A s)⁻¹ * B with hE₁def
  have hS' : ∀ s, |s| ≤ T → ∀ y z : β → ℝ, HasDerivAt (fun q => y ⬝ᵥ (schurS B (A q) *ᵥ z))
      (-((y ⬝ᵥ v s) * (v s ⬝ᵥ z)) - y ⬝ᵥ (E₁ s *ᵥ z)) s := by
    intro s hs y z
    have hsymm : ((A s)⁻¹)ᵀ = (A s)⁻¹ := by rw [transpose_nonsing_inv, hsym s hs]
    have hM : Bᵀ * (-((A s)⁻¹ * diagonal (H s) * (A s)⁻¹)) * B =
        -(E₁ s + vecMulVec (v s) (v s)) := by
      have h3 : Bᵀ * (A s)⁻¹ * single o o (1 : ℝ) * (A s)⁻¹ * B = vecMulVec (v s) (v s) := by
        ext i j
        rw [Matrix.mul_assoc (Bᵀ * (A s)⁻¹ * single o o (1 : ℝ)), response_single_mul,
          vecMulVec_apply, response_mul_symm (hsym s hs)]
        rfl
      rw [Matrix.mul_neg, Matrix.neg_mul, hsplit, Matrix.add_mul, h3]
    have h4 := response_hasDerivAt_form
      (M := fun q => schurS B (A q))
      (M' := Bᵀ * (-((A s)⁻¹ * diagonal (H s) * (A s)⁻¹)) * B)
      (fun i j => response_hasDerivAt_mul Bᵀ B (hG' s hs) i j) y z
    refine h4.congr_deriv ?_
    rw [hM, neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, response_form_vecMulVec]
    ring
  -- the vector equation
  have hw : ∀ a, |a| ≤ T → vlen (v a - Real.exp (-I a) • v 0) ≤ 3 * e₁ := by
    intro a ha
    refine response_vlen_le _ (by positivity) fun y => ?_
    set ψ : ℝ → ℝ := fun s => Real.exp (I s - I a) * (y ⬝ᵥ v s - Real.exp (-I s) * (y ⬝ᵥ v 0))
      with hψ
    have hψ' : ∀ s ∈ Set.uIcc 0 a,
        HasDerivAt ψ (Real.exp (I s - I a) * (-(y ⬝ᵥ r s))) s := by
      intro s hs
      have hsT : |s| ≤ T := (hmem a s ha hs).1.trans ha
      have h1 := ((hI' s).sub_const (I a)).exp
      have h2 := ((hI' s).fun_neg.exp).mul_const (y ⬝ᵥ v 0)
      refine (h1.fun_mul ((hv' s hsT y).fun_sub h2)).congr_deriv ?_
      rw [hgs s hsT]
      ring
    have hbound : ∀ s ∈ Set.uIcc 0 a,
        ‖Real.exp (I s - I a) * (-(y ⬝ᵥ r s))‖ ≤ 3 * (vlen y * e₁) := by
      intro s hs
      have hsT : |s| ≤ T := (hmem a s ha hs).1.trans ha
      have h1 : |I s - I a| ≤ 1 := by
        refine hI_sub a s ?_
        rw [abs_sub_comm]
        exact (hmem a s ha hs).2.trans ha
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      refine mul_le_mul (response_exp_le_three ((le_abs_self _).trans h1)) ?_ (abs_nonneg _)
        (by norm_num)
      exact (response_abs_dot_le _ _).trans
        (mul_le_mul_of_nonneg_left (hmix s hsT) (response_vlen_nonneg _))
    have hmvt := (convex_uIcc (0 : ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hψ' s hs).hasDerivWithinAt) hbound Set.left_mem_uIcc Set.right_mem_uIcc
    have hψ0 : ψ 0 = 0 := by simp [hψ, hI0]
    have hψa : ψ a = y ⬝ᵥ (v a - Real.exp (-I a) • v 0) := by
      simp [hψ, dotProduct_sub, dotProduct_smul]
    rw [hψ0, hψa, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    refine hmvt.trans ?_
    have : 0 ≤ 3 * (vlen y * e₁) := by
      have := response_vlen_nonneg y
      positivity
    exact (mul_le_of_le_one_right this (ha.trans hT1)).trans (le_of_eq (by ring))
  have hv0 : vlen (v 0) ≤ V := hV
  have h3V : 3 * e₁ ≤ 20 * (1 + V) * e₁ := by
    refine mul_le_mul_of_nonneg_right ?_ he
    linarith
  refine ⟨?_, ?_⟩
  swap
  · rw [hc t ht]
    exact (hw t ht).trans h3V
  have hint : (∫ s in (0 : ℝ)..t, c s ^ 2) = ∫ s in (0 : ℝ)..t, Real.exp (-I s) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hc s ((hmem t s ht hs).1.trans ht)]
  rw [hint]
  refine response_opLe_of_dot _ (by positivity) fun y z => ?_
  set J : ℝ → ℝ := fun s => ∫ q in (0 : ℝ)..s, Real.exp (-I q) ^ 2 with hJdef
  have hJ' : ∀ s, HasDerivAt J (Real.exp (-I s) ^ 2) s := fun s =>
    (((Real.continuous_exp.comp hI_cont.neg).pow 2).integral_hasStrictDerivAt 0 s).hasDerivAt
  set d : ℝ → ℝ := fun s => y ⬝ᵥ (schurS B (A s) *ᵥ z) - y ⬝ᵥ (schurS B (A 0) *ᵥ z) +
    J s * ((y ⬝ᵥ v 0) * (v 0 ⬝ᵥ z)) with hddef
  have hdt : y ⬝ᵥ ((schurS B (A t) - (schurS B (A 0) - J t • vecMulVec (v 0) (v 0))) *ᵥ z) =
      d t := by
    rw [sub_mulVec, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      response_form_vecMulVec, smul_eq_mul]
    simp only [hddef]
    ring
  change |y ⬝ᵥ ((schurS B (A t) - (schurS B (A 0) - J t • vecMulVec (v 0) (v 0))) *ᵥ z)| ≤ _
  rw [hdt]
  set K := 20 * (1 + V) * e₁ * vlen y * vlen z with hK
  have hy0 := response_vlen_nonneg y
  have hz0 := response_vlen_nonneg z
  have hK0 : 0 ≤ K := by positivity
  set d' : ℝ → ℝ := fun s => -((y ⬝ᵥ v s) * (v s ⬝ᵥ z)) - y ⬝ᵥ (E₁ s *ᵥ z) +
    Real.exp (-I s) ^ 2 * ((y ⬝ᵥ v 0) * (v 0 ⬝ᵥ z)) with hd'def
  have hd' : ∀ s ∈ Set.uIcc 0 t, HasDerivAt d (d' s) s := by
    intro s hs
    have hsT : |s| ≤ T := (hmem t s ht hs).1.trans ht
    exact ((hS' s hsT y z).sub_const _).fun_add ((hJ' s).mul_const _)
  have hbound : ∀ s ∈ Set.uIcc 0 t, ‖d' s‖ ≤ K := by
    intro s hs
    have hsT : |s| ≤ T := (hmem t s ht hs).1.trans ht
    set a := Real.exp (-I s) with hadef
    set w := v s - a • v 0 with hwdef
    have hwle : vlen w ≤ 3 * e₁ := hw s hsT
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha3 : a ≤ 3 := by
      refine response_exp_le_three ?_
      have := hI_sub 0 s (by rwa [sub_zero])
      rw [hI0, sub_zero] at this
      exact (neg_le_abs _).trans this
    set p := y ⬝ᵥ w with hp
    set q := w ⬝ᵥ z with hq
    set α := y ⬝ᵥ v 0 with hα
    set β' := v 0 ⬝ᵥ z with hβ
    set γ := y ⬝ᵥ (E₁ s *ᵥ z) with hγ
    have h1 : y ⬝ᵥ v s = a * α + p := by
      rw [hp, hwdef, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have h2 : v s ⬝ᵥ z = a * β' + q := by
      rw [hq, hwdef, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have e : d' s = -(a * (α * q) + a * (β' * p) + p * q + γ) := by
      simp only [hd'def, ← hγ, ← hadef, h1, h2]; ring
    have hpb : |p| ≤ vlen y * (3 * e₁) :=
      (response_abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hwle hy0)
    have hqb : |q| ≤ 3 * e₁ * vlen z :=
      (response_abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hwle hz0)
    have hαb : |α| ≤ vlen y * V :=
      (response_abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hv0 hy0)
    have hβb : |β'| ≤ V * vlen z :=
      (response_abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hv0 hz0)
    have hγb : |γ| ≤ vlen y * (e₁ * vlen z) := response_dot_opLe (hpair s hsT) y z
    have t1 : |a * (α * q)| ≤ 3 * ((vlen y * V) * (3 * e₁ * vlen z)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      exact mul_le_mul ha3 (mul_le_mul hαb hqb (abs_nonneg _) (by positivity)) (by positivity)
        (by norm_num)
    have t2 : |a * (β' * p)| ≤ 3 * ((V * vlen z) * (vlen y * (3 * e₁))) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0]
      exact mul_le_mul ha3 (mul_le_mul hβb hpb (abs_nonneg _) (by positivity)) (by positivity)
        (by norm_num)
    have t3 : |p * q| ≤ (vlen y * (3 * e₁)) * (3 * e₁ * vlen z) := by
      rw [abs_mul]
      exact mul_le_mul hpb hqb (abs_nonneg _) (by positivity)
    have t4 : |-(a * (α * q) + a * (β' * p) + p * q + γ)| ≤
        |a * (α * q)| + |a * (β' * p)| + |p * q| + |γ| := by
      rw [abs_neg]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
    rw [Real.norm_eq_abs, e]
    refine t4.trans ((add_le_add (add_le_add (add_le_add t1 t2) t3) hγb).trans ?_)
    have hyz : 0 ≤ vlen y * vlen z * e₁ := by positivity
    have h5 : 18 * V + 9 * e₁ + 1 ≤ 20 * (1 + V) := by linarith
    calc 3 * ((vlen y * V) * (3 * e₁ * vlen z)) + 3 * ((V * vlen z) * (vlen y * (3 * e₁))) +
          (vlen y * (3 * e₁)) * (3 * e₁ * vlen z) + vlen y * (e₁ * vlen z)
        = (vlen y * vlen z * e₁) * (18 * V + 9 * e₁ + 1) := by ring
      _ ≤ (vlen y * vlen z * e₁) * (20 * (1 + V)) := mul_le_mul_of_nonneg_left h5 hyz
      _ = K := by rw [hK]; ring
  have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd' s hs).hasDerivWithinAt) hbound Set.left_mem_uIcc Set.right_mem_uIcc
  have hd0 : d 0 = 0 := by simp [hddef, hJdef]
  rw [hd0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans (mul_le_of_le_one_right hK0 (ht.trans hT1))

/-- The rank-one formula used for (29.9) [eq:P34]. -/
theorem schur_rank_one {σ β : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℝ)
    (B : Matrix σ β ℝ) (o : σ) {y : ℝ} (hs : Aᵀ = A) (hA : IsUnit A.det)
    (hy : 1 + y * A⁻¹ o o ≠ 0) :
    IsUnit (A + y • single o o 1).det ∧ schurS B (A + y • single o o 1) =
      schurS B A - (y / (1 + y * A⁻¹ o o)) • vecMulVec (schurV B A o) (schurV B A o) := by
  set G := A⁻¹ with hG
  set κ := y / (1 + y * G o o) with hκ
  have hinv : (A + y • single o o 1) * (G - κ • (G * single o o 1 * G)) = 1 := by
    have hAG : A * G = 1 := mul_nonsing_inv _ hA
    have hEGE : single o o (1 : ℝ) * G * single o o 1 = G o o • single o o 1 := by
      rw [single_mul_mul_single, smul_single]; simp
    have h1 : A * (G * single o o 1 * G) = single o o 1 * G := by
      rw [Matrix.mul_assoc G, ← Matrix.mul_assoc A, hAG, Matrix.one_mul]
    have h2 : single o o (1 : ℝ) * (G * single o o 1 * G) = G o o • (single o o 1 * G) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEGE, Matrix.smul_mul]
    have h3 : y - κ - y * κ * G o o = 0 := by rw [hκ]; field_simp; ring
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hAG, Matrix.mul_smul, h1, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]
    have : (1 : Matrix σ σ ℝ) - κ • (single o o 1 * G) +
        (y • (single o o 1 * G) - (y * κ * G o o) • (single o o 1 * G)) =
        1 + (y - κ - y * κ * G o o) • (single o o 1 * G) := by
      rw [sub_smul, sub_smul]; abel
    rw [this, h3, zero_smul, add_zero]
  refine ⟨isUnit_det_of_right_inverse hinv, ?_⟩
  unfold schurS
  rw [inv_eq_right_inv hinv, ← hG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 2
  ext i j
  have : Bᵀ * (G * single o o (1 : ℝ) * G) * B =
      (Bᵀ * G) * single o o (1 : ℝ) * (G * B) := by
    simp only [Matrix.mul_assoc]
  rw [this, response_single_mul, vecMulVec_apply, hG, response_mul_symm hs]
  rfl

/-- Restoring the two boundary slots by the right inverse of the sketch, §29.3 [sub:map-3]. -/
theorem slots_restore {σ β ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [Fintype ρ]
    (F : Matrix σ β ℝ) (Y : Matrix β ρ ℝ) (T : Matrix ρ β ℝ) (w h : σ → ℝ) {f t₀ e₂ θ θ' W : ℝ}
    (ht : 0 ≤ t₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (he : 0 ≤ e₂) (hf : OpLe F f) (hT : OpLe T t₀)
    (herr : OpLe (F - F * Y * T) e₂)
    (hw : ∀ x, |w x| ≤ W) (hpair : OpLe ((F * Y)ᵀ * diagonal w * (F * Y)) θ)
    (hmix : vlen ((F * Y)ᵀ *ᵥ fun x => w x * h x) ≤ θ') :
    OpLe (Fᵀ * diagonal w * F) (t₀ ^ 2 * θ + W * e₂ * (2 * f + 3 * e₂)) ∧
      vlen (Fᵀ *ᵥ fun x => w x * h x) ≤ t₀ * θ' + W * e₂ * vlen h := by
  have hθ' : 0 ≤ θ' := (response_vlen_nonneg _).trans hmix
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have h0 : ∀ v : β → ℝ, vlen v = 0 := fun v => by simp [vlen]
    refine ⟨fun v => ?_, ?_⟩
    · rw [h0, h0, mul_zero]
    · rw [h0]
      have := response_vlen_nonneg h
      positivity
  classical
  have hf0 : 0 ≤ f := by
    obtain ⟨b⟩ := hβ
    have := hf (Pi.single b 1)
    rw [response_vlen_single, mul_one] at this
    exact (response_vlen_nonneg _).trans this
  set P := F * Y * T with hPdef
  set E := F - P with hEdef
  set D := diagonal w with hDdef
  have hD : OpLe D W := response_opLe_diagonal w hW hw
  have hF : F = P + E := by rw [hEdef, add_sub_cancel]
  have hPz : ∀ z, vlen (P *ᵥ z) ≤ f * vlen z + e₂ * vlen z := by
    intro z
    have e : P *ᵥ z = F *ᵥ z - E *ᵥ z := by
      rw [hEdef, sub_mulVec, sub_sub_cancel]
    rw [e]
    exact (response_vlen_sub _ _).trans (add_le_add (hf z) (herr z))
  have hPmul : ∀ z, P *ᵥ z = (F * Y) *ᵥ (T *ᵥ z) := fun z => by rw [hPdef, mulVec_mulVec]
  have hwh : (fun x => w x * h x) = D *ᵥ h := by
    funext x; rw [hDdef, mulVec_diagonal]
  refine ⟨?_, ?_⟩
  · refine response_opLe_of_dot _ (by positivity) fun y z => ?_
    have hy0 := response_vlen_nonneg y
    have hz0 := response_vlen_nonneg z
    have e0 : y ⬝ᵥ ((Fᵀ * D * F) *ᵥ z) = (F *ᵥ y) ⬝ᵥ (D *ᵥ (F *ᵥ z)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, response_dot_transpose, mulVec_mulVec]
    have e1 : (F *ᵥ y) ⬝ᵥ (D *ᵥ (F *ᵥ z)) = (P *ᵥ y) ⬝ᵥ (D *ᵥ (P *ᵥ z)) +
        (P *ᵥ y) ⬝ᵥ (D *ᵥ (E *ᵥ z)) + (E *ᵥ y) ⬝ᵥ (D *ᵥ (F *ᵥ z)) := by
      have hy : F *ᵥ y = P *ᵥ y + E *ᵥ y := by rw [← add_mulVec, ← hF]
      have hz : F *ᵥ z = P *ᵥ z + E *ᵥ z := by rw [← add_mulVec, ← hF]
      rw [hy, add_dotProduct]
      conv_lhs => arg 1; rw [hz, mulVec_add, dotProduct_add]
    have e2 : (P *ᵥ y) ⬝ᵥ (D *ᵥ (P *ᵥ z)) =
        (T *ᵥ y) ⬝ᵥ (((F * Y)ᵀ * D * (F * Y)) *ᵥ (T *ᵥ z)) := by
      rw [hPmul, hPmul, ← mulVec_mulVec (T *ᵥ z) ((F * Y)ᵀ * D) (F * Y),
        ← mulVec_mulVec ((F * Y) *ᵥ (T *ᵥ z)) (F * Y)ᵀ D, response_dot_transpose]
    have b1 : |(P *ᵥ y) ⬝ᵥ (D *ᵥ (P *ᵥ z))| ≤ (t₀ * vlen y) * (θ * (t₀ * vlen z)) := by
      rw [e2]
      refine (response_dot_opLe hpair _ _).trans ?_
      exact mul_le_mul (hT y) (mul_le_mul_of_nonneg_left (hT z) hθ)
        (mul_nonneg hθ (response_vlen_nonneg _)) (mul_nonneg ht hy0)
    have b2 : |(P *ᵥ y) ⬝ᵥ (D *ᵥ (E *ᵥ z))| ≤
        (f * vlen y + e₂ * vlen y) * (W * (e₂ * vlen z)) := by
      refine (response_dot_opLe hD _ _).trans ?_
      exact mul_le_mul (hPz y) (mul_le_mul_of_nonneg_left (herr z) hW)
        (mul_nonneg hW (response_vlen_nonneg _)) (by positivity)
    have b3 : |(E *ᵥ y) ⬝ᵥ (D *ᵥ (F *ᵥ z))| ≤ (e₂ * vlen y) * (W * (f * vlen z)) := by
      refine (response_dot_opLe hD _ _).trans ?_
      exact mul_le_mul (herr y) (mul_le_mul_of_nonneg_left (hf z) hW)
        (mul_nonneg hW (response_vlen_nonneg _)) (mul_nonneg he hy0)
    rw [e0, e1]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add b1 b2) b3).trans ?_)
    have h5 : 0 ≤ 2 * (W * e₂ * e₂ * (vlen y * vlen z)) := by positivity
    refine le_of_sub_nonneg (h5.trans_eq ?_)
    ring
  · have hh := response_vlen_nonneg h
    rw [hwh]
    refine response_vlen_le _ (by positivity) fun y => ?_
    have hy0 := response_vlen_nonneg y
    have hy : F *ᵥ y = P *ᵥ y + E *ᵥ y := by rw [← add_mulVec, ← hF]
    have e2 : (P *ᵥ y) ⬝ᵥ (D *ᵥ h) = (T *ᵥ y) ⬝ᵥ ((F * Y)ᵀ *ᵥ (D *ᵥ h)) := by
      rw [hPmul, response_dot_transpose]
    rw [hwh] at hmix
    have b1 : |(P *ᵥ y) ⬝ᵥ (D *ᵥ h)| ≤ (t₀ * vlen y) * θ' := by
      rw [e2]
      exact (response_abs_dot_le _ _).trans
        (mul_le_mul (hT y) hmix (response_vlen_nonneg _) (mul_nonneg ht hy0))
    have b2 : |(E *ᵥ y) ⬝ᵥ (D *ᵥ h)| ≤ (e₂ * vlen y) * (W * vlen h) :=
      (response_abs_dot_le _ _).trans
        (mul_le_mul (herr y) (hD h) (response_vlen_nonneg _) (mul_nonneg he hy0))
    rw [response_dot_transpose, hy, add_dotProduct]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    ring

/-! ### Real fields in the complex estimates, §29.1 [sub:map-1] -/

private lemma response_vlen_cvec {ι : Type*} [Fintype ι] (v : ι → ℝ) : vlen (cvec v) = vlen v := by
  simp [vlen, cvec]

private lemma response_map_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    A.map Complex.ofRealHom *ᵥ cvec v = cvec (A *ᵥ v) := by
  ext i
  simp [cvec, mulVec, dotProduct]

private lemma response_opLe_of_map {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {t : ℝ} (h : OpLe (A.map Complex.ofRealHom) t) : OpLe A t := by
  intro v
  have := h (cvec v)
  rwa [response_map_mulVec, response_vlen_cvec, response_vlen_cvec] at this

private lemma response_vlen_re_im {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    vlen w ^ 2 = vlen (fun i => (w i).re) ^ 2 + vlen (fun i => (w i).im) ^ 2 := by
  unfold vlen
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private lemma response_opLe_map {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    {t : ℝ} (ht : 0 ≤ t) (h : OpLe A t) : OpLe (A.map Complex.ofRealHom) t := by
  intro v
  have hre : (fun i => ((A.map Complex.ofRealHom *ᵥ v) i).re) = A *ᵥ fun k => (v k).re := by
    funext i; simp [mulVec, dotProduct, Complex.re_sum]
  have him : (fun i => ((A.map Complex.ofRealHom *ᵥ v) i).im) = A *ᵥ fun k => (v k).im := by
    funext i; simp [mulVec, dotProduct, Complex.im_sum]
  have h1 : vlen (A.map Complex.ofRealHom *ᵥ v) ^ 2 ≤ (t * vlen v) ^ 2 := by
    rw [response_vlen_re_im, mul_pow, response_vlen_re_im v, hre, him, mul_add, ← mul_pow,
      ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (response_vlen_nonneg _) (h _) 2)
      (pow_le_pow_left₀ (response_vlen_nonneg _) (h _) 2)
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _))).1 h1

private lemma response_map_inv {σ : Type*} [Fintype σ] [DecidableEq σ] {A : Matrix σ σ ℝ}
    (h : IsUnit A.det) : (A.map Complex.ofRealHom)⁻¹ = A⁻¹.map Complex.ofRealHom := by
  refine inv_eq_right_inv ?_
  rw [← Matrix.map_mul, mul_nonsing_inv _ h, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma response_dirKin_map (n : ℕ) :
    dirKin ℂ n = (dirKin ℝ n).map Complex.ofRealHom := by
  ext x z
  simp only [dirKin, map_apply, of_apply]
  split_ifs <;> simp

private lemma response_bdry_map (n : ℕ) : bdry ℂ n = (bdry ℝ n).map Complex.ofRealHom := by
  ext x e
  simp only [bdry, map_apply, of_apply]
  split_ifs <;> simp

private lemma response_diag_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (diagonal fun x => (d : ℂ) + cvec X x / (Real.sqrt M : ℂ)) =
      (diagonal fun x => (d : ℝ) + X x / (Real.sqrt M : ℝ)).map Complex.ofRealHom := by
  rw [diagonal_map (map_zero _)]
  congr 1
  funext x
  simp [cvec]

private lemma response_pencil_map (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    chartPencil M d n (cvec X) = (chartPencil M d n X).map Complex.ofRealHom := by
  unfold chartPencil
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Matrix.map_sub _ (map_sub Complex.ofRealHom), ← response_dirKin_map,
    ← response_diag_map]
  rfl

private lemma response_neumann_map (M d : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) (X : Sq n → ℝ) :
    neumann M d n k (cvec X) = (neumann M d n k X).map Complex.ofRealHom := by
  obtain ⟨_, _, h⟩ := dirKin_inverse
  have hu := (h n hn).1
  have hR : neumann M d n k X = ∑ j ∈ Finset.range k, ((dirKin ℝ n)⁻¹ *
      diagonal fun x => (d : ℝ) + X x / (Real.sqrt M : ℝ)) ^ j * (dirKin ℝ n)⁻¹ := rfl
  have hC : neumann M d n k (cvec X) = ∑ j ∈ Finset.range k, ((dirKin ℂ n)⁻¹ *
      diagonal fun x => (d : ℂ) + cvec X x / (Real.sqrt M : ℂ)) ^ j * (dirKin ℂ n)⁻¹ := rfl
  rw [hC, hR, response_diag_map, response_dirKin_map, response_map_inv hu]
  change _ = Complex.ofRealHom.mapMatrix _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_mul]
  rfl

private lemma response_prodCols_map {n r : ℕ} (o : Sq n) (G : Matrix (Sq n) (Sq n) ℝ)
    (Y : Matrix (Bd n) (Fin r) ℝ) :
    prodCols o (G.map Complex.ofRealHom) (Y.map Complex.ofRealHom) =
      (prodCols o G Y).map Complex.ofRealHom := by
  have hM : G.map Complex.ofRealHom * bdry ℂ n * Y.map Complex.ofRealHom =
      (G * bdry ℝ n * Y).map Complex.ofRealHom := by
    rw [response_bdry_map, Matrix.map_mul, Matrix.map_mul]
  ext x ⟨p, j⟩
  simp only [prodCols, of_apply, map_apply]
  rw [hM]
  split_ifs
  · cases p <;> simp
  · simp

private lemma response_pencil_symm (M d : ℝ) (n : ℕ) (X : Sq n → ℝ) :
    (chartPencil M d n X)ᵀ = chartPencil M d n X := by
  unfold chartPencil
  rw [transpose_sub, diagonal_transpose]
  congr 1
  ext x z
  simp only [dirKin, transpose_apply, of_apply]
  rw [abs_sub_comm (z.1.val : ℤ), abs_sub_comm (z.2.val : ℤ)]
  by_cases h : x = z
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The boundary products test `H - e_o` with error `O(exp (-a u))` at every field with the form
bound and a sketch error `exp (-4 a u)`, §29.3 [sub:map-3]. -/
theorem chart_test (a₀ : ℝ) (ha : 1 < a₀) : ∃ Cn₀ : ℝ, ∀ Cn B Cr : ℝ, Cn₀ ≤ Cn → 0 ≤ B →
    ∃ C u₀ : ℝ, ∀ (u M d : ℝ) (N n r : ℕ), ChartPar B Cr u₀ u M d N n r →
    ∀ (o : Sq n) (X : Sq n → ℝ) (Y : Matrix (Bd n) (Fin r) ℝ), FormLe M d n (cvec X) (1 / 2) →
    SketchOK (2 * Real.exp (2 * accA a₀ * u)) (Real.exp (-(4 * accA a₀ * u)))
      (centerCols o (chartPencil M d n X)⁻¹) Y →
    let G := (chartPencil M d n X)⁻¹
    let E := diagonal (chartDir M d o ⌈Cn * u⌉₊ (ridgeEta a₀ u) Y X) - pointProj ℝ o
    OpLe ((bdry ℝ n)ᵀ * G * E * G * bdry ℝ n) (C * Real.exp (-(accA a₀ * u))) ∧
      vlen (fun e => ((bdry ℝ n)ᵀ * G * E * G) e o) ≤ C * Real.exp (-(accA a₀ * u)) := by
  obtain ⟨Cn₀, hclose⟩ := prodCols_close a₀ ha
  obtain ⟨C₁, hC₁, hinv⟩ := form_inverse
  refine ⟨Cn₀, fun Cn B Cr hCn hB => ?_⟩
  obtain ⟨u₁, hu₁⟩ := hclose Cn B Cr hCn hB
  refine ⟨10 + 8 * 1600 ^ 2 * C₁ + 3200 * C₁, max 1 u₁,
    fun u M d N n r hP o X Y hX hS => ?_⟩
  intro G Em
  have ha' : 10100 < accA a₀ := by unfold accA; linarith
  set a := accA a₀ with haa
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hP.large
  have hu0 : 0 ≤ u := by linarith
  have hau : 0 ≤ a * u := mul_nonneg (by linarith) hu0
  have hM : 0 < M := lt_of_lt_of_le one_pos hP.one_le
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := (Real.one_le_rpow hu1 (by linarith)).trans hP.fine
    exact_mod_cast this
  have hn0 : 0 < n := by have := hP.size_ge; omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn2 : (n : ℝ) ^ 2 ≤ 1600 * Real.exp (13 * u) := by
    have h1 : n ≤ 40 * N := by have := hP.size_le; omega
    have h2 : (N : ℝ) ≤ Real.sqrt M := by
      rw [hP.side]
      refine (Nat.floor_le (by positivity)).trans ?_
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
    have h3 : (n : ℝ) ≤ 40 * Real.sqrt M := by
      have : (n : ℝ) ≤ 40 * N := by exact_mod_cast h1
      linarith
    have h4 : M ≤ Real.exp (13 * u) := (Real.log_le_iff_le_exp hM).1 hP.log_le
    calc (n : ℝ) ^ 2 ≤ (40 * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
      _ = 1600 * M := by rw [mul_pow, Real.sq_sqrt hM.le]; norm_num
      _ ≤ _ := by gcongr
  set t₀ := 2 * Real.exp (2 * a * u) with ht₀
  have ht00 : 0 ≤ t₀ := by positivity
  set e₂ := Real.exp (-(4 * a * u)) with he₂
  have he₂0 : 0 ≤ e₂ := (Real.exp_pos _).le
  -- the inverse of the real pencil
  obtain ⟨hdetC, hopC, -⟩ := hinv n M d (cvec X) hn0 hM hX
  have hdet : IsUnit (chartPencil M d n X).det := by
    rw [response_pencil_map] at hdetC
    change IsUnit (Complex.ofRealHom.mapMatrix (chartPencil M d n X)).det at hdetC
    rw [← RingHom.map_det] at hdetC
    exact isUnit_iff_ne_zero.2 fun h0 => hdetC.ne_zero (by rw [h0, map_zero])
  have hGmap : (chartPencil M d n (cvec X))⁻¹ = G.map Complex.ofRealHom := by
    rw [response_pencil_map, response_map_inv hdet]
  have hG : OpLe G (C₁ * (n : ℝ) ^ 2) := response_opLe_of_map (hGmap ▸ hopC)
  have hGsym : Gᵀ = G := by
    change ((chartPencil M d n X)⁻¹)ᵀ = _
    rw [transpose_nonsing_inv, response_pencil_symm]
  -- the sketch
  obtain ⟨T, s₁, s₂, hY1, hT1, hs, herr⟩ := hS
  have hs₂ : 0 ≤ s₂ := by
    have h := hT1 (Pi.single ((0, ⟨0, hn0⟩) : Bd n) 1)
    rw [response_vlen_single, mul_one] at h
    exact (response_vlen_nonneg _).trans h
  have hY : OpLe Y t₀ := response_opLe_mono hY1 (by linarith)
  have hT : OpLe T t₀ := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      intro v
      have : vlen (T *ᵥ v) = 0 := by simp [vlen]
      rw [this]
      exact mul_nonneg ht00 (response_vlen_nonneg _)
    · have hs₁ : 0 ≤ s₁ := by
        have h := hY1 (Pi.single ⟨0, hr⟩ 1)
        rw [response_vlen_single, mul_one] at h
        exact (response_vlen_nonneg _).trans h
      exact response_opLe_mono hT1 (by linarith)
  -- the two product lists
  set k := ⌈Cn * u⌉₊ with hk
  set η := ridgeEta a₀ u with hη
  have hη0 : 0 < η := Real.exp_pos _
  set J₀ := prodCols o (neumann M d n k X) Y with hJ₀
  set J := prodCols o G Y with hJ
  set δ := Real.exp (-(24 * a * u)) with hδ
  have hJJ : OpLe (J₀ - J) δ := by
    have hP' : ChartPar B Cr u₁ u M d N n r :=
      { hP with large := (le_max_right _ _).trans hP.large }
    obtain ⟨-, h⟩ := hu₁ u M d N n r hP' o (cvec X) (Y.map Complex.ofRealHom) hX
      (response_opLe_map ht00 hY)
    have e : prodCols o (neumann M d n k (cvec X)) (Y.map Complex.ofRealHom) -
        prodCols o (chartPencil M d n (cvec X))⁻¹ (Y.map Complex.ofRealHom) =
        (J₀ - J).map Complex.ofRealHom := by
      rw [response_neumann_map M d hn0, hGmap, response_prodCols_map, response_prodCols_map,
        Matrix.map_sub _ (map_sub Complex.ofRealHom)]
    rw [← hk, e] at h
    exact response_opLe_of_map h
  -- the velocity and its test
  set Pr := ridgeProj η J₀ with hPr
  set H := chartDir M d o k η Y X with hH
  set w : Sq n → ℝ := H - Pi.single o 1 with hwdef
  have hHP : H = Pr *ᵥ Pi.single o 1 := by
    rw [mulVec_single_one]
    rfl
  have hEm : Em = diagonal w := by
    change diagonal H - single o o 1 = _
    rw [← diagonal_single, diagonal_sub]
    rfl
  obtain ⟨-, hPr1, hPr2, -⟩ := ridgeProj_bounds hη0 J₀
  have heo : vlen (Pi.single o (1 : ℝ) : Sq n → ℝ) = 1 := response_vlen_single o
  have hwv : vlen w ≤ 2 := by
    refine (response_vlen_sub _ _).trans ?_
    have h1 : vlen H ≤ 1 := by
      rw [hHP]
      exact (hPr1 _).trans (by rw [heo, one_mul])
    rw [heo]
    linarith
  have hoo : InCenter o o := by
    unfold InCenter
    simp
  have hwsupp : ∀ x, ¬ InCenter o x → w x = 0 := by
    intro x hx
    have hxo : x ≠ o := fun h => hx (h ▸ hoo)
    have hrow : ∀ p, J₀ x p = 0 := fun p => by
      simp only [hJ₀, prodCols, of_apply, ite_eq_right hx]
    have h1 : H x = 0 := by
      change Pr x o = 0
      rw [hPr]
      unfold ridgeProj
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun q _ => by rw [hrow, zero_mul], zero_mul]
    simp [hwdef, h1, hxo]
  set z := Jᵀ *ᵥ w with hz
  have hzle : vlen z ≤ η := by
    have e : z = J₀ᵀ *ᵥ w - (J₀ - J)ᵀ *ᵥ w := by
      rw [hz, transpose_sub, sub_mulVec, sub_sub_cancel]
    have e' : J₀ᵀ *ᵥ w = -((J₀ᵀ * (1 - Pr)) *ᵥ Pi.single o 1) := by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, ← hHP, hwdef, ← mulVec_neg, neg_sub]
    have h1 : vlen (J₀ᵀ *ᵥ w) ≤ η / 2 := by
      rw [e', response_vlen_neg]
      exact (hPr2 _).trans (by rw [heo, mul_one])
    have h2 : vlen ((J₀ - J)ᵀ *ᵥ w) ≤ δ * 2 :=
      (response_opLe_transpose (Real.exp_pos _).le hJJ w).trans
        (mul_le_mul_of_nonneg_left hwv (Real.exp_pos _).le)
    have h3 : 4 * δ ≤ η := by
      have h4 : δ = η * Real.exp (-(14 * a * u)) := by
        rw [hδ, hη, ridgeEta, ← haa, ← Real.exp_add]; congr 1; ring
      have h5 : 4 * Real.exp (-(14 * a * u)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        have h6 := Real.add_one_le_exp (14 * a * u)
        have h7 : a * 1 ≤ a * u := mul_le_mul_of_nonneg_left hu1 (by linarith)
        linarith
      have h8 := mul_le_mul_of_nonneg_left h5 hη0.le
      rw [h4]; linarith
    rw [e]
    exact (response_vlen_sub _ _).trans (by linarith)
  -- the boundary columns on the central square
  set F := centerCols o G with hF
  set h : Sq n → ℝ := fun x => G x o with hhdef
  have hFin : ∀ x e, InCenter o x → F x e = (G * bdry ℝ n) x e := fun x e hx => by
    simp only [hF, centerCols, of_apply, ite_eq_left hx]
  have hFY : ∀ x i, InCenter o x → (F * Y) x i = (G * bdry ℝ n * Y) x i := fun x i hx => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun e _ => by rw [hFin x e hx]
  have hGB : (bdry ℝ n)ᵀ * G = (G * bdry ℝ n)ᵀ := by rw [transpose_mul, hGsym]
  have hpairE : (bdry ℝ n)ᵀ * G * Em * G * bdry ℝ n = Fᵀ * diagonal w * F := by
    have e1 : (bdry ℝ n)ᵀ * G * Em * G * bdry ℝ n =
        (G * bdry ℝ n)ᵀ * diagonal w * (G * bdry ℝ n) := by
      rw [hEm, hGB]; simp only [Matrix.mul_assoc]
    rw [e1]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_diagonal, mul_diagonal, transpose_apply, transpose_apply]
    by_cases hx : InCenter o x
    · rw [hFin x i hx, hFin x j hx]
    · simp [hwsupp x hx]
  have hmixE : (fun e => ((bdry ℝ n)ᵀ * G * Em * G) e o) = Fᵀ *ᵥ fun x => w x * h x := by
    funext e
    rw [hEm, hGB, Matrix.mul_apply]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_diagonal, transpose_apply, transpose_apply]
    by_cases hx : InCenter o x
    · rw [hFin x e hx, mul_assoc]
    · simp [hwsupp x hx]
  have hzpair : ∀ i j, ((F * Y)ᵀ * diagonal w * (F * Y)) i j = z (some i, j) := by
    intro i j
    rw [hz, Matrix.mul_apply]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_diagonal, transpose_apply, transpose_apply]
    by_cases hx : InCenter o x
    · have e : J x (some i, j) = (G * bdry ℝ n * Y) x i * (G * bdry ℝ n * Y) x j := by
        simp only [hJ, prodCols, of_apply, ite_eq_left hx, Option.elim_some]
      rw [e, hFY x i hx, hFY x j hx]; ring
    · simp [hwsupp x hx]
  have hzmix : ∀ j, ((F * Y)ᵀ *ᵥ fun x => w x * h x) j = z (none, j) := by
    intro j
    rw [hz]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [transpose_apply, transpose_apply]
    by_cases hx : InCenter o x
    · have e : J x (none, j) = G x o * (G * bdry ℝ n * Y) x j := by
        simp only [hJ, prodCols, of_apply, ite_eq_left hx, Option.elim_none]
      rw [e, hFY x j hx, hhdef]; ring
    · simp [hwsupp x hx]
  have hzsplit : ∑ p, ‖z p‖ ^ 2 =
      (∑ j, ‖z (none, j)‖ ^ 2) + ∑ i, ∑ j, ‖z (some i, j)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hpair : OpLe ((F * Y)ᵀ * diagonal w * (F * Y)) η := by
    refine response_opLe_mono (response_opLe_hs _) (le_trans ?_ hzle)
    refine Real.sqrt_le_sqrt ?_
    simp only [hzpair]
    rw [hzsplit]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmix : vlen ((F * Y)ᵀ *ᵥ fun x => w x * h x) ≤ η := by
    refine le_trans (Real.sqrt_le_sqrt ?_) hzle
    simp only [hzmix]
    rw [hzsplit]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- the norms of the columns
  have hBd : OpLe (bdry ℝ n) (2 * (n : ℝ) ^ 2) := by
    refine response_opLe_mono (response_opLe_hs _) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have h1 : ∑ x, ∑ e, ‖bdry ℝ n x e‖ ^ 2 ≤ ∑ _x : Sq n, ∑ _e : Bd n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => ?_
      simp only [bdry, of_apply]
      split_ifs <;> simp
    refine h1.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    have h2 : 0 ≤ (n : ℝ) ^ 3 * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  set f := C₁ * (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2) with hfdef
  have hFop : OpLe F f := by
    intro v
    have h1 : vlen (F *ᵥ v) ≤ vlen (G *ᵥ (bdry ℝ n *ᵥ v)) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      rw [mulVec_mulVec]
      by_cases hx : InCenter o x
      · have : (F *ᵥ v) x = ((G * bdry ℝ n) *ᵥ v) x := by
          simp only [mulVec, dotProduct]
          exact Finset.sum_congr rfl fun e _ => by rw [hFin x e hx]
        rw [this]
      · have : (F *ᵥ v) x = 0 := by
          simp only [mulVec, dotProduct]
          exact Finset.sum_eq_zero fun e _ => by
            simp only [hF, centerCols, of_apply, ite_eq_right hx, zero_mul]
        rw [this, norm_zero, zero_pow two_ne_zero]
        positivity
    refine h1.trans ((hG _).trans ?_)
    rw [hfdef, mul_assoc (C₁ * (n : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (hBd v) (by positivity)
  have hhle : vlen h ≤ C₁ * (n : ℝ) ^ 2 := by
    have e : h = G *ᵥ Pi.single o 1 := by
      rw [mulVec_single_one]; rfl
    rw [e]
    exact (hG _).trans (by rw [heo, mul_one])
  have hwle : ∀ x, |w x| ≤ 2 := fun x => (response_abs_le_vlen w x).trans hwv
  obtain ⟨hres1, hres2⟩ := slots_restore F Y T w h ht00 hη0.le zero_le_two he₂0 hFop hT herr hwle
    hpair hmix
  -- the exponents
  have hηeq : η = Real.exp (-(10 * a * u)) := by rw [hη, ridgeEta, ← haa]
  have hexp : ∀ x y : ℝ, x ≤ y → Real.exp x ≤ Real.exp y := fun x y hxy => Real.exp_le_exp.2 hxy
  have hau3 : 26 * u ≤ 3 * (a * u) := by
    have : 26 * u ≤ a * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    linarith
  have hC₁0 := hC₁.le
  have hn4 : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 1600 ^ 2 * Real.exp (26 * u) := by
    refine (mul_le_mul hn2 hn2 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, ← Real.exp_add, sq]; congr 2; ring
  set ea := Real.exp (-(a * u)) with hea
  have hea0 : 0 ≤ ea := (Real.exp_pos _).le
  have b1 : t₀ ^ 2 * η ≤ 4 * ea := by
    have : t₀ ^ 2 * η = 4 * Real.exp (-(6 * a * u)) := by
      have e : Real.exp (-(6 * a * u)) =
          Real.exp (2 * a * u) * Real.exp (2 * a * u) * Real.exp (-(10 * a * u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [ht₀, hηeq, e]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hexp _ _ (by linarith)) (by norm_num)
  have b2 : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * e₂ ≤ 1600 ^ 2 * ea := by
    refine (mul_le_mul_of_nonneg_right hn4 he₂0).trans ?_
    rw [he₂, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hexp _ _ (by linarith)) (by norm_num)
  have b3 : e₂ * e₂ ≤ ea := by
    rw [he₂, ← Real.exp_add]; exact hexp _ _ (by linarith)
  have b4 : t₀ * η ≤ 2 * ea := by
    rw [ht₀, hηeq, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hexp _ _ (by linarith)) (by norm_num)
  have b5 : (n : ℝ) ^ 2 * e₂ ≤ 1600 * ea := by
    refine (mul_le_mul_of_nonneg_right hn2 he₂0).trans ?_
    rw [he₂, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hexp _ _ (by linarith)) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hpairE]
    refine response_opLe_mono hres1 ?_
    have e : t₀ ^ 2 * η + 2 * e₂ * (2 * f + 3 * e₂) =
        t₀ ^ 2 * η + 8 * C₁ * ((n : ℝ) ^ 2 * (n : ℝ) ^ 2 * e₂) + 6 * (e₂ * e₂) := by
      rw [hfdef]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 8 * C₁ by linarith)
    have h2 : 0 ≤ 3200 * C₁ * ea := mul_nonneg (by linarith) hea0
    linarith
  · rw [hmixE]
    refine hres2.trans ?_
    have h1 : 2 * e₂ * vlen h ≤ 2 * C₁ * ((n : ℝ) ^ 2 * e₂) := by
      refine (mul_le_mul_of_nonneg_left hhle (mul_nonneg zero_le_two he₂0)).trans (le_of_eq ?_)
      ring
    have h2 := mul_le_mul_of_nonneg_left b5 (show 0 ≤ 2 * C₁ by linarith)
    have h3 : 0 ≤ (8 + 8 * 1600 ^ 2 * C₁) * ea :=
      mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by positivity) hC₁0)) hea0
    linarith

end AndersonEdge.Chart
