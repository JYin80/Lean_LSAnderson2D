module

public import AndersonEdge.Common.CellGauss
public import AndersonEdge.Common.FailColumn

/-!
# The difference of two realizations

§25.5 [sub:common-path-5]: the equations of the column of a failure at two histories on one section,
and the first part of (25.8) [eq:G102].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Return
open Anderson2D.Stage

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The Euclidean norm of a vector on the sites, §25.5 [sub:common-path-5]. -/
private theorem diffEq_lp (v : Site l → ℂ) : Real.sqrt (l2sq v) = ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

/-- At a positive solution the resolvent is invertible and symmetric, the Ward identity holds column
by column, and `RGR` is a contraction, `R = diag √(βy)`, §25.5 [sub:common-path-5]. -/
private theorem diffEq_state {d : RespData l} (hd : SrcRoot d) :
    IsUnit d.G.det ∧ (∀ x z, d.G x z = d.G z x) ∧
      (∀ x, ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 = d.y x) ∧
      ∀ v, l2sq ((Rmat d * d.G * Rmat d) *ᵥ v) ≤ l2sq v := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Site l) (Site l) ℂ,
      M = (realL d).map Complex.ofReal - Complex.I • 1 := ⟨_, rfl⟩
  rw [← hM] at hC
  have hsq : ∀ x, (Real.sqrt (d.y x) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCu : IsUnit d.C.det := by
    by_contra h
    rw [nonsing_inv_apply_not_isUnit _ h, hM] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp at this
  have hCM : d.C * M = 1 := by rw [← hC]; exact mul_nonsing_inv _ hCu
  have hMC : M * d.C = 1 := by rw [← hC]; exact nonsing_inv_mul _ hCu
  have hR : ∀ x, Rmat d x x = ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) := fun x => by
    rw [Rmat, diagonal_apply_eq]
  have hCR : d.C = Rmat d * d.G * Rmat d := by
    ext a b
    have h2 : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [Rmat, mul_diagonal, diagonal_mul]
    simp only [RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * h2
  have hMs : Mᵀ = M := by
    rw [hM, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hCs : d.Cᵀ = d.C := by
    have h1 : M⁻¹ = d.C := Matrix.inv_eq_left_inv hCM
    rw [← h1, transpose_nonsing_inv, hMs]
  have hGs : ∀ x z, d.G x z = d.G z x := fun x z => by
    have h1 := congrFun (congrFun hCs z) x
    simp only [transpose_apply, RespData.C, of_apply] at h1
    have h2 : (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y z) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') (hsq x)) (hsq z)
    exact mul_left_cancel₀ h2 (by linear_combination h1)
  have hGu : IsUnit d.G.det := by
    rw [hCR, det_mul, det_mul] at hCu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hCu)
  have hward : ∀ v, l2sq v = (star (M *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hLH : ((realL d).map Complex.ofReal).IsHermitian := by
      refine IsHermitian.ext fun x z => ?_
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hL.apply]
    have e2 : (star (((realL d).map Complex.ofReal) *ᵥ v) ⬝ᵥ v).im = 0 := by
      have h := hLH.im_star_dotProduct_mulVec_self v
      rw [star_mulVec, hLH.eq, ← dotProduct_mulVec]
      exact h
    have e3 : star v ⬝ᵥ v = ((l2sq v : ℝ) : ℂ) := by
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul, sub_dotProduct,
      smul_dotProduct, e3, Complex.sub_im, e2, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  have hcontr : ∀ v, l2sq (d.C *ᵥ v) ≤ l2sq v := fun w => by
    have h0 : ∀ f : Site l → ℂ, 0 ≤ l2sq f := fun f => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : l2sq (d.C *ᵥ w) = (star w ⬝ᵥ (d.C *ᵥ w)).im := by
      rw [hward, mulVec_mulVec, hMC, one_mulVec]
    have h2 : l2sq (d.C *ᵥ w) ≤ Real.sqrt (l2sq w) * Real.sqrt (l2sq (d.C *ᵥ w)) := by
      refine h1.trans_le ((Complex.im_le_norm _).trans ((norm_sum_le _ _).trans ?_))
      have h3 : ∀ x, ‖star w x * (d.C *ᵥ w) x‖ = ‖w x‖ * ‖(d.C *ᵥ w) x‖ := fun x => by
        rw [norm_mul, Pi.star_apply, norm_star]
      rw [Finset.sum_congr rfl fun x _ => h3 x]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have h4 : Real.sqrt (l2sq (d.C *ᵥ w)) ≤ Real.sqrt (l2sq w) := by
      rcases (Real.sqrt_nonneg (l2sq (d.C *ᵥ w))).eq_or_lt with h5 | h5
      · rw [← h5]; exact Real.sqrt_nonneg _
      · refine le_of_mul_le_mul_right ?_ h5
        rw [Real.mul_self_sqrt (h0 _)]
        exact h2
    exact (Real.sqrt_le_sqrt_iff (h0 _)).1 h4
  refine ⟨hGu, hGs, fun x => ?_, fun v => hCR ▸ hcontr v⟩
  have h1 : M *ᵥ (d.C *ᵥ Pi.single x 1) = Pi.single x 1 := by
    rw [mulVec_mulVec, hMC, one_mulVec]
  have h2 := hward (d.C *ᵥ Pi.single x 1)
  rw [h1, ← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h2
  have h3 : ∀ z, ‖d.C.col x z‖ ^ 2 = d.β * d.y x * (d.β * d.y z * ‖d.G z x‖ ^ 2) := fun z => by
    have e : d.C.col x z =
        (d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * d.G z x * (Real.sqrt (d.y x) : ℂ) := rfl
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (hy z).le, Real.sq_sqrt (hy x).le]
    ring
  have h4 : (d.C.col x x).im = d.β * d.y x * d.y x := by
    have e : d.C.col x x =
        (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) := rfl
    have e' : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have e'' : (d.G x x).im = d.y x := by rw [← hν x]; rfl
    rw [e, show (d.β : ℂ) * (Real.sqrt (d.y x) : ℂ) * d.G x x * (Real.sqrt (d.y x) : ℂ) =
        ((d.β * d.y x : ℝ) : ℂ) * d.G x x by push_cast; rw [← e']; ring,
      Complex.im_ofReal_mul, e'']
  have h5 : l2sq (d.C.col x) = d.β * d.y x * ∑ z, d.β * d.y z * ‖d.G z x‖ ^ 2 := by
    unfold l2sq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => h3 z
  rw [h5, h4] at h2
  exact mul_left_cancel₀ (mul_pos hβ (hy x)).ne' h2

/-- The caps on the field, `|ν| ≤ e^{αt}` and `e^{−αt} ≤ y ≤ e^{αt}`, §25.5 [sub:common-path-5]. -/
private theorem diffEq_cap {d : RespData l} {α t : ℝ} (hd : SrcRoot d)
    (hc : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) (x : Site l) :
    ‖d.ν x‖ ≤ Real.exp (α * t) ∧ d.y x ≤ Real.exp (α * t) ∧ Real.exp (-(α * t)) ≤ d.y x := by
  have hy : 0 < d.y x := hd.2.2.1 x
  have h1 := hc x x
  have h2 : 0 ≤ 1 / d.y x := (one_div_pos.2 hy).le
  have h3 : ‖d.ν x‖ ≤ Real.exp (α * t) := by rw [hd.2.2.2.1 x]; linarith
  refine ⟨h3, (Complex.im_le_norm _).trans h3, ?_⟩
  have h4 : 1 / d.y x ≤ Real.exp (α * t) := by linarith [norm_nonneg (d.G x x)]
  rw [one_div] at h4
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ hy h4

/-- The change of the optical field against the two damping square roots, §25.5
[sub:common-path-5]: `β|ν⁰ − ν| ≤ 2e^{2αt}√(βy⁰)√(βy)`. -/
theorem field_change {d d' : RespData l} {α t : ℝ} (hd : SrcRoot d) (hd' : SrcRoot d')
    (hβ : d'.β = d.β) (hc : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t))
    (hc' : ∀ x z, ‖d'.G x z‖ + 1 / d'.y x ≤ Real.exp (α * t)) (x : Site l) :
    d.β * ‖d'.ν x - d.ν x‖ ≤
      2 * Real.exp (2 * α * t) * (Real.sqrt (d.β * d'.y x) * Real.sqrt (d.β * d.y x)) := by
  obtain ⟨h1, -, h3⟩ := diffEq_cap hd hc x
  obtain ⟨h1', -, h3'⟩ := diffEq_cap hd' hc' x
  have hβ0 : 0 < d.β := hd.2.1
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (α * t) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hEi : Real.exp (-(α * t)) = E⁻¹ := by rw [hE, Real.exp_neg]
  have hE2 : Real.exp (2 * α * t) = E ^ 2 := by
    rw [hE, ← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [← hE] at h1 h1'
  rw [hEi] at h3 h3'
  have h4 : ∀ y : ℝ, E⁻¹ ≤ y → Real.sqrt (d.β * E⁻¹) ≤ Real.sqrt (d.β * y) := fun y hy =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy hβ0.le)
  have h5 : d.β * E⁻¹ ≤ Real.sqrt (d.β * d'.y x) * Real.sqrt (d.β * d.y x) := by
    have h6 := mul_le_mul (h4 _ h3') (h4 _ h3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (mul_nonneg hβ0.le (inv_nonneg.2 hE0.le))] at h6
  have h7 : ‖d'.ν x - d.ν x‖ ≤ 2 * E := (norm_sub_le _ _).trans (by linarith)
  rw [hE2]
  calc d.β * ‖d'.ν x - d.ν x‖ ≤ d.β * (2 * E) := mul_le_mul_of_nonneg_left h7 hβ0.le
    _ = 2 * E ^ 2 * (d.β * E⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The difference of the equations at the realizations `Z⁰` (state `d'`) and `Z` (state `d`) of the
native potential, §25.5 [sub:common-path-5]: `(G⁰)⁻¹W = ξ + (Z⁰ − Z)W − β(ν⁰ − ν)W`. -/
theorem diff_equation {d d' : RespData l} {H : Matrix (Site l) (Site l) ℂ} {E : ℝ}
    {Z Z' : Site l → ℝ} (hd : SrcRoot d) (hd' : SrcRoot d') (hβ : d'.β = d.β)
    (hr : d.G = (fieldPencil (respHam' H Z) E d.β d.ν)⁻¹)
    (hr' : d'.G = (fieldPencil (respHam' H Z') E d'.β d'.ν)⁻¹) {W ξ : Site l → ℂ}
    (hW : W = d.G *ᵥ ξ) :
    W = d'.G *ᵥ fun x =>
      ξ x + ((Z' x - Z x : ℝ) : ℂ) * W x - (d.β : ℂ) * (d'.ν x - d.ν x) * W x := by
  have hunit : ∀ {P G : Matrix (Site l) (Site l) ℂ}, IsUnit G.det → G = P⁻¹ → IsUnit P.det :=
    fun {P G} hG h => by
      by_contra hc
      rw [h, nonsing_inv_apply_not_isUnit _ hc, det_zero] at hG
      exact not_isUnit_zero hG
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil (respHam' H Z) E d.β d.ν := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = fieldPencil (respHam' H Z') E d'.β d'.ν := ⟨_, rfl⟩
  rw [← hP] at hr
  rw [← hP'] at hr'
  have hPu := hunit (diffEq_state hd).1 hr
  have hPu' := hunit (diffEq_state hd').1 hr'
  have hPW : P *ᵥ W = ξ := by rw [hW, hr, mulVec_mulVec, mul_nonsing_inv _ hPu, one_mulVec]
  have hPP : P' = P + diagonal fun x =>
      ((Z' x - Z x : ℝ) : ℂ) - (d.β : ℂ) * (d'.ν x - d.ν x) := by
    ext a b
    rw [hP, hP', hβ]
    unfold fieldPencil respHam'
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs
    · push_cast; ring
    · ring
  have h1 : (fun x => ξ x + ((Z' x - Z x : ℝ) : ℂ) * W x - (d.β : ℂ) * (d'.ν x - d.ν x) * W x) =
      P' *ᵥ W := by
    funext x
    rw [hPP, add_mulVec, hPW, Pi.add_apply, mulVec_diagonal]
    ring
  rw [h1, hr', mulVec_mulVec, nonsing_inv_mul _ hPu', one_mulVec]

/-- One exponential term against a target, with a margin that absorbs a power of `u`,
(25.8) [eq:G102]. -/
private theorem diffEq_piece {c X Y s P : ℝ} (hP : 4 * P ^ 2 ≤ Real.exp (s / 50) / 25)
    (hc : c ≤ 4 * P ^ 2) (h : X + s / 50 ≤ Y) : c * Real.exp X ≤ Real.exp Y / 25 := by
  refine (mul_le_mul_of_nonneg_right (hc.trans hP) (Real.exp_pos _).le).trans ?_
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)
  linarith

/-- The sizes of `u` and `t` that the first part of (25.8) [eq:G102] uses: every power of `u` and
the number of sites are absorbed by exponentials in `t ≥ u^{.00016}`. -/
private theorem diffEq_large (θ K : ℝ) (hθ : 0 < θ) (hK : 0 ≤ K) :
    ∃ u₀ : ℝ, 1 < u₀ ∧ ∀ u t : ℝ, u₀ ≤ u → u ^ (0.00016 : ℝ) ≤ t →
      2 ≤ t ∧ 100 * (u ^ K) ^ 2 ≤ Real.exp (θ * t / 50) ∧ 200 ≤ Real.exp t ∧
        28 * u + 50 * t + 10 ≤ Real.exp (11 * t / 4) / 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 6250 := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) = 6250 := by rw [hn]; norm_num
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).eventually_lt_const
      (show (0 : ℝ) < 1 / 200 by norm_num))
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ,
      v0 = max (max 2 T0) (50 * (Real.log 100 + 25000 * K) / θ) := ⟨_, rfl⟩
  have h2 : 2 ≤ v0 := hv0 ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hT : T0 ≤ v0 := hv0 ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hθv : 50 * (Real.log 100 + 25000 * K) ≤ θ * v0 := by
    have : 50 * (Real.log 100 + 25000 * K) / θ ≤ v0 := hv0 ▸ le_max_right _ _
    rw [div_le_iff₀ hθ] at this
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 12500 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by omega
  have hmr : (m : ℝ) = 12500 := by rw [hm]; norm_num
  refine ⟨v0 ^ m, one_lt_pow₀ (by linarith) hm0, fun u t hu ht => ?_⟩
  have hu1 : 1 ≤ u := (one_le_pow₀ (by linarith)).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = u ^ (0.00008 : ℝ) := ⟨_, rfl⟩
  have hvv : v0 ≤ v := by
    have e : (v0 ^ m) ^ (0.00008 : ℝ) = v0 := by
      rw [← Real.rpow_natCast_mul (by linarith), hmr]
      norm_num
    rw [hv, ← e]
    exact Real.rpow_le_rpow (by positivity) hu (by norm_num)
  have hv2 : u ^ (0.00016 : ℝ) = v ^ 2 := by
    rw [hv, ← Real.rpow_mul_natCast hu0.le]; norm_num
  have hv1 : 1 ≤ v := by linarith
  have hvt : v ^ 2 ≤ t := hv2 ▸ ht
  have hvv2 : v ≤ v ^ 2 := le_self_pow₀ hv1 two_ne_zero
  have ht2 : 2 ≤ t := by linarith
  have hT0t : t ^ n * Real.exp (-t) < 1 / 200 := hT0 t (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = t ^ n := ⟨_, rfl⟩
  have huQ : u ≤ Q := by
    have e : (u ^ (0.00016 : ℝ)) ^ n = u := by
      rw [← Real.rpow_mul_natCast hu0.le, hnr]; norm_num
    rw [hQ, ← e]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) ht n
  have htQ : t ≤ Q := hQ ▸ le_self_pow₀ (by linarith) hn0
  have hQe : 200 * Q ≤ Real.exp t := by
    rw [← hQ, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)] at hT0t
    linarith
  refine ⟨ht2, ?_, by linarith, ?_⟩
  · have hlu : Real.log u ≤ 12500 * v := by
      have h := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 0.00008 by norm_num)
      rw [← hv] at h
      refine h.trans (le_of_eq ?_)
      norm_num; ring
    have h1 : Real.log 100 + 2 * K * Real.log u ≤ θ * t / 50 := by
      have h3 : 2 * K * Real.log u ≤ 25000 * K * v :=
        (mul_le_mul_of_nonneg_left hlu (by positivity)).trans (le_of_eq (by ring))
      have h4 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
      have h5 : 50 * (Real.log 100 + 25000 * K) * v ≤ θ * v * v :=
        mul_le_mul_of_nonneg_right (hθv.trans (mul_le_mul_of_nonneg_left hvv hθ.le))
          (by linarith)
      have h6 : θ * v * v ≤ θ * t := by
        rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left hvt hθ.le
      have h7 : Real.log 100 ≤ Real.log 100 * v := le_mul_of_one_le_right h4 hv1
      linarith
    have e : 100 * (u ^ K) ^ 2 = Real.exp (Real.log 100 + 2 * K * Real.log u) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hu0,
        ← Real.exp_natCast_mul]
      push_cast; ring_nf
    rw [e]
    exact Real.exp_le_exp.2 h1
  · have h1 : Real.exp t ≤ Real.exp (11 * t / 4) := Real.exp_le_exp.2 (by linarith)
    linarith

/-- The first part of (25.8) [eq:G102] before the net: on the region `D` of the component,
`|W − G⁰ξ| ≤ e^{−2θt/5}`, and `‖R⁰G⁰(ξ + [(Z⁰ − Z)1_D]G⁰ξ)‖ ≤ e^{−4θt/5}`. The change of the
potential is at most `2h²e^{−7θt/16}`; outside `D` it lives at scaled distance at least `e^{4t}`
from the component, where the column is negligible by (25.6) [eq:G100]. The scaled area of `D` is at
most any fixed power of `u`. -/
theorem diff_outputs (θ Cd : ℝ) (hθ : 0 < θ ∧ θ ≤ 1 / 1000) : ∃ u₀ : ℝ, 1 < u₀ ∧
    ∀ (l : ℕ) [NeZero l] (u h t α μ : ℝ) (H Δ : Matrix (Site l) (Site l) ℂ) (E : ℝ)
      (Z Z' : Site l → ℝ) (d d' : RespData l) (F D : Finset (Site l)) (j : Site l)
      (W ξ : Site l → ℂ), u₀ ≤ u → 0 < h → h ≤ 1 → Real.log ((l : ℝ) ^ 2) ≤ 28 * u →
      u ^ (0.00016 : ℝ) ≤ t → 0 < α → α ≤ θ / 1000 → SrcRoot d → SrcRoot d' →
      d.β = h ^ 2 * Real.exp (-t) / u → d'.β = d.β →
      d.G = (fieldPencil (respHam' H Z) E d.β d.ν)⁻¹ →
      d'.G = (fieldPencil (respHam' H Z') E d'.β d'.ν)⁻¹ →
      (∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t)) →
      (∀ x z, ‖d'.G x z‖ + 1 / d'.y x ≤ Real.exp (α * t)) →
      (∀ x y, ‖gB d Δ x y‖ ≤
        Real.exp (2 * t) * Real.exp (-(Real.exp (-(5 * t / 4)) * (h * torusDist x y)))) →
      FailCol d Δ F θ (5 * α * t) h t j μ W ξ → h ^ 2 * (D.card : ℝ) ≤ u ^ Cd →
      (∀ x, |Z' x - Z x| ≤ 2 * h ^ 2 * Real.exp (-(7 * θ * t / 16))) →
      (∀ x ∉ D, Z' x ≠ Z x → ∀ s ∈ F, Real.exp (4 * t) ≤ h * torusDist x s) →
      (∀ x ∈ D, ‖W x - (d'.G *ᵥ ξ) x‖ ≤ Real.exp (-(2 * θ * t / 5))) ∧
      Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ fun x =>
        ξ x + if x ∈ D then ((Z' x - Z x : ℝ) : ℂ) * (d'.G *ᵥ ξ) x else 0)) ≤
          Real.exp (-(4 * θ * t / 5)) := by
  obtain ⟨u₀, hu₀, hbig⟩ := diffEq_large θ (max Cd 0) hθ.1 (le_max_right _ _)
  refine ⟨u₀, hu₀, ?_⟩
  intro l _ u h t α μ H Δ E Z Z' d d' F D j W ξ hu hh0 hh1 hlog ht hα0 hα hd hd' _ hβ' hr hr'
    hc hc' hdecay hfail hD hZ hfar
  obtain ⟨ht2, hQ, he200, htail⟩ := hbig u t hu ht
  have ht0 : 0 < t := by linarith
  have hu1 : 1 ≤ u := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = u ^ (max Cd 0) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_rpow hu1 (le_max_right _ _)
  have hDP : h ^ 2 * (D.card : ℝ) ≤ P :=
    hD.trans (hP ▸ Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _))
  obtain ⟨a, ha⟩ : ∃ a, a = α * t := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = θ * t := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ mul_pos hα0 ht0
  have has : a ≤ s / 1000 := by
    rw [ha, hs, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hα ht0.le
  have hst : s ≤ t / 1000 := by
    have := mul_le_mul_of_nonneg_right hθ.2 ht0.le
    rw [hs]; linarith
  have hs0 : 0 < s := hs ▸ mul_pos hθ.1 ht0
  have hP2 : 4 * P ^ 2 ≤ Real.exp (s / 50) / 25 := by
    rw [hs, hP]
    linarith
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP1 two_ne_zero
  have h1P : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hβ0 : 0 < d.β := hd.2.1
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hy' : ∀ x, 0 < d'.y x := hd'.2.2.1
  have hcap := diffEq_cap hd hc
  have hcap' := diffEq_cap hd' hc'
  rw [← ha] at hcap hcap'
  have hG' : ∀ x z, ‖d'.G x z‖ ≤ Real.exp a := fun x z => by
    have h1 := hc' x z
    have h2 : 0 ≤ 1 / d'.y x := (one_div_pos.2 (hy' x)).le
    rw [ha]; linarith
  obtain ⟨-, hGs', hward', hcontr'⟩ := diffEq_state hd'
  rw [hβ'] at hward'
  obtain ⟨δ, hδ⟩ : ∃ δ : Site l → ℂ, δ = fun x => ((Z' x - Z x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hδn : ∀ x, ‖δ x‖ ≤ 2 * h ^ 2 * Real.exp (-(7 * s / 16)) := fun x => by
    have e : -(7 * s / 16) = -(7 * θ * t / 16) := by rw [hs]; ring
    rw [hδ, e, Complex.norm_real, Real.norm_eq_abs]
    exact hZ x
  have hδ2 : ∀ x, ‖δ x‖ ≤ 2 := fun x => by
    refine (hδn x).trans ?_
    have h1 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
    have h2 : Real.exp (-(7 * s / 16)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    linarith
  obtain ⟨b, hb⟩ : ∃ b : Site l → ℂ,
      b = fun x => (d.β : ℂ) * (d'.ν x - d.ν x) * W x := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : Site l → ℂ, g = fun x => if x ∈ D then δ x * W x else 0 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ g : Site l → ℂ, g = fun x => if x ∈ D then 0 else δ x * W x := ⟨_, rfl⟩
  have hdec : W = d'.G *ᵥ ξ + d'.G *ᵥ g1 + d'.G *ᵥ f - d'.G *ᵥ b := by
    have h1 := diff_equation hd hd' hβ' hr hr' hfail.eq
    have h2 : (fun x => ξ x + ((Z' x - Z x : ℝ) : ℂ) * W x -
        (d.β : ℂ) * (d'.ν x - d.ν x) * W x) = ξ + g1 + f - b := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, hg1, hf, hb, hδ]
      split_ifs <;> ring
    rw [h2, mulVec_sub, mulVec_add, mulVec_add] at h1
    exact h1
  have hWa : ∀ x, ‖W x‖ ≤ Real.exp (5 * a) := fun x => by
    have e : Real.exp (5 * a) = Real.exp (5 * α * t) := by rw [ha]; ring_nf
    rw [e]; exact hfail.size.1 x
  -- the change of the potential off the region
  have hfz : ∀ z, ‖f z‖ ≤ 2 * Real.exp (5 * a + 2 * t - (28 * u + 50 * t + 10)) := fun z => by
    by_cases hz : z ∈ D ∨ δ z = 0
    · have : f z = 0 := by
        rw [hf]
        rcases hz with hz | hz
        · exact ite_eq_left hz
        · simp [hz]
      rw [this, norm_zero]; positivity
    obtain ⟨hzD, hzδ⟩ := not_or.1 hz
    have hZne : Z' z ≠ Z z := fun e => hzδ (by rw [hδ]; simp [e])
    obtain ⟨s0, hs0F, hnear⟩ := hfail.near
    have hfar' := hfar z hzD hZne s0 hs0F
    have htri : (torusDist z s0 : ℝ) ≤ torusDist z j + torusDist j s0 := by
      have e : ∀ x y : Site l, torusDist x y = Anderson2D.torusDist x y := fun x y => by
        unfold AndersonEdge.torusDist Anderson2D.torusDist AndersonEdge.cyclicDist
          Anderson2D.cyclicDist
        rfl
      rw [e, e, e]
      exact_mod_cast Return.transferSquares_torusDist_triangle z j s0
    have h43 : Real.exp (4 * t) / 2 ≤ h * torusDist z j := by
      have h1 := mul_le_mul_of_nonneg_left htri hh0.le
      have h2 : 20 * Real.exp (3 * t) ≤ Real.exp (4 * t) := by
        have e : Real.exp (4 * t) = Real.exp t * Real.exp (3 * t) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [mul_add] at h1
      linarith
    have h114 : Real.exp (11 * t / 4) / 2 ≤
        Real.exp (-(5 * t / 4)) * (h * torusDist z j) := by
      have e : Real.exp (11 * t / 4) = Real.exp (-(5 * t / 4)) * Real.exp (4 * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [e, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h43 (Real.exp_pos _).le
    have hgB : ‖gB d Δ z j‖ ≤ Real.exp (2 * t) * Real.exp (-(28 * u + 50 * t + 10)) :=
      (hdecay z j).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le)
    have hWz : ‖W z‖ ≤ Real.exp (5 * a) *
        (Real.exp (2 * t) * Real.exp (-(28 * u + 50 * t + 10))) := by
      have e : W z = (μ : ℂ) * gB d Δ z j := congrFun hfail.col z
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfail.coef.1.le]
      refine mul_le_mul ?_ hgB (norm_nonneg _) (Real.exp_pos _).le
      have e' : Real.exp (5 * a) = Real.exp (5 * α * t) := by rw [ha]; ring_nf
      rw [e']; exact hfail.coef.2
    have hfe : f z = δ z * W z := by rw [hf]; exact ite_eq_right hzD
    rw [hfe, norm_mul]
    refine (mul_le_mul (hδ2 z) hWz (norm_nonneg _) zero_le_two).trans (le_of_eq ?_)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
    ring
  have hτ : ∑ z, ‖f z‖ ≤ Real.exp (-(40 * t)) := by
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]; push_cast; ring
    have hl : (0 : ℝ) < (l : ℝ) ^ 2 := by
      have : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
      positivity
    have hN : (l : ℝ) ^ 2 ≤ Real.exp (28 * u) := (Real.log_le_iff_le_exp hl).1 hlog
    refine (Finset.sum_le_sum fun z _ => hfz z).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
    have h2 : 2 * Real.exp (-10) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (10 : ℝ)]
    have e : Real.exp (28 * u) * (2 * Real.exp (5 * a + 2 * t - (28 * u + 50 * t + 10))) =
        (2 * Real.exp (-10)) * Real.exp (5 * a - 48 * t) := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf
    rw [e]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [one_mul]
    exact Real.exp_le_exp.2 (by linarith)
  -- the sup norm of the image of a source
  have hsup : ∀ (g : Site l → ℂ) x, ‖(d'.G *ᵥ g) x‖ ≤ Real.exp a * ∑ z, ‖g z‖ := fun g x => by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hG' x z) (norm_nonneg _)
  -- the sum over the region
  have hsumD : ∀ (g : Site l → ℂ) (B : ℝ), 0 ≤ B → (∀ x ∈ D, ‖g x‖ ≤ B) →
      ∑ x, ‖if x ∈ D then δ x * g x else 0‖ ≤ 2 * P * Real.exp (-(7 * s / 16)) * B := by
    intro g B hB hg
    have h1 : ∀ x, ‖if x ∈ D then δ x * g x else 0‖ =
        if x ∈ D then ‖δ x * g x‖ else 0 := fun x => by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∀ x ∈ D, ‖δ x * g x‖ ≤ 2 * h ^ 2 * Real.exp (-(7 * s / 16)) * B := fun x hx => by
      rw [norm_mul]
      exact mul_le_mul (hδn x) (hg x hx) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right hDP
      (show 0 ≤ 2 * Real.exp (-(7 * s / 16)) * B by positivity)
    linear_combination h3
  have hg1s : ∑ x, ‖g1 x‖ ≤ 2 * P * Real.exp (-(7 * s / 16)) * Real.exp (5 * a) := by
    rw [hg1]
    exact hsumD W _ (Real.exp_pos _).le fun x _ => hWa x
  -- the optical term
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ,
      v = fun z => b z / ((Real.sqrt (d.β * d'.y z) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsq' : ∀ z, 0 < Real.sqrt (d.β * d'.y z) := fun z => Real.sqrt_pos.2 (mul_pos hβ0 (hy' z))
  have hRv : Rmat d' *ᵥ v = b := by
    funext z
    rw [Rmat, mulVec_diagonal, hβ', hv]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hsq' z).ne')
  have hRn : ∀ (e : RespData l) (g : Site l → ℂ) z, ‖(Rmat e *ᵥ g) z‖ =
      Real.sqrt (e.β * e.y z) * ‖g z‖ := fun e g z => by
    rw [Rmat, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hRW : Real.sqrt (l2sq (Rmat d *ᵥ W)) ≤ Real.exp (5 * a - s) := by
    have e : Real.exp (5 * a - s) = Real.exp (-(θ * t) + 5 * α * t) := by rw [ha, hs]; ring_nf
    rw [e]; exact hfail.small
  have hscale : ∀ (p q : Site l → ℂ) (c : ℝ), 0 ≤ c → (∀ z, ‖p z‖ ≤ c * ‖q z‖) →
      Real.sqrt (l2sq p) ≤ c * Real.sqrt (l2sq q) := fun p q c hc0 hpq => by
    rw [Real.sqrt_le_left (mul_nonneg hc0 (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt (show 0 ≤ l2sq q from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    unfold l2sq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpq z) 2
  have hvn : Real.sqrt (l2sq v) ≤ 2 * Real.exp (7 * a - s) := by
    have h1 : ∀ z, ‖v z‖ ≤ 2 * Real.exp (2 * a) * ‖(Rmat d *ᵥ W) z‖ := fun z => by
      have h2 := field_change hd hd' hβ' hc hc' z
      have e : Real.exp (2 * α * t) = Real.exp (2 * a) := by rw [ha]; ring_nf
      rw [e] at h2
      rw [hv, hb]
      simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [div_le_iff₀ (hsq' z), hRn]
      exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (le_of_eq (by ring))
    refine (hscale _ _ _ (by positivity) h1).trans ?_
    refine (mul_le_mul_of_nonneg_left hRW (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hsy : ∀ x, Real.sqrt (d'.y x) ≤ Real.exp (a / 2) := fun x => by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hcap' x).2.1
  have hBx : ∀ x, ‖(d'.G *ᵥ b) x‖ ≤ 2 * Real.exp (15 * a / 2 - s) := fun x => by
    have h1 : ‖(d'.G *ᵥ b) x‖ ≤
        ∑ z, (‖d'.G x z‖ * Real.sqrt (d.β * d'.y z)) * ‖v z‖ := by
      rw [← hRv]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
      rw [norm_mul, hRn, hβ', mul_assoc]
    have h2 : ∑ z, (‖d'.G x z‖ * Real.sqrt (d.β * d'.y z)) ^ 2 = d'.y x := by
      rw [← hward' x]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hβ0.le (hy' z).le), hGs' x z, mul_comm]
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    rw [h2]
    refine (mul_le_mul (hsy x) hvn (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- the first conclusion
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * P * Real.exp (6 * a - 7 * s / 16) + Real.exp (a - 40 * t) +
      2 * Real.exp (15 * a / 2 - s) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hfirst : ∀ x, ‖W x - (d'.G *ᵥ ξ) x‖ ≤ A := fun x => by
    have h1 : W x - (d'.G *ᵥ ξ) x = (d'.G *ᵥ g1) x + (d'.G *ᵥ f) x - (d'.G *ᵥ b) x := by
      have := congrFun hdec x
      simp only [Pi.add_apply, Pi.sub_apply] at this
      linear_combination this
    have h2 : ‖(d'.G *ᵥ g1) x‖ ≤ 2 * P * Real.exp (6 * a - 7 * s / 16) := by
      refine (hsup g1 x).trans ((mul_le_mul_of_nonneg_left hg1s (Real.exp_pos _).le).trans
        (le_of_eq ?_))
      have e : Real.exp (6 * a - 7 * s / 16) =
          Real.exp a * Real.exp (-(7 * s / 16)) * Real.exp (5 * a) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [e]; ring
    have h3 : ‖(d'.G *ᵥ f) x‖ ≤ Real.exp (a - 40 * t) := by
      refine (hsup f x).trans ((mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le).trans
        (le_of_eq ?_))
      rw [← Real.exp_add]; ring_nf
    rw [h1, hA]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h2 h3)) (hBx x))
  have hfirst' : A ≤ Real.exp (-(2 * s / 5)) := by
    have p1 := diffEq_piece (c := 2 * P) (X := 6 * a - 7 * s / 16) (Y := -(2 * s / 5)) hP2
      (by linarith) (by linarith)
    have p2 := diffEq_piece (c := 1) (X := a - 40 * t) (Y := -(2 * s / 5)) hP2
      (by linarith) (by linarith)
    have p3 := diffEq_piece (c := 2) (X := 15 * a / 2 - s) (Y := -(2 * s / 5)) hP2
      (by linarith) (by linarith)
    rw [hA]
    linarith [Real.exp_pos (-(2 * s / 5))]
  refine ⟨fun x _ => ?_, ?_⟩
  · have e : -(2 * θ * t / 5) = -(2 * s / 5) := by rw [hs]; ring
    rw [e]
    exact (hfirst x).trans hfirst'
  -- the second conclusion
  obtain ⟨g2, hg2⟩ : ∃ g : Site l → ℂ,
      g = fun x => if x ∈ D then δ x * (W x - (d'.G *ᵥ ξ) x) else 0 := ⟨_, rfl⟩
  have hη : (fun x => ξ x + if x ∈ D then ((Z' x - Z x : ℝ) : ℂ) * (d'.G *ᵥ ξ) x else 0) =
      ξ + g1 - g2 := by
    funext x
    have e : ((Z' x - Z x : ℝ) : ℂ) = δ x := by rw [hδ]
    simp only [Pi.add_apply, Pi.sub_apply, hg1, hg2, e]
    split_ifs <;> ring
  have hGη : d'.G *ᵥ (ξ + g1 - g2) = W - d'.G *ᵥ g2 - d'.G *ᵥ f + d'.G *ᵥ b := by
    rw [mulVec_sub, mulVec_add]
    conv_rhs => arg 1; arg 1; arg 1; rw [hdec]
    abel
  have hsplit : (Rmat d' * d'.G) *ᵥ (ξ + g1 - g2) =
      Rmat d' *ᵥ W - (Rmat d' * d'.G) *ᵥ g2 - (Rmat d' * d'.G) *ᵥ f +
        (Rmat d' * d'.G * Rmat d') *ᵥ v := by
    have e : (Rmat d' * d'.G) *ᵥ (ξ + g1 - g2) = Rmat d' *ᵥ (d'.G *ᵥ (ξ + g1 - g2)) :=
      (mulVec_mulVec _ _ _).symm
    rw [e, hGη, mulVec_add, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← hRv, mulVec_mulVec]
  have hcol : ∀ g : Site l → ℂ, Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ g)) ≤
      Real.exp (a / 2) * ∑ z, ‖g z‖ := fun g => by
    have h1 : WithLp.toLp 2 ((Rmat d' * d'.G) *ᵥ g) =
        ∑ z, g z • WithLp.toLp 2 ((Rmat d' * d'.G).col z) := by
      simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum]
      congr 1
      funext x
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact mul_comm _ _
    have h2 : ∀ z, ‖WithLp.toLp 2 ((Rmat d' * d'.G).col z)‖ ≤ Real.exp (a / 2) := fun z => by
      have h3 : l2sq ((Rmat d' * d'.G).col z) = d'.y z := by
        rw [← hward' z]
        refine Finset.sum_congr rfl fun x _ => ?_
        have e : (Rmat d' * d'.G).col z x =
            ((Real.sqrt (d'.β * d'.y x) : ℝ) : ℂ) * d'.G x z := by
          rw [col_apply, Rmat, diagonal_mul]
        rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          hβ', Real.sq_sqrt (mul_nonneg hβ0.le (hy' x).le)]
      rw [← diffEq_lp, h3]
      exact hsy z
    rw [diffEq_lp, h1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h2 z) (norm_nonneg _)
  have T1 : Real.sqrt (l2sq (Rmat d' *ᵥ W)) ≤ Real.exp (6 * a - s) := by
    have h1 : ∀ z, ‖(Rmat d' *ᵥ W) z‖ ≤ Real.exp a * ‖(Rmat d *ᵥ W) z‖ := fun z => by
      rw [hRn, hRn, hβ', ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.sqrt_le_left (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (mul_nonneg hβ0.le (hy z).le)]
      have h2 : d'.y z ≤ Real.exp a ^ 2 * d.y z := by
        refine (hcap' z).2.1.trans ?_
        have e : Real.exp a = Real.exp a ^ 2 * Real.exp (-a) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
        calc Real.exp a = Real.exp a ^ 2 * Real.exp (-a) := e
          _ ≤ Real.exp a ^ 2 * d.y z :=
            mul_le_mul_of_nonneg_left (hcap z).2.2 (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left h2 hβ0.le).trans (le_of_eq (by ring))
    refine (hscale _ _ _ (Real.exp_pos _).le h1).trans ?_
    refine (mul_le_mul_of_nonneg_left hRW (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; ring_nf
  have T2 : Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ g2)) ≤
      4 * P ^ 2 * Real.exp (13 * a / 2 - 7 * s / 8) +
      2 * P * Real.exp (3 * a / 2 - 40 * t - 7 * s / 16) +
      4 * P * Real.exp (8 * a - 23 * s / 16) := by
    have h1 : ∑ z, ‖g2 z‖ ≤ 2 * P * Real.exp (-(7 * s / 16)) * A := by
      rw [hg2]
      exact hsumD (fun x => W x - (d'.G *ᵥ ξ) x) A hA0 fun x _ => hfirst x
    refine (hcol g2).trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
      (le_of_eq ?_))
    have e1 : Real.exp (13 * a / 2 - 7 * s / 8) =
        Real.exp (a / 2) * Real.exp (-(7 * s / 16)) * Real.exp (6 * a - 7 * s / 16) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (3 * a / 2 - 40 * t - 7 * s / 16) =
        Real.exp (a / 2) * Real.exp (-(7 * s / 16)) * Real.exp (a - 40 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e3 : Real.exp (8 * a - 23 * s / 16) =
        Real.exp (a / 2) * Real.exp (-(7 * s / 16)) * Real.exp (15 * a / 2 - s) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1, e2, e3, hA]; ring
  have T3 : Real.sqrt (l2sq ((Rmat d' * d'.G) *ᵥ f)) ≤ Real.exp (a / 2 - 40 * t) := by
    refine (hcol f).trans ((mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]; ring_nf
  have T4 : Real.sqrt (l2sq ((Rmat d' * d'.G * Rmat d') *ᵥ v)) ≤ 2 * Real.exp (7 * a - s) :=
    (Real.sqrt_le_sqrt (hcontr' v)).trans hvn
  have e : -(4 * θ * t / 5) = -(4 * s / 5) := by rw [hs]; ring
  have htri : ∀ p q r w : Site l → ℂ, Real.sqrt (l2sq (p - q - r + w)) ≤
      Real.sqrt (l2sq p) + Real.sqrt (l2sq q) + Real.sqrt (l2sq r) + Real.sqrt (l2sq w) :=
    fun p q r w => by
      simp only [diffEq_lp, WithLp.toLp_add, WithLp.toLp_sub]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [hη, hsplit, e]
  refine (htri _ _ _ _).trans ?_
  have q1 := diffEq_piece (c := 1) (X := 6 * a - s) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  have q2 := diffEq_piece (c := 4 * P ^ 2) (X := 13 * a / 2 - 7 * s / 8) (Y := -(4 * s / 5)) hP2
    le_rfl (by linarith)
  have q3 := diffEq_piece (c := 2 * P) (X := 3 * a / 2 - 40 * t - 7 * s / 16)
    (Y := -(4 * s / 5)) hP2 (by linarith) (by linarith)
  have q4 := diffEq_piece (c := 4 * P) (X := 8 * a - 23 * s / 16) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  have q5 := diffEq_piece (c := 1) (X := a / 2 - 40 * t) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  have q6 := diffEq_piece (c := 2) (X := 7 * a - s) (Y := -(4 * s / 5)) hP2
    (by linarith) (by linarith)
  linarith [Real.exp_pos (-(4 * s / 5))]

end AndersonEdge
