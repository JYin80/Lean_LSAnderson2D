module

public import AndersonEdge.Common.ReturnData
public import Anderson2D.Source.Defs

/-!
# The column of a failure

(25.7) [eq:G101]: a component that fails its tests has a column that is small in the optical norm
after the normalization by its maximum on the region of the component.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Forest Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- At a positive solution `G` is invertible and `G⁻¹ = A − iR²` with `A` Hermitian and
`R = diag √(βy)`, from `C⁻¹ = L − i`, §25.5 [sub:common-path-5]. -/
private theorem failColumn_inv {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d) :
    IsUnit d.G.det ∧ IsUnit (Rmat d).det ∧ ∃ A : Matrix (Site l) (Site l) ℂ, A.IsHermitian ∧
      d.G⁻¹ = A - Complex.I • (Rmat d * Rmat d) := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  have hR : IsUnit (Rmat d).det := by
    rw [Rmat, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun x _ => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have hRH : (Rmat d).IsHermitian := by
    unfold Rmat
    exact isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)
  have hCR : d.C = Rmat d * d.G * Rmat d := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [Rmat, mul_diagonal, diagonal_mul]
    simp only [RespData.C, of_apply, Real.sqrt_mul hβ.le]
    push_cast
    linear_combination -(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  have hCu : IsUnit d.C.det := by
    by_contra h
    rw [nonsing_inv_apply_not_isUnit _ h] at hC
    have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
    simp at this
  have hG : IsUnit d.G.det := by
    rw [hCR, det_mul, det_mul] at hCu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hCu)
  refine ⟨hG, hR, Rmat d * (Stage.realL d).map Complex.ofReal * Rmat d, ?_, ?_⟩
  · have hLH : ((Stage.realL d).map Complex.ofReal).IsHermitian := by
      refine IsHermitian.ext fun x z => ?_
      rw [map_apply, map_apply, Complex.star_def, Complex.conj_ofReal, hL.apply]
    have h := isHermitian_mul_mul_conjTranspose (Rmat d) hLH
    rwa [hRH.eq] at h
  · have h1 : Rmat d * d.C⁻¹ * Rmat d = d.G⁻¹ := by
      rw [hCR, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hR, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hR,
        Matrix.mul_one]
    rw [← h1, hC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]

/-- The Ward identity for `G⁻¹ + Δ` with `Δ` Hermitian, `Im (((G⁻¹ + Δ)v)* v) = ‖Rv‖²`, and its
invertibility, §25.5 [sub:common-path-5], before (25.7) [eq:G101]. -/
private theorem failColumn_ward {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    {Δ : Matrix (Site l) (Site l) ℂ} (hΔ : Δ.IsHermitian) :
    IsUnit (d.G⁻¹ + Δ).det ∧
      ∀ v, l2sq (Rmat d *ᵥ v) = (star ((d.G⁻¹ + Δ) *ᵥ v) ⬝ᵥ v).im := by
  obtain ⟨-, hR, A, hA, hinv⟩ := failColumn_inv hd
  have hRH : (Rmat d)ᴴ = Rmat d := by
    unfold Rmat
    exact (isHermitian_diagonal_of_self_adjoint _
      (funext fun x => Complex.conj_ofReal _)).eq
  have hward : ∀ v, l2sq (Rmat d *ᵥ v) = (star ((d.G⁻¹ + Δ) *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hH : (A + Δ).IsHermitian := hA.add hΔ
    have e1 : d.G⁻¹ + Δ = (A + Δ) - Complex.I • (Rmat d * Rmat d) := by rw [hinv]; abel
    have e2 : (star ((A + Δ) *ᵥ v) ⬝ᵥ v).im = 0 := by
      have h := hH.im_star_dotProduct_mulVec_self v
      rw [star_mulVec, hH.eq, ← dotProduct_mulVec]
      exact h
    have e3 : star ((Rmat d * Rmat d) *ᵥ v) ⬝ᵥ v = ((l2sq (Rmat d *ᵥ v) : ℝ) : ℂ) := by
      rw [← mulVec_mulVec, star_mulVec, hRH, ← dotProduct_mulVec]
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [e1, sub_mulVec, smul_mulVec, star_sub, star_smul, sub_dotProduct, smul_dotProduct, e3,
      Complex.sub_im, e2, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w h => ?_),
    hward⟩
  have h0 : (d.G⁻¹ + Δ) *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
  have h1 := hward (v - w)
  rw [h0, star_zero, zero_dotProduct, Complex.zero_im] at h1
  have h2 : Rmat d *ᵥ (v - w) = 0 := by
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg
      ‖(Rmat d *ᵥ (v - w)) x‖).1 h1 x (Finset.mem_univ x)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 this)
  have h3 : v - w = 0 := by
    have := congrArg (fun u => (Rmat d)⁻¹ *ᵥ u) h2
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hR, one_mulVec, mulVec_zero] using this
  exact sub_eq_zero.1 h3

/-- The normalized column of a failure, (25.7) [eq:G101], for the change `Δ` with region `F` at the
state `d`: `W = μG_S e_j` with `μ = M_F⁻¹`, the source `ξ = μe_j − ΔW`, the maximum one on `F`, the
sizes with the loss `δ`, and `‖RW‖ ≤ e^{−θt + δ}`. -/
structure FailCol (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (F : Finset (Site l))
    (θ δ h t : ℝ) (j : Site l) (μ : ℝ) (W ξ : Site l → ℂ) : Prop where
  /-- The column starts within `10e^{3t}` scaled units of the region. -/
  near : ∃ s ∈ F, h * torusDist j s ≤ 10 * Real.exp (3 * t)
  /-- The normalization. -/
  coef : 0 < μ ∧ μ ≤ Real.exp δ
  /-- The column. -/
  col : W = fun x => (μ : ℂ) * gB d Δ x j
  /-- The source. -/
  src : ξ = Pi.single j (μ : ℂ) - Δ *ᵥ W
  /-- `G⁻¹W = ξ`. -/
  eq : W = d.G *ᵥ ξ
  /-- The maximum on the region is one. -/
  max : (∃ a ∈ F, ‖W a‖ = 1) ∧ ∀ a ∈ F, ‖W a‖ ≤ 1
  /-- The sup norm and the first norm of the source. -/
  size : (∀ x, ‖W x‖ ≤ Real.exp δ) ∧ ∑ x, ‖ξ x‖ ≤ Real.exp δ
  /-- The optical norm. -/
  small : Real.sqrt (l2sq (Rmat d *ᵥ W)) ≤ Real.exp (-(θ * t) + δ)

/-- A matrix with entries at most `a` sends the first norm to the sup norm with the factor `a`,
§25.5 [sub:common-path-5], before (25.7) [eq:G101]. -/
private theorem failColumn_le {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (hM : ∀ x z, ‖M x z‖ ≤ a)
    (f : Site l → ℂ) (x : Site l) : ‖(M *ᵥ f) x‖ ≤ a * ∑ z, ‖f z‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x z) (norm_nonneg _)

/-- (25.7) [eq:G101]: with entries and `1/y` at most `e^{αt}` and `∑|Δ_xy| ≤ e^{αt}`, a failure of
the tests has a column `FailCol` with the loss `δ = 5αt`, for `log 4 ≤ αt` and `10α ≤ θ`. -/
theorem fail_column {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {F : Finset (Site l)}
    {θ α h t : ℝ} (hd : Anderson2D.Stage.SrcRoot d) (hh : 0 < h) (hΔ : RealSym Δ) (hF : F.Nonempty)
    (hs : ∀ x z, Δ x z ≠ 0 → x ∈ F ∧ z ∈ F) (hα : 0 < α ∧ 10 * α ≤ θ) (ht : Real.log 4 ≤ α * t)
    (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp (α * t))
    (hsum : ∑ x, ∑ z, ‖Δ x z‖ ≤ Real.exp (α * t))
    (hfail : ¬ Success d Δ F θ t (-(2 * Real.log h))) :
    ∃ j μ W ξ, FailCol d Δ F θ (5 * α * t) h t j μ W ξ := by
  obtain ⟨hα0, hθ⟩ := hα
  have ht0 : 0 < t :=
    pos_of_mul_pos_right ((Real.log_pos (by norm_num : (1 : ℝ) < 4)).trans_le ht) hα0.le
  have hθt : 10 * (α * t) ≤ θ * t := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hθ ht0.le
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (α * t) := ⟨_, rfl⟩
  have ha4 : 4 ≤ a := ha ▸ (Real.log_le_iff_le_exp (by norm_num)).1 ht
  have ha0 : 0 < a := by linarith
  have hpow : ∀ n : ℕ, Real.exp (n * (α * t)) = a ^ n := fun n => by rw [ha, Real.exp_natCast_mul]
  have hG : ∀ x z, ‖d.G x z‖ ≤ a := fun x z => by
    have h1 := hcap x z
    have h2 : 0 ≤ 1 / d.y x := (one_div_pos.2 (hd.2.2.1 x)).le
    linarith
  have hy : ∀ x, a⁻¹ ≤ d.y x := fun x => by
    have h1 : 1 / d.y x ≤ a := by
      have := hcap x x
      linarith [norm_nonneg (d.G x x)]
    rw [one_div] at h1
    exact inv_le_of_inv_le₀ (hd.2.2.1 x) h1
  have hnear : ∀ x, (∃ s ∈ F, (torusDist x s : ℝ) ≤
      10 * Real.exp (3 * t) * Real.exp (-(2 * Real.log h) / 2)) →
      ∃ s ∈ F, h * torusDist x s ≤ 10 * Real.exp (3 * t) := by
    rintro x ⟨s, hsF, h1⟩
    have e : Real.exp (-(2 * Real.log h) / 2) = h⁻¹ := by
      rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh]
    rw [e, le_mul_inv_iff₀ hh, mul_comm] at h1
    exact ⟨s, hsF, h1⟩
  have hbad : ∃ j, (∃ s ∈ F, h * torusDist j s ≤ 10 * Real.exp (3 * t)) ∧
      ((∃ x, Real.exp (5 * θ * t) < ‖gB d Δ x j‖) ∨
        (gB d Δ j j).im < Real.exp (-(2 * θ * t))) := by
    by_contra hc
    push Not at hc
    refine hfail fun x hx => ⟨(hc x (hnear x hx)).2, fun z hz => ?_⟩
    exact (hc z (hnear z hz)).1 x
  obtain ⟨j, hj, hcase⟩ := hbad
  obtain ⟨hP, hW⟩ := failColumn_ward hd hΔ.1
  obtain ⟨hGu, -⟩ := failColumn_inv hd
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = gB d Δ *ᵥ Pi.single j 1 := ⟨_, rfl⟩
  have hvx : ∀ x, v x = gB d Δ x j := fun x => by rw [hv, mulVec_single_one]; rfl
  have hPv : (d.G⁻¹ + Δ) *ᵥ v = Pi.single j 1 := by
    rw [hv, gB, mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec]
  have hstar : ∀ u : Site l → ℂ, star (Pi.single j 1 : Site l → ℂ) ⬝ᵥ u = u j := fun u => by
    rw [← Pi.single_star, star_one, single_one_dotProduct]
  have hGinv : d.G * d.G⁻¹ = 1 := mul_nonsing_inv _ hGu
  have hveq : v = d.G *ᵥ (Pi.single j 1 - Δ *ᵥ v) := by
    have h1 : d.G⁻¹ *ᵥ v = Pi.single j 1 - Δ *ᵥ v := by
      rw [← hPv, add_mulVec, add_sub_cancel_right]
    rw [← h1, mulVec_mulVec, hGinv, one_mulVec]
  have hward : l2sq (Rmat d *ᵥ v) = (v j).im := by rw [hW v, hPv, hstar]
  obtain ⟨b, hbF, hmax⟩ := F.exists_max_image (fun x => ‖v x‖) hF
  obtain ⟨M, hM⟩ : ∃ M, M = ‖v b‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ norm_nonneg _
  have hΔv : ∑ x, ‖(Δ *ᵥ v) x‖ ≤ a * M := by
    have h1 : ∀ x, ‖(Δ *ᵥ v) x‖ ≤ ∑ z, ‖Δ x z‖ * M := fun x => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul]
      by_cases h0 : Δ x z = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hM ▸ hmax z (hs x z h0).2) (norm_nonneg _)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (ha ▸ hsum) hM0
  have hsup : ∀ x, ‖v x‖ ≤ a + a ^ 2 * M := fun x => by
    have h1 : ∑ z, ‖(Pi.single j 1 - Δ *ᵥ v : Site l → ℂ) z‖ ≤ 1 + a * M := by
      refine (Finset.sum_le_sum fun z _ => norm_sub_le _ _).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) hΔv
      simp [Pi.single_apply, apply_ite norm]
    have h2 := failColumn_le hG (Pi.single j 1 - Δ *ᵥ v) x
    rw [← hveq] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 ha0.le).trans (le_of_eq (by ring)))
  have key : 0 < M ∧ M⁻¹ ≤ 2 * a ^ 2 ∧
      l2sq (Rmat d *ᵥ v) ≤ (a ^ 5 * Real.exp (-(θ * t)) * M) ^ 2 := by
    rcases hcase with ⟨x, hx⟩ | hx
    · rw [← hvx] at hx
      have hL : a ^ 50 ≤ Real.exp (5 * θ * t) := by
        rw [← hpow]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      have h50 : 2 * a ≤ a ^ 50 := by
        have : 2 ≤ a ^ 49 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
        calc 2 * a ≤ a ^ 49 * a := mul_le_mul_of_nonneg_right this ha0.le
          _ = a ^ 50 := by ring
      have h1 : Real.exp (5 * θ * t) < a + a ^ 2 * M := hx.trans_le (hsup x)
      have h2 : Real.exp (5 * θ * t) < 2 * a ^ 2 * M := by nlinarith
      have hM1 : 1 ≤ M := by
        have : 2 * a ^ 2 ≤ a ^ 50 := by
          have : 2 ≤ a ^ 48 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
          calc 2 * a ^ 2 ≤ a ^ 48 * a ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = a ^ 50 := by ring
        have : 2 * a ^ 2 * 1 ≤ 2 * a ^ 2 * M := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      have hM' : 0 < M := by linarith
      refine ⟨hM', ?_, ?_⟩
      · rw [inv_le_iff_one_le_mul₀ hM']
        have : 1 ≤ a ^ 50 := one_le_pow₀ (by linarith)
        linarith
      · have h3 : l2sq (Rmat d *ᵥ v) ≤ 2 * a ^ 2 * M := by
          rw [hward]
          refine (Complex.im_le_norm _).trans ((hsup j).trans ?_)
          have h4 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
          have h5 : a ≤ a ^ 2 * M := h4.trans (le_mul_of_one_le_right (sq_nonneg _) hM1)
          linarith
        have h4 : 2 ≤ a ^ 8 * Real.exp (-(2 * (θ * t))) * M := by
          have h5 : Real.exp (-(2 * (θ * t))) * Real.exp (5 * θ * t) = Real.exp (3 * (θ * t)) := by
            rw [← Real.exp_add]; ring_nf
          have h6 : 1 ≤ Real.exp (3 * (θ * t)) := Real.one_le_exp (by
            have := mul_pos hα0 ht0; linarith)
          have h7 : 4 ≤ a ^ 6 := ha4.trans (le_self_pow₀ (by linarith) (by norm_num))
          have h8 : a ^ 8 * Real.exp (-(2 * (θ * t))) * Real.exp (5 * θ * t) ≤
              a ^ 8 * Real.exp (-(2 * (θ * t))) * (2 * a ^ 2 * M) :=
            mul_le_mul_of_nonneg_left h2.le (by positivity)
          rw [mul_assoc, h5] at h8
          have h9 : a ^ 8 ≤ a ^ 8 * Real.exp (3 * (θ * t)) :=
            le_mul_of_one_le_right (by positivity) h6
          have h10 : 4 * a ^ 2 ≤ a ^ 8 := by
            calc 4 * a ^ 2 ≤ a ^ 6 * a ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
              _ = a ^ 8 := by ring
          have h11 : 2 * (2 * a ^ 2) ≤
              (a ^ 8 * Real.exp (-(2 * (θ * t))) * M) * (2 * a ^ 2) := by
            linarith
          exact le_of_mul_le_mul_right h11 (by positivity)
        have h12 : (a ^ 5 * Real.exp (-(θ * t)) * M) ^ 2 =
            a ^ 2 * M * (a ^ 8 * Real.exp (-(2 * (θ * t))) * M) := by
          have : Real.exp (-(2 * (θ * t))) = Real.exp (-(θ * t)) ^ 2 := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
          rw [this]; ring
        rw [h12]
        refine h3.trans ?_
        calc 2 * a ^ 2 * M = a ^ 2 * M * 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    · rw [← hvx] at hx
      have hRv : l2sq (Rmat d *ᵥ v) < Real.exp (-(2 * θ * t)) := hward ▸ hx
      obtain ⟨g, hg⟩ : ∃ g, g = Δ *ᵥ v := ⟨_, rfl⟩
      have hg1 : ∑ z, ‖g z‖ ≤ a * M := hg ▸ hΔv
      obtain ⟨hP0, hW0⟩ := failColumn_ward hd (Matrix.isHermitian_zero (n := Site l) (α := ℂ))
      have hWG : ∀ f : Site l → ℂ, l2sq (Rmat d *ᵥ (d.G *ᵥ f)) = (star f ⬝ᵥ (d.G *ᵥ f)).im := by
        intro f
        rw [hW0, add_zero, mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
      have hsplit : d.G *ᵥ Pi.single j 1 = v + d.G *ᵥ g :=
        calc d.G *ᵥ Pi.single j 1 = d.G *ᵥ ((Pi.single j 1 - Δ *ᵥ v) + g) := by
              rw [hg, sub_add_cancel]
          _ = v + d.G *ᵥ g := by rw [mulVec_add, ← hveq]
      have hGg : l2sq (Rmat d *ᵥ (d.G *ᵥ g)) ≤ a ^ 3 * M ^ 2 := by
        rw [hWG]
        have h1 : ‖star g ⬝ᵥ (d.G *ᵥ g)‖ ≤ ∑ x, ‖g x‖ * (a * ∑ z, ‖g z‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [norm_mul, Pi.star_apply, norm_star]
          exact mul_le_mul_of_nonneg_left (failColumn_le hG g x) (norm_nonneg _)
        rw [← Finset.sum_mul] at h1
        have h2 : 0 ≤ ∑ z, ‖g z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        refine (Complex.im_le_norm _).trans (h1.trans ?_)
        calc (∑ z, ‖g z‖) * (a * ∑ z, ‖g z‖) ≤ (a * M) * (a * (a * M)) := by gcongr
          _ = a ^ 3 * M ^ 2 := by ring
      have hyj : l2sq (Rmat d *ᵥ (d.G *ᵥ Pi.single j 1)) = d.y j := by
        rw [hWG, hstar, mulVec_single_one]
        exact congrArg Complex.im (hd.2.2.2.1 j).symm
      have htri : ∀ p q : Site l → ℂ, l2sq (Rmat d *ᵥ (p + q)) ≤
          2 * l2sq (Rmat d *ᵥ p) + 2 * l2sq (Rmat d *ᵥ q) := fun p q => by
        unfold l2sq
        rw [mulVec_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have h1 := norm_add_le ((Rmat d *ᵥ p) x) ((Rmat d *ᵥ q) x)
        rw [Pi.add_apply]
        calc _ ≤ (‖(Rmat d *ᵥ p) x‖ + ‖(Rmat d *ᵥ q) x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ _ := by rw [← mul_add]; exact add_sq_le
      have h20 : Real.exp (-(2 * θ * t)) ≤ (a ^ 20)⁻¹ := by
        rw [← hpow, ← Real.exp_neg]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      have h4 : a⁻¹ ≤ 2 * (a ^ 20)⁻¹ + 2 * (a ^ 3 * M ^ 2) := by
        refine (hy j).trans ?_
        rw [← hyj, hsplit]
        refine (htri _ _).trans ?_
        linarith
      have h5 : 4 * (a ^ 20)⁻¹ ≤ a⁻¹ := by
        have h6 : 4 ≤ a ^ 19 := ha4.trans (le_self_pow₀ (by linarith) (by norm_num))
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),
          show a⁻¹ * a ^ 20 = a ^ 19 by field_simp]
        exact h6
      have h7 : 1 ≤ 4 * a ^ 4 * M ^ 2 := by
        have h8 : a⁻¹ ≤ 4 * (a ^ 3 * M ^ 2) := by linarith
        have h9 := mul_le_mul_of_nonneg_left h8 ha0.le
        rw [mul_inv_cancel₀ ha0.ne'] at h9
        linarith
      have h10 : 1 ≤ 2 * a ^ 2 * M := by
        refine (one_le_sq_iff₀ (by positivity)).1 ?_
        linarith
      have hM' : 0 < M := by
        refine lt_of_le_of_ne hM0 fun h => ?_
        rw [← h, mul_zero] at h10
        norm_num at h10
      refine ⟨hM', (inv_le_iff_one_le_mul₀ hM').2 h10, hRv.le.trans ?_⟩
      have h11 : 1 ≤ a ^ 5 * M := by
        have h12 : 2 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith) three_ne_zero)
        calc (1 : ℝ) ≤ 2 * a ^ 2 * M := h10
          _ ≤ a ^ 3 * a ^ 2 * M := by gcongr
          _ = a ^ 5 * M := by ring
      have e : Real.exp (-(2 * θ * t)) = Real.exp (-(θ * t)) ^ 2 := by
        rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      rw [e]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
      calc Real.exp (-(θ * t)) = 1 * Real.exp (-(θ * t)) := (one_mul _).symm
        _ ≤ (a ^ 5 * M) * Real.exp (-(θ * t)) :=
            mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le
        _ = a ^ 5 * Real.exp (-(θ * t)) * M := by ring
  obtain ⟨hM', hμ2, hsmall⟩ := key
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = M⁻¹ := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμ ▸ inv_pos.2 hM'
  have hμM : μ * M = 1 := by rw [hμ, inv_mul_cancel₀ hM'.ne']
  have hμa : μ ≤ 2 * a ^ 2 := hμ ▸ hμ2
  have h5 : Real.exp (5 * α * t) = a ^ 5 := by
    rw [← hpow]; push_cast; ring_nf
  have hbig : 2 * a ^ 3 + a ^ 2 ≤ a ^ 5 ∧ 2 * a ^ 2 + a ≤ a ^ 5 := by
    have h1 : 16 ≤ a ^ 2 := by nlinarith
    have h2 : 16 * a ^ 3 ≤ a ^ 5 := by
      calc 16 * a ^ 3 ≤ a ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = a ^ 5 := by ring
    have h3 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h6 : 0 ≤ a ^ 3 := by positivity
    exact ⟨by linarith, by linarith⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Site l → ℂ, W = fun x => (μ : ℂ) * gB d Δ x j := ⟨_, rfl⟩
  have hWv : W = (μ : ℂ) • v := by
    funext x
    rw [hWdef, Pi.smul_apply, smul_eq_mul, hvx]
  have hWn : ∀ x, ‖W x‖ = μ * ‖v x‖ := fun x => by
    rw [hWv, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ0.le]
  have hsingle : (Pi.single j (μ : ℂ) : Site l → ℂ) = (μ : ℂ) • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨j, μ, W, Pi.single j (μ : ℂ) - Δ *ᵥ W, hj, ⟨hμ0, ?_⟩, hWdef, rfl, ?_,
    ⟨⟨b, hbF, ?_⟩, fun x hx => ?_⟩, ⟨fun x => ?_, ?_⟩, ?_⟩
  · rw [h5]
    have := hbig.2
    linarith
  · have e : (Pi.single j (μ : ℂ) : Site l → ℂ) - Δ *ᵥ W =
        (μ : ℂ) • (Pi.single j 1 - Δ *ᵥ v) := by
      rw [hWv, mulVec_smul, hsingle, smul_sub]
    rw [e, mulVec_smul, ← hveq, hWv]
  · rw [hWn, ← hM, hμM]
  · rw [hWn, ← hμM]
    exact mul_le_mul_of_nonneg_left (hM ▸ hmax x hx) hμ0.le
  · rw [hWn, h5]
    refine (mul_le_mul_of_nonneg_left (hsup x) hμ0.le).trans ?_
    have e : μ * (a + a ^ 2 * M) = a * μ + a ^ 2 := by linear_combination a ^ 2 * hμM
    rw [e]
    have h1 : a * μ ≤ 2 * a ^ 3 :=
      (mul_le_mul_of_nonneg_left hμa ha0.le).trans (le_of_eq (by ring))
    linarith [hbig.1]
  · rw [h5]
    have h1 : ∑ x, ‖(Pi.single j (μ : ℂ) : Site l → ℂ) x‖ = μ := by
      simp [Pi.single_apply, apply_ite norm, abs_of_pos hμ0]
    have h2 : ∑ x, ‖(Δ *ᵥ W) x‖ ≤ a := by
      have h3 : ∀ x, ‖(Δ *ᵥ W) x‖ = μ * ‖(Δ *ᵥ v) x‖ := fun x => by
        rw [hWv, mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hμ0.le]
      simp only [h3, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hΔv hμ0.le).trans (le_of_eq ?_)
      linear_combination a * hμM
    refine (Finset.sum_le_sum fun x _ => norm_sub_le _ _).trans ?_
    rw [Finset.sum_add_distrib, h1]
    linarith [hbig.2]
  · have h1 : l2sq (Rmat d *ᵥ W) = μ ^ 2 * l2sq (Rmat d *ᵥ v) := by
      unfold l2sq
      rw [hWv, mulVec_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ0.le, mul_pow]
    have h2 : Real.exp (-(θ * t) + 5 * α * t) = a ^ 5 * Real.exp (-(θ * t)) := by
      rw [Real.exp_add, h5, mul_comm]
    rw [h2, Real.sqrt_le_left (by positivity), h1]
    refine (mul_le_mul_of_nonneg_left hsmall (sq_nonneg μ)).trans (le_of_eq ?_)
    rw [← mul_pow]
    congr 1
    linear_combination a ^ 5 * Real.exp (-(θ * t)) * hμM

/-- The column of a component solves the equation of the native operator away from the other
residuals, §25.5 [sub:common-path-5], after (25.7) [eq:G101]. -/
theorem failCol_rows {kt : ℕ} [NeZero kt] {d : RespData l} {E : ℝ} {Z : Site l → ℝ}
    {Fa : TileIndex kt kt → Finset (Site l)} {R : TileIndex kt kt → Matrix (Site l) (Site l) ℂ}
    (hs : ∀ a x z, R a x z ≠ 0 → x ∈ Fa a ∧ z ∈ Fa a) {X S : Finset (TileIndex kt kt)} (hS : S ⊆ X)
    (hd : Anderson2D.Stage.SrcRoot d)
    (hres : d.G = (fieldPencil (respHam' (tileOp R X) Z) E d.β d.ν)⁻¹) {θ δ h t μ : ℝ} {j : Site l}
    {W ξ : Site l → ℂ} (hW : FailCol d (tilePt R S) (tileReg Fa S) θ δ h t j μ W ξ) {x : Site l}
    (hx : x ∉ tileReg Fa (X \ S)) :
    (respHam Z *ᵥ W) x - (E : ℂ) * W x = (Pi.single j (μ : ℂ) : Site l → ℂ) x +
      (d.β : ℂ) * d.ν x * W x := by
  obtain ⟨hGu, -⟩ := failColumn_inv hd
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil (respHam' (tileOp R X) Z) E d.β d.ν := ⟨_, rfl⟩
  rw [← hP] at hres
  have hPu : IsUnit P.det := by
    by_contra h
    rw [hres, nonsing_inv_apply_not_isUnit _ h, det_zero] at hGu
    exact not_isUnit_zero hGu
  have hinv : d.G⁻¹ = P := by rw [hres, nonsing_inv_nonsing_inv _ hPu]
  have hPW : P *ᵥ W = ξ := by
    rw [← hinv]
    conv_lhs => rw [hW.eq]
    rw [mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
  have hP' : P = respHam Z - (tilePt R (X \ S) + tilePt R S) - (E : ℂ) • 1 -
      (d.β : ℂ) • diagonal d.ν := by
    have e : tilePt R (X \ S) + tilePt R S = ∑ a ∈ X, R a := Finset.sum_sdiff hS
    rw [hP, e]
    unfold fieldPencil respHam' tileOp respHam
    abel
  have hz : (tilePt R (X \ S) *ᵥ W) x = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h1 : tilePt R (X \ S) x z = 0 := by
      unfold tilePt
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun a ha => ?_
      by_contra h
      exact hx (Finset.mem_biUnion.2 ⟨a, ha, (hs a x z h).1⟩)
    change tilePt R (X \ S) x z * W z = 0
    rw [h1, zero_mul]
  have key := congrFun hPW x
  have hdiag : (diagonal d.ν *ᵥ W) x = d.ν x * W x := mulVec_diagonal _ _ _
  rw [hP', hW.src] at key
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hz, hdiag] at key
  linear_combination key

/-- The forcing in the equation of the column, §25.5 [sub:common-path-5]: `h⁻²β|ν W| ≤ e^{−t + 2δ}`
in sup norm. -/
theorem failCol_force {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {F : Finset (Site l)}
    {θ δ h t μ u : ℝ} {j : Site l} {W ξ : Site l → ℂ} (hW : FailCol d Δ F θ δ h t j μ W ξ)
    (hh : 0 < h) (hu : 1 ≤ u) (hβ : d.β = h ^ 2 * Real.exp (-t) / u)
    (hν : ∀ x, ‖d.ν x‖ ≤ Real.exp δ) (x : Site l) :
    ‖(d.β : ℂ) * d.ν x * W x‖ / h ^ 2 ≤ Real.exp (-t + 2 * δ) := by
  have hu0 : 0 < u := by linarith
  have hβ0 : 0 ≤ d.β := by rw [hβ]; positivity
  have h1 : d.β ≤ h ^ 2 * Real.exp (-t) := by
    rw [hβ]
    exact div_le_self (by positivity) hu
  have e : Real.exp (-t + 2 * δ) = Real.exp (-t) * Real.exp δ * Real.exp δ := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0, div_le_iff₀ (by positivity),
    e]
  calc d.β * ‖d.ν x‖ * ‖W x‖ ≤ h ^ 2 * Real.exp (-t) * Real.exp δ * Real.exp δ := by
        gcongr
        exacts [hν x, hW.size.1 x]
    _ = Real.exp (-t) * Real.exp δ * Real.exp δ * h ^ 2 := by ring

end AndersonEdge
