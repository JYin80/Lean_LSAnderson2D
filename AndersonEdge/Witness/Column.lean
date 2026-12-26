module

public import AndersonEdge.Common.FailColumn

/-!
# The failed column at a late test

§41.1 [inw:35.1]: the failure of the test at one site, the normalized column (41.1) [eq:D16] of the
restored resolvent at that site for entries of logarithm `b = o(R)`, the absence of a failure when
nothing is restored, and the Ward identity at the restored matrix with the field before the removal.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Spatial Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The failure of the test of §25.5 [sub:common-path-5] at the column `j`, §41 [sec:witness]:
`j` is within `10e^{3t}e^{X/2}` sites of the region, and either `Im G_S(j, j) < e^{−2τt}` or an
entry `G_S(z, j)` at a site `z` near the region exceeds `e^{5τt}`. -/
def failAt (d : RespData l) (Δ : Matrix (Site l) (Site l) ℂ) (F : Finset (Site l)) (τ t X : ℝ)
    (j : Site l) : Prop :=
  (∃ s ∈ F, (torusDist j s : ℝ) ≤ 10 * Real.exp (3 * t) * Real.exp (X / 2)) ∧
    ((gB d Δ j j).im < Real.exp (-(2 * τ * t)) ∨ ∃ z, (∃ s ∈ F, (torusDist z s : ℝ) ≤
      10 * Real.exp (3 * t) * Real.exp (X / 2)) ∧ Real.exp (5 * τ * t) < ‖gB d Δ z j‖)

/-- A matrix `A − iR²` with `A` Hermitian and `R = diag √(βy)` positive is invertible, and
`Im ((Pv)* v) = ‖Rv‖²`, the Ward identity of §41.1 [inw:35.1]. -/
private theorem column_ward {d : RespData l} (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    {A P : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian)
    (hP : P = A - Complex.I • (Rmat d * Rmat d)) :
    IsUnit P.det ∧ ∀ v, l2sq (Rmat d *ᵥ v) = (star (P *ᵥ v) ⬝ᵥ v).im := by
  have hward : ∀ v, l2sq (Rmat d *ᵥ v) = (star (P *ᵥ v) ⬝ᵥ v).im := fun v => by
    have hR : (Rmat d)ᴴ = Rmat d := by
      unfold Rmat
      exact (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _)).eq
    have h1 : (star (A *ᵥ v) ⬝ᵥ v).im = 0 := by
      rw [star_mulVec, hA.eq, ← dotProduct_mulVec]
      exact hA.im_star_dotProduct_mulVec_self v
    have h2 : star ((Rmat d * Rmat d) *ᵥ v) ⬝ᵥ v = ((l2sq (Rmat d *ᵥ v) : ℝ) : ℂ) := by
      rw [← mulVec_mulVec, star_mulVec, hR, ← dotProduct_mulVec]
      unfold l2sq dotProduct
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hP, sub_mulVec, smul_mulVec, star_sub, star_smul, sub_dotProduct, smul_dotProduct, h2,
      Complex.sub_im, h1, smul_eq_mul, Complex.star_def, Complex.conj_I]
    simp
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (Matrix.mulVecLin P)).2 fun v h => ?_)), hward⟩
  have h1 := hward v
  rw [mulVecLin_apply] at h
  rw [h, star_zero, zero_dotProduct, Complex.zero_im] at h1
  funext x
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg
    ‖(Rmat d *ᵥ v) x‖).1 h1 x (Finset.mem_univ x)
  have h3 : (Rmat d *ᵥ v) x = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 h2)
  rw [Rmat, mulVec_diagonal] at h3
  exact (mul_eq_zero.1 h3).resolve_left
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne')

/-- At a positive solution `G` is invertible and `G⁻¹ = A − iR²` with `A` Hermitian, from
`C⁻¹ = L − i`, §41.1 [inw:35.1]. -/
private theorem column_inv {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d) :
    IsUnit d.G.det ∧ ∃ A : Matrix (Site l) (Site l) ℂ, A.IsHermitian ∧
      d.G⁻¹ = A - Complex.I • (Rmat d * Rmat d) := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  have hR : IsUnit (Rmat d).det := by
    rw [Rmat, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun x _ => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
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
  refine ⟨hG, Rmat d * (Stage.realL d).map Complex.ofReal * Rmat d, ?_, ?_⟩
  · refine IsHermitian.ext fun x z => ?_
    rw [Rmat, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul, map_apply, map_apply,
      hL.apply]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  · have h1 : Rmat d * d.C⁻¹ * Rmat d = d.G⁻¹ := by
      rw [hCR, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hR, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hR,
        Matrix.mul_one]
    rw [← h1, hC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]

/-- A matrix with entries at most `a` sends the first norm to the sup norm with the factor `a`,
§41.1 [inw:35.1]. -/
private theorem column_le {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (hM : ∀ x z, ‖M x z‖ ≤ a)
    (f : Site l → ℂ) (x : Site l) : ‖(M *ᵥ f) x‖ ≤ a * ∑ z, ‖f z‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM x z) (norm_nonneg _)

/-- The exponents of the large entry, §41.1 [inw:35.1]: `m` is the maximum on the region,
`s = e^{−θt}` and `q = ‖R_βv‖²`. -/
private theorem column_large {a s m q : ℝ} (ha : 4 ≤ a) (hs : 0 < s) (hsa : s * a ^ 10 ≤ 1)
    (hm : 0 ≤ m) (h : 1 ≤ s ^ 5 * (a + a ^ 2 * m)) (hq : q ≤ a + a ^ 2 * m) :
    1 ≤ 2 * a ^ 2 * m ∧ q ≤ (a ^ 5 * s * m) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h1 : ∀ n : ℕ, 1 ≤ a ^ n := fun n => one_le_pow₀ (by linarith)
  have hs1 : s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (h1 10) hs.le
    linarith
  have h2 : s ^ 5 * a ^ 2 ≤ 1 / 4 := by
    have h3 : s ^ 5 ≤ s := pow_le_of_le_one hs.le hs1 (by norm_num)
    have h4 : 4 * a ^ 2 ≤ a ^ 10 := by
      calc 4 * a ^ 2 ≤ a ^ 8 * a ^ 2 := mul_le_mul_of_nonneg_right
            (ha.trans (le_self_pow₀ (by linarith) (by norm_num))) (sq_nonneg a)
        _ = a ^ 10 := by ring
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
    have h6 := mul_le_mul_of_nonneg_left h4 hs.le
    linarith
  have ha2 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have h3 : s ^ 5 * a ≤ s ^ 5 * a ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
  have h4 : 1 / 2 ≤ s ^ 5 * a ^ 2 * m := by linarith
  have hm1 : 1 ≤ m := by nlinarith
  have h5 : a ^ 2 ≤ a ^ 2 * m := le_mul_of_one_le_right (sq_nonneg a) hm1
  refine ⟨by linarith [h1 2], ?_⟩
  have h6 : 2 ≤ a ^ 8 * s ^ 2 * m := by
    have h7 : s ^ 5 ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
    have h8 : 4 ≤ a ^ 6 := ha.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc (2 : ℝ) = 4 * (1 / 2) := by norm_num
      _ ≤ a ^ 6 * (s ^ 5 * a ^ 2 * m) := by gcongr
      _ = s ^ 5 * (a ^ 8 * m) := by ring
      _ ≤ s ^ 2 * (a ^ 8 * m) := by gcongr
      _ = a ^ 8 * s ^ 2 * m := by ring
  calc q ≤ a ^ 2 * m * 2 := by linarith
    _ ≤ a ^ 2 * m * (a ^ 8 * s ^ 2 * m) := by gcongr
    _ = (a ^ 5 * s * m) ^ 2 := by ring

/-- The exponents of the small response, §41.1 [inw:35.1]: `m` is the maximum on the region,
`s = e^{−θt}` and `q = ‖R_βv‖²`. -/
private theorem column_small {a s m q : ℝ} (ha : 4 ≤ a) (hs : 0 < s) (hsa : s * a ^ 10 ≤ 1)
    (hm : 0 ≤ m) (h : a⁻¹ ≤ 2 * q + 2 * (a ^ 3 * m ^ 2)) (hq : q ≤ s ^ 2) :
    1 ≤ 2 * a ^ 2 * m ∧ q ≤ (a ^ 5 * s * m) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h1 : 4 * (a * s ^ 2) ≤ 1 := by
    have h2 : 4 * a ≤ (a ^ 10) ^ 2 := by
      calc 4 * a ≤ a ^ 19 * a := mul_le_mul_of_nonneg_right
            (ha.trans (le_self_pow₀ (by linarith) (by norm_num))) ha0.le
        _ = (a ^ 10) ^ 2 := by ring
    calc 4 * (a * s ^ 2) = 4 * a * s ^ 2 := by ring
      _ ≤ (a ^ 10) ^ 2 * s ^ 2 := by gcongr
      _ = (s * a ^ 10) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (by positivity) hsa
  have h2 := mul_le_mul_of_nonneg_left (h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hq zero_le_two) _)) ha0.le
  rw [mul_inv_cancel₀ ha0.ne'] at h2
  have h3 : 1 ≤ 2 * a ^ 2 * m := by
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    linarith
  refine ⟨h3, hq.trans (pow_le_pow_left₀ hs.le ?_ 2)⟩
  have h4 : 2 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith) three_ne_zero)
  calc s = s * 1 := (mul_one s).symm
    _ ≤ s * (2 * a ^ 2 * m) := by gcongr
    _ ≤ s * (a ^ 3 * a ^ 2 * m) := by gcongr
    _ = a ^ 5 * s * m := by ring

/-- `‖R_βGf‖² = Im (f* Gf)` at a positive solution, §41.1 [inw:35.1]. -/
private theorem column_energy {d : RespData l} (hd : Anderson2D.Stage.SrcRoot d)
    (f : Site l → ℂ) : l2sq (Rmat d *ᵥ (d.G *ᵥ f)) = (star f ⬝ᵥ (d.G *ᵥ f)).im := by
  obtain ⟨hGu, A, hA, hinv⟩ := column_inv hd
  rw [(column_ward hd.2.1 hd.2.2.1 hA hinv).2, mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]

/-- The column `v = G_Se_j` before the normalization, §41.1 [inw:35.1], with `m` its maximum on the
region: `v = G(e_j − Δv)`, `∑ |Δv| ≤ am`, `‖v‖_∞ ≤ a + a²m`, `1 ≤ 2a²m` and
`‖R_βv‖ ≤ a⁵e^{−θt}m`. -/
private theorem column_raw {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {F : Finset (Site l)}
    {a s m : ℝ} {j : Site l} (hd : Anderson2D.Stage.SrcRoot d) (hΔ : RealSym Δ)
    (hs : ∀ x z, Δ x z ≠ 0 → x ∈ F ∧ z ∈ F) (ha : 4 ≤ a) (hs0 : 0 < s) (hsa : s * a ^ 10 ≤ 1)
    (hG : ∀ x z, ‖d.G x z‖ ≤ a) (hy : a⁻¹ ≤ d.y j) (hsum : ∑ x, ∑ z, ‖Δ x z‖ ≤ a)
    {v : Site l → ℂ} (hv : v = fun x => gB d Δ x j) (hm0 : 0 ≤ m) (hm : ∀ x ∈ F, ‖v x‖ ≤ m)
    (hj : (v j).im < s ^ 2 ∨ ∃ z, 1 ≤ s ^ 5 * ‖v z‖) :
    v = d.G *ᵥ (Pi.single j 1 - Δ *ᵥ v) ∧ ∑ x, ‖(Δ *ᵥ v) x‖ ≤ a * m ∧
      (∀ x, ‖v x‖ ≤ a + a ^ 2 * m) ∧ 1 ≤ 2 * a ^ 2 * m ∧
      l2sq (Rmat d *ᵥ v) ≤ (a ^ 5 * s * m) ^ 2 := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hGu, A, hA, hinv⟩ := column_inv hd
  obtain ⟨hP, hW⟩ := column_ward (P := d.G⁻¹ + Δ) hd.2.1 hd.2.2.1 (hA.add hΔ.1)
    (by rw [hinv]; abel)
  have hPv : (d.G⁻¹ + Δ) *ᵥ v = Pi.single j 1 := by
    have e : v = gB d Δ *ᵥ Pi.single j 1 := by
      rw [hv, mulVec_single_one]
      rfl
    rw [e, gB, mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec]
  have hstar : ∀ u : Site l → ℂ, star (Pi.single j 1 : Site l → ℂ) ⬝ᵥ u = u j := fun u => by
    rw [← Pi.single_star, star_one, single_one_dotProduct]
  have hveq : v = d.G *ᵥ (Pi.single j 1 - Δ *ᵥ v) := by
    rw [← hPv, add_mulVec, add_sub_cancel_right, mulVec_mulVec, mul_nonsing_inv _ hGu, one_mulVec]
  have hΔv : ∑ x, ‖(Δ *ᵥ v) x‖ ≤ a * m := by
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      ((Finset.sum_mul _ _ m).symm.le.trans (mul_le_mul_of_nonneg_right hsum hm0))
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_mul]
    by_cases h0 : Δ x z = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hm z (hs x z h0).2) (norm_nonneg _)
  have hsup : ∀ x, ‖v x‖ ≤ a + a ^ 2 * m := fun x => by
    have h1 : ∑ z, ‖(Pi.single j 1 - Δ *ᵥ v : Site l → ℂ) z‖ ≤ 1 + a * m := by
      refine (Finset.sum_le_sum fun z _ => norm_sub_le _ _).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) hΔv
      simp [Pi.single_apply, apply_ite norm]
    have h2 := column_le hG (Pi.single j 1 - Δ *ᵥ v) x
    rw [← hveq] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 ha0.le).trans (le_of_eq (by ring)))
  have hward : l2sq (Rmat d *ᵥ v) = (v j).im := by rw [hW v, hPv, hstar]
  refine ⟨hveq, hΔv, hsup, ?_⟩
  rcases hj with hj | ⟨z, hz⟩
  · refine column_small ha hs0 hsa hm0 ?_ (hward.le.trans hj.le)
    have hsplit : d.G *ᵥ Pi.single j 1 = v + d.G *ᵥ (Δ *ᵥ v) :=
      sub_eq_iff_eq_add.1 (by rw [← mulVec_sub, ← hveq])
    have hGg : l2sq (Rmat d *ᵥ (d.G *ᵥ (Δ *ᵥ v))) ≤ a ^ 3 * m ^ 2 := by
      rw [column_energy hd]
      have h1 : ‖star (Δ *ᵥ v) ⬝ᵥ (d.G *ᵥ (Δ *ᵥ v))‖ ≤
          ∑ x, ‖(Δ *ᵥ v) x‖ * (a * ∑ z, ‖(Δ *ᵥ v) z‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        exact mul_le_mul_of_nonneg_left (column_le hG _ x) (norm_nonneg _)
      rw [← Finset.sum_mul] at h1
      have h2 : 0 ≤ ∑ z, ‖(Δ *ᵥ v) z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      refine (Complex.im_le_norm _).trans (h1.trans ?_)
      calc (∑ z, ‖(Δ *ᵥ v) z‖) * (a * ∑ z, ‖(Δ *ᵥ v) z‖) ≤ (a * m) * (a * (a * m)) := by gcongr
        _ = a ^ 3 * m ^ 2 := by ring
    have hyj : l2sq (Rmat d *ᵥ (d.G *ᵥ Pi.single j 1)) = d.y j := by
      rw [column_energy hd, hstar, mulVec_single_one]
      exact congrArg Complex.im (hd.2.2.2.1 j).symm
    have htri : l2sq (Rmat d *ᵥ (v + d.G *ᵥ (Δ *ᵥ v))) ≤
        2 * l2sq (Rmat d *ᵥ v) + 2 * l2sq (Rmat d *ᵥ (d.G *ᵥ (Δ *ᵥ v))) := by
      unfold l2sq
      rw [mulVec_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Pi.add_apply, ← mul_add]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
    rw [← hsplit, hyj] at htri
    linarith
  · refine column_large ha hs0 hsa hm0 (hz.trans (mul_le_mul_of_nonneg_left (hsup z)
      (by positivity))) ?_
    rw [hward]
    exact (Complex.im_le_norm _).trans (hsup j)

/-- **(41.1) [eq:D16]**, §41.1 [inw:35.1]: a failure at the column `j` with entries and `1/y` at
most `e^b`, a change of total mass `e^b`, `log 4 ≤ b` and `10b ≤ θt` has the normalized column
`W = μG_Se_j` with the loss `5b`: `μ ≤ e^{5b}`, `‖W‖_∞ ≤ e^{5b}` and `‖R_βW‖ ≤ e^{−θt+5b}`. -/
theorem late_column {d : RespData l} {Δ : Matrix (Site l) (Site l) ℂ} {F : Finset (Site l)}
    {θ b h t : ℝ} {j : Site l} (hd : Anderson2D.Stage.SrcRoot d) (hh : 0 < h) (hΔ : RealSym Δ)
    (hF : F.Nonempty) (hs : ∀ x z, Δ x z ≠ 0 → x ∈ F ∧ z ∈ F) (hb : Real.log 4 ≤ b) (ht : 0 < t)
    (hθ : 10 * b ≤ θ * t) (hcap : ∀ x z, ‖d.G x z‖ + 1 / d.y x ≤ Real.exp b)
    (hsum : ∑ x, ∑ z, ‖Δ x z‖ ≤ Real.exp b) (hj : failAt d Δ F θ t (-(2 * Real.log h)) j) :
    ∃ μ W ξ, FailCol d Δ F θ (5 * b) h t j μ W ξ := by
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp b := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = Real.exp (-(θ * t)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs' ▸ Real.exp_pos _
  have ha4 : 4 ≤ a := ha ▸ (Real.log_le_iff_le_exp (by norm_num)).1 hb
  have ha0 : 0 < a := by linarith
  have hsa : s * a ^ 10 ≤ 1 := by
    rw [hs', ha, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    push_cast
    linarith
  have h5 : Real.exp (5 * b) = a ^ 5 := by
    rw [ha, ← Real.exp_natCast_mul]
    norm_num
  rw [← ha] at hcap hsum
  have hG : ∀ x z, ‖d.G x z‖ ≤ a := fun x z => by
    have := (one_div_pos.2 (hd.2.2.1 x)).le
    linarith [hcap x z]
  have hy : a⁻¹ ≤ d.y j := by
    refine inv_le_of_inv_le₀ (hd.2.2.1 j) ?_
    rw [← one_div]
    linarith [hcap j j, norm_nonneg (d.G j j)]
  obtain ⟨⟨s₀, hs₀, hdist⟩, hj⟩ := hj
  have hnear : h * torusDist j s₀ ≤ 10 * Real.exp (3 * t) := by
    have e : Real.exp (-(2 * Real.log h) / 2) = h⁻¹ := by
      rw [show -(2 * Real.log h) / 2 = -Real.log h by ring, Real.exp_neg, Real.exp_log hh]
    rwa [e, le_mul_inv_iff₀ hh, mul_comm] at hdist
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun x => gB d Δ x j := ⟨_, rfl⟩
  have hvx : ∀ x, gB d Δ x j = v x := fun x => (congrFun hv x).symm
  obtain ⟨x₀, hx₀, hmax⟩ := F.exists_max_image (fun x => ‖v x‖) hF
  obtain ⟨m, hm⟩ : ∃ m, m = ‖v x₀‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ norm_nonneg _
  have hbad : (v j).im < s ^ 2 ∨ ∃ z, 1 ≤ s ^ 5 * ‖v z‖ := by
    simp only [hvx] at hj
    rcases hj with h1 | ⟨z, -, h1⟩
    · refine Or.inl (h1.trans_eq ?_)
      rw [hs', ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    · refine Or.inr ⟨z, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1.le (by positivity))⟩
      rw [hs', ← Real.exp_natCast_mul, ← Real.exp_add, eq_comm, Real.exp_eq_one_iff]
      push_cast
      ring
  obtain ⟨hveq, hΔv, hsup, hm2, hsmall⟩ :=
    column_raw hd hΔ hs ha4 hs0 hsa hG hy hsum hv hm0 (fun x hx => hm ▸ hmax x hx) hbad
  have hm' : 0 < m := by
    refine lt_of_le_of_ne hm0 fun h0 => ?_
    rw [← h0, mul_zero] at hm2
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m⁻¹ := ⟨_, rfl⟩
  have hμ0 : 0 < μ := hμ ▸ inv_pos.2 hm'
  have hμm : μ * m = 1 := by rw [hμ, inv_mul_cancel₀ hm'.ne']
  have hμa : μ ≤ 2 * a ^ 2 := hμ ▸ (inv_le_iff_one_le_mul₀ hm').2 hm2
  have hbig : 2 * a ^ 3 + a ^ 2 ≤ a ^ 5 ∧ 2 * a ^ 2 + a ≤ a ^ 5 := by
    have h1 : 16 * a ^ 3 ≤ a ^ 5 := by
      calc 16 * a ^ 3 ≤ a ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = a ^ 5 := by ring
    have h2 : a ^ 2 ≤ a ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h4 : 0 ≤ a ^ 3 := by positivity
    exact ⟨by linarith, by linarith⟩
  have hnorm : ∀ (f : Site l → ℂ) x, ‖((μ : ℂ) • f) x‖ = μ * ‖f x‖ := fun f x => by
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ0.le]
  have hsrc : (Pi.single j (μ : ℂ) : Site l → ℂ) - Δ *ᵥ ((μ : ℂ) • v) =
      (μ : ℂ) • (Pi.single j 1 - Δ *ᵥ v) := by
    rw [mulVec_smul, smul_sub, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨μ, (μ : ℂ) • v, Pi.single j (μ : ℂ) - Δ *ᵥ ((μ : ℂ) • v), ⟨s₀, hs₀, hnear⟩,
    ⟨hμ0, ?_⟩, ?_, rfl, ?_, ⟨⟨x₀, hx₀, ?_⟩, fun x hx => ?_⟩, ⟨fun x => ?_, ?_⟩, ?_⟩
  · rw [h5]
    linarith [hbig.2]
  · funext x
    rw [hvx, Pi.smul_apply, smul_eq_mul]
  · rw [hsrc, mulVec_smul, ← hveq]
  · rw [hnorm, ← hm, hμm]
  · rw [hnorm, ← hμm]
    exact mul_le_mul_of_nonneg_left (hm ▸ hmax x hx) hμ0.le
  · rw [hnorm, h5]
    refine (mul_le_mul_of_nonneg_left (hsup x) hμ0.le).trans ?_
    have e : μ * (a + a ^ 2 * m) = a * μ + a ^ 2 := by linear_combination a ^ 2 * hμm
    rw [e]
    linarith [hbig.1, mul_le_mul_of_nonneg_left hμa ha0.le]
  · rw [h5]
    have h1 : ∑ x, ‖(Pi.single j (μ : ℂ) : Site l → ℂ) x‖ = μ := by
      simp [Pi.single_apply, apply_ite norm, abs_of_pos hμ0]
    have h2 : ∑ x, ‖(Δ *ᵥ ((μ : ℂ) • v)) x‖ ≤ a := by
      simp only [mulVec_smul, hnorm, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hΔv hμ0.le).trans (le_of_eq ?_)
      linear_combination a * hμm
    refine (Finset.sum_le_sum fun x _ => norm_sub_le _ _).trans ?_
    rw [Finset.sum_add_distrib, h1]
    linarith [hbig.2]
  · have h1 : l2sq (Rmat d *ᵥ ((μ : ℂ) • v)) = μ ^ 2 * l2sq (Rmat d *ᵥ v) := by
      unfold l2sq
      simp only [mulVec_smul, hnorm, mul_pow, ← Finset.mul_sum]
    rw [Real.exp_add, h5, ← hs', Real.sqrt_le_left (by positivity), h1]
    refine (mul_le_mul_of_nonneg_left hsmall (sq_nonneg μ)).trans (le_of_eq ?_)
    linear_combination (a ^ 5 * s) ^ 2 * (μ * m + 1) * hμm

end AndersonEdge
