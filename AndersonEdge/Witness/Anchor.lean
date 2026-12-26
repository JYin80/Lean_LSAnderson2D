module

public import AndersonEdge.Witness.Replace
public import Anderson2D.Return.PathDet

/-!
# The equation at the anchor

§41.2 [inw:35.2]: the equation (41.3) [eq:D18] of the replaced vector at the anchor, assembled from
the equations of the charts, the rows off the charts and the remote rows, with the error `e₀` in
first norm and the error `e₁` in the weighted norm, and the weighted bound of (41.2) [eq:D17].
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return

noncomputable section

namespace AndersonEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A row of `R_βw` in square modulus: `|(R_βw)_z|² = √(βy_z)²·|w_z|²`. -/
private lemma norm_sq_Rmat_mulVec {l : ℕ} [NeZero l] (d : RespData l) (w : Site l → ℂ)
    (z : Site l) : ‖(Rmat d *ᵥ w) z‖ ^ 2 = √(d.β * d.y z) ^ 2 * ‖w z‖ ^ 2 := by
  rw [Rmat, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- For `βy ≥ 0` the weighted norm is `‖R_βw‖² = Σ_z βy_z|w_z|²`. -/
private lemma l2sq_Rmat_mulVec {l : ℕ} [NeZero l] (d : RespData l) (h : ∀ z, 0 ≤ d.β * d.y z)
    (w : Site l → ℂ) : l2sq (Rmat d *ᵥ w) = ∑ z, d.β * d.y z * ‖w z‖ ^ 2 := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [norm_sq_Rmat_mulVec, Real.sq_sqrt (h z)]

/-- **The error `e₁`**, §41.2 [inw:35.2]: off the charts the complex diagonal differs by
`β(ν^a − ν)`, and `‖(R^a)⁻¹β[ν^a − ν]w‖ ≤ max|ν^a − ν|/√(y^a y)·‖R_βw‖`. -/
theorem anchor_e1 {l : ℕ} [NeZero l] (d da : RespData l) (hy : ∀ z, 0 < d.y z)
    (hya : ∀ z, 0 < da.y z) (hβ : da.β = d.β) {c : ℝ} (hc : ∀ z, ‖da.ν z - d.ν z‖ ≤
      c * √(da.y z * d.y z)) (w : Site l → ℂ) :
    l2sq (fun z => (da.β : ℂ) * (da.ν z - d.ν z) * w z / √(da.β * da.y z)) ≤
      c ^ 2 * l2sq (Rmat d *ᵥ w) := by
  rw [l2sq, l2sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [norm_sq_Rmat_mulVec, hβ]
  rcases le_or_gt d.β 0 with hb | hb
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hb (hya z).le)]
    simp only [Complex.ofReal_zero, div_zero, norm_zero, zero_pow two_ne_zero]
    positivity
  · have h1 : ‖da.ν z - d.ν z‖ ^ 2 ≤ c ^ 2 * (da.y z * d.y z) := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hc z) 2
      rwa [mul_pow, Real.sq_sqrt (mul_pos (hya z) (hy z)).le] at h
    have hp : 0 < d.β * da.y z := mul_pos hb (hya z)
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_pow, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hp.le,
      Real.sq_sqrt (mul_pos hb (hy z)).le, div_le_iff₀ hp]
    calc d.β ^ 2 * ‖da.ν z - d.ν z‖ ^ 2 * ‖w z‖ ^ 2
        ≤ d.β ^ 2 * (c ^ 2 * (da.y z * d.y z)) * ‖w z‖ ^ 2 := by gcongr
      _ = c ^ 2 * (d.β * d.y z * ‖w z‖ ^ 2) * (d.β * da.y z) := by ring

/-- **The weighted bound of (41.2) [eq:D17]**, §41.2 [inw:35.2]: off the set `K` the vector `w̄` is
`w`, so `‖R^a w̄‖² ≤ max(y^a/y)·‖R_βw‖² + βΣ_K y^a|w̄|²`. -/
theorem anchor_weighted {l : ℕ} [NeZero l] (d da : RespData l) (hy : ∀ z, 0 < d.y z)
    (hya : ∀ z, 0 ≤ da.y z) (hβ : da.β = d.β) (hβ0 : 0 ≤ da.β) {K : Finset (Site l)} {q : ℝ}
    (hq : ∀ z, da.y z ≤ q * d.y z)
    (w wb : Site l → ℂ) (hoff : ∀ z ∉ K, wb z = w z) :
    l2sq (Rmat da *ᵥ wb) ≤ q * l2sq (Rmat d *ᵥ w) + da.β * ∑ z ∈ K, da.y z * ‖wb z‖ ^ 2 := by
  have hd : ∀ z, 0 ≤ d.β * d.y z := fun z => mul_nonneg (hβ ▸ hβ0) (hy z).le
  rw [l2sq_Rmat_mulVec da (fun z => mul_nonneg hβ0 (hya z)), l2sq_Rmat_mulVec d hd,
    ← Finset.sum_add_sum_compl K, add_comm, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun z _ => (mul_assoc _ _ _).le)
  have hterm : ∀ z, da.β * da.y z * ‖w z‖ ^ 2 ≤ q * (d.β * d.y z * ‖w z‖ ^ 2) := by
    intro z
    calc da.β * da.y z * ‖w z‖ ^ 2 ≤ da.β * (q * d.y z) * ‖w z‖ ^ 2 := by
          gcongr
          exact hq z
      _ = q * (d.β * d.y z * ‖w z‖ ^ 2) := by rw [hβ]; ring
  have hnn : ∀ z, 0 ≤ q * (d.β * d.y z * ‖w z‖ ^ 2) := fun z =>
    (mul_nonneg (mul_nonneg hβ0 (hya z)) (sq_nonneg _)).trans (hterm z)
  calc ∑ z ∈ Kᶜ, da.β * da.y z * ‖wb z‖ ^ 2 = ∑ z ∈ Kᶜ, da.β * da.y z * ‖w z‖ ^ 2 :=
        Finset.sum_congr rfl fun z hz => by rw [hoff z (Finset.mem_compl.1 hz)]
    _ ≤ ∑ z ∈ Kᶜ, q * (d.β * d.y z * ‖w z‖ ^ 2) := Finset.sum_le_sum fun z _ => hterm z
    _ ≤ ∑ z, q * (d.β * d.y z * ‖w z‖ ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hnn z

end AndersonEdge
