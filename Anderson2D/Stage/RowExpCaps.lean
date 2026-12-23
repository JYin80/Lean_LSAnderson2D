module

public import Anderson2D.Stage.RowExpStart
public import Anderson2D.Stage.PassDiagNode

/-!
# The derivatives of the exponential row tests along a branch

For the row tests of §14.5, (14.11) [wa:high] and (14.12) [wa:decline]: along a branch of positive
roots the resolvent conjugated by the weight `h` has derivatives of order up to three bounded by a
power of the size of the data, hence so have the functionals `Z_h`, `∑_z w²𝒫_xz` and
`∫w⁴D_xz² dc_z` with declining lengths.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Calculus

open Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a matrix function with `Cᵏ` entries on `W` is `Cᵏ` on `W`. -/
private theorem rc_det_contDiffOn {M : E → Matrix n n ℂ} {W : Set E} {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun q => M q a b) W) :
    ContDiffOn ℝ k (fun q => (M q).det) W := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  exact contDiffOn_prod fun i _ => hM _ _

/-- The entries of the inverse of a matrix function with `Cᵏ` entries are `Cᵏ` where the
determinant does not vanish. -/
private theorem rc_inv_contDiffOn {M : E → Matrix n n ℂ} {W : Set E} {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun q => M q a b) W) (hdet : ∀ q ∈ W, (M q).det ≠ 0)
    (a b : n) : ContDiffOn ℝ k (fun q => (M q)⁻¹ a b) W := by
  have hadj : ∀ i j, ContDiffOn ℝ k (fun q => (M q).adjugate i j) W := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine rc_det_contDiffOn fun c d => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hM c d
  have e : ∀ q ∈ W, ((M q).det)⁻¹ * (M q).adjugate a b = (M q)⁻¹ a b := fun q _ => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (((rc_det_contDiffOn hM).inv hdet).mul (hadj a b)).congr fun q hq => (e q hq).symm

omit [DecidableEq n] in
/-- Product rule for the entrywise directional derivative of a product of matrix functions. -/
private theorem rc_drc_mul {X Y : E → Matrix n n ℂ} {q : E}
    (hX : ∀ a b, DifferentiableAt ℝ (fun y => X y a b) q)
    (hY : ∀ a b, DifferentiableAt ℝ (fun y => Y y a b) q) (v : E) (a b : n) :
    DifferentiableAt ℝ (fun y => (X y * Y y) a b) q ∧
      fderiv ℝ (fun y => (X y * Y y) a b) q v =
        ((of fun c d => fderiv ℝ (fun y => X y c d) q v) * Y q +
          X q * (of fun c d => fderiv ℝ (fun y => Y y c d) q v)) a b := by
  have h : HasFDerivAt (fun y => (X y * Y y) a b)
      (∑ c ∈ Finset.univ, (X q a c • fderiv ℝ (fun y => Y y c b) q +
        Y q c b • fderiv ℝ (fun y => X y a c) q)) q := by
    simp only [Matrix.mul_apply]
    exact HasFDerivAt.fun_sum fun c _ => (hX a c).hasFDerivAt.mul (hY c b).hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply, ← Finset.sum_add_distrib]
  simp [mul_comm, add_comm]

/-- The directional derivative of the inverse: `∂_v(M⁻¹) = −M⁻¹(∂_vM)M⁻¹`. -/
private theorem rc_inv_dir {M : E → Matrix n n ℂ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 1 (fun y => M y a b) W) (hdet : ∀ y ∈ W, (M y).det ≠ 0)
    {q : E} (hq : q ∈ W) (v : E) :
    (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) =
      -((M q)⁻¹ * (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹) := by
  have hMd : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) q := fun a b =>
    ((hM a b).contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)
  have hGd : ∀ a b, DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) q := fun a b =>
    ((rc_inv_contDiffOn hM hdet a b).contDiffAt (hW.mem_nhds hq)).differentiableAt
      (by norm_num)
  have hprod : (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹ +
      M q * (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) = 0 := by
    ext a b
    rw [← (rc_drc_mul hMd hGd v a b).2]
    have hconst : (fun y => (M y * (M y)⁻¹) a b) =ᶠ[𝓝 q]
        fun _ => (1 : Matrix n n ℂ) a b := by
      filter_upwards [hW.mem_nhds hq] with y hy
      rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet y hy))]
    rw [hconst.fderiv_eq]
    simp
  have hunit : IsUnit (M q).det := isUnit_iff_ne_zero.mpr (hdet q hq)
  calc (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) =
      (M q)⁻¹ * (M q * (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
    _ = _ := by
        rw [eq_neg_of_add_eq_zero_right hprod, Matrix.mul_neg, ← Matrix.mul_assoc]



/-- Entrywise caps of the derivatives of an inverse: if the entries of `M` are `C³` on an open
set where `M` is invertible, with derivatives of order `1` to `3` at most `K₁ ≥ 1` and entries
of `M⁻¹` at most `K₂ ≥ 1`, then the derivatives of order `1` to `3` of the entries of `M⁻¹`
are at most `13N⁶K₁³K₂⁴`, `N` the size of the matrix. -/
private theorem rc_caps {M : E → Matrix n n ℂ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 3 (fun q => M q a b) W) (hdet : ∀ q ∈ W, (M q).det ≠ 0)
    {K₁ K₂ : ℝ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hD : ∀ q ∈ W, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => M q' a b) q‖ ≤ K₁)
    (hG : ∀ q ∈ W, ∀ a b, ‖(M q)⁻¹ a b‖ ≤ K₂) :
    ∀ q ∈ W, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => (M q')⁻¹ a b) q‖ ≤
        13 * (Fintype.card n : ℝ) ^ 6 * K₁ ^ 3 * K₂ ^ 4 := by
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hU : UniqueDiffOn ℝ W := hW.uniqueDiffOn
  have hg : ∀ a b, ContDiffOn ℝ 3 (fun q => (M q)⁻¹ a b) W := rc_inv_contDiffOn hM hdet
  have hφ : ∀ c d, ContDiffOn ℝ 2 (fun q => fderiv ℝ (fun y => M y c d) q) W := fun c d =>
    (hM c d).fderiv_of_isOpen hW (by norm_num)
  -- derivatives of `φ` are derivatives of `M`
  have hφb : ∀ q ∈ W, ∀ i : ℕ, i ≤ 2 → ∀ c d,
      ‖iteratedFDerivWithin ℝ i (fun q => fderiv ℝ (fun y => M y c d) q) W q‖ ≤ K₁ := by
    intro q hq i hi c d
    have e : iteratedFDerivWithin ℝ i (fun q => fderiv ℝ (fun y => M y c d) q) W q =
        iteratedFDerivWithin ℝ i (fderivWithin ℝ (fun y => M y c d) W) W q :=
      iteratedFDerivWithin_congr (fun y hy => (fderivWithin_of_isOpen hW hy).symm) hq i
    rw [e, norm_iteratedFDerivWithin_fderivWithin hU hq,
      iteratedFDerivWithin_of_isOpen (i + 1) hW hq]
    exact hD q hq (i + 1) (by omega) (by omega) c d
  -- the derivative of an entry of the inverse
  have hfd : ∀ a b, Set.EqOn (fderivWithin ℝ (fun q => (M q)⁻¹ a b) W)
      (-(∑ c, ∑ d, (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y))) W := by
    intro a b y hy
    rw [fderivWithin_of_isOpen hW hy]
    ext v
    have h := congrFun (congrFun (rc_inv_dir hW (fun a b => (hM a b).of_le (by norm_num))
      hdet hy v) a) b
    simp only [of_apply] at h
    rw [h]
    simp only [Matrix.neg_apply, Matrix.mul_apply, of_apply, Finset.sum_mul, Pi.neg_apply,
      Finset.sum_apply]
    change _ = -((∑ x, ∑ c, ((M y)⁻¹ a x * (M y)⁻¹ c b) • fderiv ℝ (fun y' => M y' x c) y) v)
    rw [neg_inj, Finset.sum_comm]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  -- one step of the bootstrap
  have step : ∀ m : ℕ, m ≤ 2 → ∀ B : ℕ → ℝ,
      (∀ q ∈ W, ∀ k, k ≤ m → ∀ a b,
        ‖iteratedFDerivWithin ℝ k (fun q => (M q)⁻¹ a b) W q‖ ≤ B k) →
      ∀ q ∈ W, ∀ a b, ‖iteratedFDerivWithin ℝ (m + 1) (fun q => (M q)⁻¹ a b) W q‖ ≤
        N ^ 2 * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁) := by
    intro m hm B hB q hq a b
    rw [← norm_iteratedFDerivWithin_fderivWithin hU hq,
      iteratedFDerivWithin_congr (hfd a b) hq m, iteratedFDerivWithin_neg_apply hU hq,
      norm_neg]
    have hT : ∀ c d, ContDiffOn ℝ 2 (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y) W := fun c d =>
      (((hg a c).mul (hg d b)).of_le (by norm_num)).smul (hφ c d)
    have hTb : ∀ c d, ‖iteratedFDerivWithin ℝ m (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y) W q‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁ := by
      intro c d
      refine (norm_iteratedFDerivWithin_smul_le (((hg a c).mul (hg d b)).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) (hφ c d) hU hq (by exact_mod_cast hm)).trans ?_
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hprod : ‖iteratedFDerivWithin ℝ i (fun y => (M y)⁻¹ a c * (M y)⁻¹ d b) W q‖ ≤
          ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k) := by
        refine (norm_iteratedFDerivWithin_mul_le (hg a c) (hg d b) hU hq
          (by exact_mod_cast (hi'.trans hm).trans (by norm_num : 2 ≤ 3))).trans ?_
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 := hB q hq k (hk'.trans hi') a c
        have h2 := hB q hq (i - k) ((Nat.sub_le i k).trans hi') d b
        have hc : (0 : ℝ) ≤ (i.choose k : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _)
          (mul_nonneg hc ((norm_nonneg _).trans h1))
      have h3 := hφb q hq (m - i) (by omega) c d
      have hc : (0 : ℝ) ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hprod hc) h3 (norm_nonneg _)
        (mul_nonneg hc ((norm_nonneg _).trans hprod))
    have hsum : ∀ c, ContDiffWithinAt ℝ m (∑ d, (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) •
        fderiv ℝ (fun y' => M y' c d) y)) W q := by
      intro c
      have h : ContDiffOn ℝ 2 (fun y => ∑ d, ((M y)⁻¹ a c * (M y)⁻¹ d b) •
          fderiv ℝ (fun y' => M y' c d) y) W := ContDiffOn.sum (fun d _ => hT c d)
      have e : (∑ d, (fun y => ((M y)⁻¹ a c * (M y)⁻¹ d b) • fderiv ℝ (fun y' => M y' c d) y)) =
          fun y => ∑ d, ((M y)⁻¹ a c * (M y)⁻¹ d b) • fderiv ℝ (fun y' => M y' c d) y := by
        funext y; simp [Finset.sum_apply]
      rw [e]
      exact (h.contDiffWithinAt hq).of_le (by exact_mod_cast hm)
    rw [iteratedFDerivWithin_sum_apply hU hq (fun c _ => hsum c)]
    refine (norm_sum_le _ _).trans ?_
    have hN2 : N ^ 2 * (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁) =
        ∑ _c : n, ∑ _d : n, (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * B k * B (i - k)) * K₁) := by
      simp [Finset.sum_const, Finset.card_univ, hN]; ring
    rw [hN2]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [iteratedFDerivWithin_sum_apply hU hq (fun d _ =>
      ((hT c d).contDiffWithinAt hq).of_le (by exact_mod_cast hm))]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => hTb c d)
  intro q hq j hj1 hj3 a b
  have hN1 : 1 ≤ N := by
    have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [hN]; exact_mod_cast this
  set X := N ^ 2 * K₁ * K₂ with hXdef
  have hX1 : 1 ≤ X := by
    have : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have : 1 ≤ N ^ 2 * K₁ := one_le_mul_of_one_le_of_one_le this hK₁
    exact one_le_mul_of_one_le_of_one_le this hK₂
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hb0 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDerivWithin ℝ 0 (fun q => (M q)⁻¹ a b) W q‖ ≤ K₂ := fun q hq a b => by
    rw [norm_iteratedFDerivWithin_zero]; exact hG q hq a b
  have hb1 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDerivWithin ℝ 1 (fun q => (M q)⁻¹ a b) W q‖ ≤ X * K₂ := fun q hq a b => by
    refine (step 0 (by norm_num) (fun _ => K₂) (fun q hq k hk a b => by
      rw [Nat.le_zero.mp hk]; exact hb0 q hq a b) q hq a b).trans (le_of_eq ?_)
    simp [Finset.sum_range_succ, hXdef]; ring
  have hb2 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDerivWithin ℝ 2 (fun q => (M q)⁻¹ a b) W q‖ ≤ 3 * X ^ 2 * K₂ :=
    fun q hq a b => by
    refine (step 1 (by norm_num) (fun k => if k = 0 then K₂ else X * K₂)
      (fun q hq k hk a b => ?_) q hq a b).trans ?_
    · interval_cases k
      · simpa using hb0 q hq a b
      · simpa using hb1 q hq a b
    · have e : N ^ 2 * (∑ i ∈ Finset.range (1 + 1), ((1 : ℕ).choose i : ℝ) *
          (∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
            (if k = 0 then K₂ else X * K₂) * (if i - k = 0 then K₂ else X * K₂)) * K₁) =
          X * K₂ + 2 * X ^ 2 * K₂ := by
        simp [Finset.sum_range_succ, hXdef]; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right (show X ≤ X ^ 2 by nlinarith) hK₂0]
  have hb3 : ‖iteratedFDerivWithin ℝ 3 (fun q => (M q)⁻¹ a b) W q‖ ≤
      X * K₂ + 4 * X ^ 2 * K₂ + 8 * X ^ 3 * K₂ := by
    refine (step 2 (by norm_num)
      (fun k => if k = 0 then K₂ else if k = 1 then X * K₂ else 3 * X ^ 2 * K₂)
      (fun q hq k hk a b => ?_) q hq a b).trans (le_of_eq ?_)
    · interval_cases k
      · simpa using hb0 q hq a b
      · simpa using hb1 q hq a b
      · simpa using hb2 q hq a b
    · simp [Finset.sum_range_succ, Nat.choose, hXdef]; ring
  have hgoal : 13 * N ^ 6 * K₁ ^ 3 * K₂ ^ 4 = 13 * X ^ 3 * K₂ := by rw [hXdef]; ring
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hXX3 : X ^ 2 ≤ X ^ 3 := by nlinarith
  rw [← iteratedFDerivWithin_of_isOpen j hW hq, hgoal]
  interval_cases j
  · nlinarith [hb1 q hq a b, mul_le_mul_of_nonneg_right hXX hK₂0,
      mul_le_mul_of_nonneg_right hXX3 hK₂0]
  · nlinarith [hb2 q hq a b, mul_le_mul_of_nonneg_right hXX3 hK₂0]
  · nlinarith [mul_le_mul_of_nonneg_right hXX hK₂0, mul_le_mul_of_nonneg_right hXX3 hK₂0]

end Calculus

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- A cap from the value bound and the bounds of the derivatives of order `1` to `3`. -/
private theorem rc_cap_of {U : Set E'} {f : E' → F'} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiffOn ℝ 3 f U) (h0 : ∀ q ∈ U, ‖f q‖ ≤ T)
    (h1 : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ T) :
    branchStep_cap U f T := by
  refine ⟨hT, hf, fun q hq j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h0 q hq
  · exact h1 q hq j (Finset.mem_Icc.mpr ⟨hj0, hj⟩)

/-- Functions equal on the open set have the same caps. -/
private theorem rc_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `c` multiplies the cap by `c`. -/
private theorem rc_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- The cap of a sum. -/
private theorem rc_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a difference. -/
private theorem rc_cap_sub {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q - g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.sub hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q - g q) = f - g from rfl, iteratedFDeriv_sub_apply h1 h2]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))


/-- A linear map of norm at most `1` on a set where it is at most `1` in norm has cap `1`. -/
private theorem rc_cap_lin {U : Set E'} (L : E' →L[ℝ] F') (c : F') (hL : ‖L‖ ≤ 1)
    (h0 : ∀ q ∈ U, ‖L q - c‖ ≤ 1) : branchStep_cap U (fun q => L q - c) 1 := by
  refine ⟨zero_le_one, (L.contDiff.sub contDiff_const).contDiffOn, fun q hq j _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h0 q hq
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun q => L q - c) = fun _ => L := by
      funext q'
      rw [fderiv_sub_const, L.fderiv]
    rw [e]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero]
      exact hL
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp

/-- The cap of a finite sum. -/
private theorem rc_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := rc_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

end Caps

section CapInv

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The derivatives of order `≤ 3` of `t ↦ t⁻¹` on `[δ, ∞)` are at most `6δ⁻⁴`. -/
private theorem rc_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have h := iter_deriv_inv (𝕜 := ℝ) i t
  rw [show (fun t : ℝ => t⁻¹) = Inv.inv from rfl, h]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
    rw [e]
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  have hz0 : 0 ≤ t ^ (-1 - i : ℤ) := (zpow_pos ht0 _).le
  calc (i.factorial : ℝ) * t ^ (-1 - i : ℤ) ≤ 6 * δ⁻¹ ^ 4 :=
        mul_le_mul hf hz hz0 (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem rc_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  have hδi : 1 ≤ δ⁻¹ := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have hK0 : 0 ≤ 36 * T ^ 3 * δ⁻¹ ^ 4 := by positivity
  refine ⟨hK0, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => rc_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 := by positivity
  calc (j.factorial : ℝ) * (6 * δ⁻¹ ^ 4) * T ^ j ≤ 6 * (6 * δ⁻¹ ^ 4) * T ^ 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)
    _ = 36 * T ^ 3 * δ⁻¹ ^ 4 := by ring

end CapInv

section CapExp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The derivatives of order `≤ 3` of `exp` on `(−∞, 1]` are at most `3`. -/
private theorem rc_exp_derivs {t : ℝ} (ht : t ≤ 1) {i : ℕ} :
    ‖iteratedFDerivWithin ℝ i Real.exp (Set.Iic 1) t‖ ≤ 3 := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 1)
    (Real.contDiff_exp.contDiffAt) ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.exp_le_exp.2 ht
  have h2 := Real.exp_one_lt_d9
  linarith

/-- The cap of the exponential of a real function with values at most `1`. -/
private theorem rc_cap_exp {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hup : ∀ q ∈ U, f q ≤ 1) :
    branchStep_cap U (fun q => Real.exp (f q)) (18 * T ^ 3) := by
  have hc : ContDiffOn ℝ 3 (fun q => Real.exp (f q)) U :=
    Real.contDiff_exp.comp_contDiffOn hf.2.1
  refine ⟨by positivity, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hst : Set.MapsTo f U (Set.Iic 1) := fun q hq => hup q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := f) (n := j) (s := U)
    (t := Set.Iic 1) (x := q) (N := 3) Real.contDiff_exp.contDiffOn hf.2.1 (by exact_mod_cast hj)
    (uniqueDiffOn_Iic 1) hU.uniqueDiffOn hst hq (C := 3) (D := T)
    (fun i _ => rc_exp_derivs (hup q hq))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  calc (j.factorial : ℝ) * 3 * T ^ j ≤ 6 * 3 * T ^ 3 := by gcongr
    _ = 18 * T ^ 3 := by ring

end CapExp

/-! ### Caps by powers of one size -/

section Powers

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E'} {S c c₁ c₂ : ℝ}
  {k k₁ k₂ : ℕ}

/-- The cap of a product of functions with caps `c₁S^{k₁}` and `c₂S^{k₂}`. -/
private theorem rc_pow_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (hU : IsOpen U)
    {f g : E' → 𝔸} (hf : branchStep_cap U f (c₁ * S ^ k₁)) (hg : branchStep_cap U g (c₂ * S ^ k₂)) :
    branchStep_cap U (fun q => f q * g q) (8 * c₁ * c₂ * S ^ (k₁ + k₂)) := by
  refine be_cap_mono (be_cap_mul hU hf hg) (le_of_eq ?_)
  rw [pow_add]
  ring

/-- The cap of a sum over at most `S` indices. -/
private theorem rc_pow_sum {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {ι : Type*}
    [Fintype ι] (hU : IsOpen U) (hS : 1 ≤ S) (hc : 0 ≤ c) (hι : (Fintype.card ι : ℝ) ≤ S)
    {f : ι → E' → F'} (hf : ∀ i, branchStep_cap U (f i) (c * S ^ k)) :
    branchStep_cap U (fun q => ∑ i, f i q) (c * S ^ (k + 1)) := by
  refine be_cap_mono (rc_cap_sum hU Finset.univ fun i _ => hf i) ?_
  rw [Finset.card_univ, pow_succ]
  have h : 0 ≤ c * S ^ k := by positivity
  calc (Fintype.card ι : ℝ) * (c * S ^ k) ≤ S * (c * S ^ k) := mul_le_mul_of_nonneg_right hι h
    _ = c * (S ^ k * S) := by ring

/-- The cap of `|f|²`. -/
private theorem rc_pow_normSq (hU : IsOpen U) {f : E' → ℂ} (hf : branchStep_cap U f (c * S ^ k)) :
    branchStep_cap U (fun q => ‖f q‖ ^ 2) (16 * c ^ 2 * S ^ (2 * k)) := by
  have hre := rc_cap_clm hU hf Complex.reCLM zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
      exact Complex.abs_re_le_norm z)
  have him := rc_cap_clm hU hf Complex.imCLM zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
      exact Complex.abs_im_le_norm z)
  have h := rc_cap_add hU (be_cap_mul hU hre hre) (be_cap_mul hU him him)
  refine be_cap_mono (rc_cap_congr hU h fun q _ => ?_) (le_of_eq ?_)
  · rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  · rw [two_mul, pow_add]
    ring

/-- The cap of the square of a real function. -/
private theorem rc_pow_sq (hU : IsOpen U) {f : E' → ℝ} (hf : branchStep_cap U f (c * S ^ k)) :
    branchStep_cap U (fun q => f q ^ 2) (8 * c ^ 2 * S ^ (2 * k)) := by
  refine be_cap_mono (rc_cap_congr hU (be_cap_mul hU hf hf) fun q _ => (sq (f q)).symm)
    (le_of_eq ?_)
  rw [two_mul, pow_add]
  ring

end Powers

/-! ### The resolvent conjugated by a submultiplicative weight -/

variable {l : ℕ} [NeZero l]


section Im

variable {T : ℝ} {U : Set ((Site l → ℝ) × ℝ)}


/-- The cap of the imaginary part. -/
private theorem rc_cap_im {f : (Site l → ℝ) × ℝ → ℂ} (hU : IsOpen U) (h : branchStep_cap U f T) :
    branchStep_cap U (fun q => (f q).im) T := by
  have := rc_cap_clm hU h Complex.imCLM zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
      exact Complex.abs_im_le_norm z)
  rw [one_mul] at this
  exact this

/-- The cap of a real function seen as a complex function. -/
private theorem rc_cap_ofReal {f : (Site l → ℝ) × ℝ → ℝ} (hU : IsOpen U)
    (h : branchStep_cap U f T) : branchStep_cap U (fun q => ((f q : ℝ) : ℂ)) T := by
  have := rc_cap_clm hU h Complex.ofRealCLM zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  rw [one_mul] at this
  exact this

end Im

section Conj

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U W : Set ((Site l → ℝ) × ℝ)}

/-- The entries of `K(1 + δK)⁻¹` for a diagonal `δ` of size `x` and `|K| ≤ P` entrywise are at most
`2P` once `x·P·N ≤ 1/2`: here for `K' = K − KδK'`. -/
private theorem rc_neumann {K K' : Matrix (Site l) (Site l) ℂ} {δ : Site l → ℂ} {P x N : ℝ}
    (hP : 0 ≤ P) (hx : 0 ≤ x) (hK : ∀ a b, ‖K a b‖ ≤ P) (hδ : ∀ a, ‖δ a‖ ≤ x)
    (hN : (Fintype.card (Site l) : ℝ) ≤ N) (hsmall : N * (P * x) ≤ 1 / 2)
    (h : K' = K - K * diagonal δ * K') (a b : Site l) : ‖K' a b‖ ≤ 2 * P := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Site l × Site l))
    (fun i => ‖K' i.1 i.2‖) ⟨(a, b), Finset.mem_univ _⟩
  set M := ‖K' i.1 i.2‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have h1 : M ≤ P + 1 / 2 * M := by
    have e : K' i.1 i.2 = K i.1 i.2 - ∑ c, K i.1 c * δ c * K' c i.2 := by
      conv_lhs => rw [h]
      rw [Matrix.sub_apply, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_diagonal]
    have h2 : ‖∑ c, K i.1 c * δ c * K' c i.2‖ ≤ N * (P * x) * M := by
      refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ c ∈ (Finset.univ : Finset (Site l)), ‖K i.1 c * δ c * K' c i.2‖ ≤ P * x * M := by
        intro c _
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hK _ _) (hδ c) (norm_nonneg _) hP)
          (hi (c, i.2) (Finset.mem_univ _)) (norm_nonneg _) (mul_nonneg hP hx)
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h4 : 0 ≤ P * x * M := mul_nonneg (mul_nonneg hP hx) hM0
      calc (Fintype.card (Site l) : ℝ) * (P * x * M) ≤ N * (P * x * M) :=
            mul_le_mul_of_nonneg_right hN h4
        _ = N * (P * x) * M := by ring
    calc M = ‖K i.1 i.2 - ∑ c, K i.1 c * δ c * K' c i.2‖ := by rw [hM, e]
      _ ≤ ‖K i.1 i.2‖ + ‖∑ c, K i.1 c * δ c * K' c i.2‖ := norm_sub_le _ _
      _ ≤ P + 1 / 2 * M :=
          add_le_add (hK _ _) (h2.trans (mul_le_mul_of_nonneg_right hsmall hM0))
  have h5 := hi (a, b) (Finset.mem_univ _)
  change ‖K' a b‖ ≤ M at h5
  linarith

/-- The caps of the entries of the resolvent times a submultiplicative weight `H`: on a small
convex open set around `p`, with `|H G_p| ≤ S` entrywise and all sizes at most `S`, the derivatives
of order `0` to `3` of `H_xz G_xz` are at most `1.1·10⁶S^{16}`. -/
theorem rowExpCaps_conj (h : BaseExpand_Prim H0 E γ ν U V T)
    {S r : ℝ} (hVS : V ≤ S) (hTS : T ≤ S) (hN : (Fintype.card (Site l) : ℝ) ≤ S)
    {p : (Site l → ℝ) × ℝ} (hWo : IsOpen W) (hWc : Convex ℝ W) (hWU : W ⊆ U) (hpW : p ∈ W)
    (hWr : ∀ q ∈ W, ‖q - p‖ ≤ r) (hr1 : r ≤ 1) (hrS : 18 * S ^ 4 * r ≤ 1)
    {H : Site l → Site l → ℝ} (hH0 : ∀ x z, 0 < H x z) (hHd : ∀ x, H x x = 1)
    (hHm : ∀ x y z, H x z ≤ H x y * H y z)
    (hG : ∀ x z, H x z * ‖baseBranch_G H0 E γ ν p x z‖ ≤ S) (x z : Site l) :
    branchStep_cap W (fun q => ((H x z : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z)
      (1100000 * S ^ 16) := by
  have hV1 := h.one_le
  have hS1 : 1 ≤ S := hV1.trans hVS
  have hS0 : 0 < S := by linarith
  have hUo := h.isOpen
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hWr p hpW)
  set M : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) with hM
  have hdetM : ∀ q ∈ W, IsUnit (M q).det := fun q hq => (h.root q (hWU hq)).1
  set w : Site l → ℂ := fun a => ((H x a : ℝ) : ℂ) with hw
  have hw0 : ∀ a, w a ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (hH0 x a).ne'
  set Mx : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    of fun a b => (w a)⁻¹ * M q a b * w b with hMx
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    of fun a b => (w a)⁻¹ * (M q)⁻¹ a b * w b with hK
  have hconj : ∀ A B : Matrix (Site l) (Site l) ℂ,
      (of fun a b => (w a)⁻¹ * A a b * w b) * (of fun a b => (w a)⁻¹ * B a b * w b) =
        of fun a b => (w a)⁻¹ * (A * B) a b * w b := by
    intro A B
    ext a b
    simp only [Matrix.mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hw0 c
    field_simp
  have hone : (of fun a b => (w a)⁻¹ * (1 : Matrix (Site l) (Site l) ℂ) a b * w b) =
      (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [hw0 a]
    · simp [hab]
  have hMK : ∀ q ∈ W, Mx q * K q = 1 := fun q hq => by
    simp only [hMx, hK]
    rw [hconj, mul_nonsing_inv _ (hdetM q hq), hone]
  have hKM : ∀ q ∈ W, K q * Mx q = 1 := fun q hq => by
    simp only [hMx, hK]
    rw [hconj, nonsing_inv_mul _ (hdetM q hq), hone]
  have hinv : ∀ q ∈ W, (Mx q)⁻¹ = K q := fun q hq => Matrix.inv_eq_right_inv (hMK q hq)
  have hdetx : ∀ q ∈ W, (Mx q).det ≠ 0 := fun q hq =>
    (Matrix.isUnit_det_of_right_inverse (hMK q hq)).ne_zero
  -- the diagonal difference of the pencils
  set f : Site l → (Site l → ℝ) × ℝ → ℂ := fun a q => ((remVar γ q.2 : ℝ) : ℂ) * ν q a with hf
  have cβν : ∀ a, branchStep_cap W (f a) (8 * S * S) := fun a => by
    have h1 := be_cap_mul hUo (rc_cap_ofReal hUo (be_cap_mono h.cap_beta hTS))
      (be_cap_mono (h.cap_nu a) hTS)
    exact ⟨h1.1, h1.2.1.mono hWU, fun q hq j hj => h1.2.2 q (hWU hq) j hj⟩
  set δ : (Site l → ℝ) × ℝ → Site l → ℂ := fun q a =>
    ((q.1 a - p.1 a : ℝ) : ℂ) - (f a q - f a p) with hδ
  have hMδ : ∀ q, Mx q = Mx p + diagonal (δ q) := by
    intro q
    ext a b
    simp only [hMx, hM, hδ, hf, of_apply, Matrix.add_apply]
    by_cases hab : a = b
    · subst hab
      have := hw0 a
      simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [fieldPencil, respHam', diagonal_apply_ne _ hab]
  have hδb : ∀ q ∈ W, ∀ a, ‖δ q a‖ ≤ 9 * S ^ 2 * r := by
    intro q hq a
    have h1 : ‖((q.1 a - p.1 a : ℝ) : ℂ)‖ ≤ r := by
      rw [Complex.norm_real]
      exact (norm_le_pi_norm (q.1 - p.1) a).trans ((norm_fst_le (q - p)).trans (hWr q hq))
    have h2 : ‖f a q - f a p‖ ≤ 8 * S * S * ‖q - p‖ := by
      refine hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun y hy => (((cβν a).2.1.contDiffAt (hWo.mem_nhds hy)).differentiableAt (by norm_num)))
        (fun y hy => ?_) hpW hq
      rw [← norm_iteratedFDeriv_one]
      exact (cβν a).2.2 y hy 1 (by norm_num)
    have h3 : 8 * S * S * ‖q - p‖ ≤ 8 * S * S * r :=
      mul_le_mul_of_nonneg_left (hWr q hq) (by positivity)
    have h4 : r ≤ S ^ 2 * r := le_mul_of_one_le_left hr0 (one_le_pow₀ hS1)
    calc ‖δ q a‖ ≤ ‖((q.1 a - p.1 a : ℝ) : ℂ)‖ + ‖f a q - f a p‖ := norm_sub_le _ _
      _ ≤ 9 * S ^ 2 * r := by nlinarith
  -- the entries of the conjugated resolvent
  have hKp : ∀ a b, ‖K p a b‖ ≤ S := by
    intro a b
    have h1 : ‖K p a b‖ = (H x a)⁻¹ * ‖baseBranch_G H0 E γ ν p a b‖ * H x b := by
      simp only [hK, hw, of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hH0 _ _)]
      rfl
    have h2 : (H x a)⁻¹ * ‖baseBranch_G H0 E γ ν p a b‖ * H x b ≤
        H a b * ‖baseBranch_G H0 E γ ν p a b‖ := by
      have h3 := mul_le_mul_of_nonneg_left (hHm x a b) (inv_nonneg.2 (hH0 x a).le)
      rw [← mul_assoc, inv_mul_cancel₀ (hH0 x a).ne', one_mul] at h3
      calc _ = (H x a)⁻¹ * H x b * ‖baseBranch_G H0 E γ ν p a b‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    rw [h1]
    exact h2.trans (hG a b)
  have hKb : ∀ q ∈ W, ∀ a b, ‖(Mx q)⁻¹ a b‖ ≤ 2 * S := by
    intro q hq a b
    rw [hinv q hq]
    refine rc_neumann hS0.le (by positivity : 0 ≤ 9 * S ^ 2 * r) hKp (hδb q hq) hN ?_ ?_ a b
    · calc S * (S * (9 * S ^ 2 * r)) = 18 * S ^ 4 * r / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    · have h1 : K p * Mx q * K q = K q + K p * diagonal (δ q) * K q := by
        rw [hMδ q, Matrix.mul_add, hKM p hpW, Matrix.add_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, hMK q hq, Matrix.mul_one] at h1
      exact eq_sub_of_add_eq h1.symm
  -- the caps of the entries of the conjugated pencil
  have cδ : ∀ a, branchStep_cap W (fun q => δ q a) (17 * S ^ 2) := by
    intro a
    have cZ : branchStep_cap W (fun q : (Site l → ℝ) × ℝ => ((q.1 a - p.1 a : ℝ) : ℂ)) 1 := by
      refine rc_cap_ofReal hWo ?_
      refine rc_cap_lin ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℝ) a).comp
        (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) (p.1 a) ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
        rw [one_mul]
        exact (norm_le_pi_norm q.1 a).trans (norm_fst_le q)
      · intro q hq
        exact (norm_le_pi_norm (q.1 - p.1) a).trans
          ((norm_fst_le (q - p)).trans ((hWr q hq).trans hr1))
    have c0 : branchStep_cap W (fun _ => f a p) (8 * S * S) := be_cap_const (by
      have := (cβν a).2.2 p hpW 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this)
    refine be_cap_mono (rc_cap_sub hWo cZ (rc_cap_sub hWo (cβν a) c0)) ?_
    nlinarith [one_le_pow₀ (n := 2) hS1]
  have cM : ∀ a b, branchStep_cap W (fun q => Mx q a b - Mx p a b) (17 * S ^ 2) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      refine rc_cap_congr hWo (cδ a) fun q _ => ?_
      rw [hMδ q, Matrix.add_apply, diagonal_apply_eq]
      ring
    · refine rc_cap_congr hWo (f := fun _ => 0)
        (be_cap_const (by rw [norm_zero]; positivity)) fun q _ => ?_
      rw [hMδ q, Matrix.add_apply, diagonal_apply_ne _ hab]
      ring
  have hMc : ∀ a b, ContDiffOn ℝ 3 (fun q => Mx q a b) W := fun a b =>
    ((cM a b).2.1.add contDiffOn_const).congr fun q _ => (sub_add_cancel _ (Mx p a b)).symm
  have hMd : ∀ q ∈ W, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => Mx q' a b) q‖ ≤ 17 * S ^ 2 := by
    intro q hq j hj1 hj3 a b
    have e : (fun q' => Mx q' a b) = (fun q' => Mx q' a b - Mx p a b) + fun _ => Mx p a b := by
      funext q'
      exact (sub_add_cancel _ _).symm
    have h1 : ContDiffAt ℝ j (fun q' => Mx q' a b - Mx p a b) q :=
      ((cM a b).2.1.contDiffAt (hWo.mem_nhds hq)).of_le (by exact_mod_cast hj3)
    rw [e, iteratedFDeriv_add_apply h1 contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
      Pi.zero_apply, add_zero]
    exact (cM a b).2.2 q hq j hj3
  have hS2 : 1 ≤ S ^ 2 := one_le_pow₀ hS1
  have hcaps := rc_caps hWo hMc hdetx (K₁ := 17 * S ^ 2) (K₂ := 2 * S) (by linarith) (by linarith)
    hMd hKb
  have hfin : 13 * (Fintype.card (Site l) : ℝ) ^ 6 * (17 * S ^ 2) ^ 3 * (2 * S) ^ 4 ≤
      1100000 * S ^ 16 := by
    have h1 : (Fintype.card (Site l) : ℝ) ^ 6 ≤ S ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hN 6
    calc _ ≤ 13 * S ^ 6 * (17 * S ^ 2) ^ 3 * (2 * S) ^ 4 := by gcongr
      _ = 13 * 17 ^ 3 * 2 ^ 4 * S ^ 16 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine rc_cap_congr hWo (f := fun q => (Mx q)⁻¹ x z) ?_ fun q hq => ?_
  · refine rc_cap_of (by positivity) (rc_inv_contDiffOn hMc hdetx x z) (fun q hq => ?_)
      fun q hq j hj => ?_
    · refine (hKb q hq x z).trans ?_
      have : S ^ 1 ≤ S ^ 16 := pow_le_pow_right₀ hS1 (by norm_num)
      rw [pow_one] at this
      nlinarith
    · obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
      exact (hcaps q hq j hj1 hj3 x z).trans hfin
  · rw [hinv q hq]
    simp only [hK, hw, of_apply, hHd x, Complex.ofReal_one, inv_one, one_mul]
    rw [mul_comm]
    rfl

end Conj

/-! ### The time factors of the declining weights -/

section Time

variable {W : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} {r S : ℝ}

/-- The cap of `e^{−c(s − s_p)}` for `0 ≤ c ≤ 150` on a set of radius at most `1/150`. -/
private theorem rc_cap_decay (hWo : IsOpen W) (hWr : ∀ q ∈ W, |q.2 - p.2| ≤ r)
    (hr : 150 * r ≤ 1) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 150) :
    branchStep_cap W (fun q => Real.exp (-(c * (q.2 - p.2)))) 60750000 := by
  have h1 : branchStep_cap W (fun q : (Site l → ℝ) × ℝ => q.2 - p.2) 1 := by
    refine rc_cap_lin (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) p.2
      (ContinuousLinearMap.norm_snd_le _ _ _) fun q hq => ?_
    have h2 := hWr q hq
    change |q.2 - p.2| ≤ 1
    have := abs_nonneg (q.2 - p.2)
    linarith
  have h2 := rc_cap_clm hWo h1 ((-c) • ContinuousLinearMap.id ℝ ℝ) (by norm_num : (0 : ℝ) ≤ 150)
    (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
      rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul,
        norm_neg, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have h3 := rc_cap_exp hWo h2 (by norm_num) fun q hq => by
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have h4 := neg_abs_le (q.2 - p.2)
    have h5 := hWr q hq
    nlinarith [abs_nonneg (q.2 - p.2)]
  refine be_cap_mono (rc_cap_congr hWo h3 fun q _ => ?_) (by norm_num)
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, neg_mul]

/-- The cap of `exp(2v(σe^{−c(s−s_p)} − 1))`, `0 ≤ v ≤ 2S`, `0 ≤ σ ≤ 1`, `0 ≤ c ≤ 1`: a time factor
of the weights `h²` and `w²` of §14.5 against their value at the time `s_p`. -/
private theorem rc_cap_ratio (hWo : IsOpen W) (hWr : ∀ q ∈ W, |q.2 - p.2| ≤ r)
    (hr : 150 * r ≤ 1) (hS : 1 ≤ S) (hrS : 8 * S * r ≤ 1) {v σ c : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ 2 * S) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 1) :
    branchStep_cap W (fun q => Real.exp (2 * v * (σ * Real.exp (-(c * (q.2 - p.2))) - 1)))
      (3 * 10 ^ 26 * S ^ 3) := by
  have h1 := rc_cap_decay (p := p) hWo hWr hr hc0 (by linarith)
  have h2 := rc_cap_sub hWo (rc_cap_clm hWo h1 (σ • ContinuousLinearMap.id ℝ ℝ)
    (zero_le_one : (0 : ℝ) ≤ 1) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg hσ0]
      exact mul_le_mul_of_nonneg_right hσ (norm_nonneg _)))
    (be_cap_const (U := W) (c := (1 : ℝ)) (T := 1) (by simp))
  have hS0 : 0 < S := by linarith
  have h3 := rc_cap_clm hWo h2 ((2 * v) • ContinuousLinearMap.id ℝ ℝ)
    (by positivity : (0 : ℝ) ≤ 4 * S) (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun x => by
        rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h4 := rc_cap_exp hWo h3 (by nlinarith) fun q hq => by
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have h5 := hWr q hq
    have hr0 : 0 ≤ r := (abs_nonneg _).trans h5
    have h6 : -(c * (q.2 - p.2)) ≤ r := by
      have h7 := neg_abs_le (q.2 - p.2)
      nlinarith [abs_nonneg (q.2 - p.2)]
    have h8 : Real.exp (-(c * (q.2 - p.2))) ≤ 1 + 2 * r := by
      refine (Real.exp_le_exp.2 h6).trans ?_
      have h9 := Real.abs_exp_sub_one_le (x := r) (by rw [abs_of_nonneg hr0]; linarith)
      rw [abs_of_nonneg hr0] at h9
      linarith [le_abs_self (Real.exp r - 1)]
    have h10 : σ * Real.exp (-(c * (q.2 - p.2))) - 1 ≤ 2 * r := by
      have := mul_le_mul hσ h8 (Real.exp_pos _).le zero_le_one
      linarith
    calc 2 * v * (σ * Real.exp (-(c * (q.2 - p.2))) - 1) ≤ 2 * v * (2 * r) :=
          mul_le_mul_of_nonneg_left h10 (by positivity)
      _ ≤ 2 * (2 * S) * (2 * r) := by gcongr
      _ = 8 * S * r := by ring
      _ ≤ 1 := hrS
  refine be_cap_mono (rc_cap_congr hWo h4 fun q _ => ?_) ?_
  · simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  · calc 18 * (4 * S * (1 * 60750000 + 1)) ^ 3 = 18 * (4 * (1 * 60750000 + 1)) ^ 3 * S ^ 3 := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

variable {δ ζ b τ u : ℝ}

omit [NeZero l] in
/-- `(u e^{−3t/16})^b = u^b e^{−(3b/16)t}`. -/
private theorem rc_rpow_decay (hu : 0 ≤ u) (t : ℝ) :
    (u * Real.exp (-(3 / 16 * t))) ^ b = u ^ b * Real.exp (-(3 / 16 * b * t)) := by
  rw [Real.mul_rpow hu (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

/-- The cap of `h(r e^{−3(s−s_p)/16})²/h(r)²` (§14.5). -/
private theorem rc_cap_high (hWo : IsOpen W) (hWr : ∀ q ∈ W, |q.2 - p.2| ≤ r)
    (hr : 150 * r ≤ 1) (hS : 1 ≤ S) (hrS : 8 * S * r ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1) {x : ℝ}
    (hx0 : 0 ≤ δ * ζ * x) (hx : δ * ζ * x ≤ S) :
    branchStep_cap W (fun q => rowH δ ζ b (x * Real.exp (-(3 / 16 * (q.2 - p.2)))) ^ 2 /
      rowH δ ζ b x ^ 2) (3 * 10 ^ 26 * S ^ 3) := by
  have hv0 : 0 ≤ (δ * ζ * x) ^ b := Real.rpow_nonneg hx0 _
  have hv : (δ * ζ * x) ^ b ≤ 2 * S := by
    refine (Real.rpow_le_rpow hx0 hx hb0.le).trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS hb1
    rw [Real.rpow_one] at this
    linarith
  refine rc_cap_congr hWo (rc_cap_ratio (p := p) hWo hWr hr hS hrS hv0 hv zero_le_one le_rfl
    (c := 3 / 16 * b) (by positivity) (by linarith)) fun q _ => ?_
  unfold rowH
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_sub, ← mul_assoc,
    rc_rpow_decay hx0]
  congr 1
  push_cast
  ring

/-- The cap of `w(r e^{−3(s−s_p)/16})²/h(r)²` (§14.5). -/
private theorem rc_cap_wt (hWo : IsOpen W) (hWr : ∀ q ∈ W, |q.2 - p.2| ≤ r)
    (hr : 150 * r ≤ 1) (hS : 1 ≤ S) (hrS : 8 * S * r ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {x : ℝ} (hx0 : 0 ≤ δ * ζ * x) (hx : δ * ζ * x ≤ S) :
    branchStep_cap W (fun q => rowWt δ ζ b τ (x * Real.exp (-(3 / 16 * (q.2 - p.2)))) ^ 2 /
      rowH δ ζ b x ^ 2) (8 * (8 * 1 * 60750000) * (3 * 10 ^ 26) * S ^ (800 + 0 + 3)) := by
  have hv0 : 0 ≤ (δ * ζ * x) ^ b := Real.rpow_nonneg hx0 _
  have hv : (δ * ζ * x) ^ b ≤ 2 * S := by
    refine (Real.rpow_le_rpow hx0 hx hb0.le).trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS hb1
    rw [Real.rpow_one] at this
    linarith
  have h1 := rc_cap_ratio (p := p) hWo hWr hr hS hrS hv0 hv hτ0 hτ1
    (c := 3 / 16 * b) (by positivity) (by linarith)
  have h2 : branchStep_cap W (fun q : (Site l → ℝ) × ℝ => Real.exp (-(150 * (q.2 - p.2))))
      (60750000 * S ^ 0) := by
    rw [pow_zero, mul_one]
    exact rc_cap_decay (p := p) hWo hWr hr (by norm_num) le_rfl
  have h3 : branchStep_cap W (fun _ : (Site l → ℝ) × ℝ => (δ * ζ * x) ^ (800 : ℕ))
      (1 * S ^ 800) := be_cap_const (by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 _), one_mul]
    exact pow_le_pow_left₀ hx0 hx _)
  refine rc_cap_congr hWo (rc_pow_mul hWo (rc_pow_mul hWo h3 h2) h1) fun q _ => ?_
  rw [rowExpWeight_rowWt_sq, rowExpWeight_rowH_rpow, ← mul_assoc, rc_rpow_decay hx0,
    mul_pow (δ * ζ * x),
    ← Real.exp_natCast_mul, rowH, ← Real.exp_natCast_mul, mul_div_assoc, ← Real.exp_sub]
  congr 2
  · congr 1
    push_cast
    ring
  · push_cast
    ring

/-- The cap of `(1 + c₀e^{−(s−s_p)})⁻¹` for `0 ≤ c₀ ≤ S`. -/
private theorem rc_cap_B4 (hWo : IsOpen W) (hWr : ∀ q ∈ W, |q.2 - p.2| ≤ r)
    (hr : 150 * r ≤ 1) (hS : 1 ≤ S) {c₀ : ℝ} (h0 : 0 ≤ c₀) (h1 : c₀ ≤ S) :
    branchStep_cap W (fun q => (1 + c₀ * Real.exp (-(1 * (q.2 - p.2))))⁻¹)
      (36 * (5 * 10 ^ 8) ^ 3 * S ^ 3) := by
  have h2 := rc_cap_add hWo (be_cap_const (U := W) (c := (1 : ℝ)) (T := 1) (by simp))
    (be_cap_mul hWo (be_cap_const (U := W) (c := c₀) (T := S)
      (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1))
      (rc_cap_decay (p := p) hWo hWr hr zero_le_one (by norm_num)))
  have h3 := rc_cap_inv hWo (be_cap_mono h2 (show _ ≤ 5 * 10 ^ 8 * S by nlinarith))
    (by nlinarith) one_pos le_rfl fun q _ => by
      have := mul_nonneg h0 (Real.exp_pos (-(1 * (q.2 - p.2)))).le
      linarith
  refine be_cap_mono h3 (le_of_eq ?_)
  rw [inv_one, one_pow, mul_one, mul_pow]
  ring

end Time

/-! ### The entries of the base data -/

section Entries

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {q : (Site l → ℝ) × ℝ}

/-- The entries of the base data in the units of (4.2) [eq:field]: with `n = Im ν`,
`|C_xz|² = β²n_xn_z|G_xz|²`, `𝒫_xz = βn_z|G_xz|²/n_x` and
`c_zD_xz² = β𝔪|G_xz|⁴/n_x²`. -/
private theorem rc_entries (hγ : 0 < γ) (hY : 0 < Y) (hn : ∀ x, 0 < (ν q x).im) (x z : Site l) :
    let d := baseBranch H0 E γ Y ν q
    let G := baseBranch_G H0 E γ ν q
    ‖d.C x z‖ ^ 2 = remVar γ q.2 ^ 2 * (ν q x).im * (ν q z).im * ‖G x z‖ ^ 2 ∧
      d.P x z = remVar γ q.2 * (ν q z).im * ‖G x z‖ ^ 2 * ((ν q x).im)⁻¹ ∧
      d.mass z * d.D x z ^ 2 = remVar γ q.2 * (1 / (γ * Y)) * (‖G x z‖ ^ 2) ^ 2 *
        ((ν q x).im)⁻¹ ^ 2 := by
  intro d G
  have hβ : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  have hx := hn x
  have hz := hn z
  have ey : ∀ a, d.y a = (ν q a).im / Y := fun a => by
    change (ν q a / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have eβ : d.β = Y ^ 2 * remVar γ q.2 := rfl
  have em : d.m = 1 / (γ * Y) := rfl
  have eG : ‖d.G x z‖ = Y⁻¹ * ‖G x z‖ := by
    change ‖(((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹) x z‖ = _
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hY)]
    rfl
  have eC : ‖d.C x z‖ ^ 2 = remVar γ q.2 ^ 2 * (ν q x).im * (ν q z).im * ‖G x z‖ ^ 2 := by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (by rw [ey]; positivity), Real.sq_sqrt (by rw [ey]; positivity), eG, eβ, ey,
      ey]
    field_simp
  have emass : ∀ a, d.mass a = Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) * ((ν q a).im / Y) ^ 2 :=
    fun a => by rw [RespData.mass, RespData.h, ey, eβ, em]
  have eD : d.D x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x * d.mass z) := rfl
  refine ⟨eC, ?_, ?_⟩
  · rw [RespData.P, eD, eC, emass, emass, em]
    field_simp
  · rw [eD, eC, emass, emass, em]
    field_simp

end Entries

/-! ### The functionals of the row tests -/

section Functionals

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y δ ζ b τ S r : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {W : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
  {rr : Site l → Site l → ℝ}

/-- The sizes at a state of a branch for the functionals of §14.5: the primitive caps on a convex
open set `W` of radius `r` around `p`, the lengths `rr` of a pseudometric, and the bound
`h(rr_xz)|G_xz| ≤ S` at `p`; every size is at most `S` and `150S⁴r ≤ 1`. -/
structure RowExpCaps_Pt (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y δ ζ b τ S r : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
    (rr : Site l → Site l → ℝ) : Prop where
  prim : ∃ V T : ℝ, BaseExpand_Prim H0 E γ ν W V T ∧ V ≤ S ∧ T ≤ S
  realSym : RealSym H0
  convex : Convex ℝ W
  mem : p ∈ W
  ball : ∀ q ∈ W, ‖q - p‖ ≤ r
  radius : 150 * S ^ 4 * r ≤ 1
  card : (Fintype.card (Site l) : ℝ) ≤ S
  γ_pos : 0 < γ
  Y_pos : 0 < Y
  mass_le : 1 / (γ * Y) ≤ S
  Y_le : (Y ^ 2)⁻¹ ≤ S
  len_nonneg : ∀ x z, 0 ≤ rr x z
  len_self : ∀ x, rr x x = 0
  len_tri : ∀ x y z, rr x z ≤ rr x y + rr y z
  rate_nonneg : 0 ≤ δ * ζ
  len_le : ∀ x z, δ * ζ * rr x z ≤ S
  b_pos : 0 < b
  b_le : b ≤ 1
  τ_nonneg : 0 ≤ τ
  τ_le : τ ≤ 1
  weight : ∀ x z, rowH δ ζ b (rr x z) * ‖baseBranch_G H0 E γ ν p x z‖ ≤ S

/-- `h(r) ≤ h(r₁)h(r₂)` for `r ≤ r₁ + r₂`. -/
private theorem rc_rowH_mul {r r₁ r₂ : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (ha : 0 ≤ δ * ζ) (hr : 0 ≤ r) (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (h : r ≤ r₁ + r₂) :
    rowH δ ζ b r ≤ rowH δ ζ b r₁ * rowH δ ζ b r₂ := by
  have hσ : (2 : ℝ) ^ b - 1 ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hb1
    rw [Real.rpow_one] at this
    linarith
  rcases le_total r₂ r₁ with h3 | h3
  · have := rowExpWeight_rowH_add hb0 hb1 hσ ha hr h2 h3 h
    rwa [Real.rpow_one] at this
  · have := rowExpWeight_rowH_add hb0 hb1 hσ ha hr h1 h3 (by linarith : r ≤ r₂ + r₁)
    rw [Real.rpow_one] at this
    rwa [mul_comm]

/-- The common factors of the three functionals and their caps. -/
private theorem rc_pieces (h : RowExpCaps_Pt H0 E γ Y δ ζ b τ S r ν W p rr) :
    1 ≤ S ∧ IsOpen W ∧ (∀ q ∈ W, |q.2 - p.2| ≤ r) ∧ 150 * r ≤ 1 ∧ 8 * S * r ≤ 1 ∧
      (∀ q ∈ W, ∀ x, 0 < (ν q x).im) ∧ (∀ q ∈ W, RootState (baseBranch H0 E γ Y ν q)) ∧
      branchStep_cap W (fun q => remVar γ q.2) (1 * S ^ 1) ∧
      (∀ x, branchStep_cap W (fun q => (ν q x).im) (1 * S ^ 1)) ∧
      (∀ x, branchStep_cap W (fun q => ((ν q x).im)⁻¹) (576 * S ^ 7)) ∧
      ∀ x z, branchStep_cap W (fun q => rowH δ ζ b (rr x z) ^ 2 *
        ‖baseBranch_G H0 E γ ν q x z‖ ^ 2) (16 * 1100000 ^ 2 * S ^ (2 * 16)) := by
  obtain ⟨V, T, hP, hVS, hTS⟩ := h.prim
  have hV1 := hP.one_le
  have hS1 : 1 ≤ S := hV1.trans hVS
  have hS0 : 0 < S := by linarith
  have hWo := hP.isOpen
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (h.ball p h.mem)
  have hS4 : S ≤ S ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hS41 : 1 ≤ S ^ 4 := one_le_pow₀ hS1
  have hrad := h.radius
  have hrS4 : r ≤ S ^ 4 * r := le_mul_of_one_le_left hr0 hS41
  have hrS : S * r ≤ S ^ 4 * r := mul_le_mul_of_nonneg_right hS4 hr0
  have hn : ∀ q ∈ W, ∀ x, 0 < (ν q x).im := fun q hq x => (hP.root q hq).2.2 x
  refine ⟨hS1, hWo, fun q hq => ?_, by nlinarith, by nlinarith, hn, fun q hq => ?_, ?_,
    fun x => ?_, fun x => ?_, fun x z => ?_⟩
  · exact (norm_snd_le (q - p)).trans (h.ball q hq)
  · exact passDiagNode_baseRoot h.realSym h.γ_pos h.Y_pos q (ν q) (hP.root q hq)
  · rw [pow_one, one_mul]
    exact be_cap_mono hP.cap_beta hTS
  · rw [pow_one, one_mul]
    exact be_cap_mono (rc_cap_im hWo (hP.cap_nu x)) hTS
  · have hi := rc_cap_inv hWo (be_cap_mono (rc_cap_im hWo (hP.cap_nu x)) hTS) hS1
      (δ := (2 * S)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by linarith)) fun q hq =>
        (inv_anti₀ (by positivity) (by linarith)).trans (hP.field q hq x).2
    refine be_cap_mono hi (le_of_eq ?_)
    rw [inv_inv]
    ring
  · have hc := rowExpCaps_conj hP hVS hTS h.card hWo h.convex subset_rfl h.mem h.ball
      (by nlinarith) (by nlinarith) (H := fun x z => rowH δ ζ b (rr x z))
      (fun x z => rowExpWeight_rowH_pos _ _ _ _)
      (fun x => by
        simp only [h.len_self x, rowH, mul_zero, Real.zero_rpow h.b_pos.ne', Real.exp_zero])
      (fun x y z => rc_rowH_mul h.b_pos h.b_le h.rate_nonneg (h.len_nonneg _ _)
        (h.len_nonneg _ _) (h.len_nonneg _ _) (h.len_tri x y z))
      h.weight x z
    refine rc_cap_congr hWo (rc_pow_normSq hWo hc) fun q _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The caps of the row test (14.11) [wa:high] with declining lengths. -/
theorem rowExpCaps_row : ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y δ ζ b τ S r : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
    (rr : Site l → Site l → ℝ), RowExpCaps_Pt H0 E γ Y δ ζ b τ S r ν W p rr → ∀ x : Site l,
      branchStep_cap W (rowExpColumn_F H0 E γ Y ν δ ζ b τ rr 1 (fun _ => 1) p.2 x)
        (c * S ^ k) := by
  refine ⟨8 * (8 * (8 * 1 * 60750000) * (3 * 10 ^ 26)) *
    (8 * (8 * (8 * 1 * 1) * (16 * 1100000 ^ 2)) * 576),
    800 + 0 + 3 + (1 + 1 + 2 * 16 + 7) + 1, by norm_num, ?_⟩
  intro l _ H0 E γ Y δ ζ b τ S r ν W p rr h x
  obtain ⟨hS1, hWo, hWt, hr1, hr2, hn, hRS, cβ, cn, ci, cG⟩ := rc_pieces h
  have hterm : ∀ z, branchStep_cap W (fun q =>
      (rowWt δ ζ b τ (rr x z * Real.exp (-(3 / 16 * (q.2 - p.2)))) ^ 2 /
        rowH δ ζ b (rr x z) ^ 2) *
      (remVar γ q.2 * (ν q z).im * (rowH δ ζ b (rr x z) ^ 2 *
        ‖baseBranch_G H0 E γ ν q x z‖ ^ 2) * ((ν q x).im)⁻¹)) _ := fun z =>
    rc_pow_mul hWo (rc_cap_wt hWo hWt hr1 hS1 hr2 h.b_pos h.b_le h.τ_nonneg h.τ_le
      (mul_nonneg h.rate_nonneg (h.len_nonneg x z)) (h.len_le x z))
      (rc_pow_mul hWo (rc_pow_mul hWo (rc_pow_mul hWo cβ (cn z)) (cG x z)) (ci x))
  refine rc_cap_congr hWo (rc_pow_sum hWo hS1 (by norm_num) h.card hterm) fun q hq => ?_
  rw [rowExpColumn_F_row (hRS q hq)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(rc_entries h.γ_pos h.Y_pos (hn q hq) x z).2.1, rowExpColumn_wt]
  have := (rowExpWeight_rowH_pos δ ζ b (rr x z)).ne'
  field_simp

/-- The caps of the fourth test (14.12) [wa:decline] divided by `B₄` with declining lengths. -/
theorem rowExpCaps_fourth : ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y δ ζ b τ S r : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
    (rr : Site l → Site l → ℝ), RowExpCaps_Pt H0 E γ Y δ ζ b τ S r ν W p rr →
    ∀ 𝔪 j₀ : ℝ, 0 ≤ 𝔪 → 𝔪 ^ (0.01 : ℝ) * Real.exp (-(p.2 - j₀)) ≤ S → ∀ x : Site l,
      branchStep_cap W (rowExpColumn_F H0 E γ Y ν δ ζ b τ rr 2 (rowB4 𝔪 j₀) p.2 x)
        (c * S ^ k) := by
  refine ⟨8 * (8 * (8 * (8 * (8 * 1 * 60750000) * (3 * 10 ^ 26)) ^ 2) *
    (8 * (8 * (8 * 1 * 1) * (8 * (16 * 1100000 ^ 2) ^ 2)) * (8 * 576 ^ 2))) *
      (36 * (5 * 10 ^ 8) ^ 3),
    2 * (800 + 0 + 3) + (1 + 1 + 2 * (2 * 16) + 2 * 7) + 1 + 3, by norm_num, ?_⟩
  intro l _ H0 E γ Y δ ζ b τ S r ν W p rr h 𝔪 j₀ h𝔪 hB x
  obtain ⟨hS1, hWo, hWt, hr1, hr2, hn, hRS, cβ, cn, ci, cG⟩ := rc_pieces h
  have hm0 : 0 < 1 / (γ * Y) := one_div_pos.2 (mul_pos h.γ_pos h.Y_pos)
  have cm : branchStep_cap W (fun _ : (Site l → ℝ) × ℝ => 1 / (γ * Y)) (1 * S ^ 1) :=
    be_cap_const (by
      rw [Real.norm_eq_abs, abs_of_pos hm0, one_mul, pow_one]
      exact h.mass_le)
  have hterm : ∀ z, branchStep_cap W (fun q =>
      (rowWt δ ζ b τ (rr x z * Real.exp (-(3 / 16 * (q.2 - p.2)))) ^ 2 /
        rowH δ ζ b (rr x z) ^ 2) ^ 2 *
      (remVar γ q.2 * (1 / (γ * Y)) * (rowH δ ζ b (rr x z) ^ 2 *
        ‖baseBranch_G H0 E γ ν q x z‖ ^ 2) ^ 2 * ((ν q x).im)⁻¹ ^ 2)) _ := fun z =>
    rc_pow_mul hWo (rc_pow_sq hWo (rc_cap_wt hWo hWt hr1 hS1 hr2 h.b_pos h.b_le h.τ_nonneg h.τ_le
      (mul_nonneg h.rate_nonneg (h.len_nonneg x z)) (h.len_le x z)))
      (rc_pow_mul hWo (rc_pow_mul hWo (rc_pow_mul hWo cβ cm) (rc_pow_sq hWo (cG x z)))
        (rc_pow_sq hWo (ci x)))
  have cB := rc_cap_B4 (p := p) hWo hWt hr1 hS1
    (mul_nonneg (Real.rpow_nonneg h𝔪 (0.01 : ℝ)) (Real.exp_pos (-(p.2 - j₀))).le) hB
  refine rc_cap_congr hWo (rc_pow_mul hWo (rc_pow_sum hWo hS1 (by norm_num) h.card hterm) cB)
    fun q hq => ?_
  rw [rowExpColumn_F_fourth (hRS q hq), div_eq_mul_inv]
  congr 1
  · refine Finset.sum_congr rfl fun z _ => ?_
    have e := (rc_entries (H0 := H0) (E := E) h.γ_pos h.Y_pos (hn q hq) x z).2.2
    have e2 : (baseBranch H0 E γ Y ν q).mass z * rowExpColumn_wt δ ζ b τ rr p.2 q.2 x z ^ 4 *
        (baseBranch H0 E γ Y ν q).D x z ^ 2 = rowExpColumn_wt δ ζ b τ rr p.2 q.2 x z ^ 4 *
        ((baseBranch H0 E γ Y ν q).mass z * (baseBranch H0 E γ Y ν q).D x z ^ 2) := by ring
    rw [e2, e, rowExpColumn_wt]
    have := (rowExpWeight_rowH_pos δ ζ b (rr x z)).ne'
    field_simp
  · rw [rowB4, mul_assoc, ← Real.exp_add]
    congr 4
    ring

/-- The caps of the functional `Z_h` of (14.11) [wa:high] with declining lengths. -/
theorem rowExpCaps_high : ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y δ ζ b τ S r : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (W : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ)
    (rr : Site l → Site l → ℝ), RowExpCaps_Pt H0 E γ Y δ ζ b τ S r ν W p rr →
      branchStep_cap W (rowExpHigh_F H0 E γ Y ν δ ζ b rr p.2) (c * S ^ k) := by
  refine ⟨8 * (3 * 10 ^ 26) * (8 * (8 * (8 * (8 * 1 * 1) * 1) * (16 * 1100000 ^ 2)) * 1),
    3 + (1 + 1 + 1 + 2 * 16 + 1) + 1 + 1, by norm_num, ?_⟩
  intro l _ H0 E γ Y δ ζ b τ S r ν W p rr h
  obtain ⟨hS1, hWo, hWt, hr1, hr2, hn, hRS, cβ, cn, ci, cG⟩ := rc_pieces h
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hl0 : (0 : ℝ) < (l : ℝ) := by linarith
  have hY := h.Y_pos
  have cm : branchStep_cap W (fun _ : (Site l → ℝ) × ℝ => ((l : ℝ) ^ 2 * Y ^ 2)⁻¹) (1 * S ^ 1) :=
    be_cap_const (by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_mul, pow_one]
      refine le_trans (inv_anti₀ (by positivity) ?_) h.Y_le
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl1))
  have hterm : ∀ x z, branchStep_cap W (fun q =>
      (rowH δ ζ b (rr x z * Real.exp (-(3 / 16 * (q.2 - p.2)))) ^ 2 /
        rowH δ ζ b (rr x z) ^ 2) *
      (remVar γ q.2 * (ν q x).im * (ν q z).im * (rowH δ ζ b (rr x z) ^ 2 *
        ‖baseBranch_G H0 E γ ν q x z‖ ^ 2) * ((l : ℝ) ^ 2 * Y ^ 2)⁻¹)) _ := fun x z =>
    rc_pow_mul hWo (rc_cap_high hWo hWt hr1 hS1 hr2 h.b_pos h.b_le
      (mul_nonneg h.rate_nonneg (h.len_nonneg x z)) (h.len_le x z))
      (rc_pow_mul hWo (rc_pow_mul hWo (rc_pow_mul hWo (rc_pow_mul hWo cβ (cn x)) (cn z)) (cG x z))
        cm)
  refine rc_cap_congr hWo (rc_pow_sum hWo hS1 (by norm_num) h.card fun x =>
    rc_pow_sum hWo hS1 (by norm_num) h.card (hterm x)) fun q hq => ?_
  have hβ : 0 < remVar γ q.2 := mul_pos h.γ_pos (Real.exp_pos _)
  rw [rowExpHigh_F, rowExpHigh_Z, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(rc_entries h.γ_pos h.Y_pos (hn q hq) x z).1, rowExpHigh_wt]
  have := (rowExpWeight_rowH_pos δ ζ b (rr x z)).ne'
  have e : (baseBranch H0 E γ Y ν q).β = Y ^ 2 * remVar γ q.2 := rfl
  rw [e]
  field_simp

end Functionals

end Anderson2D.Stage
