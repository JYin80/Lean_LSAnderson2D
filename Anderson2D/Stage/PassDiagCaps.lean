module

public import Anderson2D.Stage.PassDiagStep
public import Anderson2D.Stage.StepTestBound

/-!
# The logarithm of the passive diagonal along a base branch

For the passive diagonals of §14.2 the function
`log(Im G_{v'}(x, x) + .01 Im G_0(x, x)) − log Im G_0(x, x)` along a branch of positive roots:
polynomial caps of its derivatives up to order three and its second-order expansion over one step.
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
private theorem pc_det_contDiffOn {M : E → Matrix n n ℂ} {W : Set E} {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun q => M q a b) W) :
    ContDiffOn ℝ k (fun q => (M q).det) W := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  exact contDiffOn_prod fun i _ => hM _ _

/-- The entries of the inverse of a matrix function with `Cᵏ` entries are `Cᵏ` where the
determinant does not vanish. -/
private theorem pc_inv_contDiffOn {M : E → Matrix n n ℂ} {W : Set E} {k : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffOn ℝ k (fun q => M q a b) W) (hdet : ∀ q ∈ W, (M q).det ≠ 0)
    (a b : n) : ContDiffOn ℝ k (fun q => (M q)⁻¹ a b) W := by
  have hadj : ∀ i j, ContDiffOn ℝ k (fun q => (M q).adjugate i j) W := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine pc_det_contDiffOn fun c d => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hM c d
  have e : ∀ q ∈ W, ((M q).det)⁻¹ * (M q).adjugate a b = (M q)⁻¹ a b := fun q _ => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (((pc_det_contDiffOn hM).inv hdet).mul (hadj a b)).congr fun q hq => (e q hq).symm

omit [DecidableEq n] in
/-- Product rule for the entrywise directional derivative of a product of matrix functions. -/
private theorem pc_dpc_mul {X Y : E → Matrix n n ℂ} {q : E}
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
private theorem pc_inv_dir {M : E → Matrix n n ℂ} {W : Set E} (hW : IsOpen W)
    (hM : ∀ a b, ContDiffOn ℝ 1 (fun y => M y a b) W) (hdet : ∀ y ∈ W, (M y).det ≠ 0)
    {q : E} (hq : q ∈ W) (v : E) :
    (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) =
      -((M q)⁻¹ * (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹) := by
  have hMd : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) q := fun a b =>
    ((hM a b).contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)
  have hGd : ∀ a b, DifferentiableAt ℝ (fun y => (M y)⁻¹ a b) q := fun a b =>
    ((pc_inv_contDiffOn hM hdet a b).contDiffAt (hW.mem_nhds hq)).differentiableAt
      (by norm_num)
  have hprod : (of fun c d => fderiv ℝ (fun y => M y c d) q v) * (M q)⁻¹ +
      M q * (of fun a b => fderiv ℝ (fun y => (M y)⁻¹ a b) q v) = 0 := by
    ext a b
    rw [← (pc_dpc_mul hMd hGd v a b).2]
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
private theorem pc_caps {M : E → Matrix n n ℂ} {W : Set E} (hW : IsOpen W)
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
  have hg : ∀ a b, ContDiffOn ℝ 3 (fun q => (M q)⁻¹ a b) W := pc_inv_contDiffOn hM hdet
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
    have h := congrFun (congrFun (pc_inv_dir hW (fun a b => (hM a b).of_le (by norm_num))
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
private theorem pc_cap_of {U : Set E'} {f : E' → F'} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContDiffOn ℝ 3 f U) (h0 : ∀ q ∈ U, ‖f q‖ ≤ T)
    (h1 : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ T) :
    branchStep_cap U f T := by
  refine ⟨hT, hf, fun q hq j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact h0 q hq
  · exact h1 q hq j (Finset.mem_Icc.mpr ⟨hj0, hj⟩)

/-- Functions equal on the open set have the same caps. -/
private theorem pc_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `c` multiplies the cap by `c`. -/
private theorem pc_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- The cap of a sum. -/
private theorem pc_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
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
private theorem pc_cap_sub {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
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
private theorem pc_cap_lin {U : Set E'} (L : E' →L[ℝ] F') (c : F') (hL : ‖L‖ ≤ 1)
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

end Caps

section CapLog

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The derivatives of order `≤ 3` of `log` on `[δ, ∞)` are at most `6δ⁻⁴ + R` at `t ≤ R`. -/
private theorem pc_log_derivs {δ t R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) (htR : t ≤ R)
    {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i Real.log (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 + R := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hR : 0 ≤ R := ht0.le.trans htR
  have hδi : 1 ≤ δ⁻¹ := one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩
  have hca : ContDiffAt ℝ i Real.log t := Real.contDiffAt_log.2 ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_le]
    have h1 := Real.log_le_sub_one_of_pos ht0
    have h2 := Real.one_sub_inv_le_log_of_pos ht0
    have h3 : t⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ht
    have h4 : δ⁻¹ ≤ δ⁻¹ ^ 4 := le_self_pow₀ hδi (by norm_num)
    constructor <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate]
    have h := iter_deriv_inv (𝕜 := ℝ) k t
    rw [h]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
      Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
    have hf : (k.factorial : ℝ) ≤ 6 := by
      have : k.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le (by omega)
      exact_mod_cast this.trans (by decide)
    have hz : t ^ (-1 - k : ℤ) ≤ δ⁻¹ ^ 4 := by
      have e : t ^ (-1 - k : ℤ) = (t ^ (k + 1))⁻¹ := by
        rw [show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
          zpow_natCast]
      rw [e]
      have h1 : δ ^ (k + 1) ≤ t ^ (k + 1) := pow_le_pow_left₀ hδ.le ht _
      have h2 : (t ^ (k + 1))⁻¹ ≤ (δ ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) h1
      have h3 : (δ ^ (k + 1))⁻¹ = δ⁻¹ ^ (k + 1) := by rw [inv_pow]
      have h4 : δ⁻¹ ^ (k + 1) ≤ δ⁻¹ ^ 4 := pow_le_pow_right₀ hδi (by omega)
      linarith
    have hz0 : 0 ≤ t ^ (-1 - k : ℤ) := (zpow_pos ht0 _).le
    have := mul_le_mul hf hz hz0 (by norm_num)
    linarith

/-- The cap of the logarithm of a real function with values in `[δ, T]`, `δ ∈ (0, 1]`. -/
private theorem pc_cap_log {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => Real.log (f q)) (6 * (6 * δ⁻¹ ^ 4 + T) * T ^ 3) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => Real.log (f q)) U := hf.2.1.log hne
  have hC0 : 0 ≤ 6 * δ⁻¹ ^ 4 + T := by positivity
  refine ⟨by positivity, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 Real.log (Set.Ici δ) := fun t ht =>
    (Real.contDiffAt_log.2 (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have hfT : f q ≤ T := by
    have h := hf.2.2 q hq 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact (le_abs_self _).trans h
  have h := norm_iteratedFDerivWithin_comp_le (g := Real.log) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4 + T) (D := T)
    (fun i hi => pc_log_derivs hδ hδ1 (hlow q hq) hfT (hi.trans hj))
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hq]
      refine (hf.2.2 q hq i (hij.trans hj)).trans ?_
      exact le_self_pow₀ hT (by omega))
  refine h.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have : j.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hj
    exact_mod_cast this.trans (by decide)
  have hTj : T ^ j ≤ T ^ 3 := pow_le_pow_right₀ hT hj
  exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hC0) hTj (by positivity) (by positivity)

end CapLog

/-! ### The observable and its caps -/

variable {l : ℕ} [NeZero l]

/-- The diagonal matrix with entries `log(Im G_v(x, x) + .01 Im G_0(x, x)) − log Im G_0(x, x)`,
`G_v` the widened resolvent; at a positive root the entry is `log(p_{λ,x} + .01)`, `λ = 1 + v/β`
(§14.2). -/
def passDiagCaps_obs (v : ℝ) (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  diagonal fun x => ((Real.log ((wideG d v x x).im + 0.01 * (wideG d 0 x x).im) -
    Real.log (wideG d 0 x x).im : ℝ) : ℂ)

section ObsCap

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is real symmetric. -/
theorem passDiagCaps_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-- At a positive root `G_0 = G`. -/
theorem passDiagCaps_wideG_zero (d : RespData l) (hG : IsUnit d.G.det) : wideG d 0 = d.G := by
  unfold wideG
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
  exact nonsing_inv_nonsing_inv _ hG

/-- Entry bound of the widened resolvent at a positive root: `β√(y_ay_b)|G_v(a, b)| ≤ 1`. -/
theorem passDiagCaps_entry (H : Matrix (Site l) (Site l) ℂ) (E v' : ℝ) (d : RespData l)
    (hH : H.IsHermitian) (hHr : ∀ x z, (H x z).im = 0) (hβ : 0 < d.β)
    (hroot : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹)
    (hv' : 0 ≤ v') (a b : Site l) :
    d.β * Real.sqrt (d.y a) * Real.sqrt (d.y b) * ‖wideG d v' a b‖ ≤ 1 := by
  obtain ⟨hw, -, -⟩ := passDiagStep_ward H E v' d hH hHr hβ hroot hG hv'
  have hlam : 1 ≤ wideLam d v' := by
    have := div_nonneg hv' hβ.le
    unfold wideLam
    linarith
  have key : ∀ a b, ‖wideC d v' a b‖ ^ 2 ≤ ‖wideC d v' b b‖ := by
    intro a b
    have h1 : ‖wideC d v' a b‖ ^ 2 ≤ ∑ a, ‖wideC d v' a b‖ ^ 2 :=
      Finset.single_le_sum (f := fun a => ‖wideC d v' a b‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    have h2 : 0 ≤ ∑ a, ‖wideC d v' a b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := (hw b).symm.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    nlinarith
  have hb1 : ‖wideC d v' b b‖ ≤ 1 := by
    have := key b b
    nlinarith [norm_nonneg (wideC d v' b b)]
  have hab : ‖wideC d v' a b‖ ≤ 1 := by
    have := (key a b).trans hb1
    nlinarith [norm_nonneg (wideC d v' a b)]
  refine le_trans (le_of_eq ?_) hab
  simp only [wideC, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- The cap of the imaginary part. -/
private theorem pc_cap_im {f : (Site l → ℝ) × ℝ → ℂ} (hU : IsOpen U) (h : branchStep_cap U f T) :
    branchStep_cap U (fun q => (f q).im) T := by
  have := pc_cap_clm hU h Complex.imCLM zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
      exact Complex.abs_im_le_norm z)
  rw [one_mul] at this
  exact this

/-- The cap of a real function seen as a complex function. -/
private theorem pc_cap_ofReal {f : (Site l → ℝ) × ℝ → ℝ} (hU : IsOpen U)
    (h : branchStep_cap U f T) : branchStep_cap U (fun q => ((f q : ℝ) : ℂ)) T := by
  have := pc_cap_clm hU h Complex.ofRealCLM zero_le_one
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  rw [one_mul] at this
  exact this

/-- The caps of the entries of the widened resolvent along a base branch: `9·10⁷T¹⁶` for
`0 ≤ v' ≤ V`. -/
theorem passDiagCaps_cap_wide (h : BaseExpand_Prim H0 E γ ν U V T) (hH : RealSym H0)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) {N v' : ℝ} (hv' : 0 ≤ v') (hv'V : v' ≤ V)
    {p : (Site l → ℝ) × ℝ} (hball : ∀ q ∈ U, ‖q.1 - p.1‖ ≤ 1) (a b : Site l) :
    branchStep_cap U (fun q => wideG (branchData' H0 N E γ ν q) v' a b) (9 * 10 ^ 7 * T ^ 16) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 < V := by linarith
  have hT0 : 0 < T := by linarith
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans h.sq_le
  have hUo := h.isOpen
  -- the pencil
  set M : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) -
      (Complex.I * v') • diagonal fun x => (((ν q x).im : ℝ) : ℂ) with hM
  have hβ : ∀ q ∈ U, 0 < remVar γ q.2 := fun q hq =>
    lt_of_lt_of_le (by positivity) (h.beta_lo q hq)
  have hwM : ∀ q ∈ U, wideG (branchData' H0 N E γ ν q) v' = (M q)⁻¹ := fun q hq => by
    unfold wideG
    change ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹⁻¹ - _)⁻¹ = _
    rw [nonsing_inv_nonsing_inv _ (h.root q hq).1]
    rfl
  -- invertibility
  have hdet : ∀ q ∈ U, (M q).det ≠ 0 := by
    intro q hq
    have e : M q = fieldPencil (respHam' H0 q.1) E (remVar γ q.2)
        (fun x => ν q x + Complex.I * ((v' / remVar γ q.2 * (ν q x).im : ℝ) : ℂ)) := by
      have hb : ((remVar γ q.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ q hq).ne'
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [hM, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq,
          smul_eq_mul]
        push_cast
        field_simp
        ring
      · simp [hM, fieldPencil, diagonal_apply_ne _ hab]
    rw [e]
    refine root_det_ne_zero (passDiagCaps_realSym hH q.1).1 (hβ q hq) fun x => ?_
    have hy := (h.root q hq).2.2 x
    have h1 : 0 ≤ v' / remVar γ q.2 * (ν q x).im :=
      mul_nonneg (div_nonneg hv' (hβ q hq).le) hy.le
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    linarith
  -- the entries of the inverse
  have hG : ∀ q ∈ U, ∀ a b, ‖(M q)⁻¹ a b‖ ≤ 6 * T := by
    intro q hq a b
    rw [← hwM q hq]
    have h1 := passDiagCaps_entry (respHam' H0 q.1) E v' (branchData' H0 N E γ ν q)
      (passDiagCaps_realSym hH q.1).1 (passDiagCaps_realSym hH q.1).2 (hβ q hq) (h.root q hq) rfl
      hv' a b
    set g := ‖wideG (branchData' H0 N E γ ν q) v' a b‖ with hg
    have hg0 : 0 ≤ g := norm_nonneg _
    have hya : (2 * V)⁻¹ ≤ (branchData' H0 N E γ ν q).y a := (h.field q hq a).2
    have hyb : (2 * V)⁻¹ ≤ (branchData' H0 N E γ ν q).y b := (h.field q hq b).2
    have hβ' : (3 * V)⁻¹ ≤ (branchData' H0 N E γ ν q).β := h.beta_lo q hq
    have hs : (2 * V)⁻¹ ≤ Real.sqrt ((branchData' H0 N E γ ν q).y a) *
        Real.sqrt ((branchData' H0 N E γ ν q).y b) := by
      have h2V : (0 : ℝ) ≤ (2 * V)⁻¹ := by positivity
      calc (2 * V)⁻¹ = Real.sqrt ((2 * V)⁻¹) * Real.sqrt ((2 * V)⁻¹) :=
            (Real.mul_self_sqrt h2V).symm
        _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hya) (Real.sqrt_le_sqrt hyb)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : (3 * V)⁻¹ * (2 * V)⁻¹ * g ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hβ' hs (by positivity)
        (le_trans (by positivity) hβ')) hg0) ?_
      rw [← mul_assoc]
      exact h1
    have h3 : (3 * V)⁻¹ * (2 * V)⁻¹ * g = g / (6 * V ^ 2) := by
      field_simp
      ring
    rw [h3, div_le_one (by positivity)] at h2
    linarith [h.sq_le]
  -- the entries of the pencil
  set C : Matrix (Site l) (Site l) ℂ := respHam' H0 p.1 - (E : ℂ) • 1 with hC
  have cβν : ∀ a, branchStep_cap U (fun q => ((remVar γ q.2 : ℝ) : ℂ) * ν q a) (8 * T * T) :=
    fun a => be_cap_mul hUo (pc_cap_ofReal hUo h.cap_beta) (h.cap_nu a)
  have cvy : ∀ a, branchStep_cap U (fun q => (Complex.I * (v' : ℂ)) * (((ν q a).im : ℝ) : ℂ))
      (8 * T * T) := fun a =>
    be_cap_mul hUo (be_cap_const (by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hv']
      exact hv'V.trans hVT)) (pc_cap_ofReal hUo (pc_cap_im hUo (h.cap_nu a)))
  have cZ : ∀ a, branchStep_cap U (fun q : (Site l → ℝ) × ℝ => ((q.1 a - p.1 a : ℝ) : ℂ)) 1 := by
    intro a
    refine pc_cap_ofReal hUo ?_
    refine pc_cap_lin ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site l => ℝ) a).comp
      (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)) (p.1 a) ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      rw [one_mul]
      exact (norm_le_pi_norm q.1 a).trans (norm_fst_le q)
    · intro q hq
      exact (norm_le_pi_norm (q.1 - p.1) a).trans (hball q hq)
  have cMC : ∀ a b, branchStep_cap U (fun q => M q a b - C a b) (17 * T ^ 2) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have h1 := pc_cap_sub hUo (pc_cap_sub hUo (cZ a) (cβν a)) (cvy a)
      refine be_cap_mono (pc_cap_congr hUo h1 fun q _ => ?_) ?_
      · simp only [hM, hC, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
        push_cast
        ring
      · nlinarith [one_le_pow₀ (n := 2) hT1]
    · refine pc_cap_congr hUo (f := fun _ => 0)
        (be_cap_const (by rw [norm_zero]; positivity)) fun q _ => ?_
      simp [hM, hC, fieldPencil, respHam', diagonal_apply_ne _ hab]
  have hMc : ∀ a b, ContDiffOn ℝ 3 (fun q => M q a b) U := fun a b =>
    ((cMC a b).2.1.add contDiffOn_const).congr fun q _ => (sub_add_cancel _ (C a b)).symm
  have hMd : ∀ q ∈ U, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => M q' a b) q‖ ≤ 17 * T ^ 2 := by
    intro q hq j hj1 hj3 a b
    have e : (fun q' => M q' a b) = (fun q' => M q' a b - C a b) + fun _ => C a b := by
      funext q'
      exact (sub_add_cancel _ _).symm
    have h1 : ContDiffAt ℝ j (fun q' => M q' a b - C a b) q :=
      ((cMC a b).2.1.contDiffAt (hUo.mem_nhds hq)).of_le (by exact_mod_cast hj3)
    rw [e, iteratedFDeriv_add_apply h1 contDiffAt_const, iteratedFDeriv_const_of_ne (by omega),
      Pi.zero_apply, add_zero]
    exact (cMC a b).2.2 q hq j hj3
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT1
  have hcaps := pc_caps hUo hMc hdet (K₁ := 17 * T ^ 2) (K₂ := 6 * T) (by linarith) (by linarith)
    hMd hG
  have hTp : ∀ {i j : ℕ}, i ≤ j → T ^ i ≤ T ^ j := fun hij => pow_le_pow_right₀ hT1 hij
  have hfin : 13 * (Fintype.card (Site l) : ℝ) ^ 6 * (17 * T ^ 2) ^ 3 * (6 * T) ^ 4 ≤
      9 * 10 ^ 7 * T ^ 16 := by
    have h1 : (Fintype.card (Site l) : ℝ) ^ 6 ≤ T ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hN.trans hVT) 6
    calc _ ≤ 13 * T ^ 6 * (17 * T ^ 2) ^ 3 * (6 * T) ^ 4 := by gcongr
      _ = 13 * 17 ^ 3 * 6 ^ 4 * T ^ 16 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine pc_cap_congr hUo (f := fun q => (M q)⁻¹ a b) ?_ fun q hq => by rw [hwM q hq]
  refine pc_cap_of (by positivity) (pc_inv_contDiffOn hMc hdet a b) (fun q hq => ?_)
    fun q hq j hj => ?_
  · refine (hG q hq a b).trans ?_
    have : T ^ 1 ≤ T ^ 16 := hTp (by norm_num)
    rw [pow_one] at this
    nlinarith
  · obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.1 hj
    exact (hcaps q hq j hj1 hj3 a b).trans hfin

/-- The caps of the entries of the observable `passDiagCaps_obs` along a base branch: `10³⁶T⁶⁴`. -/
theorem passDiagCaps_cap_obs (h : BaseExpand_Prim H0 E γ ν U V T) (hH : RealSym H0)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) {N v' : ℝ} (hv' : 0 ≤ v') (hv'V : v' ≤ V)
    {p : (Site l → ℝ) × ℝ} (hball : ∀ q ∈ U, ‖q.1 - p.1‖ ≤ 1) (a b : Site l) :
    branchStep_cap U (fun q => passDiagCaps_obs v' (branchData' H0 N E γ ν q) a b)
      (10 ^ 36 * T ^ 64) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 < V := by linarith
  have hT0 : 0 < T := by linarith
  have hUo := h.isOpen
  by_cases hab : a = b
  swap
  · refine pc_cap_congr hUo (f := fun _ => 0)
      (be_cap_const (by rw [norm_zero]; positivity)) fun q _ => ?_
    simp [passDiagCaps_obs, diagonal_apply_ne _ hab]
  subst hab
  have hβ : ∀ q ∈ U, 0 < remVar γ q.2 := fun q hq =>
    lt_of_lt_of_le (by positivity) (h.beta_lo q hq)
  have hG0 : ∀ q ∈ U, wideG (branchData' H0 N E γ ν q) 0 a a = ν q a := fun q hq => by
    rw [passDiagCaps_wideG_zero _ (isUnit_nonsing_inv_det _ (h.root q hq).1)]
    exact ((h.root q hq).2.1 a).symm
  set K : ℝ := 10 ^ 8 * T ^ 16 with hK
  have hT16 : 1 ≤ T ^ 16 := one_le_pow₀ hT1
  have hTT : T ≤ T ^ 16 := le_self_pow₀ hT1 (by norm_num)
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have cW := pc_cap_im hUo (passDiagCaps_cap_wide h hH hN (N := N) hv' hv'V hball a a)
  have cν := pc_cap_im hUo (h.cap_nu a)
  have cνs : branchStep_cap U (fun q => 0.01 * (ν q a).im) T := by
    have h1 := be_cap_mul hUo (be_cap_const (U := U) (c := (0.01 : ℝ)) (T := 0.01)
      (by norm_num)) cν
    exact be_cap_mono h1 (by nlinarith)
  have cA : branchStep_cap U (fun q => (wideG (branchData' H0 N E γ ν q) v' a a).im +
      0.01 * (ν q a).im) K := be_cap_mono (pc_cap_add hUo cW cνs) (by rw [hK]; nlinarith)
  have hWpos : ∀ q ∈ U, 0 < (wideG (branchData' H0 N E γ ν q) v' a a).im := fun q hq =>
    (passDiagStep_ward (respHam' H0 q.1) E v' (branchData' H0 N E γ ν q)
      (passDiagCaps_realSym hH q.1).1 (passDiagCaps_realSym hH q.1).2 (hβ q hq) (h.root q hq) rfl
      hv').2.1 a
  have hδ : 0 < (200 * V)⁻¹ := by positivity
  have hδ1 : (200 * V)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hδV : 0.01 * (2 * V)⁻¹ = (200 * V)⁻¹ := by
    field_simp
    norm_num
  have c1 := pc_cap_log hUo cA hK1 hδ hδ1 fun q hq => by
    have h1 := (h.field q hq a).2
    have h2 := hWpos q hq
    linarith
  have c2 := pc_cap_log hUo (be_cap_mono cν (by rw [hK]; nlinarith : T ≤ K)) hK1 hδ hδ1
    fun q hq => by
      have h1 := (h.field q hq a).2
      have : (200 * V)⁻¹ ≤ (2 * V)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      linarith
  have c3 := pc_cap_ofReal hUo (pc_cap_sub hUo c1 c2)
  refine be_cap_mono (pc_cap_congr hUo c3 fun q hq => ?_) ?_
  · simp only [passDiagCaps_obs, diagonal_apply_eq, hG0 q hq]
  · have hV4 : (200 * V) ^ 4 ≤ 200 ^ 4 * T ^ 16 := by
      have h1 : V ^ 4 ≤ T ^ 16 := by
        calc V ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ hV0.le
              ((le_self_pow₀ hV1 two_ne_zero).trans h.sq_le) 4
          _ ≤ T ^ 16 := pow_le_pow_right₀ hT1 (by norm_num)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    rw [inv_inv]
    calc _ ≤ 6 * (6 * (200 ^ 4 * T ^ 16) + K) * K ^ 3 +
          6 * (6 * (200 ^ 4 * T ^ 16) + K) * K ^ 3 := by gcongr
      _ = 12 * (6 * 200 ^ 4 + 10 ^ 8) * (10 ^ 8) ^ 3 * T ^ 64 := by rw [hK]; ring
      _ ≤ 10 ^ 36 * T ^ 64 := mul_le_mul (by norm_num) (pow_le_pow_right₀ hT1 (by norm_num))
          (by positivity) (by norm_num)

end ObsCap

/-! ### The expansion over one step -/

section Expand

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem pc_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

omit [NeZero l] in
/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem pc_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := pc_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem pc_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- Second-order expansion of one entry of `F` over a step `p → p'` inside a convex open set on
which the entry is `C³` with second and third derivatives at most `K`. -/
private theorem pc_expand {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {W : Set ((Site l → ℝ) × ℝ)} {p p' : (Site l → ℝ) × ℝ} {γ K K' : ℝ} (hγ : 0 ≤ γ)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hpW : p ∈ W) (hp'W : p' ∈ W) (hs : p.2 ≤ p'.2)
    (hs1 : p'.2 - p.2 ≤ 1) (a b : Site l) (hFd : ContDiffOn ℝ 3 (fun q => F q a b) W)
    (hFb : ∀ r ∈ W, ‖iteratedFDeriv ℝ 2 (fun q => F q a b) r‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (fun q => F q a b) r‖ ≤ K)
    (hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ K') :
    ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * (comparisonStep_quad F p a b).trace)‖ ≤
      K' * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  have hv := pc_var γ hs hγ
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := p') (γ := γ)
    (K := K) (v := remVar γ p.2 - remVar γ p'.2) hWo hWc hFd hpW hp'W hFb hγ
    (sub_nonneg.mpr hs) hs1 hv
  set dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ) with hdZ
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) =
      ∑ y, dZ y * comparisonStep_lin F p y a b := by
    conv_lhs => rw [← Finset.univ_sum_single (p'.1 - p.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y ((p'.1 - p.1) y) = (p'.1 y - p.1 y) • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => p'.1 - p.1) =
      dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) := by
    rw [iteratedFDeriv_two_apply, pc_bilin]
    simp only [dotProduct, mulVec, Finset.mul_sum, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dZ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  have e6 : (comparisonStep_quad F p a b).trace = ∑ y, iteratedFDeriv ℝ 2
      (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have hR : 0 ≤ ‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg (sub_nonneg.mpr hs) (3 / 2 : ℝ)
    positivity
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have key : F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
      fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
      ((1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ)) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
          (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) =
      F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
        (1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) -
          ((remVar γ p.2 - remVar γ p'.2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
            (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) := by
    push_cast
    ring
  rw [key]
  exact ht.trans (mul_le_mul_of_nonneg_right hK hR)

end Expand

section Step

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- Restriction of the primitive caps to a smaller open set. -/
private theorem pc_prim_mono {W : Set ((Site l → ℝ) × ℝ)} (h : BaseExpand_Prim H0 E γ ν U V T)
    (hW : IsOpen W) (hWU : W ⊆ U) : BaseExpand_Prim H0 E γ ν W V T := by
  have sub : ∀ {f : (Site l → ℝ) × ℝ → ℂ} {K : ℝ}, branchStep_cap U f K → branchStep_cap W f K :=
    fun hf => ⟨hf.1, hf.2.1.mono hWU, fun q hq j hj => hf.2.2 q (hWU hq) j hj⟩
  have subr : ∀ {f : (Site l → ℝ) × ℝ → ℝ} {K : ℝ}, branchStep_cap U f K → branchStep_cap W f K :=
    fun hf => ⟨hf.1, hf.2.1.mono hWU, fun q hq j hj => hf.2.2 q (hWU hq) j hj⟩
  exact ⟨hW, h.one_le, h.one_le_T, h.sq_le, fun q hq => h.root q (hWU hq),
    fun q hq => h.field q (hWU hq), fun q hq => h.beta_lo q (hWU hq), subr h.cap_beta,
    fun x => sub (h.cap_nu x), fun a b => sub (h.cap_G a b)⟩

/-- The number of sites is `l²`. -/
private theorem pc_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The widened resolvent of the base data in the units of `Y`: `G_v = Y⁻¹G'_{v/Y²}`, `G'` the
resolvent of the data before rescaling. -/
theorem passDiagCaps_wideG_scale (H0 : Matrix (Site l) (Site l) ℂ) (E γ N : ℝ) {Y : ℝ} (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) (v : ℝ)
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) w) :
    wideG (baseData H0 E γ Y q w) v =
      ((Y⁻¹ : ℝ) : ℂ) • wideG (branchData' H0 N E γ (fun _ => w) q) (v / Y ^ 2) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  set P := fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w with hP
  have hPu : IsUnit P.det := hr.1
  have e1 : (baseData H0 E γ Y q w).G⁻¹ = (Y : ℂ) • P := by
    refine inv_eq_right_inv ?_
    have : (baseData H0 E γ Y q w).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := by
      ext a b
      simp [baseData, hP]
    rw [this, Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hPu]
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hYc, one_smul]
  have e2 : (branchData' H0 N E γ (fun _ => w) q).G⁻¹ = P := nonsing_inv_nonsing_inv _ hPu
  set Q := P - (Complex.I * ((v / Y ^ 2 : ℝ) : ℂ)) • diagonal fun x => (((w x).im : ℝ) : ℂ) with hQ
  have e3 : wideG (branchData' H0 N E γ (fun _ => w) q) (v / Y ^ 2) = Q⁻¹ := by
    unfold wideG
    rw [e2]
    rfl
  have e4 : (baseData H0 E γ Y q w).G⁻¹ -
      (Complex.I * v) • diagonal (fun x => (((baseData H0 E γ Y q w).y x : ℝ) : ℂ)) =
      (Y : ℂ) • Q := by
    rw [e1, hQ, smul_sub, smul_smul]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      have : (baseData H0 E γ Y q w).y a = (w a).im / Y := by
        change (w a / (Y : ℂ)).im = _
        rw [Complex.div_ofReal_im]
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, this]
      push_cast
      field_simp
    · simp [diagonal_apply_ne _ hab]
  rw [e3]
  unfold wideG
  rw [e4]
  by_cases hu : IsUnit Q.det
  · refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hu,
      Complex.ofReal_inv, mul_inv_cancel₀ hYc, one_smul]
  · have hu' : ¬ IsUnit ((Y : ℂ) • Q).det := by
      rw [det_smul, isUnit_iff_ne_zero, not_not] at *
      rw [hu, mul_zero]
    rw [nonsing_inv_apply_not_isUnit _ hu, nonsing_inv_apply_not_isUnit _ hu', smul_zero]

/-- The observable does not see the units of `Y`: its value at the base data and the parameter
`v` is its value at the data before rescaling and the parameter `v/Y²`. -/
theorem passDiagCaps_obs_scale (hH : RealSym H0) (hγ : 0 < γ) (N : ℝ) {Y : ℝ} (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) {v : ℝ} (hv : 0 ≤ v)
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) w) :
    passDiagCaps_obs v (baseData H0 E γ Y q w) =
      passDiagCaps_obs (v / Y ^ 2) (branchData' H0 N E γ (fun _ => w) q) := by
  have hβ : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  have hYi : 0 < Y⁻¹ := inv_pos.mpr hY
  have hpos : ∀ u : ℝ, 0 ≤ u → ∀ x,
      0 < (wideG (branchData' H0 N E γ (fun _ => w) q) u x x).im := fun u hu =>
    (passDiagStep_ward (respHam' H0 q.1) E u (branchData' H0 N E γ (fun _ => w) q)
      (passDiagCaps_realSym hH q.1).1 (passDiagCaps_realSym hH q.1).2 hβ hr rfl hu).2.1
  have h0 := passDiagCaps_wideG_scale H0 E γ N hY q w 0 hr
  have hv0 := passDiagCaps_wideG_scale H0 E γ N hY q w v hr
  rw [zero_div] at h0
  unfold passDiagCaps_obs
  refine congrArg diagonal (funext fun x => ?_)
  have h1 := hpos _ (div_nonneg hv (sq_nonneg Y)) x
  have h2 := hpos 0 le_rfl x
  rw [h0, hv0]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul]
  rw [show ∀ A B : ℝ, Y⁻¹ * A + 0.01 * (Y⁻¹ * B) = Y⁻¹ * (A + 0.01 * B) from fun A B => by ring,
    Real.log_mul hYi.ne' (by positivity), Real.log_mul hYi.ne' h2.ne']
  push_cast
  ring

/-- The data along a branch at one point depend on the value of the branch there only. -/
private theorem pc_branch_const (H0 : Matrix (Site l) (Site l) ℂ) (N E γ : ℝ)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (q : (Site l → ℝ) × ℝ) :
    branchData' H0 N E γ (fun _ => ν q) q = branchData' H0 N E γ ν q := by
  simp only [branchData']

set_option maxHeartbeats 1000000 in
-- the caps and the powers of `V` share one context
/-- The form of `baseStep_expand` for the observable `passDiagCaps_obs v`, `0 ≤ v ≤ Y²V`: along the
continuation step of a base each entry moves by `Δs·gen + ΔZ·∂ + ½ΔZᵀHΔZ − (v/2)tr H` up to
`C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2})`. -/
theorem passDiagCaps_expand (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ v : ℝ)
      (p p' : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    RealSym H0 → 0 < γ → 0 < Y → 0 ≤ v → v / Y ^ 2 ≤ V →
    (l : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀ →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) → p.2 ≤ p'.2 →
    ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ →
    ∀ a b : Site l,
      let F := baseObsFn H0 E γ Y ρ (passDiagCaps_obs v) ν₀
      let H := comparisonStep_quad F p a b
      let dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)
      ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
          (∑ y, dZ y * comparisonStep_lin F p y a b) -
          ((1 / 2 : ℂ) * (dZ ⬝ᵥ (H *ᵥ dZ)) -
            (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * H.trace)‖ ≤
        C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  set C₁ : ℝ := 3 * 10 ^ 36 * (Cd + 16) ^ 64 + 1000 * C₀ with hC₁
  set A₁ : ℝ := 3 + (A + 2) * (64 : ℕ) + 18 with hA₁
  have hC₁c : 3 * 10 ^ 36 * (Cd + 16) ^ 64 ≤ C₁ := by linarith
  have hC₁a : 1000 * C₀ ≤ C₁ := by
    have : 0 ≤ 3 * 10 ^ 36 * (Cd + 16) ^ 64 := by positivity
    linarith
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hAM : 0 ≤ (A + 2) * (64 : ℕ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine ⟨C₁, A₁, hC₁1, by linarith, ?_⟩
  intro l _ H0 E γ Y V ρ v p p' ν₀ hH hγ hY hv hvV hlV hβV hroot hinv hcap hρ hρle
    hs hball a b F H dZ
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ (by exact_mod_cast hl1)).trans hlV
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := pc_card (l := l) ▸ hlV
  have hN0 : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
  -- radii
  have hr1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 / 1000 := by
    have h1 : 1 / (1000 * C₀) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 1000 := mul_one _
  have hρ1 : ρ ≤ 1 / 1000 := hρle.trans hr1
  have hρV : ρ ≤ V⁻¹ := by
    refine hρle.trans ?_
    have h1 : 1 / (1000 * C₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ := one_mul _
  -- the continuation branch
  obtain ⟨hbranch, hpU, hνp, hstepU, hinvU, hderU⟩ :=
    hbr l H0 E γ V ρ p ν₀ hH hγ hlV hβV hroot hinv hcap hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
    1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 1000 * (1 / 1000) :=
      mul_le_mul hr1 hρ1 hρ.le (by norm_num)
    linarith [norm_nonneg (q.1 - p.1)]
  obtain ⟨hP, hβ2⟩ := be_prim hH hγ hlV hβV hroot hcap hρV hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  set T : ℝ := (Cd + 16) * V ^ (A + 2) with hT
  -- the step ball
  set r : ℝ := 1 / C₁ * V ^ (-A₁) * ρ with hr
  have hr0 : 0 < r := by positivity
  have hrU : r ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hρ.le
    · exact one_div_le_one_div_of_le (by positivity) hC₁a
    · exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hr1' : r ≤ 1 := by
    have h1 : 1 / C₁ ≤ 1 := by rw [div_le_one (by positivity)]; exact hC₁1
    have h2 : V ^ (-A₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith)
    have h3 : 1 / C₁ * V ^ (-A₁) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc r ≤ 1 * (1 / 1000) := mul_le_mul h3 hρ1 hρ.le zero_le_one
      _ ≤ 1 := by norm_num
  obtain ⟨hWo, hWc, hWn⟩ := be_W p r
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  have hWU : W ⊆ U := fun q hq => lt_of_lt_of_le hq hrU
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hp'W : p' ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    exact hball
  have hs1 : p'.2 - p.2 ≤ 1 := by
    have := norm_nonneg (p'.1 - p.1)
    have h : ‖p'.1 - p.1‖ + (p'.2 - p.2) < r := hball
    linarith
  have hPW : BaseExpand_Prim H0 E γ ν W V T := pc_prim_mono hP hWo hWU
  have hb1 : ∀ q ∈ W, ‖q.1 - p.1‖ ≤ 1 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < r := hq
    linarith [abs_nonneg (q.2 - p.2)]
  have hcF : branchStep_cap W (fun q => F q a b) (10 ^ 36 * T ^ 64) := by
    refine pc_cap_congr hWo (passDiagCaps_cap_obs hPW hH hN (N := 1 / γ)
      (div_nonneg hv (sq_nonneg Y)) hvV hb1 a b) fun q hq => ?_
    have h1 := passDiagCaps_obs_scale hH hγ (1 / γ) hY q (ν q) hv (hPW.root q hq)
    change _ = passDiagCaps_obs v (baseData H0 E γ Y q (ν q)) a b
    rw [h1]
    exact (congrArg (fun d => passDiagCaps_obs (v / Y ^ 2) d a b)
      (pc_branch_const H0 (1 / γ) E γ ν q)).symm
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (10 ^ 36 * T ^ 64) ≤
      C₁ * V ^ A₁ := by
    have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
    have h1 : 2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ 3 * V ^ 3 := by
      have : (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ V * V ^ 2 :=
        mul_le_mul hN hβ2 hβ0 hV0.le
      have h3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      have h4 : V * V ^ 2 = V ^ 3 := by ring
      linarith
    have hTM : T ^ 64 = (Cd + 16) ^ 64 * V ^ ((A + 2) * (64 : ℕ)) := by
      rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
    have hVe : V ^ 3 * V ^ ((A + 2) * (64 : ℕ)) = V ^ (3 + (A + 2) * (64 : ℕ)) := by
      rw [show V ^ 3 = V ^ (3 : ℝ) from (Real.rpow_natCast V 3).symm, ← Real.rpow_add hV0]
    have hVA : V ^ (3 + (A + 2) * (64 : ℕ)) ≤ V ^ A₁ :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have hK0 : 0 ≤ 10 ^ 36 * T ^ 64 := by positivity
    calc (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (10 ^ 36 * T ^ 64) ≤
        (3 * V ^ 3) * (10 ^ 36 * T ^ 64) := mul_le_mul_of_nonneg_right h1 hK0
      _ = (3 * 10 ^ 36 * (Cd + 16) ^ 64) * (V ^ 3 * V ^ ((A + 2) * (64 : ℕ))) := by
          rw [hTM]
          ring
      _ = (3 * 10 ^ 36 * (Cd + 16) ^ 64) * V ^ (3 + (A + 2) * (64 : ℕ)) := by rw [hVe]
      _ ≤ C₁ * V ^ A₁ := mul_le_mul hC₁c hVA (by positivity) (by linarith)
  exact pc_expand (F := baseObsFn H0 E γ Y ρ (passDiagCaps_obs v) ν₀) hγ.le hWo hWc hpW hp'W hs hs1
    a b hcF.2.1
    (fun r hr => ⟨hcF.2.2 r hr 2 (by norm_num), hcF.2.2 r hr 3 (by norm_num)⟩) hK

end Step

/-! ### Smoothness, drift and noise of the observable -/

section Gen

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The entries of the widened resolvent along a branch are `C³`. -/
theorem passDiagCaps_wide_contDiffOn (hH : RealSym H0) (hγ : 0 < γ) (hν : IsBranch' H0 E γ ν U)
    {N v' : ℝ} (hv' : 0 ≤ v') (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => wideG (branchData' H0 N E γ ν q) v' a b) U := by
  set M : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) -
      (Complex.I * v') • diagonal fun x => (((ν q x).im : ℝ) : ℂ) with hM
  have hβ : ∀ q : (Site l → ℝ) × ℝ, 0 < remVar γ q.2 := fun q => mul_pos hγ (Real.exp_pos _)
  have hwM : ∀ q ∈ U, wideG (branchData' H0 N E γ ν q) v' = (M q)⁻¹ := fun q hq => by
    unfold wideG
    change ((fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q))⁻¹⁻¹ - _)⁻¹ = _
    rw [nonsing_inv_nonsing_inv _ (hν.2.2 q hq).1]
    rfl
  have hdet : ∀ q ∈ U, (M q).det ≠ 0 := by
    intro q hq
    have hu : (wideG (branchData' H0 N E γ ν q) v').det ≠ 0 := by
      obtain ⟨-, hp, -⟩ := passDiagStep_ward (respHam' H0 q.1) E v' (branchData' H0 N E γ ν q)
        (passDiagCaps_realSym hH q.1).1 (passDiagCaps_realSym hH q.1).2 (hβ q) (hν.2.2 q hq) rfl hv'
      intro h0
      have h1 : wideG (branchData' H0 N E γ ν q) v' = 0 := by
        rw [hwM q hq] at h0 ⊢
        refine nonsing_inv_apply_not_isUnit _ fun hc => ?_
        exact (isUnit_iff_ne_zero.1 (isUnit_nonsing_inv_det _ hc)) h0
      have h2 := hp a
      rw [h1] at h2
      simp at h2
    intro h0
    refine hu ?_
    rw [hwM q hq, nonsing_inv_apply_not_isUnit _ (by rw [h0]; simp)]
    have : Nonempty (Site l) := ⟨a⟩
    exact det_zero
  have hνc : ∀ x, ContDiffOn ℝ 3 (fun q => ν q x) U := contDiffOn_pi.1 hν.2.1
  have hβc : ContDiff ℝ 3 (fun q : (Site l → ℝ) × ℝ => ((remVar γ q.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))
  have hZc : ∀ x, ContDiff ℝ 3 (fun q : (Site l → ℝ) × ℝ => ((q.1 x : ℝ) : ℂ)) := fun x =>
    Complex.ofRealCLM.contDiff.comp (((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Site l => ℝ) x).comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ)).contDiff)
  have hMc : ∀ a b, ContDiffOn ℝ 3 (fun q => M q a b) U := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have h1 : ContDiffOn ℝ 3 (fun q : (Site l → ℝ) × ℝ => H0 a a + ((q.1 a : ℝ) : ℂ) - E -
          ((remVar γ q.2 : ℝ) : ℂ) * ν q a - Complex.I * v' * (((ν q a).im : ℝ) : ℂ)) U :=
        ((((contDiffOn_const.add (hZc a).contDiffOn).sub contDiffOn_const).sub
          (hβc.contDiffOn.mul (hνc a))).sub (contDiffOn_const.mul
            (Complex.ofRealCLM.contDiff.comp_contDiffOn
              (Complex.imCLM.contDiff.comp_contDiffOn (hνc a)))))
      refine h1.congr fun q _ => ?_
      simp only [hM, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, diagonal_apply_eq, one_apply_eq, smul_eq_mul]
      ring
    · refine (contDiffOn_const (c := H0 a b)).congr fun q _ => ?_
      simp [hM, fieldPencil, respHam', diagonal_apply_ne _ hab, one_apply_ne hab]
  exact (pc_inv_contDiffOn hMc hdet a b).congr fun q hq => by rw [hwM q hq]

/-- The generator and the noise of a difference of two `C²` functions. -/
private theorem pc_gen_sub {F G X : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p)
    (hX : X =ᶠ[nhds p] fun q => F q - G q) :
    gen γ X p = gen γ F p - gen γ G p ∧
      ∀ j, noiseCoef γ X p j = noiseCoef γ F p j - noiseCoef γ G p j := by
  have hZ : ∀ {f : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 f p →
      ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 := fun hf =>
    ContDiffAt.comp (x := p.1) (f := fun Z : Site l → ℝ => (Z, p.2)) hf
      (contDiffAt_id.prodMk contDiffAt_const)
  have hs : ∀ {f : (Site l → ℝ) × ℝ → ℂ}, ContDiffAt ℝ 2 f p →
      DifferentiableAt ℝ (fun s => f (p.1, s)) p.2 := fun hf =>
    (ContDiffAt.comp (x := p.2) (f := fun s : ℝ => (p.1, s)) hf
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have eZ : (fun Z => X (Z, p.2)) =ᶠ[nhds p.1] fun Z => F (Z, p.2) - G (Z, p.2) := by
    have hc : Filter.Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (nhds p.1) (nhds p) :=
      (Continuous.prodMk_left p.2).tendsto p.1
    exact hc.eventually hX
  have es : (fun s => X (p.1, s)) =ᶠ[nhds p.2] fun s => F (p.1, s) - G (p.1, s) := by
    have hc : Filter.Tendsto (fun s : ℝ => (p.1, s)) (nhds p.2) (nhds p) :=
      (Continuous.prodMk_right p.1).tendsto p.2
    exact hc.eventually hX
  refine ⟨?_, fun j => ?_⟩
  · unfold gen
    rw [es.deriv_eq, deriv_fun_sub (hs hF) (hs hG)]
    have h2 : ∀ j : Site l, iteratedFDeriv ℝ 2 (fun Z => X (Z, p.2)) p.1
        (fun _ => Pi.single j 1) =
        iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 (fun _ => Pi.single j 1) -
          iteratedFDeriv ℝ 2 (fun Z => G (Z, p.2)) p.1 (fun _ => Pi.single j 1) := by
      intro j
      rw [(eZ.iteratedFDeriv ℝ 2).eq_of_nhds,
        show (fun Z => F (Z, p.2) - G (Z, p.2)) = (fun Z => F (Z, p.2)) - fun Z => G (Z, p.2)
          from rfl, iteratedFDeriv_sub_apply (hZ hF) (hZ hG)]
      rfl
    simp only [h2, Finset.sum_sub_distrib]
    ring
  · unfold noiseCoef
    rw [eZ.fderiv_eq, fderiv_fun_sub ((hZ hF).differentiableAt (by norm_num))
      ((hZ hG).differentiableAt (by norm_num))]
    simp only [FunLike.coe_sub, Pi.sub_apply]
    ring

/-- The base data and the data before rescaling at `𝔪 = 1/(γY)` have the same `C`, masses and
analytic matrix, and the widths `λ` agree at the parameters `v` and `v/Y²`. -/
theorem passDiagCaps_base_eq (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) {Y : ℝ} (hY : 0 < Y)
    (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ) :
    (baseData H0 E γ Y q w).C = (branchData' H0 (1 / (γ * Y)) E γ (fun _ => w) q).C ∧
    (baseData H0 E γ Y q w).mass = (branchData' H0 (1 / (γ * Y)) E γ (fun _ => w) q).mass ∧
    analyticQ (baseData H0 E γ Y q w).G (baseData H0 E γ Y q w).β =
      analyticQ (branchData' H0 (1 / (γ * Y)) E γ (fun _ => w) q).G
        (branchData' H0 (1 / (γ * Y)) E γ (fun _ => w) q).β ∧
    ∀ v, wideLam (baseData H0 E γ Y q w) v =
      wideLam (branchData' H0 (1 / (γ * Y)) E γ (fun _ => w) q) (v / Y ^ 2) := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hy : ∀ a, (baseData H0 E γ Y q w).y a = (w a).im / Y := fun a => by
    change (w a / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have hs : ∀ a, Real.sqrt ((w a).im / Y) = Real.sqrt (w a).im / Real.sqrt Y := fun a =>
    Real.sqrt_div' _ hY.le
  have hsY : (Real.sqrt Y : ℂ) * (Real.sqrt Y : ℂ) = Y := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hY.le]
  have hsY0 : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, ?_, fun v => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, hs]
    change ((Y ^ 2 * remVar γ q.2 : ℝ) : ℂ) * _ * (((Y⁻¹ : ℝ) : ℂ) *
      (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b) * _ = ((remVar γ q.2 : ℝ) : ℂ) *
        (Real.sqrt (w a).im : ℂ) * (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b *
          (Real.sqrt (w b).im : ℂ)
    push_cast
    field_simp
    rw [show (Real.sqrt Y : ℂ) ^ 2 = Y by rw [sq, hsY]]
    ring
  · funext a
    simp only [RespData.mass, RespData.h, hy]
    change Y ^ 2 * remVar γ q.2 / (1 / (γ * Y)) * _ = remVar γ q.2 / (1 / (γ * Y)) * _
    change _ = remVar γ q.2 / (1 / (γ * Y)) * (w a).im ^ 2
    field_simp
  · ext a b
    simp only [analyticQ, of_apply]
    change ((Y ^ 2 * remVar γ q.2 : ℝ) : ℂ) * (((Y⁻¹ : ℝ) : ℂ) *
      (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b) ^ 2 = ((remVar γ q.2 : ℝ) : ℂ) *
        (fieldPencil (respHam' H0 q.1) E (remVar γ q.2) w)⁻¹ a b ^ 2
    push_cast
    field_simp
  · change 1 + v / (Y ^ 2 * remVar γ q.2) = 1 + v / Y ^ 2 / remVar γ q.2
    rw [div_div]

/-- The form of `passDiagStep_bounds` for the observable `passDiagCaps_obs v` along the base data:
the drift and the bracket of `log(p_{λ,x} + .01)`, `λ = 1 + v/β` ((9.6)–(9.8), §14.2). -/
theorem passDiagCaps_obs_bounds (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ Y M v Pv P : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ), RealSym H0 → 0 < γ → 0 < Y → 1 < M → IsBranch' H0 E γ ν U →
      p ∈ U → 0 ≤ v → InvBound (baseBranch H0 E γ Y ν p) C₀ →
      PolySize (baseBranch H0 E γ Y ν p) M a →
      (baseBranch H0 E γ Y ν p).J 0 ≤ (baseBranch H0 E γ Y ν p).m → 1 ≤ P →
      (∀ w : ℝ, 1 ≤ w → ∀ z, (passiveN (baseBranch H0 E γ Y ν p).C w z z).re /
        ((baseBranch H0 E γ Y ν p).m * (baseBranch H0 E γ Y ν p).mass z) ≤ P) →
      (∀ z, (passiveN (baseBranch H0 E γ Y ν p).C (wideLam (baseBranch H0 E γ Y ν p) v) z z).re /
        ((baseBranch H0 E γ Y ν p).m * (baseBranch H0 E γ Y ν p).mass z) ≤ Pv) →
      ∀ x : Site l,
        let d := baseBranch H0 E γ Y ν p
        let lam := wideLam d v
        let ε := d.J 0 / d.m
        let X := fun q => passDiagCaps_obs v (baseBranch H0 E γ Y ν q) x x
        (gen γ X p).re ≤ (lam - 1) / lam * Real.sqrt (Pv / lam) +
            Cst * ((1 + Real.log M) * Real.sqrt ε + Real.sqrt (ε * Pv) + ε +
              P ^ 3 * ε ^ (1 / 15 : ℝ)) ∧
          ∑ j, ‖noiseCoef γ X p j‖ ^ 2 ≤ Cst * (P ^ 3 * ε ^ (1 / 15 : ℝ) + ε) ∧
          X p = ((Real.log ((passiveN d.C lam x x).re / (d.m * d.mass x) + 0.01) : ℝ) : ℂ) := by
  obtain ⟨Cst, hCst, hB⟩ := passDiagStep_bounds C₀ a hC₀ ha
  refine ⟨Cst, hCst, ?_⟩
  intro l _ H0 E γ Y M v Pv P ν U p hH hγ hY hM hν hp hv hinv hPS hJ hP1 hP hPv x d lam ε X
  set m : ℝ := 1 / (γ * Y) with hmdef
  have hm : 0 < m := by positivity
  set d' := branchData' H0 m E γ ν p with hd'
  obtain ⟨eC, emass, eQ, elam⟩ := passDiagCaps_base_eq H0 E γ hY p (ν p)
  have eC' : d.C = d'.C := eC
  have emass' : d.mass = d'.mass := emass
  have eQ' : analyticQ d.G d.β = analyticQ d'.G d'.β := eQ
  have elam' : ∀ v, wideLam d v = wideLam d' (v / Y ^ 2) := elam
  have edm : d.m = m := rfl
  have edm' : d'.m = m := rfl
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hroot := hν.2.2 p hp
  have hy' : ∀ z, 0 < d'.y z := fun z => hroot.2.2 z
  have hy : ∀ z, 0 < d.y z := fun z => by
    change 0 < (ν p z / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 z) hY
  have hh' : 0 < d'.h := div_pos hβ hm
  have hh : 0 < d.h := div_pos (mul_pos (pow_pos hY 2) hβ) hm
  have eJ : d.J 0 = d'.J 0 := by
    simp only [RespData.J, RespData.D, eC', emass', edm, edm', mul_zero, pow_zero, mul_one]
  have hinv' : InvBound d' C₀ := by
    rw [invBound_iff_opNormLe d' C₀ hh' hy', ← eQ', ← invBound_iff_opNormLe d C₀ hh hy]
    exact hinv
  have hPS' : PolySize d' M a := by
    have h := hPS
    refine ⟨h.1, fun z => ?_, h.2.2.1, h.2.2.2⟩
    rw [← emass']
    exact h.2.1 z
  have hv' : 0 ≤ v / Y ^ 2 := div_nonneg hv (sq_nonneg Y)
  have hS := (passDiagCaps_realSym hH p.1)
  obtain ⟨-, hpas⟩ := passDiagStep_passive (respHam' H0 p.1) E (v / Y ^ 2) d' hS.1 hβ hm hroot rfl
    hv'
  have hb := hB l H0 E γ m M (v / Y ^ 2) Pv P ν U p hH hγ hm hM hν hp hv' hinv' hPS'
    (by rw [← hd', ← eJ]; exact hJ) hP1
    (fun w hw z => by
      have h := hP w hw z
      rw [show (baseBranch H0 E γ Y ν p).C = d'.C from eC',
        show (baseBranch H0 E γ Y ν p).mass = d'.mass from emass'] at h
      exact h)
    (fun z => by
      have h := hPv z
      rw [show (baseBranch H0 E γ Y ν p).C = d'.C from eC',
        show (baseBranch H0 E γ Y ν p).mass = d'.mass from emass',
        show wideLam (baseBranch H0 E γ Y ν p) v = wideLam d' (v / Y ^ 2) from elam' v] at h
      rw [← hpas z]
      exact h) x
  simp only at hb
  obtain ⟨hb1, hb2, hb3⟩ := hb
  -- positivity and smoothness along the branch
  have hpos : ∀ u : ℝ, 0 ≤ u → ∀ q ∈ U, 0 < (wideG (branchData' H0 m E γ ν q) u x x).im :=
    fun u hu q hq => (passDiagStep_ward (respHam' H0 q.1) E u (branchData' H0 m E γ ν q)
      (passDiagCaps_realSym hH q.1).1 (passDiagCaps_realSym hH q.1).2 (mul_pos hγ (Real.exp_pos _))
      (hν.2.2 q hq) rfl hu).2.1 x
  have hUn : U ∈ nhds p := hν.1.mem_nhds hp
  have hcW : ∀ u : ℝ, 0 ≤ u →
      ContDiffAt ℝ 2 (fun q => (wideG (branchData' H0 m E γ ν q) u x x).im) p := fun u hu =>
    Complex.imCLM.contDiff.contDiffAt.comp p
      (((passDiagCaps_wide_contDiffOn hH hγ hν (N := m) hu x x).contDiffAt hUn).of_le (by norm_num))
  have hcF : ContDiffAt ℝ 2 (fun q => ((Real.log ((wideG (branchData' H0 m E γ ν q)
      (v / Y ^ 2) x x).im + 0.01 * (wideG (branchData' H0 m E γ ν q) 0 x x).im) : ℝ) : ℂ)) p := by
    refine Complex.ofRealCLM.contDiff.contDiffAt.comp p (ContDiffAt.log
      ((hcW _ hv').add (contDiffAt_const.mul (hcW 0 le_rfl))) ?_)
    have h1 := hpos _ hv' p hp
    have h2 := hpos 0 le_rfl p hp
    positivity
  have hcY : ContDiffAt ℝ 2 (fun q => ((Real.log
      (wideG (branchData' H0 m E γ ν q) 0 x x).im : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (ContDiffAt.log (hcW 0 le_rfl) (hpos 0 le_rfl p hp).ne')
  have hXq : ∀ q ∈ U, X q = ((Real.log ((wideG (branchData' H0 m E γ ν q)
      (v / Y ^ 2) x x).im + 0.01 * (wideG (branchData' H0 m E γ ν q) 0 x x).im) : ℝ) : ℂ) -
      ((Real.log (wideG (branchData' H0 m E γ ν q) 0 x x).im : ℝ) : ℂ) := by
    intro q hq
    have h1 := passDiagCaps_obs_scale hH hγ m hY q (ν q) hv (hν.2.2 q hq)
    change passDiagCaps_obs v (baseData H0 E γ Y q (ν q)) x x = _
    rw [h1]
    simp only [passDiagCaps_obs, diagonal_apply_eq]
    push_cast
    rfl
  obtain ⟨hg, hn⟩ := pc_gen_sub (γ := γ) hcF hcY (Filter.eventually_of_mem hUn hXq)
  refine ⟨?_, ?_, ?_⟩
  · rw [hg, Complex.sub_re] at *
    have e1 : ε = d'.J 0 / m := congrArg (· / m) eJ
    have e2 : lam = wideLam d' (v / Y ^ 2) := elam' v
    rw [e1, e2, ← Complex.sub_re]
    exact hb1
  · simp only [hn]
    have e1 : ε = d'.J 0 / m := congrArg (· / m) eJ
    rw [e1]
    exact hb2
  · rw [hXq p hp, ← Complex.ofReal_sub, ← Real.log_div
      (by have h1 := hpos _ hv' p hp; have h2 := hpos 0 le_rfl p hp; positivity)
      (hpos 0 le_rfl p hp).ne', hb3]
    rw [show lam = wideLam d' (v / Y ^ 2) from elam' v, eC', emass', edm]

end Gen

end Anderson2D.Stage
