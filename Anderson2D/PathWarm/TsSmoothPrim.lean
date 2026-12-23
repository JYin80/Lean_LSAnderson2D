module

public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.PathWarm.TsEventMeas
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.StartTests
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.LatePrimitive
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.Evol.PassiveTools
public import Anderson2D.Evol.Smooth
public import Anderson2D.Evol.Inverse
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The primitive tests on the transition window

The primitive tests of §13.9 on `[s₀/2, s₀]` before the stop of the trials of
Proposition 15 [ts:clean].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Brackets as quadratic forms -/

/-- `v* v = ∑_p |v_p|²`. -/
private theorem tsSmoothPrim_star_dot_self {d : Type*} [Fintype d] (v : d → ℂ) :
    star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

/-- `c ∑_y ‖B_y w‖² ≤ t ‖w‖²` when `‖c ∑_y B_y* B_y‖ ≤ t` with `c, t ≥ 0`. -/
private theorem tsSmoothPrim_bracket {B : Site l → Matrix (Site l) (Site l) ℂ} {c t : ℝ}
    (ht : 0 ≤ t) (h : OpNormLe (((c : ℝ) : ℂ) • ∑ y, (B y)ᴴ * B y) t) (w : Site l → ℂ) :
    c * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  set M := ((c : ℝ) : ℂ) • ∑ y, (B y)ᴴ * B y with hM
  have hy : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, tsSmoothPrim_star_dot_self]
  have hq : star w ⬝ᵥ (M *ᵥ w) = ((c * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [hM, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum]
    simp only [hy, smul_eq_mul]
    push_cast
    ring
  have hcs : ‖star w ⬝ᵥ (M *ᵥ w)‖ ≤
      Real.sqrt (∑ p, ‖w p‖ ^ 2) * Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) := by
    simp only [dotProduct]
    refine (norm_sum_le _ _).trans ?_
    simp only [Pi.star_apply, norm_mul, norm_star]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hMw : Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) ≤ t * Real.sqrt (∑ p, ‖w p‖ ^ 2) := by
    calc _ ≤ Real.sqrt (t ^ 2 * ∑ p, ‖w p‖ ^ 2) := Real.sqrt_le_sqrt (h w)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hW := Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg ‖w p‖ :
    (0 : ℝ) ≤ ∑ p, ‖w p‖ ^ 2)
  rw [hq, Complex.norm_real, Real.norm_eq_abs] at hcs
  have h1 := le_abs_self (c * ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hMw (Real.sqrt_nonneg (∑ p, ‖w p‖ ^ 2))
  have h3 : Real.sqrt (∑ p, ‖w p‖ ^ 2) * (t * Real.sqrt (∑ p, ‖w p‖ ^ 2)) =
      t * ∑ p, ‖w p‖ ^ 2 := by
    rw [show Real.sqrt (∑ p, ‖w p‖ ^ 2) * (t * Real.sqrt (∑ p, ‖w p‖ ^ 2)) =
      t * Real.sqrt (∑ p, ‖w p‖ ^ 2) ^ 2 by ring, hW]
  linarith

/-- Both brackets of `cA_y` for a real `c` are `c²` times those of `A_y`. -/
private theorem tsSmoothPrim_noise_sq (c : ℝ) (A : Site l → Matrix (Site l) (Site l) ℂ) :
    ∑ y, (((c : ℝ) : ℂ) • A y)ᴴ * (((c : ℝ) : ℂ) • A y) =
        (((c ^ 2 : ℝ)) : ℂ) • ∑ y, (A y)ᴴ * A y ∧
      ∑ y, (((c : ℝ) : ℂ) • A y) * (((c : ℝ) : ℂ) • A y)ᴴ =
        (((c ^ 2 : ℝ)) : ℂ) • ∑ y, ((A y)ᴴ)ᴴ * (A y)ᴴ := by
  constructor
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    push_cast
    ring_nf
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, conjTranspose_conjTranspose]
    push_cast
    ring_nf

/-- If `N_y = cA_y` with `c` real and both brackets of `N` are at most `t`, then
`c² ∑_y ‖A_y w‖² ≤ t‖w‖²` and `c² ∑_y ‖A_y* w‖² ≤ t‖w‖²`. -/
private theorem tsSmoothPrim_noise_bracket {c t : ℝ} (A N : Site l → Matrix (Site l) (Site l) ℂ)
    (hN : ∀ y, N y = ((c : ℝ) : ℂ) • A y) (ht : 0 ≤ t)
    (h1 : OpNormLe (∑ y, (N y)ᴴ * N y) t) (h2 : OpNormLe (∑ y, N y * (N y)ᴴ) t)
    (w : Site l → ℂ) :
    c ^ 2 * ∑ y, ∑ p, ‖(A y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 ∧
      c ^ 2 * ∑ y, ∑ p, ‖((A y)ᴴ *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  simp only [hN] at h1 h2
  rw [(tsSmoothPrim_noise_sq c A).1] at h1
  rw [(tsSmoothPrim_noise_sq c A).2] at h2
  exact ⟨tsSmoothPrim_bracket ht h1 w, tsSmoothPrim_bracket (B := fun y => (A y)ᴴ) ht h2 w⟩

/-- For a diagonal matrix `A`, `‖A* w‖ = ‖A w‖`. -/
private theorem tsSmoothPrim_diag_adj {A : Matrix (Site l) (Site l) ℂ}
    (hA : ∀ a b, a ≠ b → A a b = 0)
    (w : Site l → ℂ) : ∑ p, ‖(Aᴴ *ᵥ w) p‖ ^ 2 = ∑ p, ‖(A *ᵥ w) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Aᴴ *ᵥ w) p = star (A p p) * w p := by
    simp only [mulVec, dotProduct, conjTranspose_apply]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA q p hq, star_zero, zero_mul])
      (by simp)]
  have h2 : (A *ᵥ w) p = A p p * w p := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA p q (Ne.symm hq), zero_mul])
      (by simp)]
  rw [h1, h2, norm_mul, norm_mul, norm_star]

/-- `‖diag(c) w‖² ≤ K² ‖w‖²` when `|c_p| ≤ K`. -/
private theorem tsSmoothPrim_diag_scale {c : Site l → ℝ} {K : ℝ} (hc : ∀ p, |c p| ≤ K)
    (w : Site l → ℂ) :
    ∑ p, ‖(diagonal (fun q => ((c q : ℝ) : ℂ)) *ᵥ w) p‖ ^ 2 ≤ K ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc p) 2) (sq_nonneg _)

/-! ### The grid clock -/

/-- The node `0` is at time `0`. -/
private theorem tsSmoothPrim_time_zero {n : ℕ} (g : GridNodes n) : gridTime g 0 = 0 := by
  simp [gridTime, g.time_zero]

/-- The steps of the grid sum to its final time. -/
private theorem tsSmoothPrim_time_sum {n : ℕ} (g : GridNodes n) :
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) = g.time (Fin.last n) := by
  rw [Finset.sum_range_sub (fun j => gridTime g j), tsSmoothPrim_time_zero, sub_zero]
  simp only [gridTime]
  congr 1
  ext
  simp

/-- A sum over the nodes before `min(t, n)` of terms at most `K Δs_j` is at most `K T` when the
final time is at most `T`. -/
private theorem tsSmoothPrim_cap_sum {n : ℕ} (g : GridNodes n) (f : ℕ → ℝ) (t : ℕ) {K T : ℝ}
    (hK : 0 ≤ K) (hT : g.time (Fin.last n) ≤ T)
    (hf : ∀ j, j < min t n → f j ≤ K * (gridTime g (j + 1) - gridTime g j)) :
    ∑ j ∈ Finset.range (min t n), f j ≤ K * T := by
  calc ∑ j ∈ Finset.range (min t n), f j ≤
        ∑ j ∈ Finset.range (min t n), K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ ≤ ∑ j ∈ Finset.range n, K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (min_le_right _ _)) fun j _ _ =>
          mul_nonneg hK (sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j)))
    _ = K * g.time (Fin.last n) := by rw [← Finset.mul_sum, tsSmoothPrim_time_sum]
    _ ≤ K * T := mul_le_mul_of_nonneg_left hT hK

/-! ### The test matrices are the tracked quantities -/

/-- The diagonal `ν/Im ν₀` of the continuation from `ν₀` is the scaled field `ν/Y` of the data
of §13, entry by entry. -/
private theorem tsSmoothPrim_eqF (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (a b : Site l) :
    (fun Z => (diagonal fun x => localRoot E γ ρ s ν₀ Z x / ((ν₀ x).im : ℂ)) a b) =
      (((Y / (ν₀ b).im : ℝ) : ℂ)) • fun Z =>
        comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀ (Z, s) a b := by
  funext Z
  simp only [Pi.smul_apply, smul_eq_mul, comparisonNode_fn, clData, localRoot]
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq]
    push_cast
    have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
    rw [div_mul_div_comm, mul_comm (Y : ℂ), mul_div_mul_right _ _ hY']
  · simp [diagonal_apply_ne _ hab]

/-- `Q = βG∘G` of the continuation from `ν₀` is `Q` of the data of §13. -/
private theorem tsSmoothPrim_eqQ (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (a b : Site l) :
    (fun Z => analyticQ (fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹
      (remVar γ s) a b) =
      fun Z => comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀ (Z, s) a b := by
  funext Z
  simp only [analyticQ, of_apply, comparisonNode_fn, clData, localRoot, Matrix.smul_apply,
    smul_eq_mul]
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY
  push_cast
  field_simp

/-- `β|G|^{∘2}` of the continuation from `ν₀` is `𝒫^♮` of the data of §13. -/
private theorem tsSmoothPrim_eqP (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (a b : Site l) :
    (fun Z => ((remVar γ s * ‖(fieldPencil (respHam Z) E (remVar γ s)
      (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) =
      fun Z => comparisonNode_fn E γ Y ρ pNat ν₀ (Z, s) a b := by
  funext Z
  simp only [pNat, of_apply, comparisonNode_fn, clData, localRoot, Matrix.smul_apply,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  field_simp

/-- The derivative of `ν/Im ν₀` of the continuation from `ν₀` is the derivative of the field
`ν/Y` of the data of §13 times `diag(Y/Im ν₀)`. -/
private theorem tsSmoothPrim_coefF (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (X : Site l → ℝ)
    (y : Site l) :
    (of fun a b => fderiv ℝ (fun Z => (diagonal fun x =>
      localRoot E γ ρ s ν₀ Z x / ((ν₀ x).im : ℂ)) a b) X (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ (fun d => diagonal d.ν) ν₀) (X, s) y *
        diagonal fun b => (((Y / (ν₀ b).im : ℝ)) : ℂ) := by
  ext a b
  rw [mul_diagonal]
  simp only [of_apply, comparisonStep_lin]
  rw [tsSmoothPrim_eqF E γ Y ρ s hY ν₀ a b]
  by_cases hc : (((Y / (ν₀ b).im : ℝ)) : ℂ) = 0
  · rw [hc, zero_smul, mul_zero]
    simp
  · let _ := invertibleOfNonzero hc
    rw [fderiv_const_smul_of_invertible, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm]

/-- The derivative of `Q` of the continuation from `ν₀` is the derivative of `Q` of the data
of §13. -/
private theorem tsSmoothPrim_coefQ (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (X : Site l → ℝ)
    (y : Site l) :
    (of fun a b => fderiv ℝ (fun Z => analyticQ (fieldPencil (respHam Z) E (remVar γ s)
      (localRoot E γ ρ s ν₀ Z))⁻¹ (remVar γ s) a b) X (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ (fun d => analyticQ d.G d.β) ν₀) (X, s) y := by
  ext a b
  simp only [of_apply, comparisonStep_lin]
  rw [tsSmoothPrim_eqQ E γ Y ρ s hY ν₀ a b]

/-- The derivative of `β|G|^{∘2}` of the continuation from `ν₀` is the derivative of `𝒫^♮` of
the data of §13. -/
private theorem tsSmoothPrim_coefP (E γ Y ρ s : ℝ) (hY : Y ≠ 0) (ν₀ : Site l → ℂ) (X : Site l → ℝ)
    (y : Site l) :
    (of fun a b => fderiv ℝ (fun Z => (of fun a b => ((remVar γ s * ‖(fieldPencil (respHam Z) E
      (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ)) a b) X (Pi.single y 1)) =
      comparisonStep_lin (comparisonNode_fn E γ Y ρ pNat ν₀) (X, s) y := by
  ext a b
  simp only [of_apply, comparisonStep_lin]
  rw [tsSmoothPrim_eqP E γ Y ρ s hY ν₀ a b]

/-! ### Measurability of the coefficient of `𝒫^♮` -/

/-- The entries of `𝒫^♮` of the data of §13 are Borel functions of the state and the field. -/
private theorem tsSmoothPrim_pNat_borel (E γ Y : ℝ) (a b : Site l) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => pNat (clData E γ Y q.1 q.2) a b := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG := (tsEvent_meas_inv hP.measurable).eval_matrix (i := a) (j := b)
  have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => remVar γ q.1.2 :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_snd.comp measurable_fst).neg)
  have hm : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((((Y ^ 2 * remVar γ q.1.2) * ‖((Y⁻¹ : ℝ) : ℂ) •
        (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ a b‖ ^ 2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((measurable_const.mul hβ).mul
        (((measurable_const (a := ((Y⁻¹ : ℝ) : ℂ))).smul hG).norm.pow_const 2))
  exact hm

/-- Along a branch the entries of `𝒫^♮` of the data of §13 are differentiable in the potential at
the state of the branch. -/
private theorem tsSmoothPrim_pNat_diff {E γ Y ρ e C₀ 𝔪 : ℝ} {ν₀ : Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y e C₀ 𝔪 (fun q => (contStep E γ ρ q ν₀).getD 0) U p) (a b : Site l) :
    DifferentiableAt ℝ (fun Z => comparisonNode_fn E γ Y ρ pNat ν₀ (Z, p.2) a b) p.1 := by
  obtain ⟨-, -, -, ⟨hUo, hcd, hroot⟩, hpU, -⟩ := hst
  have hν : DifferentiableAt ℝ (fun q => (contStep E γ ρ q ν₀).getD 0) (p.1, p.2) :=
    (hcd.contDiffAt (hUo.mem_nhds hpU)).differentiableAt (by norm_num)
  have hpair : DifferentiableAt ℝ (fun Z : Site l → ℝ => (Z, p.2)) p.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have h1 : ∀ x, DifferentiableAt ℝ (fun Z => (contStep E γ ρ (Z, p.2) ν₀).getD 0 x) p.1 :=
    fun x => differentiableAt_pi.1 (DifferentiableAt.comp
      (g := fun q : (Site l → ℝ) × ℝ => (contStep E γ ρ q ν₀).getD 0) p.1 hν hpair) x
  have hG := tsEventMeas_inv_diff (tsEventMeas_pencil_diff E (remVar γ p.2) h1)
    (isUnit_iff_ne_zero.mp (hroot p hpU).1) a b
  exact Complex.ofRealCLM.differentiableAt.comp p.1
    ((differentiableAt_const (Y ^ 2 * remVar γ p.2)).fun_mul
      (DifferentiableAt.norm_sq ℝ (hG.const_mul ((Y⁻¹ : ℝ) : ℂ))))

section Proc

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The stopped first-order coefficient of `𝒫^♮` at node `j` is measurable for the past at `j`
when the good set is and `𝒫^♮` is differentiable in the potential at every good node. -/
private theorem tsSmoothPrim_pNat_meas (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ)
    (y : Site l)
    (hS : MeasurableSet[gridPast j]
      {ω : GridSpace (Site l) n Ωs | tsStep_good E 𝔪 cg ρ m g ω j})
    (hd : ∀ ω : GridSpace (Site l) n Ωs, tsStep_good E 𝔪 cg ρ m g ω j → ∀ a b,
      DifferentiableAt ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ pNat
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
        (gridX g (1 / 𝔪) j ω)) :
    Measurable[gridPast j] (tsStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g pNat j y) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  set S := {ω : GridSpace (Site l) n Ωs | tsStep_good E 𝔪 cg ρ m g ω j} with hSdef
  have hZ : Measurable (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    tsEvent_gridX_measurable g _ le_rfl
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
  have hfm : ∀ a b, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable z →
      Measurable (fun ω => comparisonNode_fn E (1 / 𝔪) m.im ρ pNat
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω, gridTime g j) a b) := by
    intro a b z hz
    have h1 : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        comparisonNode_fn E (1 / 𝔪) m.im ρ pNat q.2 q.1 a b :=
      (tsSmoothPrim_pNat_borel E (1 / 𝔪) m.im a b).comp
        (measurable_fst.prodMk (contStep_measurable E (1 / 𝔪) ρ).2)
    exact h1.comp ((hz.prodMk measurable_const).prodMk hν)
  refine Measurable.of_eval_matrix _ fun a b => ?_
  have e : (fun ω => tsStep_linProc E 𝔪 cg ρ m g pNat j y ω a b) =
      S.indicator (fun ω => fderiv ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ pNat
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (Z, gridTime g j) a b)
        (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
    funext ω
    by_cases h : tsStep_good E 𝔪 cg ρ m g ω j
    · rw [Set.indicator_of_mem (show ω ∈ S from h)]
      simp only [tsStep_linProc, h, ↓reduceIte]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
      simp only [tsStep_linProc, h, ↓reduceIte]
      rfl
  rw [e]
  exact tsEvent_meas_fderiv hS _ (fun t => hfm a b _ (hZ.add measurable_const))
    fun ω hω => hd ω hω a b

end Proc

/-- §19.2 on the grid for `𝒫^♮`: its stopped first-order coefficient at a node of a trial run is
measurable for the past, and at a good node both brackets are `≤ C₃Δs b₂`, `b₂ = ε^{2/3} + ε`. -/
private theorem tsSmoothPrim_pNat_proc (c C CL aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hCL : 7 ≤ CL)
    (haρ : 19 ≤ aρ) :
    ∃ C₃ 𝔪₁ : ℝ, 0 < C₃ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ 𝔪' : ℝ, ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪' E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ j : ℕ, (∀ y : Site L,
        Measurable[gridPast j] (tsStep_linProc (Ωs := Ωs) E 𝔪' c ρ m g pNat j y)) ∧
      ∀ ω : GridSpace (Site L) n Ωs, tsStep_good E 𝔪' c ρ m g ω j →
        let ε := (tsDk E 𝔪' ρ m g ω j).J 0 / (tsDk E 𝔪' ρ m g ω j).m
        ∀ w : Site L → ℂ,
          g.stepVarN (1 / 𝔪') j *
              ∑ y : Site L, ∑ p : Site L,
                ‖(tsStep_linProc E 𝔪' c ρ m g pNat j y ω *ᵥ w) p‖ ^ 2 ≤
            C₃ * (gridTime g (j + 1) - gridTime g j) * (ε ^ (2 / 3 : ℝ) + ε) * ∑ p, ‖w p‖ ^ 2 ∧
          g.stepVarN (1 / 𝔪') j *
              ∑ y : Site L, ∑ p : Site L,
                ‖((tsStep_linProc E 𝔪' c ρ m g pNat j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
            C₃ * (gridTime g (j + 1) - gridTime g j) * (ε ^ (2 / 3 : ℝ) + ε) *
              ∑ p, ‖w p‖ ^ 2 := by
  have hmc : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hmc]
    linarith [min_le_left 1 c]
  obtain ⟨C₃, hC₃, hAn⟩ := cl_analytic (4 / min 1 c) (2 * CL + 10) hCa (by linarith)
  obtain ⟨𝔪a, -, hBr⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪b, hMs⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  refine ⟨C₃, max 𝔪a 𝔪b, hC₃, ?_⟩
  intro 𝔪 h𝔪 𝔪' L _ hev hl hlC E m hfr n Ωs _ g hT ρ j
  have hbranch := fun (ω : GridSpace (Site L) n Ωs) (hgood : tsStep_good E 𝔪' c ρ m g ω j) =>
    hBr 𝔪 ((le_max_left _ _).trans h𝔪) 𝔪' L hev hl hlC E m hfr
      (gridX g (1 / 𝔪') j ω, gridTime g j) ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0)
      (tsEvent_time_nonneg g j) ((tsEvent_time_le g j).trans hT) hgood.2
  refine ⟨fun y => ?_, ?_⟩
  · exact tsSmoothPrim_pNat_meas E 𝔪' c ρ m g j y
      (hMs 𝔪 ((le_max_right _ _).trans h𝔪) 𝔪' L hev hl hlC E m hfr n Ωs g hT j).1
      fun ω hgood a b => tsSmoothPrim_pNat_diff (hbranch ω hgood).1 a b
  · intro ω hgood ε w
    obtain ⟨hst, hνp, -⟩ := hbranch ω hgood
    have hγ : 0 < 1 / 𝔪' := hst.1
    have hY : 0 < m.im := hst.2.1
    obtain ⟨-, hN1, hN2⟩ := hAn L E (1 / 𝔪') m.im 𝔪
      (fun q => (contStep E (1 / 𝔪') ρ q ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0)).getD 0) _ _ hst
      (fun p' => pNat (branchCl E (1 / 𝔪') m.im
        (fun q => (contStep E (1 / 𝔪') ρ q ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0)).getD 0) p'))
      (Or.inr rfl)
    have e : branchCl E (1 / 𝔪') m.im
        (fun q => (contStep E (1 / 𝔪') ρ q ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0)).getD 0)
        (gridX g (1 / 𝔪') j ω, gridTime g j) = tsDk E 𝔪' ρ m g ω j :=
      congrArg (clData E (1 / 𝔪') m.im (gridX g (1 / 𝔪') j ω, gridTime g j)) hνp
    rw [e] at hN1 hN2
    have hε : 0 ≤ ε := tsEvent_eps_nonneg hγ.le hY.le _ _
    have hb : 0 ≤ ε ^ (2 / 3 : ℝ) + ε := add_nonneg (Real.rpow_nonneg hε _) hε
    have hβ : 0 < remVar (1 / 𝔪') (gridTime g j) := mul_pos hγ (Real.exp_pos _)
    have hP := tsSmoothPrim_noise_bracket (c := Real.sqrt (remVar (1 / 𝔪') (gridTime g j)))
      (fun y => tsStep_linProc E 𝔪' c ρ m g pNat j y ω)
      (fun y => noiseM (1 / 𝔪') (fun p' => pNat (branchCl E (1 / 𝔪') m.im
        (fun q => (contStep E (1 / 𝔪') ρ q ((rootPath E (1 / 𝔪') ρ m g ω j).getD 0)).getD 0) p'))
        (gridX g (1 / 𝔪') j ω, gridTime g j) y)
      (fun y => by
        ext a b
        simp only [noiseM, noiseCoef, tsStep_linProc, hgood, ↓reduceIte,
          comparisonStep_lin, of_apply, Matrix.smul_apply, smul_eq_mul]
        rfl)
      (mul_nonneg hC₃.le hb) hN1 hN2 w
    beta_reduce at hP
    rw [Real.sq_sqrt hβ.le] at hP
    obtain ⟨-, hvle, -⟩ := tsEvent_stepVar g hγ.le j
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
    have key : ∀ S : ℝ, 0 ≤ S → remVar (1 / 𝔪') (gridTime g j) * S ≤
        C₃ * (ε ^ (2 / 3 : ℝ) + ε) * ∑ p, ‖w p‖ ^ 2 →
        g.stepVarN (1 / 𝔪') j * S ≤ C₃ * (gridTime g (j + 1) - gridTime g j) *
          (ε ^ (2 / 3 : ℝ) + ε) * ∑ p, ‖w p‖ ^ 2 := by
      intro S hS h
      have h1 := mul_le_mul_of_nonneg_right hvle hS
      have h2 := mul_le_mul_of_nonneg_left h hΔs
      linarith
    exact ⟨key _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hP.1,
      key _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hP.2⟩

/-! ### The nodes before the stop -/

/-- The node conditions of a trial give `Im ν_a ≥ 7Y/8`. -/
private theorem tsSmoothPrim_im {E 𝔪 cg : ℝ} {m : ℂ} (hY : 0 < m.im) {p : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (h : tsMargin E 𝔪 cg m p ν) (a : Site l) : 7 / 8 * m.im ≤ (ν a).im := by
  have ha : ‖ν a / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 :=
    (le_ciSup (f := fun x => ‖ν x / (m.im : ℂ) - m / (m.im : ℂ)‖)
      (Finite.bddAbove_range _) a).trans h.2.1
  have him := (Complex.abs_im_le_norm _).trans ha
  have e : (ν a / (m.im : ℂ) - m / (m.im : ℂ)).im = (ν a).im / m.im - 1 := by
    rw [Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im, div_self hY.ne']
  rw [e] at him
  have h7 : 7 / 8 ≤ (ν a).im / m.im := by linarith [(abs_le.1 him).1]
  rwa [le_div_iff₀ hY] at h7

/-- `Y ≤ C(1 + log 𝔪)` from (19.2) [ts:root], since `h(E) ≤ 1 + log 𝔪`. -/
private theorem tsSmoothPrim_Y {𝔪 E : ℝ} {m : ℂ} {c C : ℝ} (hC : 0 < C) (h𝔪 : 1 ≤ 𝔪)
    (h : TsRoot 𝔪 E m c C) : m.im ≤ C * (1 + Real.log 𝔪) := by
  refine h.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hd : 1 / (|E| + 1 / 𝔪) ≤ 𝔪 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 𝔪 * (1 / 𝔪) = 1 := by field_simp
    nlinarith [mul_nonneg h𝔪0.le (abs_nonneg E)]
  have h2 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := Real.log_le_log (by positivity) hd
  unfold heightFn
  linarith [max_le (Real.log_nonneg h𝔪) h2]

/-! ### The test of one coefficient on the windows after a time -/

section Test

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The primitive test of §13.9 for one matrix function `F_i` of the potential: if before a
stopping index `τ` its derivative at node `i` is a coefficient `A_{i,y}` measurable for the past,
and at the nodes after time `s₁` both brackets of `A` are at most `KΔs_i`, then every window
`k₁ ≤ k₂ ≤ min(τ, n)` with `s_{k₁} ≥ s₁` has primitive below `r` outside probability
`2|Site l| exp(−r²/(8KT))`, `T` a bound of the final time. -/
private theorem tsSmoothPrim_test (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ K T r s₁ : ℝ} (hγ : 0 < γ) (hK : 0 < K) (hT0 : 0 < T) (hr : 0 ≤ r)
    (hT : g.time (Fin.last n) ≤ T) {τ : GridSpace (Site l) n Ωs → ℕ} (hτ : IsStopIdx 0 τ)
    (F : GridSpace (Site l) n Ωs → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (A : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (hA : ∀ j y, Measurable[gridPast j] (A j y))
    (hAF : ∀ ω j, j < τ ω → ∀ y, (of fun a b => fderiv ℝ (fun Z => F ω j Z a b) (gridX g γ j ω)
      (Pi.single y 1)) = A j y ω)
    (hcap : ∀ ω j, j < τ ω → s₁ ≤ gridTime g j → ∀ w : Site l → ℂ,
      g.stepVarN γ j * ∑ y, ∑ p, ‖(A j y ω *ᵥ w) p‖ ^ 2 ≤
          K * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) ∧
        g.stepVarN γ j * ∑ y, ∑ p, ‖((A j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
          K * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j)) :
    (gridMeasure P).real {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ k₂ ≤ min (τ ω) n ∧ s₁ ≤ gridTime g k₁ ∧
      r ≤ opNorm (gridPrimitive g γ (F ω) ω k₁ k₂)} ≤
      2 * Fintype.card (Site l) * Real.exp (-r ^ 2 / (8 * (K * T))) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  -- the coefficient on the nodes after `s₁`
  set B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun j y ω =>
    if s₁ ≤ gridTime g j then A j y ω else 0 with hB
  have hBm : ∀ j y, Measurable[gridPast j] (B j y) := by
    intro j y
    by_cases h : s₁ ≤ gridTime g j
    · simp only [hB, h, ↓reduceIte]
      exact hA j y
    · simp only [hB, h, ↓reduceIte]
      exact measurable_const
  have hKT : 0 < K * T := mul_pos hK hT0
  have hσ2 : Real.sqrt (K * T) ^ 2 = K * T := Real.sq_sqrt hKT.le
  have hsum : ∀ ω (w : Site l → ℂ) (D : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℂ),
      D 0 = 0 → (∀ j, j < τ ω → s₁ ≤ gridTime g j →
        g.stepVarN γ j * ∑ y, ∑ p, ‖(D (A j y ω) *ᵥ w) p‖ ^ 2 ≤
          K * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j)) →
      ∑ j ∈ Finset.range (min (τ ω) n), g.stepVarN γ j *
        ∑ y, ∑ p, ‖(D (B j y ω) *ᵥ w) p‖ ^ 2 ≤
          Real.sqrt (K * T) ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro ω w D hD h
    have hKw : 0 ≤ K * (∑ p, ‖w p‖ ^ 2) :=
      mul_nonneg hK.le (Finset.sum_nonneg fun p _ => sq_nonneg _)
    have hs := tsSmoothPrim_cap_sum g (fun j => g.stepVarN γ j *
      ∑ y, ∑ p, ‖(D (B j y ω) *ᵥ w) p‖ ^ 2) (τ ω) hKw hT fun j hj => by
        by_cases hc : s₁ ≤ gridTime g j
        · simp only [hB, hc, ↓reduceIte]
          exact h j (lt_of_lt_of_le hj (min_le_left _ _)) hc
        · simp only [hB, hc, ↓reduceIte, hD, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
          exact mul_nonneg hKw (sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j)))
    rw [hσ2]
    linarith
  have ht := latePrim_test P g hγ (Real.sqrt_pos.2 hKT) hr B hBm τ hτ
    (fun ω w => hsum ω w id rfl fun j hj hc => (hcap ω j hj hc w).1)
    (fun ω w => hsum ω w conjTranspose conjTranspose_zero fun j hj hc => (hcap ω j hj hc w).2)
  rw [hσ2] at ht
  refine (measureReal_mono ?_).trans ht
  rintro ω ⟨k₁, k₂, hk12, hk2, hs, hrS⟩
  refine ⟨k₁, k₂, hk12, hk2, hrS.trans_eq (congrArg opNorm ?_)⟩
  unfold gridPrimitive
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [hAF ω i (lt_of_lt_of_le hi2 (hk2.trans (min_le_left _ _))) y]
  simp only [hB, hs.trans (tsEvent_time_mono g hi1), ↓reduceIte]

end Test

/-! ### Thresholds -/

/-- `ε ≤ 𝔟^{−d₀/20}` gives `ε ≤ ε^{2/3} + ε ≤ 2𝔟^{−d₀/30}`. -/
private theorem tsSmoothPrim_b2 {ε 𝔟 : ℝ} (hε0 : 0 ≤ ε) (h𝔟 : 1 ≤ 𝔟)
    (hε : ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20))) :
    ε ≤ ε ^ (2 / 3 : ℝ) + ε ∧ ε ^ (2 / 3 : ℝ) + ε ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  refine ⟨le_add_of_nonneg_left (Real.rpow_nonneg hε0 _), ?_⟩
  have h1 : ε ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
    calc ε ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-((1e-10 : ℝ) / 20))) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hε0 hε (by norm_num)
      _ = 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
          rw [← Real.rpow_mul h𝔟0.le]
          norm_num
  have h2 : 𝔟 ^ (-((1e-10 : ℝ) / 20)) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num)
  linarith

/-- For `a > 0`, `C(1 + log x)² ≤ x^a` for all large `x`. -/
private theorem tsSmoothPrim_ev (a C : ℝ) (ha : 0 < a) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * (1 + Real.log x) ^ 2 ≤ x ^ a := by
  have h1 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    isLittleO_log_rpow_rpow_atTop 2 ha
  have h2 : Real.log =o[Filter.atTop] fun x => x ^ a := isLittleO_log_rpow_atTop ha
  have h3 : (fun _ : ℝ => (1 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    (Asymptotics.isLittleO_one_left_iff ℝ).2
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop ha))
  have h := (h3.add (h2.const_mul_left 2)).add h1
  have hc : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    ((h.bound hc).and (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hb, hx0⟩ := hx₀ x hx
  have e : (1 : ℝ) + 2 * Real.log x + Real.log x ^ (2 : ℝ) = (1 + Real.log x) ^ 2 := by
    rw [Real.rpow_two]
    ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 a)] at hb
  have hxa := Real.rpow_nonneg hx0 a
  have hC : C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hC1 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 := hC
    _ ≤ |C| * (1 / (|C| + 1) * x ^ a) := mul_le_mul_of_nonneg_left hb (abs_nonneg C)
    _ = (|C| * (1 / (|C| + 1))) * x ^ a := by ring
    _ ≤ 1 * x ^ a := mul_le_mul_of_nonneg_right hC1 hxa
    _ = x ^ a := one_mul _

/-- The union bound of the three tests at tolerance `r = 𝔟^{−d₀/100}` with
`σ² = C_t T φ`, `T = d₀ log 𝔟`, `φ = 2𝔟^{−d₀/30}`, `d₀ = 10⁻¹⁰`: `r²/(8σ²) = 𝔟^{d₀/75}/(16C_tT)`,
and `3 · 2c e^{−r²/(8σ²)} ≤ 𝔪^{−D_*}` once `c ≤ 𝔪^{2C_L}` and `𝔟^{d₀/75}` dominates. -/
private theorem tsSmoothPrim_final {𝔪 𝔟 Ct DS CL Ab c : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hlog𝔟 : 1 ≤ Real.log 𝔟) (hCt : 0 < Ct) (hK : 0 ≤ DS + 2 * CL) (hAb : 0 ≤ Ab)
    (hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hc : c ≤ 𝔪 ^ (2 * CL))
    (h3 : 16 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + Real.log 𝔟) ^ 2 ≤
      𝔟 ^ ((1e-10 : ℝ) / 75)) :
    3 * (2 * c * Real.exp (-(𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
      (8 * (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))))) ≤
      𝔪 ^ (-DS) := by
  rw [neg_div]
  set u := Real.log 𝔟 with hu
  set X := (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
    (8 * (Ct * ((1e-10 : ℝ) * u) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))) with hXdef
  have hu0 : 0 < u := by linarith
  have hX : X = 𝔟 ^ ((1e-10 : ℝ) / 75) / (16 * Ct * 1e-10 * u) := by
    have e1 : (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 = 𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      norm_num
    have e2 : 𝔟 ^ ((1e-10 : ℝ) / 75) * 𝔟 ^ (-((1e-10 : ℝ) / 30)) =
        𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have hp : 0 < 𝔟 ^ (-((1e-10 : ℝ) / 30)) := Real.rpow_pos_of_pos h𝔟 _
    rw [hXdef, e1, ← e2]
    field_simp
    ring
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hKA : 0 ≤ (DS + 2 * CL) * Ab := mul_nonneg hK hAb
  have hXlow : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have h1 : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤
        Real.log 6 + (DS + 2 * CL) * Ab * u := by
      have := mul_le_mul_of_nonneg_left hlogA hK
      linarith
    have h2 : u * (Real.log 6 + (DS + 2 * CL) * Ab * u) ≤
        (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2 := by
      have a1 : Real.log 6 * u ≤ Real.log 6 * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog6
      have a2 : (DS + 2 * CL) * Ab * u ^ 2 ≤ (DS + 2 * CL) * Ab * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hKA
      nlinarith
    have h4 : 0 ≤ 16 * Ct * 1e-10 := by positivity
    calc (Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) * (16 * Ct * 1e-10 * u) ≤
          (Real.log 6 + (DS + 2 * CL) * Ab * u) * (16 * Ct * 1e-10 * u) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 16 * Ct * 1e-10 * (u * (Real.log 6 + (DS + 2 * CL) * Ab * u)) := by ring
      _ ≤ 16 * Ct * 1e-10 * ((Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
      _ ≤ _ := h3
  have hE : Real.exp (-X) ≤ (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
    calc Real.exp (-X) ≤ Real.exp (-(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
        have e : -(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) =
            -Real.log 6 + Real.log 𝔪 * (-(DS + 2 * CL)) := by ring
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
          ← Real.rpow_def_of_pos h𝔪]
        ring
  have hpow : 𝔪 ^ (2 * CL) * 𝔪 ^ (-(DS + 2 * CL)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪]
    ring_nf
  have hexp := Real.exp_pos (-X)
  have hm1 : 0 ≤ 𝔪 ^ (2 * CL) := Real.rpow_nonneg h𝔪.le _
  calc 3 * (2 * c * Real.exp (-X)) ≤ 3 * (2 * 𝔪 ^ (2 * CL) * Real.exp (-X)) := by
        have := mul_le_mul_of_nonneg_right hc hexp.le
        linarith
    _ ≤ 3 * (2 * 𝔪 ^ (2 * CL) * ((1 / 6) * 𝔪 ^ (-(DS + 2 * CL)))) := by
        have := mul_le_mul_of_nonneg_left hE hm1
        linarith
    _ = 𝔪 ^ (-DS) := by
        rw [← hpow]
        ring

/-- Before the stop `ε = J₀Y/𝔪 ≤ 𝔟^{−d/20}`: `J₀ ≤ 𝔟^{.0032}e^{7s}`, `s ≤ d log 𝔟`,
`Y ≤ C(1 + A_b log 𝔟)` and `𝔟 ≤ 2𝔪`, once `2C(1 + A_b log 𝔟) ≤ 𝔟^{.9}`. -/
private theorem tsSmoothPrim_eps {J Y 𝔪 𝔟 s C Ab : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 1 ≤ 𝔟)
    (h𝔟𝔪 : 𝔟 ≤ 2 * 𝔪) (hY0 : 0 < Y) (hY : Y ≤ C * (1 + Ab * Real.log 𝔟))
    (hs : s ≤ (1e-10 : ℝ) * Real.log 𝔟) (hJ : J ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s))
    (hB : 2 * C * (1 + Ab * Real.log 𝔟) ^ 1 ≤ 𝔟 ^ (0.9 : ℝ)) :
    J / (1 / (1 / 𝔪 * Y)) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have e : J / (1 / (1 / 𝔪 * Y)) = J * Y / 𝔪 := by field_simp
  have hexp : Real.exp (7 * s) ≤ 𝔟 ^ (7e-10 : ℝ) := by
    rw [Real.rpow_def_of_pos h𝔟0]
    exact Real.exp_le_exp.2 (by linarith)
  have hp1 : 0 ≤ 𝔟 ^ (0.0032 : ℝ) := Real.rpow_nonneg h𝔟0.le _
  have hp2 : 0 ≤ 𝔟 ^ (7e-10 : ℝ) := Real.rpow_nonneg h𝔟0.le _
  have hJ' : J ≤ 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7e-10 : ℝ) :=
    hJ.trans (mul_le_mul_of_nonneg_left hexp hp1)
  have hY2 : 2 * Y ≤ 𝔟 ^ (0.9 : ℝ) := by
    rw [pow_one] at hB
    linarith
  rw [e, div_le_iff₀ h𝔪]
  have h1 : J * Y ≤ 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7e-10 : ℝ) * Y := mul_le_mul_of_nonneg_right hJ' hY0.le
  have h2 : 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7e-10 : ℝ) * (2 * Y) ≤
      𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7e-10 : ℝ) * 𝔟 ^ (0.9 : ℝ) :=
    mul_le_mul_of_nonneg_left hY2 (mul_nonneg hp1 hp2)
  have h3 : 𝔟 ^ (0.0032 : ℝ) * 𝔟 ^ (7e-10 : ℝ) * 𝔟 ^ (0.9 : ℝ) ≤
      𝔟 ^ (-((1e-10 : ℝ) / 20)) * 𝔟 := by
    have e2 : 𝔟 ^ (-((1e-10 : ℝ) / 20)) * 𝔟 = 𝔟 ^ (-((1e-10 : ℝ) / 20) + 1) := by
      rw [Real.rpow_add h𝔟0, Real.rpow_one]
    rw [e2, ← Real.rpow_add h𝔟0, ← Real.rpow_add h𝔟0]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num)
  have h4 : 𝔟 ^ (-((1e-10 : ℝ) / 20)) * 𝔟 ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) * (2 * 𝔪) :=
    mul_le_mul_of_nonneg_left h𝔟𝔪 (Real.rpow_nonneg h𝔟0.le _)
  linarith

/-! ### The primitive tests before the stop -/

/-- The primitive tests of §13.9 on `[s₀/2, s₀]` at `γ = 1/𝔪`: outside probability `𝔪^{−D_*}`,
before the stop of §19.2, they hold at tolerance `𝔟^{−d/100}` on every window there. -/
theorem tsSmoothPrim_prob (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < tsNodeStop true E 𝔪 𝔟 c ρ m g ω ∧
      ¬ ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → dExp * Real.log 𝔟 / 2 ≤ gridTime g k₁ →
        LatePrimTests E (1 / 𝔪) ρ (𝔟 ^ (-((1e-10 : ℝ) / 100))) m g ω k₁ k₂} ≤
      𝔪 ^ (-DS) := by
  classical
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨C₁, A₁, C₂, 𝔪₁, -, -, hC₂, hPc⟩ := tsStep_procCaps c C CL aρ hc hC hCL haρ
  obtain ⟨𝔪₂, hMs⟩ := tsStep_measurable c C CL aρ hc hC hCL haρ
  obtain ⟨C₃, 𝔪₃, hC₃, hPn⟩ := tsSmoothPrim_pNat_proc c C CL aρ hc hC hCL haρ
  set Ct : ℝ := 2 * C₂ + C₃ with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨b₁, hb₁⟩ := tsSmoothPrim_ev ((1e-10 : ℝ) / 75)
    (16 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * CL) * Ab)) (by norm_num)
  obtain ⟨b₂, hb₂1, hb₂⟩ := Free_log_pow_le (2 * C) Ab (0.9 : ℝ) 1 one_pos (by norm_num)
  set B₀ : ℝ := max (max b₁ b₂) (Real.exp 1) with hB₀
  refine ⟨1, max (max 𝔪₁ (max 𝔪₂ 𝔪₃)) (max (B₀ ^ Ab) 2), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 L _ hev hL7 hLC E hwin m hm hfree n Ωs _ P _ g hT _ ρ
  obtain ⟨⟨h𝔪1, h𝔪2, h𝔪3⟩, h𝔪B, h𝔪2'⟩ := by
    simp only [max_le_iff] at h𝔪
    exact h𝔪
  -- scales
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hB0𝔟 : B₀ ≤ 𝔟 := by
    have : 0 ≤ B₀ := (Real.exp_pos 1).le.trans (le_max_right _ _)
    exact (Real.rpow_le_rpow_iff this h𝔟.le (by linarith)).1 (h𝔪B.trans h𝔪𝔟)
  have hlog𝔟 : 1 ≤ Real.log 𝔟 :=
    (Real.le_log_iff_exp_le h𝔟).2 ((le_max_right _ _).trans hB0𝔟)
  have h𝔟1 : 1 ≤ 𝔟 := by
    have := Real.add_one_le_exp 1
    linarith [(le_max_right (max b₁ b₂) (Real.exp 1)).trans hB0𝔟]
  have hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hd : dExp = (1e-10 : ℝ) := rfl
  have hT' : g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 := by rw [hT, hd]
  have hTm : g.time (Fin.last n) ≤ Real.log 𝔪 := by
    have h1 := Real.log_le_log h𝔟 h𝔟𝔪
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log 𝔪 := Real.log_le_log (by norm_num) h𝔪2'
    linarith
  have hγ0 : (0 : ℝ) < 1 / 𝔪 := by positivity
  -- the frame at `𝔪' = 𝔪`
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  obtain ⟨hR, hA, -⟩ := hfree.2 𝔪 h13 le_rfl m hm
  have hframe : TsNodeFrame L 𝔪 𝔪 E m c C :=
    ⟨h13, le_rfl, hwin.2.trans (by linarith [hκ.1]), hm, hR, hA⟩
  have hY0 : 0 < m.im := lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos
    (Defs_one_le_heightFn 𝔪 E))) hR.2.1
  have hYhi : m.im ≤ C * (1 + Ab * Real.log 𝔟) :=
    (tsSmoothPrim_Y hC (by linarith) hR).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  -- the stop and the nodes before it
  obtain ⟨hstop, hstopN⟩ := tsNodeStop_isStopIdx (l := L) (Ωs := Ωs) true E 𝔪 𝔟 c ρ m g
  set τ := tsNodeStop (l := L) (Ωs := Ωs) true E 𝔪 𝔟 c ρ m g with hτ
  have hgood : ∀ ω j, j < τ ω → tsStep_good E 𝔪 c ρ m g ω j := fun ω j hj =>
    ⟨((hstopN ω).1 j hj).1, ((hstopN ω).1 j hj).2.1⟩
  set φ : ℝ := 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) with hφ
  have hφ0 : 0 < φ := by
    have := Real.rpow_pos_of_pos h𝔟 (-((1e-10 : ℝ) / 30))
    positivity
  have hsmall : ∀ ω j, j < τ ω →
      let ε := (tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m
      0 ≤ ε ∧ ε ≤ ε ^ (2 / 3 : ℝ) + ε ∧ ε ^ (2 / 3 : ℝ) + ε ≤ φ := by
    intro ω j hj ε
    have h0 : 0 ≤ ε := tsEvent_eps_nonneg hγ0.le hY0.le _ _
    have hε : ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) :=
      tsSmoothPrim_eps h𝔪0 h𝔟1 h𝔟𝔪 hY0 hYhi ((tsEvent_time_le g j).trans hT')
        ((hstopN ω).1 j hj).2.2.1
        (hb₂ 𝔟 (((le_max_right _ _).trans (le_max_left _ _)).trans hB0𝔟))
    exact ⟨h0, tsSmoothPrim_b2 h0 h𝔟1 hε⟩
  -- a bracket `kΔs e` with `k ≤ C_t`, `e ≤ φ`
  have hgen : ∀ (j : ℕ) (k e S : ℝ) (w : Site L → ℂ), 0 ≤ k → k ≤ Ct → 0 ≤ e → e ≤ φ →
      S ≤ k * (gridTime g (j + 1) - gridTime g j) * e * ∑ p, ‖w p‖ ^ 2 →
      S ≤ Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
    intro j k e S w hk hkC he heφ hS
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hkC heφ he hCt0.le) hW0) hΔs
    linarith
  have hobsF : (fun d : RespData L => diagonal d.ν) ∈ tsNodeObs (l := L) := by
    simp [tsNodeObs]
  have hobsQ : (fun d : RespData L => analyticQ d.G d.β) ∈ tsNodeObs (l := L) := by
    simp [tsNodeObs]
  have hMj := fun j => (hMs 𝔪 h𝔪2 𝔪 L hev hL7 hLC E m hframe n Ωs g hTm j).2.1
  have hPj := hPn 𝔪 h𝔪3 𝔪 L hev hL7 hLC E m hframe n Ωs g hTm
  have hCj := hPc 𝔪 h𝔪1 𝔪 L hev hL7 hLC E m hframe n Ωs g hTm
  have hr0 : (0 : ℝ) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 100)) := Real.rpow_nonneg h𝔟.le _
  have hT0 : 0 < (1e-10 : ℝ) * Real.log 𝔟 := by positivity
  have hK0 : 0 < Ct * φ := mul_pos hCt0 hφ0
  -- the field
  have tF := tsSmoothPrim_test P g (s₁ := dExp * Real.log 𝔟 / 2) hγ0 hK0 hT0 hr0 hT' hstop
    (fun ω i Z => diagonal fun a => localRoot E (1 / 𝔪) ρ (gridTime g i)
      ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z a /
        (((rootPath E (1 / 𝔪) ρ m g ω i).getD 0 a).im : ℂ))
    (fun j y ω => tsStep_linProc E 𝔪 c ρ m g (fun d => diagonal d.ν) j y ω *
      diagonal (fun b => (((m.im / ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ)))
    (fun j y => by
      let _ : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
      have hlin := (hMj j _ hobsF).1 y
      have hν := (rootPath_measurable (l := L) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
      refine Measurable.of_eval_matrix _ fun a b => ?_
      simp only [mul_diagonal]
      exact hlin.eval_matrix.mul (Complex.measurable_ofReal.comp (measurable_const.div
        (Complex.measurable_im.comp ((measurable_pi_apply b).comp hν)))))
    (fun ω j hj y => by
      simp only [tsStep_linProc, hgood ω j hj, ↓reduceIte]
      exact tsSmoothPrim_coefF E (1 / 𝔪) m.im ρ (gridTime g j) hY0.ne' _ _ y)
    (fun ω j hj _ w => by
      obtain ⟨hε0, hεb, hbφ⟩ := hsmall ω j hj
      obtain ⟨-, hF, -⟩ := hCj ω j
      have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
        sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
      have hD : ∀ p, |m.im / (((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) p).im| ≤ 8 / 7 := by
        intro p
        have h7 := tsSmoothPrim_im hY0 (hgood ω j hj).2 p
        have hpos : 0 < (((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) p).im := by linarith
        rw [abs_of_nonneg (div_nonneg hY0.le hpos.le), div_le_iff₀ hpos]
        linarith
      have h1 : g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((tsStep_linProc E 𝔪 c ρ m g
          (fun d => diagonal d.ν) j y ω * diagonal (fun b => (((m.im /
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ))) *ᵥ w) p‖ ^ 2 ≤
          Ct * φ * (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by
        have hq := mul_nonneg (mul_nonneg hC₂.le hΔs) hε0
        refine hgen j (2 * C₂) _ _ w (by linarith) (by linarith) hε0 (hεb.trans hbφ) ?_
        simp only [← mulVec_mulVec]
        refine (tsSmoothPrim_bracket hq hF _).trans ?_
        have h2 := mul_le_mul_of_nonneg_left (tsSmoothPrim_diag_scale hD w) hq
        have h3 := mul_nonneg hq (Finset.sum_nonneg fun p _ => sq_nonneg ‖w p‖ :
          (0 : ℝ) ≤ ∑ p, ‖w p‖ ^ 2)
        refine h2.trans ?_
        linarith
      refine ⟨h1, ?_⟩
      have e : ∀ y, ∑ p, ‖((tsStep_linProc E 𝔪 c ρ m g (fun d => diagonal d.ν) j y ω *
          diagonal (fun b => (((m.im / ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ)))ᴴ
            *ᵥ w) p‖ ^ 2 = ∑ p, ‖((tsStep_linProc E 𝔪 c ρ m g (fun d => diagonal d.ν) j y ω *
          diagonal (fun b => (((m.im / ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0 b).im : ℝ)) : ℂ)))
            *ᵥ w) p‖ ^ 2 := fun y => tsSmoothPrim_diag_adj (fun a b hab => by
        rw [mul_diagonal]
        simp only [tsStep_linProc, hgood ω j hj, ↓reduceIte, comparisonStep_lin,
          comparisonNode_fn, of_apply, diagonal_apply_ne _ hab]
        simp) w
      simp only [e]
      exact h1)
  -- `Q`
  have tQ := tsSmoothPrim_test P g (s₁ := dExp * Real.log 𝔟 / 2) hγ0 hK0 hT0 hr0 hT' hstop
    (fun ω i Z => analyticQ (fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g i))
      (localRoot E (1 / 𝔪) ρ (gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹
        (remVar (1 / 𝔪) (gridTime g i)))
    (tsStep_linProc E 𝔪 c ρ m g (fun d => analyticQ d.G d.β))
    (fun j y => (hMj j _ hobsQ).1 y)
    (fun ω j hj y => by
      simp only [tsStep_linProc, hgood ω j hj, ↓reduceIte]
      exact tsSmoothPrim_coefQ E (1 / 𝔪) m.im ρ (gridTime g j) hY0.ne' _ _ y)
    (fun ω j hj _ w => by
      obtain ⟨hε0, hεb, hbφ⟩ := hsmall ω j hj
      obtain ⟨-, -, hQ1, hQ2, -⟩ := hCj ω j
      have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
        sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
      have hq := mul_nonneg (mul_nonneg hC₂.le hΔs) (hε0.trans hεb)
      refine ⟨hgen j C₂ _ _ w hC₂.le (by linarith) (hε0.trans hεb) hbφ
        (tsSmoothPrim_bracket hq hQ1 w), hgen j C₂ _ _ w hC₂.le (by linarith) (hε0.trans hεb) hbφ
        (tsSmoothPrim_bracket (B := fun y =>
          (tsStep_linProc E 𝔪 c ρ m g (fun d => analyticQ d.G d.β) j y ω)ᴴ) hq ?_ w)⟩
      simp only [conjTranspose_conjTranspose]
      exact hQ2)
  -- `𝒫^♮`
  have tP := tsSmoothPrim_test P g (s₁ := dExp * Real.log 𝔟 / 2) hγ0 hK0 hT0 hr0 hT' hstop
    (fun ω i Z => of fun a b => ((remVar (1 / 𝔪) (gridTime g i) *
      ‖(fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g i)) (localRoot E (1 / 𝔪) ρ
        (gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) Z))⁻¹ a b‖ ^ 2 : ℝ) : ℂ))
    (tsStep_linProc E 𝔪 c ρ m g pNat)
    (fun j y => (hPj j).1 y)
    (fun ω j hj y => by
      simp only [tsStep_linProc, hgood ω j hj, ↓reduceIte]
      exact tsSmoothPrim_coefP E (1 / 𝔪) m.im ρ (gridTime g j) hY0.ne' _ _ y)
    (fun ω j hj _ w => by
      obtain ⟨hε0, hεb, hbφ⟩ := hsmall ω j hj
      obtain ⟨h1, h2⟩ := (hPj j).2 ω (hgood ω j hj) w
      exact ⟨hgen j C₃ _ _ w hC₃.le (by linarith) (hε0.trans hεb) hbφ h1,
        hgen j C₃ _ _ w hC₃.le (by linarith) (hε0.trans hεb) hbφ h2⟩)
  -- the failure event lies in the union of the three test events
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  have hcard : (Fintype.card (Site L) : ℝ) ≤ 𝔪 ^ (2 * CL) := by
    rw [tsEvent_card, mul_comm, Real.rpow_mul h𝔪0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hLC 2
  have hfin := tsSmoothPrim_final h𝔪0 h𝔟 hlog𝔟 hCt0 (by linarith) (by linarith) hlogA hcard
    (hb₁ 𝔟 (((le_max_left _ _).trans (le_max_left _ _)).trans hB0𝔟))
  have eK : Ct * φ * ((1e-10 : ℝ) * Real.log 𝔟) = Ct * ((1e-10 : ℝ) * Real.log 𝔟) *
      (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) := by
    rw [hφ]
    ring
  rw [eK] at tF tQ tP
  refine le_trans (measureReal_mono ?_) (le_trans (measureReal_union_le _ _) (le_trans
    (add_le_add (le_trans (measureReal_union_le _ _) (add_le_add tF tQ)) tP) (by linarith)))
  rintro ω ⟨hn, hnt⟩
  push Not at hnt
  obtain ⟨k₁, k₂, hk12, hk2, hs, h⟩ := hnt
  have hk2' : k₂ ≤ min (τ ω) n := le_min (hk2.trans hn.le) hk2
  simp only [LatePrimTests, not_and_or, not_le] at h
  rcases h with h | h | h
  · exact Or.inl (Or.inl ⟨k₁, k₂, hk12, hk2', hs, h.le⟩)
  · exact Or.inl (Or.inr ⟨k₁, k₂, hk12, hk2', hs, h.le⟩)
  · exact Or.inr ⟨k₁, k₂, hk12, hk2', hs, h.le⟩

end Anderson2D.PathWarm
