module

public import Anderson2D.Flow.StopRun
public import Anderson2D.Grid.Azuma
public import Anderson2D.Grid.Restart
public import Anderson2D.Grid.CondMax
public import Anderson2D.Grid.Dilation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The empirical lines on the node grid

Line 1 of (6.23) for the continuous part of the empirical field on squares, and line 2 of
(6.23) for the gap matrix with jumps at the returns, both on the node grid, in the
conditional failure form.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Spatial

section Helpers

variable {n : ℕ}

/-- Node times are monotone on `ℕ`. -/
private theorem emp_time_mono (g : GridNodes n) : Monotone (gridTime g) := fun _ _ hab =>
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))

/-- Every node time is at most the last one. -/
private theorem emp_time_le_last (g : GridNodes n) (k : ℕ) : gridTime g k ≤ gridTime g n := by
  refine g.strictMono.monotone (Fin.mk_le_mk.2 ?_)
  simp

/-- A time step is at most the mesh. -/
private theorem emp_step_le_mesh (g : GridNodes n) (k : ℕ) :
    gridTime g (k + 1) - gridTime g k ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh := by
    unfold GridNodes.mesh
    exact Real.iSup_nonneg fun i => sub_nonneg.2 (g.strictMono.monotone Fin.castSucc_lt_succ.le)
  by_cases h : k < n
  · have e : gridTime g (k + 1) - gridTime g k =
        g.time (Fin.succ ⟨k, h⟩) - g.time (Fin.castSucc ⟨k, h⟩) := by
      unfold gridTime
      congr 2
      · ext
        simp [min_eq_left (Nat.succ_le_of_lt h)]
      · ext
        simp [min_eq_left h.le]
    rw [e]
    exact le_ciSup (Finite.bddAbove_range
      (fun i : Fin n => g.time i.succ - g.time i.castSucc)) ⟨k, h⟩
  · have h1 : gridTime g k = gridTime g (k + 1) := by
      unfold gridTime
      congr 2
      omega
    rw [h1, sub_self]
    exact hnn

end Helpers

section BoxDraw

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The box indicator is Borel. -/
private theorem emp_boxInd_measurable (x : ℝ) : Measurable (boxInd (ι := ι) x) := by
  have hS : MeasurableSet {w : ι → ℝ | ∀ y, |w y| ≤ x} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  unfold boxInd
  exact Measurable.ite hS measurable_const measurable_const

omit [Fintype ι] in
/-- The draw of a step is measurable. -/
private theorem emp_drawAt_measurable (j : ℕ) :
    Measurable fun ω : GridSpace ι n Ωs => drawAt ω j := by
  unfold drawAt
  split_ifs with h
  · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · exact measurable_const

end BoxDraw

/-! ### Operator norms of matrices -/

section OpNorm

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The operator norm `‖M‖_{2→2}` in counting coordinates. -/
def empirical_op (M : Matrix d d ℂ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖

private theorem empiricalOp_nonneg (M : Matrix d d ℂ) : 0 ≤ empirical_op M := norm_nonneg _

omit [DecidableEq d] in
/-- The Euclidean norm of a counting vector. -/
private theorem emp_norm_toLp (x : d → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ d)‖ = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]

/-- The operator norm bounds the image of every counting vector. -/
private theorem empiricalOp_apply (M : Matrix d d ℂ) (x : d → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ empirical_op M * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← emp_norm_toLp, ← emp_norm_toLp, ← Matrix.toEuclideanCLM_toLp]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm _

/-- A bound on the image of every vector bounds the operator norm. -/
private theorem empiricalOp_le_of {M : Matrix d d ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x : d → ℂ, Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2)) :
    empirical_op M ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, Matrix.toEuclideanCLM_toLp, emp_norm_toLp, emp_norm_toLp]
  exact h _

/-- `OpNormLe M t` gives `‖M‖ ≤ |t|`. -/
private theorem empiricalOp_le_of_opNormLe {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    {t : ℝ}
    (h : OpNormLe M t) : empirical_op M ≤ |t| := by
  refine empiricalOp_le_of (abs_nonneg t) fun x => ?_
  rw [← Real.sqrt_sq (abs_nonneg t), ← Real.sqrt_mul (sq_nonneg _), sq_abs]
  exact Real.sqrt_le_sqrt (h x)

/-- `‖M‖ ≤ t` with `t ≥ 0` gives `OpNormLe M t`. -/
private theorem opNormLe_of_empOp {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : empirical_op M ≤ t) : OpNormLe M t := by
  intro x
  have h1 := empiricalOp_apply M x
  have h2 : Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3

private theorem empiricalOp_add (M N : Matrix d d ℂ) :
    empirical_op (M + N) ≤ empirical_op M + empirical_op N := by
  unfold empirical_op
  rw [map_add]
  exact norm_add_le _ _

private theorem empiricalOp_mul (M N : Matrix d d ℂ) :
    empirical_op (M * N) ≤ empirical_op M * empirical_op N := by
  unfold empirical_op
  rw [map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

private theorem empiricalOp_smul (c : ℝ) (M : Matrix d d ℂ) :
    empirical_op ((c : ℂ) • M) = |c| * empirical_op M := by
  unfold empirical_op
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

private theorem empiricalOp_zero : empirical_op (0 : Matrix d d ℂ) = 0 := by
  unfold empirical_op
  rw [map_zero, norm_zero]

private theorem empiricalOp_sum {κ : Type*} (s : Finset κ) (M : κ → Matrix d d ℂ) :
    empirical_op (∑ k ∈ s, M k) ≤ ∑ k ∈ s, empirical_op (M k) := by
  unfold empirical_op
  rw [map_sum]
  exact norm_sum_le _ _

/-- The operator norm is at most the sum of the moduli of the entries. -/
private theorem empiricalOp_le_entries (M : Matrix d d ℂ) : empirical_op M ≤ ∑ a, ∑ b, ‖M a b‖ := by
  refine empiricalOp_le_of (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun x => ?_
  set X := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hxb : ∀ b, ‖x b‖ ≤ X := fun b => by
    rw [hX]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun b => ‖x b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ b)
  have hrow : ∀ a, ‖(M *ᵥ x) a‖ ≤ (∑ b, ‖M a b‖) * X := fun a => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hxb b) (norm_nonneg _)
  calc Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ ∑ a, ‖(M *ᵥ x) a‖ := by
        refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ ∑ a, (∑ b, ‖M a b‖) * X := Finset.sum_le_sum fun a _ => hrow a
    _ = (∑ a, ∑ b, ‖M a b‖) * X := by rw [Finset.sum_mul]

/-- Above the operator norm there is a unit vector whose image is longer. -/
private theorem empiricalOp_exists_of_lt {M : Matrix d d ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (h : r < empirical_op M) :
    ∃ w : d → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧ r ≤ Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) := by
  obtain ⟨x, hx1, hrx⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm _ h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hrx
    linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set y : EuclideanSpace ℂ d := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hy
  have hy1 : ‖y‖ = 1 := by
    rw [hy, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hxpos.ne']
  refine ⟨WithLp.ofLp y, ?_, ?_⟩
  · have := hy1
    rw [EuclideanSpace.norm_eq] at this
    have h2 := Real.sqrt_eq_one.1 this
    exact h2
  · have hyy : (WithLp.toLp 2 (WithLp.ofLp y) : EuclideanSpace ℂ d) = y := rfl
    rw [← emp_norm_toLp, ← Matrix.toEuclideanCLM_toLp, hyy, hy, map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    have hr : r ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M x‖ := hrx.le
    rw [le_inv_mul_iff₀ hxpos]
    calc ‖x‖ * r ≤ 1 * r := mul_le_mul_of_nonneg_right hx1.le hr0
      _ = r := one_mul r
      _ ≤ _ := hr

/-- The operator norm is continuous. -/
private theorem empiricalOp_continuous : Continuous (empirical_op (d := d)) :=
  continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := d)).toAlgEquiv.toLinearEquiv.toLinearMap)

end OpNorm


/-! ### Deterministic sequence bounds -/

section Seq

/-- A capped telescoping bound for a left Riemann sum of `e^{κS}`: when every counted step ends
below the cap, `∑ e^{κS_j}(S_{j+1} − S_j) ≤ C/κ`. -/
private theorem emp_riemann (S : ℕ → ℝ) (hS : Monotone S) {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (c : ℕ → Prop) [DecidablePred c] (hc : ∀ j, c j → Real.exp (κ * S (j + 1)) ≤ C) (N : ℕ) :
    ∑ j ∈ Finset.range N, (if c j then Real.exp (κ * S j) * (S (j + 1) - S j) else 0) ≤
      C / κ := by
  set E : ℕ → ℝ := fun j => min (Real.exp (κ * S j)) C with hEdef
  have hE : Monotone E := fun a b h =>
    min_le_min_right _ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS h) hκ.le))
  have hterm : ∀ j, (if c j then Real.exp (κ * S j) * (S (j + 1) - S j) else 0) ≤
      (E (j + 1) - E j) / κ := by
    intro j
    split_ifs with h
    · have h1 := hc j h
      have h0 : Real.exp (κ * S j) ≤ C :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hS (Nat.le_succ j)) hκ.le)).trans h1
      simp only [hEdef, min_eq_left h1, min_eq_left h0]
      rw [le_div_iff₀ hκ]
      have h2 := Real.add_one_le_exp (κ * (S (j + 1) - S j))
      have he : Real.exp (κ * S (j + 1)) =
          Real.exp (κ * S j) * Real.exp (κ * (S (j + 1) - S j)) := by
        rw [← Real.exp_add]; ring_nf
      rw [he]
      nlinarith [Real.exp_pos (κ * S j)]
    · exact div_nonneg (sub_nonneg.2 (hE (Nat.le_succ j))) hκ.le
  calc _ ≤ ∑ j ∈ Finset.range N, (E (j + 1) - E j) / κ := Finset.sum_le_sum fun j _ => hterm j
    _ = (E N - E 0) / κ := by rw [← Finset.sum_div, Finset.sum_range_sub]
    _ ≤ C / κ := by
        refine div_le_div_of_nonneg_right ?_ hκ.le
        have h1 : E N ≤ C := min_le_right _ _
        have h2 : 0 ≤ E 0 := le_min (Real.exp_pos _).le hC
        linarith

variable (Δ : ℕ → ℝ)

/-- The discrete propagator `Π_t = ∏_{i<t}(1 − Δ_i)`. -/
def empirical_pr (t : ℕ) : ℝ := ∏ i ∈ Finset.range t, (1 - Δ i)

variable {Δ}

private theorem empiricalPr_succ (t : ℕ) : empirical_pr Δ (t + 1) = empirical_pr Δ t * (1 - Δ t) :=
  Finset.prod_range_succ _ _

private theorem empiricalPr_pos (hΔ : ∀ i, Δ i ≤ 1 / 2) (t : ℕ) : 0 < empirical_pr Δ t :=
  Finset.prod_pos fun i _ => by linarith [hΔ i]

/-- `Π_t ≤ Π_r e^{−∑_{r ≤ i < t} Δ_i}`. -/
private theorem empiricalPr_le_exp (hΔ : ∀ i, Δ i ≤ 1 / 2) {r t : ℕ} (hrt : r ≤ t) :
    empirical_pr Δ t ≤ empirical_pr Δ r * Real.exp (-(∑ i ∈ Finset.Ico r t, Δ i)) := by
  induction t, hrt using Nat.le_induction with
  | base => simp
  | succ t hrt ih =>
    rw [empiricalPr_succ, Finset.sum_Ico_succ_top hrt, neg_add, Real.exp_add, ← mul_assoc]
    have h1 : 0 ≤ 1 - Δ t := by linarith [hΔ t]
    exact mul_le_mul ih (Real.one_sub_le_exp_neg _) h1
      (mul_nonneg (empiricalPr_pos hΔ r).le (Real.exp_pos _).le)

/-- `1 − x ≥ e^{−x−x²}` for `0 ≤ x ≤ 1/2`. -/
private theorem emp_exp_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have hy : 0 ≤ x + x ^ 2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have hmul : 1 ≤ Real.exp (x + x ^ 2) * (1 - x) := by
    have h3 : 1 ≤ (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) * (1 - x) := by
      nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0,
        mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) h0]
    exact h3.trans (mul_le_mul_of_nonneg_right hq (by linarith))
  rw [show -x - x ^ 2 = -(x + x ^ 2) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

/-- `Π_t ≥ e^{−∑_{i<t}Δ_i − ∑_{i<t}Δ_i²}`. -/
private theorem empiricalPr_ge (hΔ0 : ∀ i, 0 ≤ Δ i) (hΔ : ∀ i, Δ i ≤ 1 / 2) (t : ℕ) :
    Real.exp (-(∑ i ∈ Finset.range t, Δ i) - ∑ i ∈ Finset.range t, Δ i ^ 2) ≤ empirical_pr Δ t := by
  induction t with
  | zero => simp [empirical_pr]
  | succ t ih =>
    rw [empiricalPr_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      show -((∑ i ∈ Finset.range t, Δ i) + Δ t) -
          ((∑ i ∈ Finset.range t, Δ i ^ 2) + Δ t ^ 2) =
        (-(∑ i ∈ Finset.range t, Δ i) - ∑ i ∈ Finset.range t, Δ i ^ 2) + (-Δ t - Δ t ^ 2) by ring,
      Real.exp_add]
    exact mul_le_mul ih (emp_exp_le_one_sub (hΔ0 t) (hΔ t)) (Real.exp_pos _).le
      (empiricalPr_pos hΔ t).le

/-- The drift weights sum exactly: `∑_{j<t} Δ_j/Π_{j+1} = 1/Π_t − 1`. -/
private theorem empiricalPr_sum (hΔ : ∀ i, Δ i ≤ 1 / 2) (t : ℕ) :
    ∑ j ∈ Finset.range t, Δ j / empirical_pr Δ (j + 1) = 1 / empirical_pr Δ t - 1 := by
  induction t with
  | zero => simp [empirical_pr]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, empiricalPr_succ]
    have h1 := empiricalPr_pos hΔ t
    have h2 : 0 < 1 - Δ t := by linarith [hΔ t]
    field_simp
    ring

/-- Discrete Duhamel: `Q_t = Π_t(Q_0 + ∑_{j<t} Π_{j+1}^{−1}(Q_{j+1} − (1 − Δ_j)Q_j))`. -/
private theorem emp_duhamel {d : Type*} (hΔ : ∀ i, Δ i ≤ 1 / 2)
    (Q : ℕ → Matrix d d ℂ) (t : ℕ) :
    Q t = ((empirical_pr Δ t : ℝ) : ℂ) • (Q 0 + ∑ j ∈ Finset.range t,
      (((empirical_pr Δ (j + 1))⁻¹ : ℝ) : ℂ) • (Q (j + 1) - ((1 - Δ j : ℝ) : ℂ) • Q j)) := by
  induction t with
  | zero => simp [empirical_pr]
  | succ t ih =>
    have h1 := empiricalPr_pos hΔ t
    have h2 : 0 < 1 - Δ t := by linarith [hΔ t]
    have hP : empirical_pr Δ (t + 1) = empirical_pr Δ t * (1 - Δ t) := empiricalPr_succ t
    rw [Finset.sum_range_succ, ← add_assoc, smul_add]
    have e1 : ((empirical_pr Δ (t + 1) : ℝ) : ℂ) • (Q 0 + ∑ j ∈ Finset.range t,
        (((empirical_pr Δ (j + 1))⁻¹ : ℝ) : ℂ) • (Q (j + 1) - ((1 - Δ j : ℝ) : ℂ) • Q j)) =
        ((1 - Δ t : ℝ) : ℂ) • Q t := by
      rw [ih, smul_smul, hP]
      congr 1
      push_cast
      ring
    rw [e1, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (empiricalPr_pos hΔ (t + 1)).ne',
      Complex.ofReal_one,
      one_smul]
    abel

/-- `Π` is antitone. -/
private theorem empiricalPr_anti (hΔ0 : ∀ i, 0 ≤ Δ i) (hΔ : ∀ i, Δ i ≤ 1 / 2) {r t : ℕ}
    (hrt : r ≤ t) : empirical_pr Δ t ≤ empirical_pr Δ r := by
  refine (empiricalPr_le_exp hΔ hrt).trans ?_
  refine mul_le_of_le_one_right (empiricalPr_pos hΔ r).le ?_
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => hΔ0 i

/-- The deterministic estimate behind line 2 of (6.23): for
`Q_{j+1} − Q_j = Δ_j(−Q_j + Q_j² + 𝓔_j) + N_j + d_j + e_j + J_j` with `‖Q_j‖ ≤ q` and
`‖𝓔_j‖ ≤ c` for `j < t`, the norm `‖Q_t‖` is at most
`Π_tq_i + (1 − Π_t)(q² + c) + Π_t‖∑_{j<t}Π_{j+1}^{−1}N_j‖ + ‖∑_{j<t}Π_{j+1}^{−1}d_j‖ +
∑_{j<t}‖e_j‖ + ∑_{j<t}(Π_t/Π_{j+1})‖J_j‖`. -/
private theorem empirical_gapDet {d : Type} [Fintype d] [DecidableEq d]
    (hΔ0 : ∀ i, 0 ≤ Δ i) (hΔ : ∀ i, Δ i ≤ 1 / 2) {q qi c : ℝ} (hq : 0 ≤ q)
    (Q N Dd Ee E J : ℕ → Matrix d d ℂ) (t : ℕ)
    (hrec : ∀ j < t, Q (j + 1) - Q j = ((Δ j : ℝ) : ℂ) • (-Q j + Q j * Q j + E j) + N j + Dd j +
      Ee j + J j)
    (hQ : ∀ j < t, empirical_op (Q j) ≤ q) (hE : ∀ j < t, empirical_op (E j) ≤ c)
    (hQ0 : empirical_op (Q 0) ≤ qi) :
    empirical_op (Q t) ≤ empirical_pr Δ t * qi + (1 - empirical_pr Δ t) * (q ^ 2 + c) +
      empirical_pr Δ t * empirical_op (∑ j ∈ Finset.range t,
        (((empirical_pr Δ (j + 1))⁻¹ : ℝ) : ℂ) • N j) +
      empirical_op (∑ j ∈ Finset.range t, (((empirical_pr Δ (j + 1))⁻¹ : ℝ) : ℂ) • Dd j) +
      (∑ j ∈ Finset.range t, empirical_op (Ee j)) +
      ∑ j ∈ Finset.range t, empirical_pr Δ t / empirical_pr Δ (j + 1) * empirical_op (J j) := by
  set Pr := empirical_pr Δ with hPr
  have hP : ∀ k, 0 < Pr k := empiricalPr_pos hΔ
  have hPt1 : Pr t ≤ 1 := by
    have := empiricalPr_anti hΔ0 hΔ (Nat.zero_le t)
    simpa [hPr, empirical_pr] using this
  have hF : ∀ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) •
      (Q (j + 1) - ((1 - Δ j : ℝ) : ℂ) • Q j) =
      (((Pr (j + 1))⁻¹ * Δ j : ℝ) : ℂ) • (Q j * Q j + E j) +
        (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • N j + (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • Dd j +
        (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • Ee j + (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • J j := by
    intro j hj
    have h := hrec j (Finset.mem_range.1 hj)
    have e : Q (j + 1) = Q j + (Q (j + 1) - Q j) := by abel
    rw [e, h]
    push_cast
    module
  have hdec : Q t = ((Pr t : ℝ) : ℂ) • Q 0 +
      (∑ j ∈ Finset.range t, ((Pr t * (Pr (j + 1))⁻¹ * Δ j : ℝ) : ℂ) • (Q j * Q j + E j)) +
      ((Pr t : ℝ) : ℂ) • (∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • N j) +
      ((Pr t : ℝ) : ℂ) • (∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • Dd j) +
      (∑ j ∈ Finset.range t, ((Pr t * (Pr (j + 1))⁻¹ : ℝ) : ℂ) • Ee j) +
      ∑ j ∈ Finset.range t, ((Pr t * (Pr (j + 1))⁻¹ : ℝ) : ℂ) • J j := by
    rw [emp_duhamel hΔ Q t, ← hPr, Finset.sum_congr rfl hF]
    simp only [Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
    push_cast
    simp only [mul_assoc]
    abel
  have hw : ∀ j ∈ Finset.range t, Pr t * (Pr (j + 1))⁻¹ ≤ 1 := fun j hj => by
    rw [← div_eq_mul_inv, div_le_one (hP _)]
    exact empiricalPr_anti hΔ0 hΔ (Finset.mem_range.1 hj)
  have hw0 : ∀ j, 0 ≤ Pr t * (Pr (j + 1))⁻¹ := fun j => by
    have := hP t; have := hP (j + 1); positivity
  -- the six bounds
  have b1 : empirical_op (((Pr t : ℝ) : ℂ) • Q 0) ≤ Pr t * qi := by
    rw [empiricalOp_smul, abs_of_pos (hP t)]
    exact mul_le_mul_of_nonneg_left hQ0 (hP t).le
  have b2 : empirical_op (∑ j ∈ Finset.range t, ((Pr t * (Pr (j + 1))⁻¹ * Δ j : ℝ) : ℂ) •
      (Q j * Q j + E j)) ≤ (1 - Pr t) * (q ^ 2 + c) := by
    refine (empiricalOp_sum _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range t, empirical_op (((Pr t * (Pr (j + 1))⁻¹ * Δ j : ℝ) : ℂ) •
        (Q j * Q j + E j)) ≤ Pr t * (Δ j / Pr (j + 1)) * (q ^ 2 + c) := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      rw [empiricalOp_smul, abs_of_nonneg (mul_nonneg (hw0 j) (hΔ0 j))]
      have hQQ : empirical_op (Q j * Q j + E j) ≤ q ^ 2 + c := by
        refine (empiricalOp_add _ _).trans (add_le_add ((empiricalOp_mul _ _).trans ?_) (hE j hj'))
        rw [sq]
        exact mul_le_mul (hQ j hj') (hQ j hj') (empiricalOp_nonneg _) hq
      calc _ ≤ Pr t * (Pr (j + 1))⁻¹ * Δ j * (q ^ 2 + c) :=
            mul_le_mul_of_nonneg_left hQQ (mul_nonneg (hw0 j) (hΔ0 j))
        _ = _ := by rw [div_eq_mul_inv]; ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, empiricalPr_sum hΔ t, ← hPr]
    have := hP t
    field_simp
  have b3 : empirical_op (((Pr t : ℝ) : ℂ) • ∑ j ∈ Finset.range t,
      (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • N j) = Pr t * empirical_op (∑ j ∈ Finset.range t,
        (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • N j) := by
    rw [empiricalOp_smul, abs_of_pos (hP t)]
  have b4 : empirical_op (((Pr t : ℝ) : ℂ) • ∑ j ∈ Finset.range t,
      (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • Dd j) ≤ empirical_op (∑ j ∈ Finset.range t,
        (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • Dd j) := by
    rw [empiricalOp_smul, abs_of_pos (hP t)]
    exact mul_le_of_le_one_left (empiricalOp_nonneg _) hPt1
  have b5 : empirical_op (∑ j ∈ Finset.range t, ((Pr t * (Pr (j + 1))⁻¹ : ℝ) : ℂ) • Ee j) ≤
      ∑ j ∈ Finset.range t, empirical_op (Ee j) := by
    refine (empiricalOp_sum _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [empiricalOp_smul, abs_of_nonneg (hw0 j)]
    exact mul_le_of_le_one_left (empiricalOp_nonneg _) (hw j hj)
  have b6 : empirical_op (∑ j ∈ Finset.range t, ((Pr t * (Pr (j + 1))⁻¹ : ℝ) : ℂ) • J j) ≤
      ∑ j ∈ Finset.range t, Pr t / Pr (j + 1) * empirical_op (J j) := by
    refine (empiricalOp_sum _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [empiricalOp_smul, abs_of_nonneg (hw0 j), div_eq_mul_inv]
  rw [hdec]
  refine (empiricalOp_add _ _).trans ?_
  refine add_le_add ?_ b6
  refine (empiricalOp_add _ _).trans ?_
  refine add_le_add ?_ b5
  refine (empiricalOp_add _ _).trans ?_
  refine add_le_add ?_ b4
  refine (empiricalOp_add _ _).trans ?_
  refine add_le_add ?_ b3.le
  refine (empiricalOp_add _ _).trans ?_
  exact add_le_add b1 b2

end Seq


/-! ### Tails -/

section Tails

/-- Conditional Azuma with an upper bound `S₀ > 0` on `∑_{j<K} c_j²`:
`P(A ∩ {max_{j ≤ K}|Y_j| ≥ r}) ≤ 2e^{−r²/(2S₀)} P(A)`. -/
private theorem emp_condAzuma {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ K : ℕ) (Y : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ) (A : Set (GridSpace ι n Ωs))
    (hY : ∀ j, Measurable[gridPast (k₀ + j)] (Y j)) (hY0 : ∀ ω, Y 0 ω = 0)
    (hc : ∀ j ω, |Y (j + 1) ω - Y j ω| ≤ c j)
    (hmean : ∀ j, (gridMeasure P)[fun ω => Y (j + 1) ω - Y j ω | gridPast (k₀ + j)]
      =ᵐ[gridMeasure P] 0)
    (hA : MeasurableSet[gridPast k₀] A) {S0 r : ℝ} (hS : ∑ j ∈ Finset.range K, c j ^ 2 ≤ S0)
    (hr : 0 < r) :
    (gridMeasure P).real (A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * S0)) * (gridMeasure P).real A := by
  have hA0 : 0 ≤ (gridMeasure P).real A := measureReal_nonneg
  by_cases hz : ∑ j ∈ Finset.range K, c j ^ 2 = 0
  · have hc0 : ∀ j < K, c j = 0 := fun j hj =>
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 hz j
          (Finset.mem_range.2 hj))
    have hYz : ∀ j ≤ K, ∀ ω, Y j ω = 0 := by
      intro j
      induction j with
      | zero => exact fun _ ω => hY0 ω
      | succ j ih =>
        intro hj ω
        have h1 := hc j ω
        rw [hc0 j (by omega)] at h1
        have h2 : Y (j + 1) ω - Y j ω = 0 := abs_nonpos_iff.1 h1
        rw [ih (by omega) ω] at h2
        linarith
    have hempty : A ∩ {ω | ∃ j ≤ K, r ≤ |Y j ω|} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_exists]
      intro _ j hj hrj
      rw [hYz j hj ω, abs_zero] at hrj
      linarith
    rw [hempty, measureReal_empty]
    positivity
  · have hpos : 0 < ∑ j ∈ Finset.range K, c j ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (c i)) (Ne.symm hz)
    refine (grid_condAzuma ι n Ωs P k₀ K Y c A hY hY0 hc hmean hA r hr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hA0
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)

/-- The union count: `c L^N e^{−(D+3)(1 + log L²)} ≤ (L²)^{−D}` for `L ≥ 1`, `N ≤ 6`,
`c ≤ e³`, `D ≥ 0`. -/
private theorem emp_tail {L D c : ℝ} (N : ℕ) (hL : 1 ≤ L) (hN : N ≤ 6) (hc : c ≤ Real.exp 3)
    (hD : 0 ≤ D) :
    c * L ^ N * Real.exp (-(D + 3) * (1 + Real.log (L ^ 2))) ≤ (L ^ 2) ^ (-D) := by
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hLN : L ^ N = Real.exp (Real.log L * N) := by
    rw [← Real.rpow_def_of_pos hL0, Real.rpow_natCast]
  have hV : (L ^ 2) ^ (-D) = Real.exp (Real.log (L ^ 2) * (-D)) :=
    Real.rpow_def_of_pos (by positivity) _
  rw [hLN, hV, Real.log_pow]
  have hc0 : c * Real.exp (Real.log L * N) * Real.exp (-(D + 3) * (1 + (2 : ℕ) * Real.log L)) ≤
      Real.exp 3 * Real.exp (Real.log L * N) * Real.exp (-(D + 3) * (1 + (2 : ℕ) * Real.log L)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
      (Real.exp_pos _).le
  refine hc0.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hN' : (N : ℝ) ≤ 6 := by exact_mod_cast hN
  push_cast
  nlinarith [mul_nonneg hD hlog]

end Tails


/-- The past data of the grid at node `k₀`: every seed and the draws before `k₀`. -/
abbrev Empirical_Past (ι : Type) (n : ℕ) (Ωs : Fin (n + 1) → Type) (k₀ : ℕ) : Type :=
  (∀ k, Ωs k) × ({i : Fin n // (i : ℕ) < k₀} → ι → ℝ)

/-- The future draws of the grid at node `k₀`: the draws from `k₀` on and the final draw. -/
abbrev Empirical_Fut (ι : Type) (n : ℕ) (k₀ : ℕ) : Type :=
  ({i : Fin n // ¬ (i : ℕ) < k₀} → ι → ℝ) × (ι → ℝ)

section Reseed

variable {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The splitting of the grid space into the past data and the future draws at node `k₀`. -/
def empirical_split (k₀ : ℕ) :
    GridSpace ι n Ωs ≃ᵐ Empirical_Past ι n Ωs k₀ × Empirical_Fut ι n k₀ :=
  ((MeasurableEquiv.refl _).prodCongr
    (((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ι → ℝ)
      (fun i : Fin n => (i : ℕ) < k₀)).prodCongr (MeasurableEquiv.refl _)).trans
        MeasurableEquiv.prodAssoc)).trans MeasurableEquiv.prodAssoc.symm

omit [Fintype ι] in
private theorem empirical_split_apply (k₀ : ℕ) (ω : GridSpace ι n Ωs) :
    empirical_split k₀ ω = ((ω.1, fun i : {i : Fin n // (i : ℕ) < k₀} => ω.2.1 i),
      (fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => ω.2.1 i, ω.2.2)) := rfl

/-- The grid point made of the seed `0` (the past data at `k₀`) and the draws from `k₀` on. -/
def empirical_psi (k₀ : ℕ) (ω' : GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀)) :
    GridSpace ι n Ωs :=
  ((ω'.1 0).1, fun i => if h : (i : ℕ) < k₀ then (ω'.1 0).2 ⟨i, h⟩ else ω'.2.1 i, ω'.2.2)

omit [Fintype ι] in
private theorem empirical_split_psi (k₀ : ℕ)
    (ω' : GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀)) :
    empirical_split k₀ (empirical_psi k₀ ω') =
      ((ω'.1 0 : Empirical_Past ι n Ωs k₀),
        (fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => ω'.2.1 i, ω'.2.2)) := by
  rw [empirical_split_apply]
  simp only [empirical_psi]
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
  · funext i
    simp [i.property]
  · funext i
    simp [i.property]

private theorem empirical_stdGauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

/-- The splitting is measure preserving onto the product of the laws of the two parts. -/
private theorem empirical_split_mp (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) :
    MeasurePreserving (empirical_split (ι := ι) (Ωs := Ωs) k₀) (gridMeasure P)
      (((Measure.pi P).prod (Measure.pi fun _ : {i : Fin n // (i : ℕ) < k₀} => stdGauss ι)).prod
        ((Measure.pi fun _ : {i : Fin n // ¬ (i : ℕ) < k₀} => stdGauss ι).prod (stdGauss ι))) := by
  have := empirical_stdGauss_prob (ι := ι)
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => stdGauss ι)
    (fun i : Fin n => (i : ℕ) < k₀)
  have h2 := (MeasurePreserving.id (Measure.pi P)).prod
    ((measurePreserving_prodAssoc _ _ _).comp (h1.prod (MeasurePreserving.id (stdGauss ι))))
  have h3 := (measurePreserving_prodAssoc (Measure.pi P)
    (Measure.pi fun _ : {i : Fin n // (i : ℕ) < k₀} => stdGauss ι)
    ((Measure.pi fun _ : {i : Fin n // ¬ (i : ℕ) < k₀} => stdGauss ι).prod (stdGauss ι))).symm
  exact h3.comp h2

omit [Fintype ι] in
/-- Every event of the past at `k₀` is determined by the past data at `k₀`. -/
private theorem empirical_past_comap (k₀ : ℕ) :
    gridPast (ι := ι) (n := n) (Ωs := Ωs) k₀ ≤
      MeasurableSpace.comap (fun ω => (empirical_split (ι := ι) (Ωs := Ωs) k₀ ω).1)
        inferInstance := by
  refine sup_le (iSup₂_le fun j _ => ?_) (iSup₂_le fun j hj => ?_)
  · have h : (fun ω : GridSpace ι n Ωs => ω.1 j) = (fun p : Empirical_Past ι n Ωs k₀ => p.1 j) ∘
        (fun ω => (empirical_split (ι := ι) (Ωs := Ωs) k₀ ω).1) := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_pi_apply j).comp measurable_fst).comap_le
  · have h : (fun ω : GridSpace ι n Ωs => ω.2.1 j) =
        (fun p : Empirical_Past ι n Ωs k₀ => p.2 ⟨j, hj⟩) ∘
          (fun ω => (empirical_split (ι := ι) (Ωs := Ωs) k₀ ω).1) := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((measurable_pi_apply (⟨j, hj⟩ : {i : Fin n // (i : ℕ) < k₀})).comp measurable_snd).comap_le

/-- Reseeding at node `k₀`: conditioned on an event `A` of the past at `k₀` with `P(A) > 0`, the
grid law is the image under `empirical_psi` of a grid law whose seed `0` carries the conditioned
past data. -/
private theorem empirical_psi_map (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (A : Set (GridSpace ι n Ωs)) (hA : MeasurableSet[gridPast k₀] A)
    (hA0 : gridMeasure P A ≠ 0) :
    ∃ (ν : Measure (Empirical_Past ι n Ωs k₀)) (hν : IsProbabilityMeasure ν),
      haveI := hν
      (gridMeasure (ι := ι) (fun _ : Fin (n + 1) => ν)).map (empirical_psi k₀) =
        ProbabilityTheory.cond (gridMeasure P) A := by
  have := empirical_stdGauss_prob (ι := ι)
  set e := empirical_split (ι := ι) (Ωs := Ωs) k₀ with hedef
  set lP := (Measure.pi P).prod (Measure.pi fun _ : {i : Fin n // (i : ℕ) < k₀} => stdGauss ι)
    with hlP
  set lF := (Measure.pi fun _ : {i : Fin n // ¬ (i : ℕ) < k₀} => stdGauss ι).prod (stdGauss ι)
    with hlF
  have he : MeasurePreserving e (gridMeasure P) (lP.prod lF) := empirical_split_mp P k₀
  obtain ⟨S, hS, hSA⟩ := (MeasurableSpace.measurableSet_comap).1 (empirical_past_comap k₀ A hA)
  have hAe : A = e ⁻¹' (S ×ˢ Set.univ) := by
    rw [← hSA]
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    exact Iff.rfl
  have hμA : gridMeasure P A = lP S := by
    rw [hAe, he.measure_preimage (hS.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
  have hlP0 : lP S ≠ 0 := hμA ▸ hA0
  refine ⟨ProbabilityTheory.cond lP S, cond_isProbabilityMeasure hlP0, ?_⟩
  set ν := ProbabilityTheory.cond lP S with hν
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hlP0
  -- the forward map of the reseeded space
  set Φ : GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) →
      Empirical_Past ι n Ωs k₀ × Empirical_Fut ι n k₀ :=
    fun ω' => (ω'.1 0, (fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => ω'.2.1 i, ω'.2.2)) with hΦ
  have hpsi : empirical_psi (ι := ι) (Ωs := Ωs) k₀ = e.symm ∘ Φ := by
    funext ω'
    rw [Function.comp_apply, MeasurableEquiv.eq_symm_apply]
    exact empirical_split_psi k₀ ω'
  have hhi : Measurable fun x : Fin n → ι → ℝ => fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => x i :=
    Measurable.of_eval fun i => measurable_pi_apply (i : Fin n)
  have hΦm : Measurable Φ :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((hhi.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have hmapΦ : (gridMeasure (ι := ι) (fun _ : Fin (n + 1) => ν)).map Φ = ν.prod lF := by
    have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => stdGauss ι)
      (fun i : Fin n => (i : ℕ) < k₀)
    have hhimap : (Measure.pi fun _ : Fin n => stdGauss ι).map
        (fun x : Fin n → ι → ℝ => fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => x i) =
        Measure.pi fun _ : {i : Fin n // ¬ (i : ℕ) < k₀} => stdGauss ι := by
      have h1 : (fun x : Fin n → ι → ℝ => fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => x i) =
          Prod.snd ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ι → ℝ)
            (fun i : Fin n => (i : ℕ) < k₀)) := rfl
      rw [h1, ← Measure.map_map measurable_snd hsplit.measurable, hsplit.map_eq,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hΦeq : Φ = Prod.map (fun s : (Fin (n + 1) → Empirical_Past ι n Ωs k₀) => s 0)
        (Prod.map (fun x : Fin n → ι → ℝ => fun i : {i : Fin n // ¬ (i : ℕ) < k₀} => x i) id) :=
      rfl
    rw [hΦeq]
    unfold gridMeasure
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply 0) (hhi.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hhi measurable_id, hhimap, Measure.map_id,
      (measurePreserving_eval (fun _ : Fin (n + 1) => ν) 0).map_eq]
  have hcond : ProbabilityTheory.cond (gridMeasure P) A = (ν.prod lF).map e.symm := by
    have hμ : gridMeasure P = (lP.prod lF).map e.symm := by
      rw [← he.map_eq, MeasurableEquiv.map_symm_map]
    have hpre : e.symm ⁻¹' A = S ×ˢ Set.univ := by
      rw [hAe]
      exact e.toEquiv.symm_preimage_preimage _
    unfold ProbabilityTheory.cond
    rw [hμA]
    conv_lhs => rw [hμ, MeasurableEquiv.restrict_map, hpre, ← Measure.prod_restrict,
      Measure.restrict_univ]
    rw [hν]
    unfold ProbabilityTheory.cond
    rw [Measure.prod_smul_left, Measure.map_smul]
    exact e.symm.measurable.aemeasurable
  rw [hcond, hpsi, ← Measure.map_map e.symm.measurable hΦm, hmapΦ]

omit [Fintype ι] in
/-- `empirical_psi` maps the past at node `j` of the reseeded space into the past at `j`. -/
private theorem empirical_psi_past (k₀ j : ℕ) :
    Measurable[gridPast (ι := ι) (n := n) (Ωs := fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) j,
      gridPast (ι := ι) (n := n) (Ωs := Ωs) j] (empirical_psi k₀) := by
  set m' := gridPast (ι := ι) (n := n) (Ωs := fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) j
  have hseed : Measurable[m'] fun ω' : GridSpace ι n
      (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) => ω'.1 0 :=
    measurable_iff_comap_le.2 (le_sup_of_le_left (le_iSup₂_of_le 0 (Nat.zero_le _) le_rfl))
  have hdraw : ∀ i : Fin n, (i : ℕ) < j → Measurable[m'] fun ω' : GridSpace ι n
      (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) => ω'.2.1 i := fun i hi =>
    measurable_iff_comap_le.2 (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine sup_le (iSup₂_le fun i _ => ?_) (iSup₂_le fun i hi => ?_)
  · rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    have he : ((fun ω : GridSpace ι n Ωs => ω.1 i) ∘ empirical_psi k₀) =
        (fun p : Empirical_Past ι n Ωs k₀ => p.1 i) ∘ (fun ω' : GridSpace ι n
          (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) => ω'.1 0) := rfl
    rw [he]
    exact measurable_iff_comap_le.1 (((measurable_pi_apply i).comp measurable_fst).comp hseed)
  · rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    by_cases h : (i : ℕ) < k₀
    · have he : ((fun ω : GridSpace ι n Ωs => ω.2.1 i) ∘ empirical_psi k₀) =
          fun ω' : GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) =>
            (ω'.1 0).2 ⟨i, h⟩ := by
        funext ω'
        simp [empirical_psi, h]
      rw [he]
      exact ((measurable_pi_apply (⟨i, h⟩ : {i : Fin n // (i : ℕ) < k₀})).comp
        measurable_snd).comp hseed
    · have he : ((fun ω : GridSpace ι n Ωs => ω.2.1 i) ∘ empirical_psi k₀) =
          fun ω' : GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) => ω'.2.1 i := by
        funext ω'
        simp [empirical_psi, h]
      rw [he]
      exact hdraw i hi

omit [Fintype ι] in
/-- `empirical_psi` is measurable. -/
private theorem empirical_psi_measurable (k₀ : ℕ) :
    Measurable (empirical_psi (ι := ι) (Ωs := Ωs) (n := n) k₀) := by
  have hseed : Measurable fun ω' : GridSpace ι n
      (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) => ω'.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  refine (measurable_fst.comp hseed).prodMk (Measurable.prodMk ?_
    (measurable_snd.comp measurable_snd))
  refine Measurable.of_eval fun i => ?_
  by_cases h : (i : ℕ) < k₀
  · simp only [h, ↓reduceDIte]
    exact ((measurable_pi_apply (⟨i, h⟩ : {i : Fin n // (i : ℕ) < k₀})).comp
      measurable_snd).comp hseed
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

omit [Fintype ι] [∀ k, MeasurableSpace (Ωs k)] in
/-- From node `k₀` on, `empirical_psi` keeps the draws. -/
private theorem empirical_psi_drawAt (k₀ : ℕ)
    (ω' : GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀)) {j : ℕ} (hj : k₀ ≤ j) :
    drawAt (empirical_psi k₀ ω') j = drawAt ω' j := by
  unfold drawAt
  split_ifs with h
  · simp [empirical_psi, show ¬ j < k₀ by omega]
  · rfl

end Reseed


/-! ### The conditional dilation tail -/

/-- Dilation tail conditioned on an event `A` of the past at `k₀`, for matrix primitives whose
coefficients vanish before `k₀`: with both brackets at most `σ²`,
`P(A ∩ {∃ k ≤ n, ‖∑_{j<k} 1_box√v_j ∑_y g_y B_{j,y}‖ > r}) ≤ 2|d|e^{−r²/(2σ²)} P(A)`. -/
private theorem empirical_condDilation {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ x σ r : ℝ) (d : Type) [Fintype d] [DecidableEq d] (k₀ : ℕ)
    (B : ℕ → ι → GridSpace ι n Ωs → Matrix d d ℂ) (A : Set (GridSpace ι n Ωs))
    (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 ≤ r) (hBm : ∀ j y, Measurable[gridPast j] (B j y))
    (hB0 : ∀ j < k₀, ∀ y ω, B j y ω = 0)
    (hcap1 : ∀ ω (w : d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2)
    (hcap2 : ∀ ω (w : d → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
      ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2)
    (hA : MeasurableSet[gridPast k₀] A) :
    gridMeasure P (A ∩ {ω | ∃ k ≤ n, r < empirical_op (∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω)}) ≤
      ENNReal.ofReal (2 * Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * gridMeasure P A := by
  have := empirical_stdGauss_prob (ι := ι)
  have : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by unfold gridMeasure; infer_instance
  have : SecondCountableTopology (Matrix d d ℂ) :=
    inferInstanceAs (SecondCountableTopology (d → d → ℂ))
  set μ := gridMeasure (ι := ι) P with hμ
  have hAm : MeasurableSet A := gridPast_le k₀ _ hA
  by_cases hA0 : μ A = 0
  · rw [hA0, mul_zero]
    exact le_of_le_of_eq (measure_mono Set.inter_subset_left) hA0
  obtain ⟨ν, hν, hmap⟩ := empirical_psi_map P k₀ A hA hA0
  have := hν
  have : IsProbabilityMeasure (gridMeasure (ι := ι) (fun _ : Fin (n + 1) => ν)) := by
    unfold gridMeasure; infer_instance
  -- the sum and the event
  set Ssum : ℕ → GridSpace ι n Ωs → Matrix d d ℂ := fun k ω => ∑ j ∈ Finset.range k,
    ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
      ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B j y ω with hSsum
  set E := {ω : GridSpace ι n Ωs | ∃ k ≤ n, r < empirical_op (Ssum k ω)} with hEdef
  have hSm : ∀ k, Measurable (Ssum k) := by
    intro k
    refine Finset.measurable_sum _ fun j _ => ?_
    have hd := emp_drawAt_measurable (ι := ι) (Ωs := Ωs) j
    refine (Complex.measurable_ofReal.comp (((emp_boxInd_measurable x).comp hd).mul_const _)).smul
      (Finset.measurable_sum _ fun y _ => ?_)
    exact (Complex.measurable_ofReal.comp ((measurable_pi_apply y).comp hd)).smul
      ((hBm j y).mono (gridPast_le j) le_rfl)
  have hE : MeasurableSet E := by
    have : E = ⋃ k, ⋃ (_ : k ≤ n), {ω | r < empirical_op (Ssum k ω)} := by
      ext ω; simp [hEdef]
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (empiricalOp_continuous.measurable.comp (hSm k))
  -- the reseeded space
  set Ψ := empirical_psi (ι := ι) (Ωs := Ωs) (n := n) k₀ with hΨ
  set B' : ℕ → ι → GridSpace ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀) →
      Matrix d d ℂ := fun j y ω' => B j y (Ψ ω') with hB'
  have hdil := grid_dilation ι n (fun _ : Fin (n + 1) => Empirical_Past ι n Ωs k₀)
    (fun _ : Fin (n + 1) => ν) g γ x σ r d B' hγ hσ hr
    (fun j y => (hBm j y).comp (empirical_psi_past k₀ j)) (fun ω' w => hcap1 (Ψ ω') w)
    (fun ω' w => hcap2 (Ψ ω') w)
  have hsub : Ψ ⁻¹' E ⊆ {ω' | ∃ k ≤ n, ∃ w : d → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 ∧
      r ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω' j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω' j y : ℝ) : ℂ) • B' j y ω') *ᵥ w) p‖ ^ 2)} := by
    rintro ω' ⟨k, hk, hrk⟩
    refine ⟨k, hk, ?_⟩
    have heq : Ssum k (Ψ ω') = ∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω' j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω' j y : ℝ) : ℂ) • B' j y ω' := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j < k₀
      · simp [hB', hB0 j hj]
      · rw [hΨ, empirical_psi_drawAt k₀ ω' (not_lt.1 hj)]
    rw [heq] at hrk
    exact empiricalOp_exists_of_lt hr hrk
  have hcond : μ (A ∩ E) = μ A * ProbabilityTheory.cond μ A E := by
    rw [ProbabilityTheory.cond_apply hAm, ← mul_assoc, ENNReal.mul_inv_cancel hA0
      (measure_ne_top _ _), one_mul]
  have hprob : ProbabilityTheory.cond μ A E ≤
      ENNReal.ofReal (2 * Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
    rw [← hmap, Measure.map_apply (empirical_psi_measurable k₀) hE]
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hdil
  calc μ (A ∩ E) = μ A * ProbabilityTheory.cond μ A E := hcond
    _ ≤ μ A * ENNReal.ofReal (2 * Fintype.card d * Real.exp (-r ^ 2 / (2 * σ ^ 2))) :=
        mul_le_mul_right hprob _
    _ = _ := mul_comm _ _

/-- `∑_p ‖((cM)w)_p‖² = c²∑_p ‖(Mw)_p‖²` for real `c`. -/
private theorem emp_smul_sq {d : Type} [Fintype d] (c : ℝ) (M : Matrix d d ℂ) (w : d → ℂ) :
    ∑ p, ‖((((c : ℝ) : ℂ) • M) *ᵥ w) p‖ ^ 2 = c ^ 2 * ∑ p, ‖(M *ᵥ w) p‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-- The weighted noise of line 2 of (6.23) in one block: for deterministic weights `w_j`, a
deterministic block condition and both brackets at most `v` per unit time, the conditional
probability that `‖∑_{j<t} w_j 1_box√v_j ∑_y g_y B_{j,y}‖ > r` at some `t ≤ τ` inside the block
is at most `2|Λ|e^{−r²/(2Kv)}`, where `K` bounds `∑ w_j²Δ_j` over the block. -/
private theorem empirical_gapNoise {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (γ x v Kc r : ℝ) (k₀ : ℕ) (τ : GridSpace (Site l) n Ωs → ℕ)
    (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
    (A : Set (GridSpace (Site l) n Ωs)) (wt : ℕ → ℝ) (cnd : ℕ → Prop) [DecidablePred cnd]
    (hγ : 0 < γ) (hv : 0 < v) (hKc : 0 < Kc) (hr : 0 ≤ r)
    (hτ : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j})
    (hA : MeasurableSet[gridPast k₀] A)
    (hBm : ∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => B j y ω a b)
    (hbr1 : ∀ ω ∈ A, ∀ j < τ ω, ∀ w : Site l → ℂ,
      g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤
        v * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * ∑ p, ‖w p‖ ^ 2)
    (hbr2 : ∀ ω ∈ A, ∀ j < τ ω, ∀ w : Site l → ℂ,
      g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        v * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * ∑ p, ‖w p‖ ^ 2)
    (hweight : ∀ N, ∑ j ∈ Finset.range N, (if cnd j then
      wt j ^ 2 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) ≤ Kc) :
    (gridMeasure P).real (A ∩ {ω | ∃ t, k₀ + t ≤ n ∧ t ≤ τ ω ∧ (∀ j < t, cnd j) ∧
      r < empirical_op (∑ j ∈ Finset.range t, ((wt j : ℝ) : ℂ) •
        (((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω))}) ≤
      2 * Fintype.card (Site l) * Real.exp (-r ^ 2 / (2 * (Kc * v))) *
        (gridMeasure P).real A := by
  classical
  have := empirical_stdGauss_prob (ι := Site l)
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hσsq : 0 < Kc * v := mul_pos hKc hv
  have hσ0 : 0 < Real.sqrt (Kc * v) := Real.sqrt_pos.2 hσsq
  have hσ2 : Real.sqrt (Kc * v) ^ 2 = Kc * v := Real.sq_sqrt hσsq.le
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ,
      B' = fun j' y ω => if k₀ ≤ j' ∧ ω ∈ A ∧ j' - k₀ < τ ω ∧ cnd (j' - k₀) then
        ((wt (j' - k₀) : ℝ) : ℂ) • B (j' - k₀) y ω else 0 := ⟨_, rfl⟩
  have hB'k : ∀ j y ω, B' (k₀ + j) y ω = if ω ∈ A ∧ j < τ ω ∧ cnd j then
      ((wt j : ℝ) : ℂ) • B j y ω else 0 := by
    intro j y ω
    rw [hB']
    simp only [Nat.le_add_right, true_and, Nat.add_sub_cancel_left]
  have hB0 : ∀ j < k₀, ∀ y ω, B' j y ω = 0 := by
    intro j hj y ω
    rw [hB']
    simp only [show ¬ k₀ ≤ j by omega, false_and, ite_false]
  have hB'm : ∀ j' y, Measurable[gridPast j'] (B' j' y) := by
    intro j' y
    by_cases hj : k₀ ≤ j'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
      have he : B' (k₀ + j) y = fun ω => if ω ∈ A ∧ j < τ ω ∧ cnd j then
          ((wt j : ℝ) : ℂ) • B j y ω else 0 := funext fun ω => hB'k j y ω
      rw [he]
      have hset : MeasurableSet[gridPast (k₀ + j)] {ω | ω ∈ A ∧ j < τ ω ∧ cnd j} := by
        have e : {ω | ω ∈ A ∧ j < τ ω ∧ cnd j} = A ∩ ({ω | τ ω ≤ j}ᶜ ∩ {_ω | cnd j}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
        rw [e]
        exact (gridPast_mono (Nat.le_add_right k₀ j) _ hA).inter
          ((hτ j).compl.inter (MeasurableSet.const _))
      have hBj : Measurable[gridPast (k₀ + j)] (B j y) :=
        @Measurable.of_eval _ _ _ (gridPast (k₀ + j)) _ _ fun a =>
          @Measurable.of_eval _ _ _ (gridPast (k₀ + j)) _ _ fun b => hBm j y a b
      exact Measurable.ite hset (hBj.const_smul (((wt j : ℝ) : ℂ))) measurable_const
    · have he : B' j' y = fun _ => 0 := funext fun ω => hB0 j' (by omega) y ω
      rw [he]
      exact measurable_const
  -- the bracket caps
  have hcapgen : ∀ (F : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℂ),
      (∀ (c : ℝ) M, F (((c : ℝ) : ℂ) • M) = ((c : ℝ) : ℂ) • F M) → F 0 = 0 →
      (∀ ω ∈ A, ∀ j < τ ω, ∀ w : Site l → ℂ,
        g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖(F (B j y ω) *ᵥ w) p‖ ^ 2 ≤
          v * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * ∑ p, ‖w p‖ ^ 2) →
      ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range n, g.stepVarN γ j *
        ∑ y, ∑ p, ‖(F (B' j y ω) *ᵥ w) p‖ ^ 2 ≤ Real.sqrt (Kc * v) ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro F hFs hF0 hbr ω w
    have hw0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hterm : ∀ j, g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖(F (B' (k₀ + j) y ω) *ᵥ w) p‖ ^ 2 ≤
        (if cnd j then wt j ^ 2 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) *
          (v * ∑ p, ‖w p‖ ^ 2) := by
      intro j
      simp only [hB'k]
      by_cases hc : ω ∈ A ∧ j < τ ω ∧ cnd j
      · simp only [hc, and_self, ite_true, hFs, emp_smul_sq]
        have h1 := hbr ω hc.1 j hc.2.1 w
        rw [← Finset.mul_sum]
        calc g.stepVarN γ (k₀ + j) * (wt j ^ 2 * ∑ y, ∑ p, ‖(F (B j y ω) *ᵥ w) p‖ ^ 2)
            = wt j ^ 2 * (g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖(F (B j y ω) *ᵥ w) p‖ ^ 2) := by
              ring
          _ ≤ wt j ^ 2 * (v * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
                ∑ p, ‖w p‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = _ := by ring
      · simp only [hc, ite_false, hF0, Matrix.zero_mulVec, Pi.zero_apply, norm_zero]
        have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
          sub_nonneg.2 (emp_time_mono g (Nat.le_succ _))
        have : 0 ≤ (if cnd j then wt j ^ 2 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
            else 0) := by
          split_ifs
          · positivity
          · exact le_rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        positivity
    rw [hσ2]
    rcases le_or_gt k₀ n with hk | hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range k₀, g.stepVarN γ j *
          ∑ y, ∑ p, ‖(F (B' j y ω) *ᵥ w) p‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp [hB0 j (Finset.mem_range.1 hj), hF0]
      rw [h0, zero_add]
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [← Finset.sum_mul]
      calc _ ≤ Kc * (v * ∑ p, ‖w p‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hweight m) (mul_nonneg hv.le hw0)
        _ = _ := by ring
    · have h0 : ∑ j ∈ Finset.range n, g.stepVarN γ j *
          ∑ y, ∑ p, ‖(F (B' j y ω) *ᵥ w) p‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          simp [hB0 j (lt_trans (Finset.mem_range.1 hj) hk), hF0]
      rw [h0]
      positivity
  have hcap1 := hcapgen id (fun _ _ => rfl) rfl hbr1
  have hcap2 := hcapgen (fun M => Mᴴ) (fun c M => by
    simp [Matrix.conjTranspose_smul]) (Matrix.conjTranspose_zero) hbr2
  have hdil := empirical_condDilation P g γ x (Real.sqrt (Kc * v)) r (Site l) k₀ B' A hγ hσ0 hr
    hB'm hB0 (fun ω w => hcap1 ω w) (fun ω w => hcap2 ω w) hA
  rw [hσ2] at hdil
  -- the event inclusion
  have hsub : A ∩ {ω | ∃ t, k₀ + t ≤ n ∧ t ≤ τ ω ∧ (∀ j < t, cnd j) ∧
      r < empirical_op (∑ j ∈ Finset.range t, ((wt j : ℝ) : ℂ) •
        (((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω))} ⊆
      A ∩ {ω | ∃ k ≤ n, r < empirical_op (∑ j ∈ Finset.range k,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B' j y ω)} := by
    rintro ω ⟨hωA, t, htn, htτ, hcnd, hlt⟩
    refine ⟨hωA, k₀ + t, htn, ?_⟩
    rw [Finset.sum_range_add]
    have h0 : ∑ j ∈ Finset.range k₀,
        ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B' j y ω = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [hB0 j (Finset.mem_range.1 hj)]
    rw [h0, zero_add]
    convert hlt using 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hc : ω ∈ A ∧ j < τ ω ∧ cnd j :=
      ⟨hωA, by have := Finset.mem_range.1 hj; omega, hcnd j (Finset.mem_range.1 hj)⟩
    simp only [hB'k, hc, and_self, ite_true]
    rw [smul_comm (((wt j : ℝ) : ℂ))]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  have hfin : gridMeasure P (A ∩ {ω | ∃ k ≤ n, r < empirical_op (∑ j ∈ Finset.range k,
      ((boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B' j y ω)}) ≠ ⊤ := measure_ne_top _ _
  refine (measureReal_mono hsub hfin).trans ?_
  have hc0 : 0 ≤ 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-r ^ 2 / (2 * (Kc * v))) := by
    positivity
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hdil
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at this

/-- One real entry of the weighted second chaos of line 2 of (6.23): for deterministic weights
`|w_j| ≤ W` and martingale increments `|F_j| ≤ c_j` with `∑ c_j² ≤ S`, the conditional
probability that `|∑_{j<k} w_jF_j| ≥ r` at some `k ≤ n` is at most `2e^{−r²/(2W²S)}`. -/
private theorem empirical_gapEntry {ι : Type} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k₀ : ℕ) (F : ℕ → GridSpace ι n Ωs → ℝ) (c wt : ℕ → ℝ) (A : Set (GridSpace ι n Ωs))
    {W S r : ℝ} (hFm : ∀ j, Measurable[gridPast (k₀ + j + 1)] (F j))
    (hF0 : ∀ j, (gridMeasure P)[F j | gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0)
    (hFc : ∀ j ω, |F j ω| ≤ c j) (hwt : ∀ j, |wt j| ≤ W)
    (hS : ∑ j ∈ Finset.range n, c j ^ 2 ≤ S) (hA : MeasurableSet[gridPast k₀] A) (hr : 0 < r) :
    (gridMeasure P).real (A ∩ {ω | ∃ k ≤ n, r ≤ |∑ j ∈ Finset.range k, wt j * F j ω|}) ≤
      2 * Real.exp (-r ^ 2 / (2 * (W ^ 2 * S))) * (gridMeasure P).real A := by
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwt 0)
  refine emp_condAzuma P k₀ n (fun k ω => ∑ j ∈ Finset.range k, wt j * F j ω)
    (fun j => W * c j) A (fun k => ?_) (fun ω => by simp) (fun j ω => ?_) (fun j => ?_) hA
    ?_ hr
  · exact Finset.measurable_sum _ fun j hj =>
      ((hFm j).mono (gridPast_mono (by have := Finset.mem_range.1 hj; omega)) le_rfl).const_mul _
  · simp only [Finset.sum_range_succ, add_sub_cancel_left, abs_mul]
    exact mul_le_mul (hwt j) (hFc j ω) (abs_nonneg _) hW
  · have e : (fun ω => (∑ i ∈ Finset.range (j + 1), wt i * F i ω) -
        ∑ i ∈ Finset.range j, wt i * F i ω) = wt j • F j := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [e]
    refine (condExp_smul (wt j) (F j) _).trans ?_
    filter_upwards [hF0 j] with ω hω
    simp [hω]
  · calc ∑ j ∈ Finset.range n, (W * c j) ^ 2 = W ^ 2 * ∑ j ∈ Finset.range n, c j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ W ^ 2 * S := mul_le_mul_of_nonneg_left hS (sq_nonneg _)

/-- The weight bound of one noise block of line 2 of (6.23): for weights
`0 ≤ w_j ≤ e^{s_{j+1} − s_0 + 1/8}` and steps at most `1/16`,
`∑_{j < N, s_j − s_0 < i + 1} w_j²Δ_j ≤ 2e^{2(i+1)}`. -/
private theorem empirical_gapWeight {n : ℕ} (g : GridNodes n) (k₀ i : ℕ) {Ng : ℝ}
    (hN4 : (Ng ^ 4)⁻¹ ≤ 1 / 16)
    (hΔδ : ∀ j, gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) ≤ (Ng ^ 4)⁻¹)
    (wt : ℕ → ℝ) (hw0 : ∀ j, 0 ≤ wt j)
    (hw : ∀ j, wt j ≤ Real.exp ((gridTime g (k₀ + (j + 1)) - gridTime g k₀) + 1 / 8)) (N : ℕ) :
    ∑ j ∈ Finset.range N, (if gridTime g (k₀ + j) - gridTime g k₀ < (i : ℝ) + 1 then
      wt j ^ 2 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) ≤
      2 * Real.exp (2 * ((i : ℝ) + 1)) := by
  classical
  set cnd : ℕ → Prop := fun j => gridTime g (k₀ + j) - gridTime g k₀ < (i : ℝ) + 1 with hcnd
  set Δ : ℕ → ℝ := fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) with hΔdef
  have hΔ0 : ∀ j, 0 ≤ Δ j := fun j => sub_nonneg.2 (emp_time_mono g (Nat.le_succ _))
  set S : ℕ → ℝ := fun j => gridTime g (k₀ + j) - gridTime g k₀ with hSdef
  have hSm : Monotone S := fun a b hab => by
    simp only [hSdef]; linarith [emp_time_mono g (show k₀ + a ≤ k₀ + b by omega)]
  have hSd : ∀ j, S (j + 1) - S j = Δ j := fun j => by
    simp only [hSdef, hΔdef, ← add_assoc]; ring
  have hterm : ∀ j, (if cnd j then
      wt j ^ 2 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) ≤
      Real.exp (3 / 8) *
        (if cnd j then Real.exp (2 * S j) * (S (j + 1) - S j) else 0) := by
    intro j
    split_ifs with hc
    · rw [hSd]
      have h1 : wt j ^ 2 ≤ Real.exp (3 / 8) * Real.exp (2 * S j) := by
        have hw2 := pow_le_pow_left₀ (hw0 j) (hw j) 2
        refine hw2.trans ?_
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : S (j + 1) = S j + Δ j := by linarith [hSd j]
        have hS1 : gridTime g (k₀ + (j + 1)) - gridTime g k₀ = S (j + 1) := rfl
        rw [hS1, this]
        push_cast
        linarith [hΔδ j, hN4]
      exact (mul_le_mul_of_nonneg_right h1 (hΔ0 j)).trans (le_of_eq (by ring))
    · simp
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum]
  have hriem := emp_riemann S hSm two_pos (Real.exp_pos (2 * ((i : ℝ) + 1) + 1 / 8)).le
    cnd (fun j hj => by
      refine Real.exp_le_exp.2 ?_
      have : S (j + 1) = S j + Δ j := by linarith [hSd j]
      have hj' : S j < (i : ℝ) + 1 := hj
      rw [this]
      linarith [hΔδ j, hN4]) N
  calc Real.exp (3 / 8) * ∑ j ∈ Finset.range N,
        (if cnd j then Real.exp (2 * S j) * (S (j + 1) - S j) else 0)
      ≤ Real.exp (3 / 8) * (Real.exp (2 * ((i : ℝ) + 1) + 1 / 8) / 2) :=
        mul_le_mul_of_nonneg_left hriem (Real.exp_pos _).le
    _ = Real.exp (2 * ((i : ℝ) + 1)) * (Real.exp (1 / 2) / 2) := by
        rw [Real.exp_add, show (1 / 2 : ℝ) = 3 / 8 + 1 / 8 by norm_num, Real.exp_add]
        ring
    _ ≤ Real.exp (2 * ((i : ℝ) + 1)) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
        have := Real.exp_one_lt_d9
        linarith
    _ = _ := by ring

/-- One square of line 1 of (6.23): for a fixed corner `o` and side `R ≥ 1`, the cut
`θ = K²(p/𝔪)R²` is crossed by `‖1_U X‖²` at some node `t ≤ τ` with `ρ₀ℓ_t ≤ R` with conditional
probability at most `4e^{−(D+3)p}`. -/
private theorem empirical_line1_square (Cs ρ₀ D K2 p : ℝ) (hCs : 0 < Cs) (hρ₀ : 0 < ρ₀)
    (hD : 0 < D) (hK2ge : 24 * Cs ≤ K2) (hK2 : K2 * ρ₀ ^ 2 = 8 * Cs * (D + 3))
    {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    (γ m x Ng : ℝ) (k₀ : ℕ) (X : GridSpace (Site l) n Ωs → ℕ → Site l → ℂ)
    (τ : GridSpace (Site l) n Ωs → ℕ) (dr dd ee : ℕ → GridSpace (Site l) n Ωs → ℝ)
    (a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ) (ddc : ℕ → ℝ)
    (A : Set (GridSpace (Site l) n Ωs)) (o : Site l) (R : ℕ) (hR : 1 ≤ R)
    (hγ : 0 < γ) (hm0 : 0 < m) (hmN : m ≤ Ng) (hN1 : 1 ≤ Ng) (hp1 : 1 ≤ p) (hpN : p ≤ Ng)
    (hKp : K2 * (p / m) ≤ 1) (hD3 : D + 3 ≤ 12 * Cs ^ 2 * Ng) (hNCs : 1 ≤ 5 * Cs * Ng)
    (htime : gridTime g n - gridTime g k₀ ≤ p)
    (hτ : ∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) (hτn : ∀ ω, k₀ + τ ω ≤ n)
    (hA : MeasurableSet[gridPast k₀] A) (hX0 : ∀ ω, X ω 0 = 0)
    (hXm : ∀ j b, Measurable[gridPast (k₀ + j)] fun ω => X ω j b)
    (ham : ∀ j y, Measurable[gridPast (k₀ + j)] fun ω => a j ω y)
    (hddm : ∀ j, Measurable[gridPast (k₀ + j + 1)] (dd j))
    (hdd0 : ∀ j, (gridMeasure P)[dd j | gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0)
    (hddc : ∀ j ω, |dd j ω| ≤ ddc j) (hddsum : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ (Ng ^ 16)⁻¹)
    (hstep : ∀ ω ∈ A, ∀ j < τ ω, ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R →
        (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω +
              boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
                (∑ y, a j ω y * drawAt ω (k₀ + j) y) + dd j ω + ee j ω ∧
          |dr j ω| ≤
            Cs * ((R : ℝ) ^ 2 + Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R) / m ∧
          g.stepVarN γ (k₀ + j) * ∑ y, a j ω y ^ 2 ≤
            Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * ellAt m (gridTime g (k₀ + j)) ^ 2 /
              m * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)))
    (hee : ∀ ω ∈ A, ∑ j ∈ Finset.range (τ ω), |ee j ω| ≤ (Ng ^ 16)⁻¹) :
    (gridMeasure P).real (A ∩ {ω | ∃ t ≤ τ ω,
      ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
        K2 * (p / m) * (R : ℝ) ^ 2 < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2}) ≤
      4 * Real.exp (-(D + 3) * p) * (gridMeasure P).real A := by
  classical
  have := empirical_stdGauss_prob (ι := Site l)
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hNg0 : 0 < Ng := by linarith
  have hK2pos : 0 < K2 := by linarith
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hθ0 : 0 < K2 * (p / m) * (R : ℝ) ^ 2 := by positivity
  have hθR : K2 * (p / m) * (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hKp (sq_nonneg (R : ℝ))
    rwa [one_mul] at this
  have hell : ∀ {i j : ℕ}, i ≤ j → ellAt m (gridTime g i) ≤ ellAt m (gridTime g j) := fun hij => by
    unfold ellAt
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by linarith [emp_time_mono g hij])) hm0.le
  have hZm : ∀ j, Measurable[gridPast (k₀ + j)]
      fun ω => ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 := fun j =>
    Finset.measurable_sum _ fun b _ => (measurable_norm.pow_const 2).comp (hXm j b)
  -- the truncated coefficients, indexed by absolute nodes
  obtain ⟨at', hat'⟩ : ∃ at' : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ, at' = fun j' ω y =>
      if k₀ ≤ j' then (if ω ∈ A ∧ j' - k₀ < τ ω ∧
        ∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j' - k₀) b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
        ρ₀ * ellAt m (gridTime g (k₀ + (j' - k₀) + 1)) ≤ R then a (j' - k₀) ω y else 0)
      else 0 := ⟨_, rfl⟩
  have hat_k : ∀ j ω y, at' (k₀ + j) ω y = if ω ∈ A ∧ j < τ ω ∧
      ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
      ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then a j ω y else 0 := by
    intro j ω y
    rw [hat']
    simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
  have hatm : ∀ j' y, Measurable[gridPast j'] fun ω => at' j' ω y := by
    intro j' y
    by_cases hj : k₀ ≤ j'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
      simp only [hat_k]
      have hset : MeasurableSet[gridPast (k₀ + j)] {ω | ω ∈ A ∧ j < τ ω ∧
          ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
          ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R} := by
        have he : {ω | ω ∈ A ∧ j < τ ω ∧
            ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
            ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R} =
            A ∩ ({ω | τ ω ≤ j}ᶜ ∩ ({ω | ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤
              K2 * (p / m) * (R : ℝ) ^ 2} ∩
                {_ω | ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R})) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_le]
        rw [he]
        exact (gridPast_mono (Nat.le_add_right k₀ j) _ hA).inter ((hτ j).compl.inter
          ((measurableSet_le (hZm j) measurable_const).inter (MeasurableSet.const _)))
      exact Measurable.ite hset (ham j y) measurable_const
    · rw [hat']
      simp only [hj, ite_false]
      exact measurable_const
  -- the bracket cap of the truncated noise
  set σsq : ℝ := Cs * (K2 * (p / m) * (R : ℝ) ^ 2) / m * ((R : ℝ) ^ 2 / ρ₀ ^ 2) with hσsq
  have hσsq0 : 0 < σsq := by positivity
  set σ : ℝ := Real.sqrt σsq with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσsq0
  have hσ2 : σ ^ 2 = σsq := Real.sq_sqrt hσsq0.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun i => if i = 0 then k₀ else max k₀ n := ⟨_, rfl⟩
  have hu0 : u 0 = k₀ := by rw [hu]; rfl
  have hu1 : u 1 = max k₀ n := by rw [hu]; rfl
  have humono : Monotone u := by
    intro i j hij
    rw [hu]
    simp only
    split_ifs <;> omega
  have hcap : ∀ i < (1 : ℕ), ∀ ω, ∑ j' ∈ Finset.Ico (u i) (u (i + 1)),
      g.stepVarN γ j' * ∑ y, at' j' ω y ^ 2 ≤ σ ^ 2 := by
    intro i hi ω
    obtain rfl : i = 0 := by omega
    rw [zero_add, hu0, hu1, Finset.sum_Ico_eq_sum_range, hσ2]
    have hterm : ∀ j, g.stepVarN γ (k₀ + j) * ∑ y, at' (k₀ + j) ω y ^ 2 ≤
        Cs * (K2 * (p / m) * (R : ℝ) ^ 2) / m *
          (m ^ 2 * (if ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then
            Real.exp (1 * gridTime g (k₀ + j)) *
              (gridTime g (k₀ + (j + 1)) - gridTime g (k₀ + j)) else 0)) := by
      intro j
      have e1 : gridTime g (k₀ + (j + 1)) = gridTime g (k₀ + j + 1) := rfl
      have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
        sub_nonneg.2 (emp_time_mono g (Nat.le_succ _))
      simp only [hat_k, e1]
      by_cases hc : ω ∈ A ∧ j < τ ω ∧
          ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ K2 * (p / m) * (R : ℝ) ^ 2 ∧
          ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R
      · simp only [hc, and_self, ite_true]
        have h1 := (hstep ω hc.1 j hc.2.1 hc.2.2.2).2.2
        have hell2 : ellAt m (gridTime g (k₀ + j)) ^ 2 =
            m ^ 2 * Real.exp (1 * gridTime g (k₀ + j)) := by
          unfold ellAt
          rw [mul_pow, ← Real.exp_natCast_mul, one_mul]
          congr 2
          push_cast
          ring
        refine h1.trans ?_
        calc Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * ellAt m (gridTime g (k₀ + j)) ^ 2 /
              m * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))
            = Cs * (m ^ 2 * Real.exp (1 * gridTime g (k₀ + j))) / m *
                (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
                  (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) := by rw [hell2]; ring
          _ ≤ Cs * (m ^ 2 * Real.exp (1 * gridTime g (k₀ + j))) / m *
                (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
                  (K2 * (p / m) * (R : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hc.2.2.1 (by positivity)
          _ = _ := by ring
      · simp only [hc, ite_false]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        have : 0 ≤ (if ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then
            Real.exp (1 * gridTime g (k₀ + j)) *
              (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) := by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le hΔ
          · exact le_rfl
        positivity
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hriem := emp_riemann (fun j => gridTime g (k₀ + j))
      (fun i j hij => emp_time_mono g (by omega)) one_pos
      (show (0 : ℝ) ≤ (R : ℝ) ^ 2 / (ρ₀ ^ 2 * m ^ 2) by positivity)
      (fun j => ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R) (fun j hj => by
        have h2 : (ρ₀ * ellAt m (gridTime g (k₀ + j + 1))) ^ 2 ≤ (R : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by unfold ellAt; positivity) hj 2
        rw [le_div_iff₀ (by positivity), one_mul]
        have he : (ρ₀ * ellAt m (gridTime g (k₀ + j + 1))) ^ 2 =
            Real.exp (gridTime g (k₀ + (j + 1))) * (ρ₀ ^ 2 * m ^ 2) := by
          unfold ellAt
          rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
          push_cast
          ring_nf
        linarith) (max k₀ n - k₀)
    have h3 : m ^ 2 * ∑ j ∈ Finset.range (max k₀ n - k₀),
        (if ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R then
          Real.exp (1 * gridTime g (k₀ + j)) *
            (gridTime g (k₀ + (j + 1)) - gridTime g (k₀ + j)) else 0) ≤
        (R : ℝ) ^ 2 / ρ₀ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hriem (sq_nonneg m)).trans (le_of_eq ?_)
      field_simp
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hA' : MeasurableSet[gridPast (u 0)] A := by rw [hu0]; exact hA
  have hnoise := grid_condUnitMax (Site l) n Ωs P g γ x σ (K2 * (p / m) * (R : ℝ) ^ 2 / 2) 1 u
    at' A hγ hσ0 (by positivity) humono hatm hcap hA'
  have hexp : -(K2 * (p / m) * (R : ℝ) ^ 2 / 2) ^ 2 / (2 * σ ^ 2) = -(D + 3) * p := by
    rw [hσ2, hσsq]
    have hρ2 : ρ₀ ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination -hK2
  rw [hexp] at hnoise
  -- the second chaos
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → GridSpace (Site l) n Ωs → ℝ,
      Y = fun j ω => ∑ i ∈ Finset.range j, dd i ω := ⟨_, rfl⟩
  have hYm : ∀ j, Measurable[gridPast (k₀ + j)] (Y j) := fun j => by
    rw [hY]
    exact Finset.measurable_sum _ fun i hi =>
      (hddm i).mono (gridPast_mono (by have := Finset.mem_range.1 hi; omega)) le_rfl
  have hYinc : ∀ j ω, Y (j + 1) ω - Y j ω = dd j ω := fun j ω => by
    simp only [hY, Finset.sum_range_succ, add_sub_cancel_left]
  have hraz : 0 < 5 * Cs / Ng := by positivity
  have hazuma := emp_condAzuma P k₀ n Y ddc A hYm (fun ω => by simp [hY])
    (fun j ω => by rw [hYinc]; exact hddc j ω)
    (fun j => by
      have : (fun ω => Y (j + 1) ω - Y j ω) = dd j := funext fun ω => hYinc j ω
      rw [this]; exact hdd0 j) hA hddsum hraz
  have hazexp : Real.exp (-(5 * Cs / Ng) ^ 2 / (2 * (Ng ^ 16)⁻¹)) ≤
      Real.exp (-(D + 3) * p) := by
    refine Real.exp_le_exp.2 ?_
    have he : (5 * Cs / Ng) ^ 2 / (2 * (Ng ^ 16)⁻¹) = 25 * Cs ^ 2 * Ng ^ 14 / 2 := by
      field_simp
      ring
    rw [neg_div, he, neg_mul, neg_le_neg_iff]
    have h14 : Ng ^ 2 ≤ Ng ^ 14 := pow_le_pow_right₀ hN1 (by norm_num)
    have hpD : (D + 3) * p ≤ (D + 3) * Ng := mul_le_mul_of_nonneg_left hpN (by linarith)
    have h1 : (D + 3) * Ng ≤ 12 * Cs ^ 2 * Ng * Ng := mul_le_mul_of_nonneg_right hD3 (by linarith)
    have h2 : 12 * Cs ^ 2 * Ng ^ 2 ≤ 12 * Cs ^ 2 * Ng ^ 14 :=
      mul_le_mul_of_nonneg_left h14 (by positivity)
    have h3 : 0 ≤ Cs ^ 2 * Ng ^ 14 := by positivity
    have e : 12 * Cs ^ 2 * Ng * Ng = 12 * Cs ^ 2 * Ng ^ 2 := by ring
    linarith
  set θ := K2 * (p / m) * (R : ℝ) ^ 2 with hθ
  -- the decomposition
  have hsub : A ∩ {ω | ∃ t ≤ τ ω, ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
      θ < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2} ⊆
      (A ∩ {ω | ∃ i < (1 : ℕ), ∃ k, u i ≤ k ∧ k ≤ u (i + 1) ∧ θ / 2 ≤
        |∑ j ∈ Finset.Ico (u i) k, boxInd x (drawAt ω j) * Real.sqrt (g.stepVarN γ j) *
          ∑ y, at' j ω y * drawAt ω j y|}) ∪ (A ∩ {ω | ∃ j ≤ n, 5 * Cs / Ng ≤ |Y j ω|}) := by
    rintro ω ⟨hωA, hex⟩
    obtain ⟨htsτ, htsR, htsZ⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ θ := by
      intro j hj
      have h := Nat.find_min hex hj
      by_contra hc
      exact h ⟨by omega, le_trans (mul_le_mul_of_nonneg_left (hell (by omega)) hρ₀.le) htsR,
        not_le.1 hc⟩
    have helig : ∀ j < Nat.find hex, ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R := fun j hj =>
      le_trans (mul_le_mul_of_nonneg_left (hell (show k₀ + j + 1 ≤ k₀ + Nat.find hex by omega))
        hρ₀.le) htsR
    generalize Nat.find hex = ts at htsτ htsR htsZ hmin helig
    have hZ0 : ∑ b ∈ sqrW o.1 o.2 R, ‖X ω 0 b‖ ^ 2 = 0 := by simp [hX0]
    have htel : ∑ b ∈ sqrW o.1 o.2 R, ‖X ω ts b‖ ^ 2 = ∑ j ∈ Finset.range ts,
        ((∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) := by
      rw [Finset.sum_range_sub (fun j => ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2), hZ0, sub_zero]
    have hinc : ∀ j ∈ Finset.range ts,
        (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω +
            boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
              (∑ y, a j ω y * drawAt ω (k₀ + j) y) + dd j ω + ee j ω := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      exact (hstep ω hωA j (by omega) (helig j hj')).1
    rw [Finset.sum_congr rfl hinc, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at htel
    have hSDD : ∑ j ∈ Finset.range ts, dd j ω = Y ts ω := by rw [hY]
    -- the drift
    have hSDb : |∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω|
        ≤ 2 * Cs * p * (R : ℝ) ^ 2 / m := by
      have hdr : ∀ j ∈ Finset.range ts, |dr j ω| ≤ 2 * Cs * (R : ℝ) ^ 2 / m := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have h1 := (hstep ω hωA j (by omega) (helig j hj')).2.1
        have hsq : Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) ≤ R := by
          calc Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) ≤ Real.sqrt θ :=
                Real.sqrt_le_sqrt (hmin j hj')
            _ ≤ Real.sqrt ((R : ℝ) ^ 2) := Real.sqrt_le_sqrt hθR
            _ = R := Real.sqrt_sq (by positivity)
        refine h1.trans ?_
        rw [div_le_div_iff_of_pos_right hm0]
        have : Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R ≤ (R : ℝ) * R :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        refine (mul_le_mul_of_nonneg_left (add_le_add_right this _) hCs.le).trans (le_of_eq ?_)
        ring
      have htime' : ∑ j ∈ Finset.range ts,
          (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) ≤ p := by
        have h1 : ∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) =
            gridTime g (k₀ + ts) - gridTime g k₀ := by
          have := Finset.sum_range_sub (fun j => gridTime g (k₀ + j)) ts
          simpa [add_assoc] using this
        rw [h1]
        have := emp_time_le_last g (k₀ + ts)
        linarith
      calc _ ≤ ∑ j ∈ Finset.range ts,
            |(gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) *
              (2 * Cs * (R : ℝ) ^ 2 / m) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hΔ : 0 ≤ gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) :=
              sub_nonneg.2 (emp_time_mono g (Nat.le_succ _))
            rw [abs_mul, abs_of_nonneg hΔ]
            exact mul_le_mul_of_nonneg_left (hdr j hj) hΔ
        _ = (∑ j ∈ Finset.range ts, (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) *
              (2 * Cs * (R : ℝ) ^ 2 / m) := by rw [Finset.sum_mul]
        _ ≤ p * (2 * Cs * (R : ℝ) ^ 2 / m) :=
            mul_le_mul_of_nonneg_right htime' (by positivity)
        _ = 2 * Cs * p * (R : ℝ) ^ 2 / m := by ring
    have hSEb : |∑ j ∈ Finset.range ts, ee j ω| ≤ (Ng ^ 16)⁻¹ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (hee ω hωA)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htsτ)
        fun _ _ _ => abs_nonneg _
    -- the noise in absolute nodes
    have hSN' : ∑ j ∈ Finset.Ico (u 0) (k₀ + ts), boxInd x (drawAt ω j) *
        Real.sqrt (g.stepVarN γ j) * ∑ y, at' j ω y * drawAt ω j y =
        ∑ j ∈ Finset.range ts, boxInd x (drawAt ω (k₀ + j)) *
          Real.sqrt (g.stepVarN γ (k₀ + j)) * (∑ y, a j ω y * drawAt ω (k₀ + j) y) := by
      rw [hu0, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hc : ω ∈ A ∧ j < τ ω ∧ ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 ≤ θ ∧
          ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R :=
        ⟨hωA, by omega, hmin j hj', helig j hj'⟩
      simp only [hat_k, hc, and_self, ite_true]
    -- the thresholds
    have hthr : 5 * Cs / Ng + (Ng ^ 16)⁻¹ ≤ θ / 2 - 2 * Cs * p * (R : ℝ) ^ 2 / m := by
      have hpR : 1 ≤ p * (R : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hR1)
      have h2 : 10 * Cs * (p * (R : ℝ) ^ 2) / m ≤ θ / 2 - 2 * Cs * p * (R : ℝ) ^ 2 / m := by
        have e : θ / 2 - 2 * Cs * p * (R : ℝ) ^ 2 / m =
            (K2 / 2 - 2 * Cs) * (p * (R : ℝ) ^ 2) / m := by
          rw [hθ]; field_simp
        rw [e]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hm0.le
      have h3 : 10 * Cs / Ng ≤ 10 * Cs * (p * (R : ℝ) ^ 2) / m := by
        rw [div_le_div_iff₀ (by linarith) hm0]
        have e1 := mul_le_mul_of_nonneg_left hmN (show 0 ≤ 10 * Cs by positivity)
        have e2 := mul_le_mul_of_nonneg_left hpR (show 0 ≤ 10 * Cs * Ng by positivity)
        linarith
      have h4 : (Ng ^ 16)⁻¹ ≤ 5 * Cs / Ng := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
        have h15 : Ng ≤ Ng ^ 15 := by
          calc Ng = Ng ^ 1 := (pow_one Ng).symm
            _ ≤ Ng ^ 15 := pow_le_pow_right₀ hN1 (by norm_num)
        have e : 5 * Cs * Ng ^ 16 = Ng ^ 15 * (5 * Cs * Ng) := by ring
        rw [e]
        exact h15.trans (le_mul_of_one_le_right (by positivity) hNCs)
      have : 10 * Cs / Ng = 5 * Cs / Ng + 5 * Cs / Ng := by ring
      linarith
    by_cases hcase : θ / 2 ≤ ∑ j ∈ Finset.range ts, boxInd x (drawAt ω (k₀ + j)) *
        Real.sqrt (g.stepVarN γ (k₀ + j)) * (∑ y, a j ω y * drawAt ω (k₀ + j) y)
    · refine Or.inl ⟨hωA, 0, one_pos, k₀ + ts, by rw [hu0]; omega, ?_, ?_⟩
      · rw [zero_add, hu1]
        have := hτn ω
        omega
      · rw [hSN']
        exact hcase.trans (le_abs_self _)
    · refine Or.inr ⟨hωA, ts, by have := hτn ω; omega, ?_⟩
      rw [← hSDD]
      have h1 := neg_abs_le (∑ j ∈ Finset.range ts,
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω)
      have h2 := le_abs_self (∑ j ∈ Finset.range ts, ee j ω)
      have h3 := not_le.1 hcase
      have h4 := le_abs_self (∑ j ∈ Finset.range ts,
        (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr j ω)
      rw [htel] at htsZ
      refine le_trans ?_ (le_abs_self _)
      linarith
  -- the two events together
  have hA0 : 0 ≤ (gridMeasure P).real A := measureReal_nonneg
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  calc _ ≤ 2 * (1 : ℕ) * Real.exp (-(D + 3) * p) * (gridMeasure P).real A +
        2 * Real.exp (-(D + 3) * p) * (gridMeasure P).real A := by
        refine add_le_add hnoise (hazuma.trans ?_)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hazexp (by norm_num)) hA0
    _ = 4 * Real.exp (-(D + 3) * p) * (gridMeasure P).real A := by push_cast; ring


/-- Line 1 of (6.23) on the node grid, in the jump-subtracted form: for the
continuous part `X` of (B3-3-78) with the drift and bracket rates (B3-3-79) of `‖1_U X‖²` on
every eligible square, and the window `ρ₀ℓ ≤ L` at the nodes up to `τ`, outside conditional
probability `V^{−D}`, `‖1_U X_t‖₂ ≤ C_{*,D}√(p/𝔪) R` at every node `t ≤ τ` and every square `U` of
side `R ≥ ρ₀ℓ_t`. -/
theorem spatial_empiricalLine (Cs ρ₀ D : ℝ) (hCs : 0 < Cs) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1)
    (hD : 0 < D) :
    ∃ CD cvol N0 : ℝ, 0 < CD ∧ 0 < cvol ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (γ m x Ng : ℝ) (k₀ : ℕ)
      (X : GridSpace (Site l) n Ωs → ℕ → Site l → ℂ) (τ : GridSpace (Site l) n Ωs → ℕ)
      (dr dd ee : Site l → ℕ → ℕ → GridSpace (Site l) n Ωs → ℝ)
      (a : Site l → ℕ → ℕ → GridSpace (Site l) n Ωs → Site l → ℝ) (ddc : ℕ → ℝ)
      (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → m = 1 / γ → m ≤ Ng → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → 1 ≤ x →
      1 + Real.log ((l : ℝ) ^ 2) ≤ cvol * m →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ ω ∈ A, ∀ j < τ ω, ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ l) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A → (∀ ω, X ω 0 = 0) →
      (∀ j b, Measurable[gridPast (k₀ + j)] fun ω => X ω j b) →
      (∀ o R j y, Measurable[gridPast (k₀ + j)] fun ω => a o R j ω y) →
      (∀ o R j, Measurable[gridPast (k₀ + j + 1)] (dd o R j)) →
      (∀ o R j, (gridMeasure P)[dd o R j | gridPast (k₀ + j)] =ᵐ[gridMeasure P] 0) →
      (∀ o R j ω, |dd o R j ω| ≤ ddc j) → ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ Ng ^ (-16 : ℝ) →
      (∀ ω ∈ A, ∀ (o : Site l) (R : ℕ), ∀ j < τ ω,
        ρ₀ * ellAt m (gridTime g (k₀ + j + 1)) ≤ R →
        (∑ b ∈ sqrW o.1 o.2 R, ‖X ω (j + 1) b‖ ^ 2) - ∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2 =
            (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * dr o R j ω +
              boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) *
                (∑ y, a o R j ω y * drawAt ω (k₀ + j) y) + dd o R j ω + ee o R j ω ∧
          |dr o R j ω| ≤
            Cs * ((R : ℝ) ^ 2 + Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * R) / m ∧
          g.stepVarN γ (k₀ + j) * ∑ y, a o R j ω y ^ 2 ≤
            Cs * (∑ b ∈ sqrW o.1 o.2 R, ‖X ω j b‖ ^ 2) * ellAt m (gridTime g (k₀ + j)) ^ 2 /
              m * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j))) →
      (∀ ω ∈ A, ∀ o R, ∑ j ∈ Finset.range (τ ω), |ee o R j ω| ≤ Ng ^ (-16 : ℝ)) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, ∃ (o : Site l) (R : ℕ),
        ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
        CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) / m) * R <
          Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2)} D := by
  set K2 : ℝ := 8 * Cs * (D + 3) / ρ₀ ^ 2 with hK2
  have hK2pos : 0 < K2 := by positivity
  have hK2ge : 24 * Cs ≤ K2 := by
    rw [hK2, le_div_iff₀ (by positivity)]
    have hρ2 : ρ₀ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨Real.sqrt K2, 1 / K2, max 1 (max (1 / (5 * Cs)) ((D + 3) / (12 * Cs ^ 2))),
    Real.sqrt_pos.2 hK2pos, by positivity, ?_⟩
  intro l _ n Ωs _ P _ g γ m x Ng k₀ X τ dr dd ee a ddc A hγ hγ1 hm hmN hN0 hlN hx hp htime hwin
    hτ hτn hA hX0 hXm ham hddm hdd0 hddc hddsum hstep hee
  have := empirical_stdGauss_prob (ι := Site l)
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  -- sizes
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  set p : ℝ := 1 + Real.log ((l : ℝ) ^ 2) with hpdef
  have hp1 : 1 ≤ p := by have := Real.log_nonneg hV1; linarith
  have hm0 : 0 < m := by rw [hm]; positivity
  have hN1 : 1 ≤ Ng := le_trans (le_max_left _ _) hN0
  have hNg0 : 0 < Ng := by linarith
  have hNCs : 1 / (5 * Cs) ≤ Ng := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hND : (D + 3) / (12 * Cs ^ 2) ≤ Ng :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
  have hpN : p ≤ Ng := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (l : ℝ) ^ 2)
    linarith
  have hKp : K2 * (p / m) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hm0]
    have h1 : K2 * p ≤ K2 * (1 / K2 * m) := mul_le_mul_of_nonneg_left hp hK2pos.le
    rwa [← mul_assoc, mul_one_div_cancel hK2pos.ne', one_mul] at h1
  have hN16 : Ng ^ (-16 : ℝ) = (Ng ^ 16)⁻¹ := by
    rw [Real.rpow_neg hNg0.le]
    norm_cast
  have hK2' : K2 * ρ₀ ^ 2 = 8 * Cs * (D + 3) := by
    rw [hK2]; field_simp
  have hD3 : D + 3 ≤ 12 * Cs ^ 2 * Ng := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hND
  have hNCs' : 1 ≤ 5 * Cs * Ng := by
    rw [div_le_iff₀ (by positivity)] at hNCs
    linarith
  have hsq : ∀ (o : Site l) (R : ℕ), 1 ≤ R → μ.real (A ∩ {ω | ∃ t ≤ τ ω,
      ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
        K2 * (p / m) * (R : ℝ) ^ 2 < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2}) ≤
      4 * Real.exp (-(D + 3) * p) * μ.real A := fun o R hR =>
    empirical_line1_square Cs ρ₀ D K2 p hCs hρ₀ hD hK2ge hK2' P g γ m x Ng k₀ X τ (dr o R)
      (dd o R) (ee o R) (a o R) ddc A o R hR hγ hm0 hmN hN1 hp1 hpN hKp hD3 hNCs' htime hτ hτn
      hA hX0 hXm (ham o R) (hddm o R) (hdd0 o R) (hddc o R) (hN16 ▸ hddsum)
      (fun ω hω j hj hR' => hstep ω hω o R j hj hR') (fun ω hω => hN16 ▸ hee ω hω o R)
  -- the reduction to squares of side at most `L`
  have hcover : A ∩ {ω | ∃ t ≤ τ ω, ∃ (o : Site l) (R : ℕ),
      ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
      Real.sqrt K2 * Real.sqrt (p / m) * R < Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2)} ⊆
      ⋃ o ∈ (Finset.univ : Finset (Site l)), ⋃ R ∈ Finset.Icc 1 l, A ∩ {ω | ∃ t ≤ τ ω,
        ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
          K2 * (p / m) * (R : ℝ) ^ 2 < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2} := by
    rintro ω ⟨hωA, t, ht, o, R, hR, hlt⟩
    have hθ : K2 * (p / m) * (R : ℝ) ^ 2 < ∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2 := by
      have e : Real.sqrt K2 * Real.sqrt (p / m) * R = Real.sqrt (K2 * (p / m) * (R : ℝ) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK2pos.le, Real.sqrt_sq (by positivity)]
      rw [e] at hlt
      exact (Real.sqrt_lt_sqrt_iff (by positivity)).1 hlt
    have hR0 : 0 < (R : ℝ) := lt_of_lt_of_le (by unfold ellAt; positivity) hR
    have hR1 : 1 ≤ R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · subst h; simp at hR0
      · exact h
    simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_Icc, exists_true_left]
    by_cases hRl : R ≤ l
    · exact ⟨o, R, ⟨hR1, hRl⟩, hωA, t, ht, hR, hθ⟩
    · replace hRl := not_le.1 hRl
      have hfull : ∀ R' : ℕ, l ≤ R' → sqrW o.1 o.2 R' = Finset.univ := by
        intro R' hR'
        ext b
        simp only [sqrW, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨lt_of_lt_of_le (ZMod.val_lt _) hR', lt_of_lt_of_le (ZMod.val_lt _) hR'⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        have h0 : ∑ b ∈ sqrW o.1 o.2 R, ‖X ω 0 b‖ ^ 2 = 0 := by simp [hX0]
        rw [h0] at hθ
        exact absurd hθ (not_lt.2 (by positivity))
      refine ⟨o, l, ⟨Nat.one_le_iff_ne_zero.2 (NeZero.ne l), le_rfl⟩, hωA, t, ht, ?_, ?_⟩
      · have := hwin ω hωA (t - 1) (by omega)
        rwa [show k₀ + (t - 1) + 1 = k₀ + t by omega] at this
      · rw [hfull l le_rfl]
        rw [hfull R hRl.le] at hθ
        refine lt_of_le_of_lt ?_ hθ
        have : ((l : ℕ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hRl.le) 2
        exact mul_le_mul_of_nonneg_left this (by positivity)
  have hreal : μ.real (A ∩ {ω | ∃ t ≤ τ ω, ∃ (o : Site l) (R : ℕ),
      ρ₀ * ellAt m (gridTime g (k₀ + t)) ≤ R ∧
      Real.sqrt K2 * Real.sqrt (p / m) * R < Real.sqrt (∑ b ∈ sqrW o.1 o.2 R, ‖X ω t b‖ ^ 2)}) ≤
      ((l : ℝ) ^ 2) ^ (-D) * μ.real A := by
    refine (measureReal_mono hcover (measure_ne_top μ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun o _ => (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun R hR => hsq o R (Finset.mem_Icc.1 hR).1)).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Site, ZMod.card, sq]
    rw [hcard, Nat.add_sub_cancel]
    have htail := emp_tail (L := (l : ℝ)) (D := D) (c := 4) 3 hl1 (by norm_num)
      (by have := Real.add_one_le_exp 3; linarith) hD.le
    have hA0 : 0 ≤ μ.real A := measureReal_nonneg
    calc (l : ℝ) ^ 2 * ((l : ℝ) * (4 * Real.exp (-(D + 3) * p) * μ.real A))
        = 4 * (l : ℝ) ^ 3 * Real.exp (-(D + 3) * p) * μ.real A := by ring
      _ ≤ ((l : ℝ) ^ 2) ^ (-D) * μ.real A := mul_le_mul_of_nonneg_right htail hA0
  unfold CondFail
  rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top μ A),
    ← ENNReal.ofReal_mul
    (Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) / m) = Real.sqrt (p / m) := rfl
  simpa only [e] using hreal


/-- Line 2 of (6.23) on the node grid with jumps at the return nodes: for
`Q_{j+1} − Q_j = Δ_j(−Q_j + Q_j² + 𝓔_j) + 1_box√v_j ∑_y g_y B_y + d_j + e_j + J_{j+1}` with
`‖Q_j‖ ≤ q`, `‖𝓔_j‖ ≤ C_e/√𝔪`, both brackets at most `v` per unit time and `‖J_r‖ ≤ λ_r`:
outside conditional probability `V^{−D}`, at every node `t ≤ τ`, `‖Q_t‖ ≤ e^{−(s_t − s_0)}q_i +
(1 − e^{−(s_t − s_0)})(q² + C_e/√𝔪) + C_{*,D}√(pv) + ∑_{r ≤ t} e^{−(s_t − s_r)}λ_r`. -/
theorem spatial_gapLine (D : ℝ) (hD : 0 < D) :
    ∃ CD N0 : ℝ, 0 < CD ∧ ∀ (l : ℕ) [NeZero l] (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k))
      [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n) (γ x Ng q qi Ce v : ℝ) (k₀ : ℕ)
      (ret : Finset ℕ) (Q : GridSpace (Site l) n Ωs → ℕ → Matrix (Site l) (Site l) ℂ)
      (τ : GridSpace (Site l) n Ωs → ℕ)
      (Ee dd ee Jm : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ)
      (lam : ℕ → GridSpace (Site l) n Ωs → ℝ) (ddc : ℕ → ℝ) (A : Set (GridSpace (Site l) n Ωs)),
      0 < γ → γ ≤ 1 → N0 ≤ Ng → (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng 4 → 1 ≤ x → 0 ≤ q → q < 1 →
      0 ≤ Ce → Ce * Real.sqrt γ ≤ 1 → Ng⁻¹ ≤ v →
      gridTime g n - gridTime g k₀ ≤ 1 + Real.log ((l : ℝ) ^ 2) →
      (∀ j, MeasurableSet[gridPast (k₀ + j)] {ω | τ ω ≤ j}) → (∀ ω, k₀ + τ ω ≤ n) →
      MeasurableSet[gridPast k₀] A → 0 ≤ qi → (∀ ω ∈ A, OpNormLe (Q ω 0) qi) →
      (∀ j a b, Measurable[gridPast (k₀ + j)] fun ω => Q ω j a b) →
      (∀ j y a b, Measurable[gridPast (k₀ + j)] fun ω => B j y ω a b) →
      (∀ j a b, Measurable[gridPast (k₀ + j + 1)] fun ω => dd j ω a b) →
      (∀ j a b, (gridMeasure P)[fun ω => (dd j ω a b).re | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0) →
      (∀ j a b, (gridMeasure P)[fun ω => (dd j ω a b).im | gridPast (k₀ + j)]
        =ᵐ[gridMeasure P] 0) →
      (∀ j ω, ∑ a, ∑ b, ‖dd j ω a b‖ ≤ ddc j) →
      ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ Ng ^ (-16 : ℝ) →
      (∀ ω ∈ A, ∀ j < τ ω,
        Q ω (j + 1) - Q ω j =
            ((gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) : ℝ) : ℂ) •
              (-Q ω j + Q ω j * Q ω j + Ee j ω) +
            ((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
              (∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω) +
            dd j ω + ee j ω + (if j + 1 ∈ ret then Jm (j + 1) ω else 0) ∧
        OpNormLe (Q ω j) q ∧ OpNormLe (Ee j ω) (Ce * Real.sqrt γ) ∧
        (∀ w : Site l → ℂ, g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤
          v * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * ∑ p, ‖w p‖ ^ 2) ∧
        (∀ w : Site l → ℂ, g.stepVarN γ (k₀ + j) * ∑ y, ∑ p, ‖((B j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
          v * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) * ∑ p, ‖w p‖ ^ 2)) →
      (∀ ω ∈ A, ∀ r ∈ ret, r ≤ τ ω → 0 ≤ lam r ω ∧ OpNormLe (Jm r ω) (lam r ω)) →
      (∀ ω ∈ A, ∑ j ∈ Finset.range (τ ω), ∑ a, ∑ b, ‖ee j ω a b‖ ≤ Ng ^ (-16 : ℝ)) →
      CondFail l (gridMeasure P) A {ω | ∃ t ≤ τ ω, ¬ OpNormLe (Q ω t)
        (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * qi +
          (1 - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) * (q ^ 2 + Ce * Real.sqrt γ) +
          CD * Real.sqrt ((1 + Real.log ((l : ℝ) ^ 2)) * v) +
          ∑ r ∈ ret.filter (· ≤ t),
            Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + r))) * lam r ω)} D := by
  classical
  refine ⟨6 * Real.sqrt (D + 3) + 5, max 2 (54 * (D + 3)), by positivity, ?_⟩
  intro l _ n Ωs _ P _ g γ x Ng q qi Ce v k₀ ret Q τ Ee dd ee Jm B lam ddc A hγ hγ1 hN0 hlN hmesh
    hx hq0 hq1 hCe0 hCe hv htime hτ hτn hA hqi hQ0 hQm hBm hddm hddre hddim hddc hddsum hstep
    hjump hee
  have := empirical_stdGauss_prob (ι := Site l)
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  -- sizes
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
  set p : ℝ := 1 + Real.log ((l : ℝ) ^ 2) with hpdef
  have hp1 : 1 ≤ p := by have := Real.log_nonneg hV1; linarith
  have hpV : p ≤ (l : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (l : ℝ) ^ 2)
    linarith
  have hN2 : 2 ≤ Ng := le_trans (le_max_left _ _) hN0
  have hN54 : 54 * (D + 3) ≤ Ng := le_trans (le_max_right _ _) hN0
  have hNg0 : 0 < Ng := by linarith
  have hpN : p ≤ Ng := hpV.trans hlN
  have hv0 : 0 < v := lt_of_lt_of_le (inv_pos.2 hNg0) hv
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card, sq]
  -- the steps
  set Δ : ℕ → ℝ := fun j => gridTime g (k₀ + j + 1) - gridTime g (k₀ + j) with hΔdef
  have hΔ0 : ∀ j, 0 ≤ Δ j := fun j => sub_nonneg.2 (emp_time_mono g (Nat.le_succ _))
  have hΔδ : ∀ j, Δ j ≤ (Ng ^ 4)⁻¹ := fun j => by
    have h1 := emp_step_le_mesh g (k₀ + j)
    have h2 : g.mesh ≤ Ng ^ (-(4 : ℝ)) := hmesh
    rw [Real.rpow_neg hNg0.le] at h2
    norm_cast at h2
    exact h1.trans h2
  have hN16' : (16 : ℝ) ≤ Ng ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hN2 4
    norm_num at this
    exact this
  have hN4 : (Ng ^ 4)⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hN16'
  have hΔh : ∀ j, Δ j ≤ 1 / 2 := fun j => by linarith [hΔδ j]
  have hSum : ∀ r t, r ≤ t →
      ∑ i ∈ Finset.Ico r t, Δ i = gridTime g (k₀ + t) - gridTime g (k₀ + r) := by
    intro r t hrt
    induction t, hrt using Nat.le_induction with
    | base => simp
    | succ t hrt ih =>
      rw [Finset.sum_Ico_succ_top hrt, ih]
      simp only [hΔdef, ← add_assoc]
      ring
  have hS : ∀ t, ∑ i ∈ Finset.range t, Δ i = gridTime g (k₀ + t) - gridTime g k₀ := fun t => by
    rw [Finset.range_eq_Ico, hSum 0 t (Nat.zero_le _), add_zero]
  have hSp : ∀ t, gridTime g (k₀ + t) - gridTime g k₀ ≤ p := fun t => by
    have := emp_time_le_last g (k₀ + t)
    linarith
  have hS0 : ∀ t, 0 ≤ gridTime g (k₀ + t) - gridTime g k₀ := fun t =>
    sub_nonneg.2 (emp_time_mono g (Nat.le_add_right _ _))
  have hN3 : (8 : ℝ) ≤ Ng ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hN2 3
    norm_num at this
    exact this
  have hNp : (Ng ^ 4)⁻¹ * p ≤ (Ng ^ 3)⁻¹ :=
    calc (Ng ^ 4)⁻¹ * p ≤ (Ng ^ 4)⁻¹ * Ng := mul_le_mul_of_nonneg_left hpN (by positivity)
      _ = (Ng ^ 3)⁻¹ := by field_simp
  have hN3a : (Ng ^ 3)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN3
  have hN3b : (Ng ^ 3)⁻¹ ≤ Ng⁻¹ := inv_anti₀ hNg0 (by
    calc Ng = Ng * 1 := (mul_one Ng).symm
      _ ≤ Ng * Ng ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hNg0.le
      _ = Ng ^ 3 := by ring)
  have hNinv : Ng⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN2
  have hsq : ∀ t, ∑ i ∈ Finset.range t, Δ i ^ 2 ≤ (Ng ^ 3)⁻¹ := by
    intro t
    calc ∑ i ∈ Finset.range t, Δ i ^ 2 ≤ ∑ i ∈ Finset.range t, (Ng ^ 4)⁻¹ * Δ i :=
          Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hΔδ i) (hΔ0 i)
      _ = (Ng ^ 4)⁻¹ * ∑ i ∈ Finset.range t, Δ i := (Finset.mul_sum _ _ _).symm
      _ ≤ (Ng ^ 4)⁻¹ * p := by
          rw [hS]; exact mul_le_mul_of_nonneg_left (hSp t) (by positivity)
      _ ≤ (Ng ^ 3)⁻¹ := hNp
  -- the propagator
  set Pr := empirical_pr Δ with hPr
  have hP : ∀ k, 0 < Pr k := empiricalPr_pos hΔh
  have hPE : ∀ t, Pr t ≤ Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) := fun t => by
    have h := empiricalPr_le_exp hΔh (Nat.zero_le t)
    rw [← Finset.range_eq_Ico, hS, show empirical_pr Δ 0 = 1 from Finset.prod_range_zero _,
      one_mul] at h
    exact h
  have hPge : ∀ t, Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) -
      ∑ i ∈ Finset.range t, Δ i ^ 2 ≤ Pr t := fun t => by
    have h := empiricalPr_ge hΔ0 hΔh t
    rw [hS, sub_eq_add_neg, Real.exp_add] at h
    have h1 := Real.one_sub_le_exp_neg (∑ i ∈ Finset.range t, Δ i ^ 2)
    have hE1 : Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [hS0 t]
    have hE0 := Real.exp_pos (-(gridTime g (k₀ + t) - gridTime g k₀))
    have hs0 : 0 ≤ ∑ i ∈ Finset.range t, Δ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hw : ∀ j, (Pr (j + 1))⁻¹ ≤
      Real.exp ((gridTime g (k₀ + (j + 1)) - gridTime g k₀) + 1 / 8) := fun j => by
    have h := empiricalPr_ge hΔ0 hΔh (j + 1)
    rw [hS] at h
    have h2 : Real.exp (-((gridTime g (k₀ + (j + 1)) - gridTime g k₀) + 1 / 8)) ≤ Pr (j + 1) := by
      refine le_trans (Real.exp_le_exp.2 ?_) h
      have := hsq (j + 1)
      linarith
    rw [Real.exp_neg] at h2
    have := inv_anti₀ (by positivity) h2
    rwa [inv_inv] at this
  set W : ℝ := Real.exp (p + 1 / 8) with hWdef
  have hwW : ∀ j, |(Pr (j + 1))⁻¹| ≤ W := fun j => by
    rw [abs_of_pos (inv_pos.2 (hP _))]
    exact (hw j).trans (Real.exp_le_exp.2 (by linarith [hSp (j + 1)]))
  have he3 : Real.exp 3 ≤ 27 := by
    have h := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    have : Real.exp 1 ≤ 3 := by linarith
    calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le this 3
      _ = 27 := by norm_num
  have hW2 : W ^ 2 ≤ 27 * (l : ℝ) ^ 4 := by
    have e : W ^ 2 = Real.exp (9 / 4) * ((l : ℝ) ^ 2) ^ 2 := by
      rw [hWdef, ← Real.exp_natCast_mul, hpdef]
      rw [show ((2 : ℕ) : ℝ) * (1 + Real.log ((l : ℝ) ^ 2) + 1 / 8) =
        9 / 4 + 2 * Real.log ((l : ℝ) ^ 2) by push_cast; ring, Real.exp_add,
        ← Real.log_rpow (by positivity), Real.exp_log (by positivity)]
      norm_cast
    rw [e]
    have : Real.exp (9 / 4) ≤ 27 := (Real.exp_le_exp.2 (by norm_num)).trans he3
    calc Real.exp (9 / 4) * ((l : ℝ) ^ 2) ^ 2 ≤ 27 * ((l : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 27 * (l : ℝ) ^ 4 := by ring
  have hA0 : 0 ≤ μ.real A := measureReal_nonneg
  have hpv : Ng⁻¹ ≤ Real.sqrt (p * v) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : Ng⁻¹ ^ 2 ≤ Ng⁻¹ := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    have h2 : v ≤ p * v := le_mul_of_one_le_left hv0.le hp1
    linarith
  -- the noise blocks
  set cnd : ℕ → ℕ → Prop := fun i j => gridTime g (k₀ + j) - gridTime g k₀ < (i : ℝ) + 1
    with hcnd
  set rN : ℕ → ℝ := fun i => 2 * Real.exp ((i : ℝ) + 1) * Real.sqrt ((D + 3) * p * v) with hrN
  set NF : ℕ → Set (GridSpace (Site l) n Ωs) := fun i => A ∩ {ω | ∃ t, k₀ + t ≤ n ∧ t ≤ τ ω ∧
      (∀ j < t, cnd i j) ∧ rN i < empirical_op (∑ j ∈ Finset.range t,
        (((Pr (j + 1))⁻¹ : ℝ) : ℂ) •
        (((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω))} with hNF
  have hNFb : ∀ i, μ.real (NF i) ≤
      2 * (l : ℝ) ^ 2 * Real.exp (-(D + 3) * p) * μ.real A := by
    intro i
    have hweight : ∀ N, ∑ j ∈ Finset.range N, (if cnd i j then
        (Pr (j + 1))⁻¹ ^ 2 * (gridTime g (k₀ + j + 1) - gridTime g (k₀ + j)) else 0) ≤
        2 * Real.exp (2 * ((i : ℝ) + 1)) := by
      exact empirical_gapWeight g k₀ i hN4 hΔδ _ (fun j => (inv_pos.2 (hP _)).le) hw
    have h := empirical_gapNoise P g γ x v (2 * Real.exp (2 * ((i : ℝ) + 1))) (rN i) k₀ τ B A
      (fun j => (Pr (j + 1))⁻¹) (cnd i) hγ hv0 (by positivity) (by positivity) hτ hA hBm
      (fun ω hω j hj w => (hstep ω hω j hj).2.2.2.1 w)
      (fun ω hω j hj w => (hstep ω hω j hj).2.2.2.2 w) hweight
    refine h.trans (le_of_eq ?_)
    rw [hcard]
    congr 3
    have e1 : Real.exp (2 * ((i : ℝ) + 1)) = Real.exp ((i : ℝ) + 1) ^ 2 := by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    have e2 : Real.sqrt ((D + 3) * p * v) ^ 2 = (D + 3) * p * v :=
      Real.sq_sqrt (by positivity)
    simp only [hrN]
    rw [e1, mul_pow, mul_pow, e2]
    have := Real.exp_pos ((i : ℝ) + 1)
    field_simp
  -- the second chaos, entrywise
  have hN16 : Ng ^ (-16 : ℝ) = (Ng ^ 16)⁻¹ := by
    rw [Real.rpow_neg hNg0.le]
    norm_cast
  have hddsum' : ∑ j ∈ Finset.range n, ddc j ^ 2 ≤ (Ng ^ 16)⁻¹ := hN16 ▸ hddsum
  set rd : ℝ := (Ng ^ 6)⁻¹ with hrd
  have hrd0 : 0 < rd := by positivity
  have hazexp : Real.exp (-rd ^ 2 / (2 * (W ^ 2 * (Ng ^ 16)⁻¹))) ≤ Real.exp (-(D + 3) * p) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hl4 : (l : ℝ) ^ 4 ≤ Ng ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlN 2
      rw [← pow_mul] at this
      exact this
    have hW2' : W ^ 2 ≤ 27 * Ng ^ 2 := hW2.trans (by linarith)
    calc (D + 3) * p * (2 * (W ^ 2 * (Ng ^ 16)⁻¹))
        ≤ (D + 3) * Ng * (2 * (27 * Ng ^ 2 * (Ng ^ 16)⁻¹)) := by
          gcongr
      _ = 54 * (D + 3) * (Ng ^ 3 * (Ng ^ 16)⁻¹) := by ring
      _ ≤ Ng * (Ng ^ 3 * (Ng ^ 16)⁻¹) := mul_le_mul_of_nonneg_right hN54 (by positivity)
      _ = rd ^ 2 := by rw [hrd]; field_simp
  have hentry : ∀ (a b : Site l) (f : ℂ → ℝ), Measurable f → (∀ z, |f z| ≤ ‖z‖) →
      (∀ j, μ[fun ω => f (dd j ω a b) | gridPast (k₀ + j)] =ᵐ[μ] 0) →
      μ.real (A ∩ {ω | ∃ k ≤ n, rd ≤ |∑ j ∈ Finset.range k,
        (Pr (j + 1))⁻¹ * f (dd j ω a b)|}) ≤ 2 * Real.exp (-(D + 3) * p) * μ.real A := by
    intro a b f hf hfn hf0
    have h := empirical_gapEntry P k₀ (fun j ω => f (dd j ω a b)) ddc (fun j => (Pr (j + 1))⁻¹) A
      (fun j => hf.comp (hddm j a b)) hf0 (fun j ω => (hfn _).trans (by
        have h1 : ‖dd j ω a b‖ ≤ ∑ b', ‖dd j ω a b'‖ :=
          Finset.single_le_sum (f := fun b' => ‖dd j ω a b'‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ b)
        have h2 : ∑ b', ‖dd j ω a b'‖ ≤ ∑ a', ∑ b', ‖dd j ω a' b'‖ :=
          Finset.single_le_sum (f := fun a' => ∑ b', ‖dd j ω a' b'‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
        exact h1.trans (h2.trans (hddc j ω)))) hwW hddsum' hA hrd0
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hazexp (by norm_num)) hA0
  set RF : Site l → Site l → Set (GridSpace (Site l) n Ωs) := fun a b => A ∩ {ω | ∃ k ≤ n,
    rd ≤ |∑ j ∈ Finset.range k, (Pr (j + 1))⁻¹ * (dd j ω a b).re|} with hRF
  set IF : Site l → Site l → Set (GridSpace (Site l) n Ωs) := fun a b => A ∩ {ω | ∃ k ≤ n,
    rd ≤ |∑ j ∈ Finset.range k, (Pr (j + 1))⁻¹ * (dd j ω a b).im|} with hIF
  have hRFb : ∀ a b, μ.real (RF a b) ≤ 2 * Real.exp (-(D + 3) * p) * μ.real A := fun a b =>
    hentry a b Complex.re Complex.measurable_re Complex.abs_re_le_norm (fun j => hddre j a b)
  have hIFb : ∀ a b, μ.real (IF a b) ≤ 2 * Real.exp (-(D + 3) * p) * μ.real A := fun a b =>
    hentry a b Complex.im Complex.measurable_im Complex.abs_im_le_norm (fun j => hddim j a b)
  -- the estimate off the failure events
  have hq2 : q ^ 2 ≤ 1 := by exact pow_le_one₀ hq0 hq1.le
  have hb2 : q ^ 2 + Ce * Real.sqrt γ ≤ 2 := by linarith
  have hgood : ∀ ω ∈ A, ∀ t ≤ τ ω, ω ∉ NF ⌊gridTime g (k₀ + t) - gridTime g k₀⌋₊ →
      (∀ a b, ω ∉ RF a b ∧ ω ∉ IF a b) →
      empirical_op (Q ω t) ≤ Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * qi +
        (1 - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) * (q ^ 2 + Ce * Real.sqrt γ) +
        (6 * Real.sqrt (D + 3) + 5) * Real.sqrt (p * v) +
        ∑ r ∈ ret.filter (· ≤ t),
          Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + r))) * lam r ω := by
    intro ω hωA t ht hNFω hRIω
    have htn : k₀ + t ≤ n := le_trans (by omega) (hτn ω)
    have hdet := empirical_gapDet (qi := qi) hΔ0 hΔh hq0 (Q ω)
      (fun j => ((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω)
      (fun j => dd j ω) (fun j => ee j ω) (fun j => Ee j ω)
      (fun j => if j + 1 ∈ ret then Jm (j + 1) ω else 0) t
      (fun j hj => (hstep ω hωA j (by omega)).1)
      (fun j hj => by
        have := empiricalOp_le_of_opNormLe (hstep ω hωA j (by omega)).2.1
        rwa [abs_of_nonneg hq0] at this)
      (fun j hj => by
        have := empiricalOp_le_of_opNormLe (hstep ω hωA j (by omega)).2.2.1
        rwa [abs_of_nonneg (by positivity)] at this)
      (by
        have := empiricalOp_le_of_opNormLe (hQ0 ω hωA)
        rw [abs_of_nonneg hqi] at this; exact this)
    rw [← hPr] at hdet
    -- the deterministic part
    have hPt := hPE t
    have hPg := hPge t
    have hsqt := hsq t
    have ha : Pr t * qi + (1 - Pr t) * (q ^ 2 + Ce * Real.sqrt γ) ≤
        Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * qi +
          (1 - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) * (q ^ 2 + Ce * Real.sqrt γ) +
          2 * Ng⁻¹ := by
      have h1 : (Pr t - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) * qi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hqi
      have h2 : (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) - Pr t) *
          (q ^ 2 + Ce * Real.sqrt γ) ≤
          (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) - Pr t) * 2 :=
        mul_le_mul_of_nonneg_left hb2 (by linarith)
      have e : Pr t * qi + (1 - Pr t) * (q ^ 2 + Ce * Real.sqrt γ) =
          Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * qi +
          (1 - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) * (q ^ 2 + Ce * Real.sqrt γ) +
          (Pr t - Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀))) * qi +
          (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) - Pr t) *
            (q ^ 2 + Ce * Real.sqrt γ) := by ring
      linarith
    -- the noise
    set i := ⌊gridTime g (k₀ + t) - gridTime g k₀⌋₊ with hi
    have hopN : empirical_op (∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) •
        (((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω)) ≤ rN i := by
      by_contra hlt
      refine hNFω ⟨hωA, t, htn, ht, fun j hj => ?_, not_le.1 hlt⟩
      have h1 : gridTime g (k₀ + j) ≤ gridTime g (k₀ + t) := emp_time_mono g (by omega)
      have h2 := Nat.lt_floor_add_one (gridTime g (k₀ + t) - gridTime g k₀)
      have h3 : gridTime g (k₀ + j) - gridTime g k₀ < (i : ℝ) + 1 := by linarith
      exact h3
    have hnoise : Pr t * empirical_op (∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) •
        (((boxInd x (drawAt ω (k₀ + j)) * Real.sqrt (g.stepVarN γ (k₀ + j)) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω (k₀ + j) y : ℝ) : ℂ) • B j y ω)) ≤
        6 * Real.sqrt (D + 3) * Real.sqrt (p * v) := by
      refine (mul_le_mul hPt hopN (empiricalOp_nonneg _) (Real.exp_pos _).le).trans ?_
      have hfl : (i : ℝ) ≤ gridTime g (k₀ + t) - gridTime g k₀ := Nat.floor_le (hS0 t)
      have he : Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * Real.exp ((i : ℝ) + 1) ≤ 3 := by
        rw [← Real.exp_add]
        have : Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀) + ((i : ℝ) + 1)) ≤ Real.exp 1 :=
          Real.exp_le_exp.2 (by linarith)
        have := Real.exp_one_lt_d9
        linarith
      have hsq3 : Real.sqrt ((D + 3) * p * v) = Real.sqrt (D + 3) * Real.sqrt (p * v) := by
        rw [mul_assoc, Real.sqrt_mul (by linarith)]
      simp only [hrN]
      rw [hsq3]
      have h0 : 0 ≤ Real.sqrt (D + 3) * Real.sqrt (p * v) := by positivity
      calc Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) *
            (2 * Real.exp ((i : ℝ) + 1) * (Real.sqrt (D + 3) * Real.sqrt (p * v)))
          = 2 * (Real.exp (-(gridTime g (k₀ + t) - gridTime g k₀)) * Real.exp ((i : ℝ) + 1)) *
              (Real.sqrt (D + 3) * Real.sqrt (p * v)) := by ring
        _ ≤ 2 * 3 * (Real.sqrt (D + 3) * Real.sqrt (p * v)) := by gcongr
        _ = _ := by ring
    -- the second chaos
    have hdpart : empirical_op (∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • dd j ω) ≤
        2 * Ng⁻¹ := by
      refine (empiricalOp_le_entries _).trans ?_
      have hM : ∀ a b, (∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • dd j ω) a b =
          ∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) * dd j ω a b := by
        intro a b
        simp [Matrix.sum_apply]
      have hent : ∀ a b, ‖(∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • dd j ω) a b‖ ≤
          2 * rd := by
        intro a b
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hre : |((∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • dd j ω) a b).re| < rd := by
          rw [hM, Complex.re_sum]
          simp only [Complex.re_ofReal_mul]
          by_contra hc
          exact (hRIω a b).1 ⟨hωA, t, by omega, not_lt.1 hc⟩
        have him : |((∑ j ∈ Finset.range t, (((Pr (j + 1))⁻¹ : ℝ) : ℂ) • dd j ω) a b).im| < rd := by
          rw [hM, Complex.im_sum]
          simp only [Complex.im_ofReal_mul]
          by_contra hc
          exact (hRIω a b).2 ⟨hωA, t, by omega, not_lt.1 hc⟩
        linarith
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hent a b).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have hl4 : (l : ℝ) ^ 2 * (l : ℝ) ^ 2 ≤ Ng ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ (by positivity) hlN 2
      calc (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (2 * rd)) = ((l : ℝ) ^ 2 * (l : ℝ) ^ 2) * (2 * rd) := by
            ring
        _ ≤ Ng ^ 2 * (2 * rd) := mul_le_mul_of_nonneg_right hl4 (by positivity)
        _ = 2 * (Ng ^ 4)⁻¹ := by rw [hrd]; field_simp
        _ ≤ 2 * Ng⁻¹ := by
            refine mul_le_mul_of_nonneg_left (inv_anti₀ hNg0 ?_) (by norm_num)
            exact le_self_pow₀ (by linarith) (by norm_num)
    -- the error terms
    have hepart : ∑ j ∈ Finset.range t, empirical_op (ee j ω) ≤ Ng⁻¹ := by
      calc ∑ j ∈ Finset.range t, empirical_op (ee j ω)
          ≤ ∑ j ∈ Finset.range t, ∑ a, ∑ b, ‖ee j ω a b‖ :=
            Finset.sum_le_sum fun j _ => empiricalOp_le_entries _
        _ ≤ ∑ j ∈ Finset.range (τ ω), ∑ a, ∑ b, ‖ee j ω a b‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
        _ ≤ (Ng ^ 16)⁻¹ := hN16 ▸ hee ω hωA
        _ ≤ Ng⁻¹ := inv_anti₀ hNg0 (le_self_pow₀ (by linarith) (by norm_num))
    -- the jumps
    have hjpart : ∑ j ∈ Finset.range t, Pr t / Pr (j + 1) *
        empirical_op (if j + 1 ∈ ret then Jm (j + 1) ω else 0) ≤
        ∑ r ∈ ret.filter (· ≤ t),
          Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + r))) * lam r ω := by
      set f : ℕ → ℝ := fun r => if r ∈ ret then
        Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + r))) * lam r ω else 0 with hf
      have hterm : ∀ j ∈ Finset.range t, Pr t / Pr (j + 1) *
          empirical_op (if j + 1 ∈ ret then Jm (j + 1) ω else 0) ≤ f (j + 1) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        simp only [hf]
        split_ifs with hr
        · obtain ⟨hl0, hJ⟩ := hjump ω hωA (j + 1) hr (by omega)
          have hop := empiricalOp_le_of_opNormLe hJ
          rw [abs_of_nonneg hl0] at hop
          have hrat : Pr t / Pr (j + 1) ≤
              Real.exp (-(gridTime g (k₀ + t) - gridTime g (k₀ + (j + 1)))) := by
            rw [div_le_iff₀ (hP _), mul_comm, ← hSum (j + 1) t (by omega)]
            exact empiricalPr_le_exp hΔh (by omega)
          exact mul_le_mul hrat hop (empiricalOp_nonneg _) (Real.exp_pos _).le
        · rw [empiricalOp_zero, mul_zero]
      refine (Finset.sum_le_sum hterm).trans ?_
      have hshift : ∑ j ∈ Finset.range t, f (j + 1) = ∑ r ∈ Finset.Ico 1 (t + 1), f r := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun j _ => by rw [add_comm]
      rw [hshift, hf, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
        exact ⟨hr.2, by omega⟩
      · intro r hr _
        simp only [Finset.mem_filter] at hr
        exact mul_nonneg (Real.exp_pos _).le (hjump ω hωA r hr.1 (by omega)).1
    have e : (6 * Real.sqrt (D + 3) + 5) * Real.sqrt (p * v) =
        6 * Real.sqrt (D + 3) * Real.sqrt (p * v) + 5 * Real.sqrt (p * v) := by ring
    rw [e]
    linarith [hdet, ha, hnoise, hdpart, hepart, hjpart, hpv]
  -- the cover by the failure events
  unfold CondFail
  rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top μ A),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono
    (s₂ := (⋃ i ∈ Finset.range (⌊p⌋₊ + 1), NF i) ∪
      ⋃ a ∈ (Finset.univ : Finset (Site l)), ⋃ b ∈ (Finset.univ : Finset (Site l)),
        (RF a b ∪ IF a b)) ?_ (measure_ne_top μ _)).trans ?_)
  · rintro ω ⟨hωA, t, ht, hbad⟩
    by_cases h1 : ω ∈ NF ⌊gridTime g (k₀ + t) - gridTime g k₀⌋₊
    · refine Or.inl ?_
      simp only [Set.mem_iUnion]
      exact ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (hSp t))), h1⟩
    by_cases h2 : ∃ a b, ω ∈ RF a b ∨ ω ∈ IF a b
    · refine Or.inr ?_
      obtain ⟨a, b, h⟩ := h2
      simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, h⟩
    · simp only [not_exists, not_or] at h2
      exact absurd (opNormLe_of_empOp (hgood ω hωA t ht h1 h2)) hbad
  · refine (measureReal_union_le _ _).trans ?_
    have h1 : μ.real (⋃ i ∈ Finset.range (⌊p⌋₊ + 1), NF i) ≤
        ((⌊p⌋₊ + 1 : ℕ) : ℝ) * (2 * (l : ℝ) ^ 2 * Real.exp (-(D + 3) * p) * μ.real A) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hNFb i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : μ.real (⋃ a ∈ (Finset.univ : Finset (Site l)), ⋃ b ∈ (Finset.univ : Finset (Site l)),
        (RF a b ∪ IF a b)) ≤
        (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (2 * Real.exp (-(D + 3) * p) * μ.real A +
          2 * Real.exp (-(D + 3) * p) * μ.real A)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => (measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun b _ => (measureReal_union_le _ _).trans
          (add_le_add (hRFb a b) (hIFb a b)))).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hfl : ((⌊p⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (l : ℝ) ^ 2 := by
      push_cast
      have := Nat.floor_le (by linarith : (0 : ℝ) ≤ p)
      linarith
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
      linarith
    have htail := emp_tail (L := (l : ℝ)) (D := D) (c := 8) 4 hl1 (by norm_num) h8 hD.le
    have he0 : 0 ≤ 2 * (l : ℝ) ^ 2 * Real.exp (-(D + 3) * p) * μ.real A := by positivity
    calc _ ≤ ((⌊p⌋₊ + 1 : ℕ) : ℝ) * (2 * (l : ℝ) ^ 2 * Real.exp (-(D + 3) * p) * μ.real A) +
          (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (2 * Real.exp (-(D + 3) * p) * μ.real A +
            2 * Real.exp (-(D + 3) * p) * μ.real A)) := add_le_add h1 h2
      _ ≤ 2 * (l : ℝ) ^ 2 * (2 * (l : ℝ) ^ 2 * Real.exp (-(D + 3) * p) * μ.real A) +
          (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * (2 * Real.exp (-(D + 3) * p) * μ.real A +
            2 * Real.exp (-(D + 3) * p) * μ.real A)) :=
          by linarith [mul_le_mul_of_nonneg_right hfl he0]
      _ = 8 * (l : ℝ) ^ 4 * Real.exp (-(D + 3) * p) * μ.real A := by ring
      _ ≤ ((l : ℝ) ^ 2) ^ (-D) * μ.real A := mul_le_mul_of_nonneg_right htail hA0

end Anderson2D.Spatial
