module

public import Anderson2D.Unif.DynGenF
public import Anderson2D.Unif.DynCaps
public import Anderson2D.Unif.DynStepTools

/-!
# One grid step of the ordinary quadratic forms, (18.6)

For a fixed real input chosen at the start node, one grid step of `R' = ‖RGξ‖₂²` and
`F = ‖RGξ‖⁴_{4,c}`: conditional drifts and variances with a relative remainder, before division.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists

noncomputable section

namespace Anderson2D.Unif

/-! ### Calculus and conditioning helpers -/

section Helpers

/-- `x^{3/2} = x√x` for `x ≥ 0`. -/
private theorem dyn_rpow32 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [Real.rpow_add h, Real.rpow_one]

/-- The unit vector `e_y` has sup norm at most `1`, for any decidable equality. -/
private theorem dyn_single_le {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι) :
    ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
  by_cases h : z = y
  · subst h
    simp
  · simp [h]

open scoped Classical in
/-- The Laplacian `∑_y D²F(b)[e_y, e_y]` is at most `|ι|‖D²F(b)‖`. -/
private theorem dyn_lap_le {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {b : ι → ℝ} {K : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 F b‖ ≤ K) : |laplacianAt F b| ≤ (Fintype.card ι : ℝ) * K := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ y : ι, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ K := fun y => by
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
    have hp : ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (dyn_single_le y)
    calc ‖iteratedFDeriv ℝ 2 F b‖ * ∏ _i : Fin 2, ‖(Pi.single y (1 : ℝ) : ι → ℝ)‖
        ≤ ‖iteratedFDeriv ℝ 2 F b‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ K := by rw [mul_one]; exact h
  calc ∑ y, |iteratedFDeriv ℝ 2 F b (fun _ => Pi.single y 1)| ≤ ∑ _y : ι, K :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = (Fintype.card ι : ℝ) * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The sum of squares of a linear form on the unit vectors does not depend on the decidable
equality instance of the index type. -/
private theorem dyn_grad_inst {ι : Type*} [Fintype ι] (i1 i2 : DecidableEq ι)
    (L : (ι → ℝ) →L[ℝ] ℝ) :
    ∑ y, (L (@Pi.single ι (fun _ => ℝ) _ i1 y 1)) ^ 2 =
      ∑ y, (L (@Pi.single ι (fun _ => ℝ) _ i2 y 1)) ^ 2 := by
  rw [Subsingleton.elim i1 i2]

/-- Conditional variance at most the conditional second moment, for a bounded integrable `W`. -/
private theorem dyn_condVar_le {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {W : Ω → ℝ} {C : ℝ} (hW : Integrable W μ)
    (hWb : ∀ ω, |W ω| ≤ C) :
    μ[fun ω => (W ω - μ[W | m] ω) ^ 2 | m] ≤ᵐ[μ] μ[fun ω => W ω ^ 2 | m] := by
  set c := μ[W | m] with hcdef
  have hcb : ∀ᵐ ω ∂μ, |c ω| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hWb)
  have hcs : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  have hcs0 : StronglyMeasurable c := hcs.mono hm
  have hci : Integrable c μ := integrable_condExp
  have hW2 : Integrable (fun ω => W ω ^ 2) μ :=
    Integrable.of_bound (hW.1.pow 2) (C ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hWb ω) 2)
  have hcW : Integrable (c * W) μ :=
    Integrable.of_bound (hcs0.aestronglyMeasurable.mul hW.1) (C * C) (hcb.mono fun ω hω => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul hω (hWb ω) (abs_nonneg _) ((abs_nonneg _).trans hω))
  have hc2 : Integrable (fun ω => c ω ^ 2) μ :=
    Integrable.of_bound (hcs0.aestronglyMeasurable.pow 2) (C ^ 2) (hcb.mono fun ω hω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  have e : (fun ω => (W ω - c ω) ^ 2) =
      ((fun ω => W ω ^ 2) - (2 : ℝ) • (c * W)) + fun ω => c ω ^ 2 := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [e]
  have h1 := condExp_add (hW2.sub (hcW.smul (2 : ℝ))) hc2 m
  have h2 := condExp_sub hW2 (hcW.smul (2 : ℝ)) m
  have h3 := condExp_smul (μ := μ) (2 : ℝ) (c * W) m
  have h4 := condExp_mul_of_stronglyMeasurable_left (μ := μ) hcs hcW hW
  have h5 : μ[fun ω => c ω ^ 2 | m] = fun ω => c ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (hcs.pow 2) hc2
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, Pi.mul_apply, smul_eq_mul]
  nlinarith [sq_nonneg (c ω)]

variable {l : ℕ} [NeZero l]

/-- The mean value bound of a joint cap: on the product ball of radius `r`,
`|F(Z', s') − F(Z, s)| ≤ K max(‖Z' − Z‖, |s' − s|)`. -/
private theorem dyn_jointCap_lip (F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ) (s r K : ℝ)
    (hF : JointCap F Z s r K) (Z' : Site l → ℝ) (s' : ℝ) (h1 : ‖Z' - Z‖ ≤ r) (h2 : |s' - s| ≤ r) :
    |F (Z', s') - F (Z, s)| ≤ K * max ‖Z' - Z‖ |s' - s| := by
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hmem : ∀ p ∈ Metric.closedBall (Z, s) r, ‖p.1 - Z‖ ≤ r ∧ |p.2 - s| ≤ r := fun p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hp
    exact ⟨le_of_max_le_left hp, by simpa [Real.norm_eq_abs] using le_of_max_le_right hp⟩
  have hin : ∀ (Z'' : Site l → ℝ) (s'' : ℝ), ‖Z'' - Z‖ ≤ r → |s'' - s| ≤ r →
      (Z'', s'') ∈ Metric.closedBall (Z, s) r := fun Z'' s'' h1 h2 => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs]
    exact max_le h1 h2
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (s := Metric.closedBall (Z, s) r)
    (fun p hp => ((hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).1).differentiableAt (by simp))
    (fun p hp => by
      rw [← norm_iteratedFDeriv_one]
      exact (hF p.1 p.2 (hmem p hp).1 (hmem p hp).2).2 1 (by simp))
    (convex_closedBall _ _) (hin Z s (by simp [hr]) (by simp [hr])) (hin Z' s' h1 h2)
  rw [Real.norm_eq_abs, Prod.mk_sub_mk, Prod.norm_mk, Real.norm_eq_abs] at h
  exact h

/-- On a squared sum: `∑ a_y² ≤ 2∑ b_y² + 2|ι|E²` when `|a_y − b_y| ≤ E`. -/
private theorem dyn_grad_shift {ι : Type*} [Fintype ι] (a b : ι → ℝ) {E : ℝ}
    (h : ∀ y, |a y - b y| ≤ E) :
    ∑ y, a y ^ 2 ≤ 2 * (∑ y, b y ^ 2) + 2 * (Fintype.card ι : ℝ) * E ^ 2 := by
  have hy : ∀ y, a y ^ 2 ≤ 2 * b y ^ 2 + 2 * E ^ 2 := fun y => by
    have h1 : (a y - b y) ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h y) 2
    nlinarith [sq_nonneg (a y - 2 * b y)]
  calc ∑ y, a y ^ 2 ≤ ∑ y, (2 * b y ^ 2 + 2 * E ^ 2) := Finset.sum_le_sum fun y _ => hy y
    _ = 2 * (∑ y, b y ^ 2) + 2 * (Fintype.card ι : ℝ) * E ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring

/-- `Rq` and `Fq` are measurable along a measurable family of states and inputs. -/
private theorem dyn_quad_meas {Ω : Type*} [MeasurableSpace Ω] (d : Ω → RespData l)
    (ξ : Ω → Site l → ℂ) (hm : Measurable fun ω => (d ω).m)
    (hβ : Measurable fun ω => (d ω).β) (hG : Measurable fun ω => (d ω).G)
    (hν : Measurable fun ω => (d ω).ν) (hξ : Measurable ξ) :
    Measurable (fun ω => Rq (d ω) (ξ ω)) ∧ Measurable (fun ω => Fq (d ω) (ξ ω)) := by
  have hy : ∀ a, Measurable fun ω => (d ω).y a := fun a =>
    Complex.measurable_im.comp (hν.eval (a := a))
  have hz : ∀ a, Measurable fun ω => ((Rmat (d ω) * (d ω).G) *ᵥ ξ ω) a := by
    intro a
    have e : (fun ω => ((Rmat (d ω) * (d ω).G) *ᵥ ξ ω) a) = fun ω =>
        ∑ b, (((Real.sqrt ((d ω).β * (d ω).y a) : ℝ) : ℂ) * (d ω).G a b * ξ ω b) := by
      funext ω
      simp [Rmat, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc]
    rw [e]
    refine Finset.measurable_sum _ fun b _ => ?_
    have h1 : Measurable fun ω => ((Real.sqrt ((d ω).β * (d ω).y a) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp ((hβ.mul (hy a)).sqrt)
    have h2 : Measurable fun ω => (d ω).G a b := hG.eval_matrix
    have h3 : Measurable fun ω => ξ ω b := (measurable_pi_apply b).comp hξ
    exact (h1.mul h2).mul h3
  refine ⟨?_, ?_⟩
  · unfold Rq l2sq
    exact Finset.measurable_sum _ fun a _ => ((hz a).norm).pow_const 2
  · unfold Fq fourthC
    refine Finset.measurable_sum _ fun a _ => ?_
    have hmass : Measurable fun ω => (d ω).mass a := by
      simp only [RespData.mass, RespData.h]
      exact (hβ.div hm).mul ((hy a).pow_const 2)
    exact ((hz a).norm.pow_const 4).div hmass

/-- `R'` and `F` of the state data are jointly measurable in the base matrix, the input and the
state `(Z, s)`. -/
private theorem dyn_Φ_meas (E γ : ℝ) (hγ : 0 < γ) :
    (Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => Rq (stateData' p.1.1.1 E γ p.2) p.1.2) ∧
      Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => Fq (stateData' p.1.1.1 E γ p.2) p.1.2 := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  have hβ : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => remVar γ p.2.2 := by
    unfold remVar
    exact measurable_const.mul (Real.measurable_exp.comp measurable_snd.snd.neg)
  exact dyn_quad_meas (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => stateData' p.1.1.1 E γ p.2) (fun p => p.1.2) measurable_const hβ h1 h2
    measurable_fst.snd

/-- On a guard state with field cap `V` and `‖ξ‖₂ ≤ 1`: `R' ≤ V/β`, from the contraction
`‖C‖_{2→2} ≤ 1` of (5.9). -/
private theorem dyn_Rq_le {H0 : Matrix (Site l) (Site l) ℂ} {E γ V : ℝ} {Z : Site l → ℝ} {s : ℝ}
    (hH : RealSym H0) (hγ : 0 < γ) (hp : (Z, s) ∈ rootDomain' H0 E γ)
    (hcap : FieldCap (stateData' H0 E γ (Z, s)) V) {ξ : Site l → ℂ}
    (hξ : ∑ x, ‖ξ x‖ ^ 2 ≤ 1) :
    Rq (stateData' H0 E γ (Z, s)) ξ ≤ V / remVar γ s := by
  set d := stateData' H0 E γ (Z, s) with hd
  obtain ⟨hm, hβ, hν, hG, q, hq0, hq1, hgap⟩ := dynGenR_state H0 E γ Z s hH hγ hp
  obtain ⟨hHh, hHr⟩ := dynGenR_ham H0 hH Z
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hC : OpNormLe d.C 1 := (resp_markov hHh hHr d hm hβ hν hG ⟨hq0, hq1⟩ hgap).2.2.2.1
  set u : Site l → ℂ := fun b => ξ b / ((Real.sqrt (d.y b) : ℝ) : ℂ) with hudef
  have hCu : ∀ a, (d.C *ᵥ u) a =
      (d.β : ℂ) * ((Real.sqrt (d.y a) : ℝ) : ℂ) * (d.G *ᵥ ξ) a := by
    intro a
    simp only [mulVec, dotProduct, RespData.C, of_apply, hudef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have : ((Real.sqrt (d.y b) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hy b)).ne'
    field_simp
  have hnorm : ∀ a, ‖(d.C *ᵥ u) a‖ ^ 2 = d.β * (d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2) := by
    intro a
    rw [hCu, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
      Real.sq_sqrt (hy a).le]
    ring
  have hu : ∀ b, ‖u b‖ ^ 2 = ‖ξ b‖ ^ 2 / d.y b := by
    intro b
    rw [hudef, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (hy b).le]
  have hyb : ∀ b, 1 / d.y b ≤ V := fun b => le_trans (le_add_of_nonneg_left (norm_nonneg _))
    (hcap b)
  have hV0 : 0 ≤ V := le_trans (one_div_pos.2 (hy (0 : Site l))).le (hyb 0)
  have h1 := hC u
  rw [one_pow, one_mul] at h1
  have hRq : Rq d ξ = ∑ a, d.β * d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2 := by
    unfold Rq l2sq
    exact Finset.sum_congr rfl fun a _ => dynGenR_RG_sq d hβ.le hy ξ a
  have h2 : d.β * Rq d ξ ≤ V := by
    calc d.β * Rq d ξ = ∑ a, ‖(d.C *ᵥ u) a‖ ^ 2 := by
          rw [hRq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (hnorm a).symm
      _ ≤ ∑ b, ‖u b‖ ^ 2 := h1
      _ = ∑ b, ‖ξ b‖ ^ 2 * (1 / d.y b) :=
          Finset.sum_congr rfl fun b _ => by rw [hu b]; ring
      _ ≤ ∑ b, ‖ξ b‖ ^ 2 * V :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hyb b) (sq_nonneg _)
      _ = (∑ b, ‖ξ b‖ ^ 2) * V := by rw [Finset.sum_mul]
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right hξ hV0
      _ = V := one_mul V
  change Rq d ξ ≤ V / d.β
  rw [le_div_iff₀ hβ]
  linarith

end Helpers

/-! ### One step of the frozen run -/

section Step

open scoped Classical

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The step variance before the last node: `v_k = β_{s_k} − β_{s_{k+1}}`. -/
private theorem dyn_stepVar (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k < n) :
    g.stepVarN γ k = remVar γ (gridTime g k) - remVar γ (gridTime g (k + 1)) := by
  have e1 : gridTime g (k + 1) = g.time (⟨k, hk⟩ : Fin n).succ := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_succ]
    omega
  have e0 : gridTime g k = g.time (⟨k, hk⟩ : Fin n).castSucc := by
    unfold gridTime
    congr 1
    ext
    simp only [Fin.val_castSucc]
    omega
  rw [e0, e1]
  simp [GridNodes.stepVarN, hk, GridNodes.stepVar]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the frozen run while alive and inside the guard, before the last node:
`Z_{j+1} = Z_j + 1_B(w)√v w`. -/
private theorem dyn_st_succ (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : r.k₀ + j < n) (h1 : (r.st ω j).1 = true) (h2 : (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)) :
    (r.st ω (j + 1)).2 = (r.st ω j).2 + (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
      Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0) := by
  have hd : drawAt ω (r.k₀ + j) = ω.2.1 ⟨r.k₀ + j, hk⟩ := dite_eq_left hk
  show (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
  rw [frozenSeq]
  simp only
  rw [hd]
  split_ifs with hc hb hb
  · rfl
  · exact absurd hc.2.2 hb
  · exact absurd ⟨h1, h2, hb⟩ hc
  · rw [add_zero]
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node the frozen run does not move. -/
private theorem dyn_st_end (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hk : ¬ r.k₀ + j < n) : (r.st ω (j + 1)).2 = (r.st ω j).2 := by
  have hd : drawAt ω (r.k₀ + j) = 0 := dite_eq_right hk
  show (frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω (j + 1)).2 = _
  rw [frozenSeq]
  simp only
  rw [hd]
  split_ifs <;> simp [Run.st]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- After the last node the clock does not move. -/
private theorem dyn_t_end (r : Run l n Ωs) (j : ℕ) (hk : ¬ r.k₀ + j < n) :
    r.t (j + 1) = r.t j := by
  unfold Run.t gridTime
  congr 1
  ext
  simp only
  omega

/-- One frozen grid step of a functional `Φ_θ(Z, s)` with a joint cap `K` at `(Z, s)` of
radius `r`: on a past event `A`, the conditional mean of the increment is
`Δ∂_sΦ + (v/2)Δ_ZΦ` up to `K(Δ² + vdΔ/2 + d^{3/2}v^{3/2}/2 + v·gaussTail(d, x))`, and the
conditional second moment of the centred increment on `A` is at most
`2v|∇_ZΦ(Z, s + Δ)|² + 2K²v²d²`, `d = |Site l|`. -/
private theorem dyn_core {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : Fin n)
    (θ : GridSpace (Site l) n Ωs → Θ) (hθ : Measurable[gridPast k] θ)
    (Z : GridSpace (Site l) n Ωs → Site l → ℝ) (hZ : Measurable[gridPast k] Z)
    (A : Set (GridSpace (Site l) n Ωs)) (hA : MeasurableSet[gridPast k] A)
    (Φ : Θ → (Site l → ℝ) × ℝ → ℝ)
    (hΦ : Measurable fun p : Θ × ((Site l → ℝ) × ℝ) => Φ p.1 p.2)
    {s Δ v x r Kb : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 ≤ v) (hx : 1 ≤ x) (hΔr : Δ ≤ r)
    (hvr : Real.sqrt v * x ≤ r) (K : GridSpace (Site l) n Ωs → ℝ)
    (hK : ∀ ω ∈ A, JointCap (Φ (θ ω)) (Z ω) s r (K ω)) (hKb : ∀ ω ∈ A, K ω ≤ Kb)
    (D : GridSpace (Site l) n Ωs → ℝ)
    (hD : ∀ ω ∈ A, D ω = Φ (θ ω) (Z ω + (if ω.2.1 k ∈ gaussFreezeSet x then
      Real.sqrt v • ω.2.1 k else 0), s + Δ) - Φ (θ ω) (Z ω, s)) :
    ∀ᵐ ω ∂gridMeasure P, ω ∈ A →
      |(gridMeasure P)[A.indicator D | gridPast k] ω -
          (Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s +
            v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω))| ≤
        K ω * (Δ ^ 2 + v * (Fintype.card (Site l) : ℝ) * Δ / 2 +
          ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
            v * gaussTail (Fintype.card (Site l)) x)) ∧
      (gridMeasure P)[A.indicator (fun ω => (D ω -
          (gridMeasure P)[A.indicator D | gridPast k] ω) ^ 2) | gridPast k] ω ≤
        2 * v * (∑ y, (fderiv ℝ (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) (Pi.single y 1)) ^ 2) +
          2 * K ω ^ 2 * v ^ 2 * (Fintype.card (Site l) : ℝ) ^ 2 := by
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hm := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) k
  have hr0 : 0 ≤ r := hΔ.trans hΔr
  have hx0 : 0 ≤ x := by linarith
  have hBm : MeasurableSet (gaussFreezeSet (ι := Site l) x) := by
    have e : gaussFreezeSet (ι := Site l) x = ⋂ y, {w : Site l → ℝ | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  have hKb0 : 0 ≤ max Kb 0 := le_max_right _ _
  -- the frozen increment as a function of the past and of the draw
  set f : ℝ × Θ × (Site l → ℝ) → (Site l → ℝ) → ℝ := fun p w => p.1 *
    ((if w ∈ gaussFreezeSet x then Φ p.2.1 (p.2.2 + Real.sqrt v • w, s + Δ)
      else Φ p.2.1 (p.2.2, s + Δ)) - Φ p.2.1 (p.2.2, s + Δ)) with hfdef
  set Y : GridSpace (Site l) n Ωs → ℝ × Θ × (Site l → ℝ) :=
    fun ω => (A.indicator (fun _ => (1 : ℝ)) ω, θ ω, Z ω) with hYdef
  have hY : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    exact (measurable_const.indicator hA).prodMk (hθ.prodMk hZ)
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2, s + Δ) :=
      hΦ.comp (f := fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        (q.1.2.1, (q.1.2.2 + Real.sqrt v • q.2, s + Δ))) (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2, s + Δ) :=
      hΦ.comp (f := fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        (q.1.2.1, (q.1.2.2, s + Δ))) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (Site l → ℝ)) × (Site l → ℝ) =>
        if q.2 ∈ gaussFreezeSet x then Φ q.1.2.1 (q.1.2.2 + Real.sqrt v • q.2, s + Δ)
        else Φ q.1.2.1 (q.1.2.2, s + Δ) :=
      Measurable.ite (hBm.preimage measurable_snd) h1 h2
    exact (measurable_fst.comp measurable_fst).mul (h3.sub h2)
  have hG : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  set W : GridSpace (Site l) n Ωs → ℝ := fun ω => f (Y ω) (ω.2.1 k) with hWdef
  set Y0 : GridSpace (Site l) n Ωs → ℝ :=
    A.indicator (fun ω => Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s)) with hY0def
  -- the Lipschitz bound of the caps on `A`
  have hlip : ∀ ω ∈ A, ∀ (Z' : Site l → ℝ) (t : ℝ), ‖Z' - Z ω‖ ≤ r → |t - s| ≤ r →
      |Φ (θ ω) (Z', t) - Φ (θ ω) (Z ω, s)| ≤ max Kb 0 * r := fun ω hω Z' t h1 h2 =>
    (dyn_jointCap_lip _ _ _ _ _ (hK ω hω) Z' t h1 h2).trans
      (mul_le_mul ((hKb ω hω).trans (le_max_left _ _)) (max_le h1 h2)
        (le_max_of_le_left (norm_nonneg _)) hKb0)
  have hs'r : |s + Δ - s| ≤ r := by rw [add_sub_cancel_left, abs_of_nonneg hΔ]; exact hΔr
  have hmove : ∀ w : Site l → ℝ, w ∈ gaussFreezeSet x → ‖Real.sqrt v • w‖ ≤ r := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => ?_)
      (Real.sqrt_nonneg _)) hvr
    rw [Real.norm_eq_abs]
    exact hw y
  have hstep : ∀ ω ∈ A, ∀ w : Site l → ℝ,
      |(if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
        else Φ (θ ω) (Z ω, s + Δ)) - Φ (θ ω) (Z ω, s + Δ)| ≤ 2 * max Kb 0 * r := by
    intro ω hω w
    split_ifs with hw
    · have e1 := hlip ω hω (Z ω + Real.sqrt v • w) (s + Δ)
        (by rw [add_sub_cancel_left]; exact hmove w hw) hs'r
      have e2 := hlip ω hω (Z ω) (s + Δ) (by rw [sub_self, norm_zero]; exact hr0) hs'r
      have e3 : Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) - Φ (θ ω) (Z ω, s + Δ) =
          (Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) - Φ (θ ω) (Z ω, s)) -
            (Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s)) := by ring
      rw [e3]
      exact (abs_sub _ _).trans (by linarith)
    · rw [sub_self, abs_zero]
      positivity
  have hWb : ∀ ω, |W ω| ≤ 2 * max Kb 0 * r := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [hWdef, hfdef, hYdef, Set.indicator_of_mem hω, one_mul]
      exact hstep ω hω _
    · simp only [hWdef, hfdef, hYdef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      positivity
  have hY0b : ∀ ω, |Y0 ω| ≤ max Kb 0 * r := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [hY0def, Set.indicator_of_mem hω]
      exact hlip ω hω (Z ω) (s + Δ) (by rw [sub_self, norm_zero]; exact hr0) hs'r
    · rw [hY0def, Set.indicator_of_notMem hω, abs_zero]
      exact mul_nonneg hKb0 hr0
  -- measurability and integrability
  have hWm : Measurable W := hf.comp ((hY.mono hm le_rfl).prodMk hG)
  have hWi : Integrable W (gridMeasure P) :=
    Integrable.of_bound hWm.aestronglyMeasurable (2 * max Kb 0 * r)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb ω)
  have hY0s : StronglyMeasurable[gridPast k] Y0 := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
    have h1 : Measurable fun ω => Φ (θ ω) (Z ω, s + Δ) :=
      hΦ.comp (hθ.prodMk (hZ.prodMk measurable_const))
    have h2 : Measurable fun ω => Φ (θ ω) (Z ω, s) :=
      hΦ.comp (hθ.prodMk (hZ.prodMk measurable_const))
    exact ((h1.sub h2).indicator hA).stronglyMeasurable
  have hY0i : Integrable Y0 (gridMeasure P) :=
    Integrable.of_bound (hY0s.mono hm).aestronglyMeasurable (max Kb 0 * r)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY0b ω)
  -- the increment is the time part plus the frozen Gaussian step
  have hsplit : A.indicator D = Y0 + W := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Pi.add_apply, hY0def, hWdef, hfdef, hYdef, Set.indicator_of_mem hω, one_mul,
        hD ω hω]
      split_ifs <;> simp
    · simp [hY0def, hWdef, hfdef, hYdef, Set.indicator_of_notMem hω]
  have hmean : (gridMeasure P)[A.indicator D | gridPast k] =ᵐ[gridMeasure P]
      Y0 + (gridMeasure P)[W | gridPast k] := by
    rw [hsplit]
    refine (condExp_add hY0i hWi _).trans ?_
    rw [condExp_of_stronglyMeasurable hm hY0s hY0i]
  have hfz : (gridMeasure P)[W | gridPast k] =ᵐ[gridMeasure P]
      fun ω => ∫ w, f (Y ω) w ∂stdGauss (Site l) := grid_freeze P k Y hY f hf hWi
  -- the second moment of the frozen step
  have hf2 : Measurable (Function.uncurry fun p w => f p w ^ 2) := hf.pow_const 2
  have hW2i : Integrable (fun ω => W ω ^ 2) (gridMeasure P) :=
    Integrable.of_bound (hWm.pow_const 2).aestronglyMeasurable ((2 * max Kb 0 * r) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hWb ω) 2)
  have hfz2 : (gridMeasure P)[fun ω => W ω ^ 2 | gridPast k] =ᵐ[gridMeasure P]
      fun ω => ∫ w, f (Y ω) w ^ 2 ∂stdGauss (Site l) :=
    grid_freeze P k Y hY (fun p w => f p w ^ 2) hf2 hW2i
  have hvar := dyn_condVar_le hm hWi hWb
  -- the centred increment on `A`
  have hcb : ∀ᵐ ω ∂gridMeasure P, |(gridMeasure P)[W | gridPast k] ω| ≤ 2 * max Kb 0 * r :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hWb)
  have hcm : StronglyMeasurable ((gridMeasure P)[W | gridPast k]) :=
    stronglyMeasurable_condExp.mono hm
  have hWWi : Integrable (fun ω => (W ω - (gridMeasure P)[W | gridPast k] ω) ^ 2)
      (gridMeasure P) :=
    Integrable.of_bound ((hWm.aestronglyMeasurable.sub hcm.aestronglyMeasurable).pow 2)
      ((4 * max Kb 0 * r) ^ 2) (hcb.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (by linarith [hWb ω]))
  have hvi : A.indicator (fun ω => (D ω - (gridMeasure P)[A.indicator D | gridPast k] ω) ^ 2)
      =ᵐ[gridMeasure P]
      A.indicator (fun ω => (W ω - (gridMeasure P)[W | gridPast k] ω) ^ 2) := by
    filter_upwards [hmean] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, hω, Pi.add_apply]
      have h := congrFun hsplit ω
      rw [Set.indicator_of_mem hωA, Pi.add_apply] at h
      rw [h]
      ring
    · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]
  have hind := condExp_indicator (m := gridPast k) hWWi hA
  filter_upwards [hmean, hfz, condExp_congr_ae (m := gridPast k) hvi, hind, hvar, hfz2]
    with ω h1 h2 h3 h4 h5 h6 hωA
  -- the caps at the state of `ω`
  obtain ⟨cap1, cap2, cap3, -, -⟩ := jointCap_step (Φ (θ ω)) (Z ω) s r (K ω) Δ
    (Real.sqrt v * x) (hK ω hωA) hΔ hΔr hvr
  set U : Set (Site l → ℝ) := {z | ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z} with hUdef
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z from hz).eventually (by decide)
  have hF3 : ContDiffOn ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) U := fun z hz =>
    (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s + Δ)) z from hz).contDiffWithinAt
  have hball : Metric.closedBall (Z ω) (Real.sqrt v * x) ⊆ U := fun z hz => (cap1 z hz).1
  have hKz : ∀ z ∈ Metric.closedBall (Z ω) (Real.sqrt v * x), ∀ i ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ i (fun Z' => Φ (θ ω) (Z', s + Δ)) z‖ ≤ K ω := fun z hz => (cap1 z hz).2
  have htay := gaussStep_taylor_sharp hU hF3 (Z ω) hv hx hball hKz
  have hsq := gaussStep_sq hU hF3 (Z ω) hv hx hball hKz
  have hYω : ∀ w, f (Y ω) w = (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
      else Φ (θ ω) (Z ω, s + Δ)) - Φ (θ ω) (Z ω, s + Δ) := fun w => by
    simp only [hfdef, hYdef, Set.indicator_of_mem hωA, one_mul]
  refine ⟨?_, ?_⟩
  · have hΦm : Measurable fun Z' : Site l → ℝ => Φ (θ ω) (Z', s + Δ) :=
      hΦ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hint : Integrable (fun w => if w ∈ gaussFreezeSet x then
        Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) else Φ (θ ω) (Z ω, s + Δ)) (stdGauss (Site l)) := by
      refine Integrable.of_bound (Measurable.ite hBm
        (hΦm.comp (f := fun w : Site l → ℝ => Z ω + Real.sqrt v • w) (by fun_prop))
        measurable_const).aestronglyMeasurable
        (2 * max Kb 0 * r + |Φ (θ ω) (Z ω, s + Δ)|) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      exact (sub_le_iff_le_add.1 (abs_sub_abs_le_abs_sub _ _)).trans
        (add_le_add (hstep ω hωA w) le_rfl)
    have hWmean : ∫ w, f (Y ω) w ∂stdGauss (Site l) =
        (∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
          else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) := by
      rw [integral_congr_ae (ae_of_all _ hYω), integral_sub hint (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [h1, Pi.add_apply, h2, hWmean, hY0def, Set.indicator_of_mem hωA]
    have hv2 : 0 ≤ v / 2 := by positivity
    have e : Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s) +
        ((∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
          else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ)) -
        (Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s +
          v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω)) =
        (Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s) - Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s) +
        ((∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
          else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) -
          v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω)) +
        v / 2 * (laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) -
          laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω)) := by ring
    rw [e]
    have h3' : |v / 2 * (laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) -
        laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω))| ≤
        v / 2 * ((Fintype.card (Site l) : ℝ) * K ω * Δ) := by
      rw [abs_mul, abs_of_nonneg hv2]
      exact mul_le_mul_of_nonneg_left cap3 hv2
    calc _ ≤ |Φ (θ ω) (Z ω, s + Δ) - Φ (θ ω) (Z ω, s) - Δ * deriv (fun t => Φ (θ ω) (Z ω, t)) s|
          + |(∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ)
            else Φ (θ ω) (Z ω, s + Δ)) ∂stdGauss (Site l)) - Φ (θ ω) (Z ω, s + Δ) -
            v / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω)| +
          |v / 2 * (laplacianAt (fun Z' => Φ (θ ω) (Z', s + Δ)) (Z ω) -
            laplacianAt (fun Z' => Φ (θ ω) (Z', s)) (Z ω))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ K ω * Δ ^ 2 + K ω * ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 +
            v * gaussTail (Fintype.card (Site l)) x) +
          v / 2 * ((Fintype.card (Site l) : ℝ) * K ω * Δ) := add_le_add (add_le_add cap2 htay) h3'
      _ = _ := by ring
  · rw [h3, h4, Set.indicator_of_mem hωA]
    refine h5.trans ?_
    have h6' : (gridMeasure P)[fun ω => W ω ^ 2 | gridPast k] ω =
        ∫ w, (if w ∈ gaussFreezeSet x then Φ (θ ω) (Z ω + Real.sqrt v • w, s + Δ) -
          Φ (θ ω) (Z ω, s + Δ) else 0) ^ 2 ∂stdGauss (Site l) := by
      rw [h6]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [hYω]
      split_ifs <;> simp
    rw [h6']
    refine hsq.trans (le_of_eq ?_)
    congr 2
    exact dyn_grad_inst _ _ _

end Step

/-! ### Size bookkeeping -/

section Sizes

/-- For `N ≥ 1` and an exponent `e ≤ -1`: `N^e ≤ N⁻¹`. -/
private theorem dyn_rpow_inv {N e : ℝ} (hN : 1 ≤ N) (he : e ≤ -1) : N ^ e ≤ N⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN he

/-- The Gaussian tail at a truncation level above `truncCap`: at most `2N_g^{-(A_F+5)}`. -/
private theorem dyn_gT {d n : ℕ} {Ng x AF D : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdN : (d : ℝ) ≤ Ng)
    (hx : 1 ≤ x) (hxN : x ^ 2 ≤ Ng)
    (htr : truncCap d n Ng (max (D + 2) (AF + 4)) ≤ x) :
    gaussTail d x ≤ 2 * Ng ^ (-(AF + 5)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNg : 1 ≤ Ng := hd1.trans hdN
  have hN0 : 0 < Ng := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2nd : (1 : ℝ) ≤ 2 * n * d := by nlinarith
  have hl1 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg h2nd
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have hmax : AF + 4 ≤ max (D + 2) (AF + 4) := le_max_right _ _
  unfold truncCap at htr
  have hLx := (Real.sqrt_le_left (by linarith)).1 htr
  have hL' : Real.log (2 * n * d) + (AF + 6) * Real.log Ng ≤ x ^ 2 / 2 := by nlinarith
  have hexp : Real.exp (-x ^ 2 / 2) ≤ (2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6)) := by
    rw [Real.rpow_def_of_pos hN0,
      ← Real.exp_log (show 0 < (2 * (n : ℝ) * (d : ℝ))⁻¹ by positivity), ← Real.exp_add,
      Real.log_inv]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hT : Ng * Ng ^ (-(AF + 6)) = Ng ^ (-(AF + 5)) := by
    rw [show -(AF + 5) = 1 + -(AF + 6) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hTp : 0 ≤ Ng ^ (-(AF + 6)) := Real.rpow_nonneg hN0.le _
  have hxle : x ≤ Ng := by nlinarith
  unfold gaussTail
  calc (d : ℝ) * (x + 1 + d) * Real.exp (-x ^ 2 / 2)
      ≤ d * (x + 1 + d) * ((2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (x + 1 + d) / (2 * n) * Ng ^ (-(AF + 6)) := by
        field_simp
    _ ≤ (3 * Ng / 2) * Ng ^ (-(AF + 6)) := by
        refine mul_le_mul_of_nonneg_right ?_ hTp
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = 3 / 2 * (Ng * Ng ^ (-(AF + 6))) := by ring
    _ ≤ 2 * Ng ^ (-(AF + 5)) := by
        rw [hT]
        nlinarith [Real.rpow_nonneg hN0.le (-(AF + 5))]

/-- The error of one step against `Δ·N_g^{-(A_F+5)}`: the time Taylor term, the Laplacian shift,
the clock defect, the cubic and the tail terms of the frozen Gaussian step. -/
private theorem dyn_err {Ng AF Δ v β γ d gT K : ℝ} (hNg : 1 ≤ Ng) (hAF : 0 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ)
    (hβv : |v - β * Δ| ≤ γ * Δ ^ 2) (hγ1 : γ ≤ 1) (hd1 : 1 ≤ d) (hdN : d ≤ Ng)
    (hgT : gT ≤ 2 * Ng ^ (-(AF + 5))) (hK : 0 ≤ K) :
    K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)) +
      |v - β * Δ| / 2 * (d * K) ≤ 6 * K * Δ * Ng ^ (-(AF + 5)) := by
  have hN0 : 0 < Ng := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hT0 : 0 ≤ Ng ^ (-(AF + 5)) := Real.rpow_nonneg hN0.le _
  have hM0 : 0 ≤ Ng ^ (-(2 * AF + 36)) := Real.rpow_nonneg hN0.le _
  have hNM : Ng * Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(AF + 5)) := by
    calc Ng * Ng ^ (-(2 * AF + 36)) = Ng ^ (1 + -(2 * AF + 36)) := by
          rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  have hMT : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-(AF + 5)) :=
    le_trans (le_mul_of_one_le_left hM0 hNg) hNM
  have hN3 : Ng ^ 2 * Ng * Ng ^ (-(2 * AF + 36)) ≤ (Ng ^ (-(AF + 5))) ^ 2 := by
    calc Ng ^ 2 * Ng * Ng ^ (-(2 * AF + 36)) =
          Ng ^ (1 + 1 + 1 + -(2 * AF + 36)) := by
          rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
          ring
      _ ≤ Ng ^ (-(AF + 5) + -(AF + 5)) := Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  have h32 : d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ Δ * Ng ^ (-(AF + 5)) := by
    rw [dyn_rpow32 hd0, dyn_rpow32 hv0]
    have hsv : Real.sqrt v ≤ Real.sqrt Δ := Real.sqrt_le_sqrt hvΔ
    have hsq : d * Real.sqrt d * Real.sqrt Δ ≤ Ng ^ (-(AF + 5)) := by
      have hsq2 : (d * Real.sqrt d * Real.sqrt Δ) ^ 2 ≤ (Ng ^ (-(AF + 5))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd0, Real.sq_sqrt hΔ0]
        refine le_trans ?_ hN3
        have h1 : d ^ 2 * d ≤ Ng ^ 2 * Ng :=
          mul_le_mul (pow_le_pow_left₀ hd0 hdN 2) hdN hd0 (by positivity)
        exact mul_le_mul h1 hΔM hΔ0 (by positivity)
      exact (pow_le_pow_iff_left₀ (by positivity) hT0 two_ne_zero).1 hsq2
    have hsv0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
    calc d * Real.sqrt d * (v * Real.sqrt v) ≤ d * Real.sqrt d * (Δ * Real.sqrt Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hvΔ hsv hsv0 hΔ0) (by positivity)
      _ = Δ * (d * Real.sqrt d * Real.sqrt Δ) := by ring
      _ ≤ Δ * Ng ^ (-(AF + 5)) := mul_le_mul_of_nonneg_left hsq hΔ0
  have hΔ2 : Δ ^ 2 ≤ Δ * Ng ^ (-(AF + 5)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hΔM.trans hMT) hΔ0
  have hdΔ : d * Δ ≤ Ng ^ (-(AF + 5)) :=
    le_trans (mul_le_mul hdN hΔM hΔ0 (by linarith)) hNM
  have hvd : v * d * Δ / 2 ≤ Δ * Ng ^ (-(AF + 5)) := by
    have : v * (d * Δ) ≤ Δ * Ng ^ (-(AF + 5)) :=
      mul_le_mul hvΔ hdΔ (by positivity) hΔ0
    nlinarith
  have hvg : v * gT ≤ 2 * Δ * Ng ^ (-(AF + 5)) := by
    rcases le_or_gt 0 gT with hg | hg
    · calc v * gT ≤ Δ * (2 * Ng ^ (-(AF + 5))) := mul_le_mul hvΔ hgT hg hΔ0
        _ = _ := by ring
    · nlinarith
  have hβd : |v - β * Δ| / 2 * d ≤ Δ * Ng ^ (-(AF + 5)) := by
    have h1 : |v - β * Δ| ≤ Δ ^ 2 := hβv.trans (by nlinarith [sq_nonneg Δ])
    have h2 : |v - β * Δ| * d ≤ Δ * (d * Δ) := by
      calc |v - β * Δ| * d ≤ Δ ^ 2 * d := mul_le_mul_of_nonneg_right h1 hd0
        _ = Δ * (d * Δ) := by ring
    have h3 : Δ * (d * Δ) ≤ Δ * Ng ^ (-(AF + 5)) := mul_le_mul_of_nonneg_left hdΔ hΔ0
    nlinarith [abs_nonneg (v - β * Δ)]
  have hsum : Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) +
      |v - β * Δ| / 2 * d ≤ 6 * Δ * Ng ^ (-(AF + 5)) := by
    have : 0 ≤ Δ * Ng ^ (-(AF + 5)) := mul_nonneg hΔ0 hT0
    linarith
  calc K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)) +
        |v - β * Δ| / 2 * (d * K) =
        K * (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) +
          |v - β * Δ| / 2 * d) := by ring
    _ ≤ K * (6 * Δ * Ng ^ (-(AF + 5))) := mul_le_mul_of_nonneg_left hsum hK
    _ = 6 * K * Δ * Ng ^ (-(AF + 5)) := by ring

/-- The two smallness conditions on `N_g`: `6C₁V^{a₁}√V N_g^{-(A_F+5)} ≤ 1` and
`6C₁²V^{2a₁}V⁴Δ ≤ 1`. -/
private theorem dyn_small {Ng AF V C₁ a₁ Δ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (ha : 0 ≤ a₁) (hC : 1 ≤ C₁) (hAF : a₁ + 1 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hN : 6 * C₁ ^ 2 + 6 * C₁ ≤ Ng) :
    6 * C₁ * V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ 1 ∧
      6 * C₁ ^ 2 * (V ^ a₁) ^ 2 * V ^ 4 * Δ ≤ 1 := by
  have hN0 : 0 < Ng := by linarith
  have hPa : V ^ a₁ ≤ Ng ^ a₁ := Real.rpow_le_rpow (by linarith) hVN ha
  have hP0 : 0 ≤ V ^ a₁ := Real.rpow_nonneg (by linarith) _
  have hsV : Real.sqrt V ≤ Ng := by
    refine le_trans ?_ hVN
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hinv : 0 < Ng⁻¹ := inv_pos.2 hN0
  have hNinv : Ng * Ng⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
  refine ⟨?_, ?_⟩
  · have h1 : V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ Ng⁻¹ := by
      calc V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ Ng ^ a₁ * Ng * Ng ^ (-(AF + 5)) := by
            gcongr
        _ = Ng ^ (a₁ + 1 + -(AF + 5)) := by
            rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
        _ ≤ Ng⁻¹ := dyn_rpow_inv hNg (by linarith)
    have h2 : 6 * C₁ * Ng⁻¹ ≤ 1 := by
      have : 6 * C₁ ≤ Ng := by nlinarith
      calc 6 * C₁ * Ng⁻¹ ≤ Ng * Ng⁻¹ := mul_le_mul_of_nonneg_right this hinv.le
        _ = 1 := hNinv
    calc 6 * C₁ * V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5)) =
          6 * C₁ * (V ^ a₁ * Real.sqrt V * Ng ^ (-(AF + 5))) := by ring
      _ ≤ 6 * C₁ * Ng⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 := h2
  · have h1 : (V ^ a₁) ^ 2 * V ^ 4 * Δ ≤ Ng⁻¹ := by
      calc (V ^ a₁) ^ 2 * V ^ 4 * Δ ≤ (Ng ^ a₁) ^ 2 * Ng ^ 4 * Ng ^ (-(2 * AF + 36)) := by
            gcongr
        _ = Ng ^ (a₁ + a₁ + 4 + -(2 * AF + 36)) := by
            rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ ≤ Ng⁻¹ := dyn_rpow_inv hNg (by linarith)
    have h2 : 6 * C₁ ^ 2 * Ng⁻¹ ≤ 1 := by
      have : 6 * C₁ ^ 2 ≤ Ng := by nlinarith
      calc 6 * C₁ ^ 2 * Ng⁻¹ ≤ Ng * Ng⁻¹ := mul_le_mul_of_nonneg_right this hinv.le
        _ = 1 := hNinv
    calc 6 * C₁ ^ 2 * (V ^ a₁) ^ 2 * V ^ 4 * Δ = 6 * C₁ ^ 2 * ((V ^ a₁) ^ 2 * V ^ 4 * Δ) := by
          ring
      _ ≤ 6 * C₁ ^ 2 * Ng⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := h2

/-- The step stays in the cap ball: `Δ ≤ cV^{-a₀}` and `√v·x ≤ cV^{-a₀}`. -/
private theorem dyn_ball {Ng AF V Δ v x c a₀ : ℝ} (hNg : 1 ≤ Ng) (hV : 1 ≤ V) (hVN : V ≤ Ng)
    (hc : 0 < c) (hcN : 1 / c ≤ Ng) (hAF : max a₀ 0 + 1 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hx : 0 ≤ x)
    (hxN : x ^ 2 ≤ Ng) :
    Δ ≤ c * V ^ (-a₀) ∧ Real.sqrt v * x ≤ c * V ^ (-a₀) := by
  have hN0 : 0 < Ng := by linarith
  have hb0 : 0 ≤ max a₀ 0 := le_max_right _ _
  have hVb : Ng ^ (-max a₀ 0) ≤ V ^ (-a₀) :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) hVN (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg (le_max_left _ _)))
  have hcinv : Ng⁻¹ ≤ c := by
    rw [one_div] at hcN
    exact (inv_le_comm₀ hc hN0).1 hcN
  have hQ : Ng ^ (-1 + -max a₀ 0) ≤ c * V ^ (-a₀) := by
    rw [Real.rpow_add hN0, Real.rpow_neg_one]
    exact mul_le_mul hcinv hVb (Real.rpow_nonneg hN0.le _) hc.le
  have hQ0 : 0 ≤ Ng ^ (-1 + -max a₀ 0) := Real.rpow_nonneg hN0.le _
  have hMQ : Ng ^ (-(2 * AF + 36)) ≤ Ng ^ (-1 + -max a₀ 0) :=
    Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
  refine ⟨hΔM.trans (hMQ.trans hQ), ?_⟩
  refine le_trans ?_ hQ
  have hsq : (Real.sqrt v * x) ^ 2 ≤ (Ng ^ (-1 + -max a₀ 0)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv0]
    calc v * x ^ 2 ≤ Δ * Ng := mul_le_mul hvΔ hxN (sq_nonneg _) hΔ0
      _ ≤ Ng ^ (-(2 * AF + 36)) * Ng := mul_le_mul_of_nonneg_right hΔM hN0.le
      _ = Ng ^ (-(2 * AF + 36) + 1) := by rw [Real.rpow_add hN0, Real.rpow_one]
      _ ≤ Ng ^ ((-1 + -max a₀ 0) + (-1 + -max a₀ 0)) :=
          Real.rpow_le_rpow_of_exponent_le hNg (by linarith)
      _ = _ := by rw [Real.rpow_add hN0]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) hQ0 two_ne_zero).1 hsq

/-- The mean of `R'` against its drift: `|m| ≤ Cs R'√γΔ + rem` from the generator bound and the
step error. -/
private theorem dyn_meanR {m g dv lap Δ v β d K E Cs₁ Cs sγ R e rem : ℝ}
    (hm : |m - (Δ * dv + v / 2 * lap)| ≤ K * E) (hg : g = dv + β / 2 * lap)
    (hgb : |g| ≤ Cs₁ * sγ * R) (hlap : |lap| ≤ d * K)
    (herr : K * E + |v - β * Δ| / 2 * (d * K) ≤ e) (he : e ≤ R * sγ * Δ) (hΔ : 0 ≤ Δ)
    (hCs : Cs₁ + 1 ≤ Cs) (hR : 0 ≤ R) (hsγ : 0 ≤ sγ) (hrem : 0 ≤ rem) :
    |m| ≤ Cs * R * sγ * Δ + rem := by
  have e1 : m - Δ * g = (m - (Δ * dv + v / 2 * lap)) + (v - β * Δ) / 2 * lap := by
    rw [hg]
    ring
  have h1 : |(v - β * Δ) / 2 * lap| ≤ |v - β * Δ| / 2 * (d * K) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left hlap (by positivity)
  have h2 : |m - Δ * g| ≤ e := by
    rw [e1]
    exact (abs_add_le _ _).trans (by linarith)
  have h3 : |Δ * g| ≤ Δ * (Cs₁ * sγ * R) := by
    rw [abs_mul, abs_of_nonneg hΔ]
    exact mul_le_mul_of_nonneg_left hgb hΔ
  have h4 : |m| ≤ |m - Δ * g| + |Δ * g| := by
    have := abs_add_le (m - Δ * g) (Δ * g)
    rwa [sub_add_cancel] at this
  have h5 : 0 ≤ R * sγ * Δ := by positivity
  nlinarith

/-- The mean of `F` against its drift: `m ≤ (−F + Cs√F R' + Cs√γF^{3/4}√R')Δ + rem`. -/
private theorem dyn_meanF {m g dv lap Δ v β d K E e FF q1 q2 q3 R Cs₂ Cs sγ rem : ℝ}
    (hm : |m - (Δ * dv + v / 2 * lap)| ≤ K * E) (hg : g = dv + β / 2 * lap)
    (hgb : g ≤ -FF + Cs₂ * q1 * R + Cs₂ * sγ * q2 * q3) (hlap : |lap| ≤ d * K)
    (herr : K * E + |v - β * Δ| / 2 * (d * K) ≤ e) (he : e ≤ q1 * R * Δ) (hΔ : 0 ≤ Δ)
    (hCs : Cs₂ + 1 ≤ Cs) (hq1 : 0 ≤ q1) (hR : 0 ≤ R) (hsγ : 0 ≤ sγ)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hrem : 0 ≤ rem) :
    m ≤ (-FF + Cs * q1 * R + Cs * sγ * q2 * q3) * Δ + rem := by
  have e1 : m - Δ * g = (m - (Δ * dv + v / 2 * lap)) + (v - β * Δ) / 2 * lap := by
    rw [hg]
    ring
  have h1 : |(v - β * Δ) / 2 * lap| ≤ |v - β * Δ| / 2 * (d * K) := by
    rw [abs_mul, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left hlap (by positivity)
  have h2 : m - Δ * g ≤ e := by
    rw [e1]
    exact (le_abs_self _).trans ((abs_add_le _ _).trans (by linarith))
  have h3 : Δ * g ≤ Δ * (-FF + Cs₂ * q1 * R + Cs₂ * sγ * q2 * q3) :=
    mul_le_mul_of_nonneg_left hgb hΔ
  have h4 : Cs₂ * q1 * R * Δ + q1 * R * Δ ≤ Cs * q1 * R * Δ := by
    have : 0 ≤ q1 * R * Δ := by positivity
    nlinarith
  have h5 : Cs₂ * sγ * q2 * q3 * Δ ≤ Cs * sγ * q2 * q3 * Δ := by
    have : 0 ≤ sγ * q2 * q3 * Δ := by positivity
    nlinarith
  nlinarith

/-- The conditional variance against the bracket: from the frozen second moment, the shift of the
gradient over the step and `v ≤ βΔ`. -/
private theorem dyn_var_le {var v Δ β Sg' Sg d K B X : ℝ}
    (hvar : var ≤ 2 * v * Sg' + 2 * K ^ 2 * v ^ 2 * d ^ 2)
    (hSg : Sg' ≤ 2 * Sg + 2 * d * (K * Δ) ^ 2) (hSg0 : 0 ≤ Sg) (hbr : β * Sg ≤ B)
    (hv0 : 0 ≤ v) (hvβ : v ≤ β * Δ) (hvΔ : v ≤ Δ) (hΔ1 : Δ ≤ 1) (hd1 : 1 ≤ d)
    (hX : 6 * d ^ 2 * K ^ 2 * Δ ^ 2 ≤ X) : var ≤ 4 * Δ * B + X := by
  have hΔ0 : 0 ≤ Δ := hv0.trans hvΔ
  have h1 : 2 * v * Sg' ≤ 4 * (v * Sg) + 4 * v * d * (K * Δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hSg (by positivity : (0 : ℝ) ≤ 2 * v)
    linarith
  have h2 : v * Sg ≤ Δ * B := by
    calc v * Sg ≤ β * Δ * Sg := mul_le_mul_of_nonneg_right hvβ hSg0
      _ = Δ * (β * Sg) := by ring
      _ ≤ Δ * B := mul_le_mul_of_nonneg_left hbr hΔ0
  have hKΔ : 0 ≤ (K * Δ) ^ 2 := sq_nonneg _
  have h3 : v * d * (K * Δ) ^ 2 ≤ d ^ 2 * K ^ 2 * Δ ^ 2 := by
    have hv1 : v ≤ 1 := hvΔ.trans hΔ1
    have : v * d ≤ d ^ 2 := by nlinarith
    calc v * d * (K * Δ) ^ 2 ≤ d ^ 2 * (K * Δ) ^ 2 := mul_le_mul_of_nonneg_right this hKΔ
      _ = d ^ 2 * K ^ 2 * Δ ^ 2 := by ring
  have h4 : K ^ 2 * v ^ 2 * d ^ 2 ≤ d ^ 2 * K ^ 2 * Δ ^ 2 := by
    have : v ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ hv0 hvΔ 2
    calc K ^ 2 * v ^ 2 * d ^ 2 = (K ^ 2 * d ^ 2) * v ^ 2 := by ring
      _ ≤ (K ^ 2 * d ^ 2) * Δ ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = d ^ 2 * K ^ 2 * Δ ^ 2 := by ring
  linarith

/-- The four bounds of one step from the frozen-step estimates, the generator bounds and the
size conditions, with `K_R = C₁PaR'`, `K_F = C₁PaR'²` and `Cs = 4max(Cs₁, Cs₂) + 1`. -/
private theorem dyn_assemble {R0 F0 mR mF vR vF Δ v β γ d V Ng AF C₁ Pa Cs₁ Cs₂ rem gT
    dR lR SR SR' dF lF SF SF' : ℝ}
    (hR0 : 0 ≤ R0) (hF0 : 0 ≤ F0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hγV : 1 / γ ≤ V)
    (hV1 : 1 ≤ V) (hNg1 : 1 ≤ Ng) (hAF : 0 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ Ng ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvβ : v ≤ β * Δ) (hvΔ : v ≤ Δ)
    (hβv : |v - β * Δ| ≤ γ * Δ ^ 2) (hdV : d = V) (hVN : V ≤ Ng)
    (hgT : gT ≤ 2 * Ng ^ (-(AF + 5))) (hC1 : 1 ≤ C₁) (hPa : 0 ≤ Pa)
    (hsm1 : 6 * C₁ * Pa * Real.sqrt V * Ng ^ (-(AF + 5)) ≤ 1)
    (hsm2 : 6 * C₁ ^ 2 * Pa ^ 2 * V ^ 4 * Δ ≤ 1)
    (hRF : R0 ^ 2 ≤ V * γ * F0) (hrem : 0 ≤ rem) (hCs₁ : 0 < Cs₁)
    (hRm : |mR - (Δ * dR + v / 2 * lR)| ≤ C₁ * Pa * R0 *
      (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)))
    (hgR : |dR + β / 2 * lR| ≤ Cs₁ * Real.sqrt γ * R0) (hlR : |lR| ≤ d * (C₁ * Pa * R0))
    (hRv : vR ≤ 2 * v * SR' + 2 * (C₁ * Pa * R0) ^ 2 * v ^ 2 * d ^ 2)
    (hSR : SR' ≤ 2 * SR + 2 * d * (C₁ * Pa * R0 * Δ) ^ 2) (hSR0 : 0 ≤ SR)
    (hbR : β * SR ≤ Cs₁ * γ * F0)
    (hFm : |mF - (Δ * dF + v / 2 * lF)| ≤ C₁ * Pa * R0 ^ 2 *
      (Δ ^ 2 + v * d * Δ / 2 + (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT)))
    (hgF : dF + β / 2 * lF ≤ -F0 + Cs₂ * Real.sqrt F0 * R0 +
      Cs₂ * Real.sqrt γ * F0 ^ (3 / 4 : ℝ) * Real.sqrt R0)
    (hlF : |lF| ≤ d * (C₁ * Pa * R0 ^ 2))
    (hFv : vF ≤ 2 * v * SF' + 2 * (C₁ * Pa * R0 ^ 2) ^ 2 * v ^ 2 * d ^ 2)
    (hSF : SF' ≤ 2 * SF + 2 * d * (C₁ * Pa * R0 ^ 2 * Δ) ^ 2) (hSF0 : 0 ≤ SF)
    (hbF : β * SF ≤ Cs₂ * γ * F0 ^ 2) :
    |mR| ≤ (4 * max Cs₁ Cs₂ + 1) * R0 * Real.sqrt γ * Δ + rem ∧
      mF ≤ (-F0 + (4 * max Cs₁ Cs₂ + 1) * Real.sqrt F0 * R0 +
        (4 * max Cs₁ Cs₂ + 1) * Real.sqrt γ * F0 ^ (3 / 4 : ℝ) * Real.sqrt R0) * Δ + rem ∧
      vR ≤ (4 * max Cs₁ Cs₂ + 1) * F0 * γ * Δ + rem ∧
      vF ≤ (4 * max Cs₁ Cs₂ + 1) * F0 ^ 2 * γ * Δ + rem := by
  have hmax1 : Cs₁ ≤ max Cs₁ Cs₂ := le_max_left _ _
  have hmax2 : Cs₂ ≤ max Cs₁ Cs₂ := le_max_right _ _
  have hd1 : 1 ≤ d := by rw [hdV]; exact hV1
  have hdN : d ≤ Ng := by rw [hdV]; exact hVN
  have hΔ1 : Δ ≤ 1 := hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hsγV : 1 ≤ Real.sqrt γ * Real.sqrt V := by
    rw [← Real.sqrt_mul hγ0.le]
    refine Real.one_le_sqrt.2 ?_
    have := (div_le_iff₀ hγ0).1 hγV
    linarith
  have hsV0 : 0 < Real.sqrt V := Real.sqrt_pos.2 (by linarith)
  have hX : 6 * C₁ * Pa * Ng ^ (-(AF + 5)) ≤ Real.sqrt γ := by
    refine le_of_mul_le_mul_right ?_ hsV0
    calc 6 * C₁ * Pa * Ng ^ (-(AF + 5)) * Real.sqrt V =
          6 * C₁ * Pa * Real.sqrt V * Ng ^ (-(AF + 5)) := by ring
      _ ≤ 1 := hsm1
      _ ≤ _ := hsγV
  have hKR0 : 0 ≤ C₁ * Pa * R0 := by positivity
  have hKF0 : 0 ≤ C₁ * Pa * R0 ^ 2 := by positivity
  have herrR := dyn_err hNg1 (by linarith) hΔ0 hΔM hv0 hvΔ hβv hγ1 hd1 hdN hgT hKR0
  have herrF := dyn_err hNg1 (by linarith) hΔ0 hΔM hv0 hvΔ hβv hγ1 hd1 hdN hgT hKF0
  have hRγ : R0 ^ 2 ≤ V * F0 := by
    have h1 : V * γ * F0 ≤ V * 1 * F0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ1 (by linarith)) hF0
    linarith
  have hRsF : R0 ≤ Real.sqrt V * Real.sqrt F0 := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq hR0]
    exact Real.sqrt_le_sqrt hRγ
  have heR : 6 * (C₁ * Pa * R0) * Δ * Ng ^ (-(AF + 5)) ≤
      R0 * Real.sqrt γ * Δ := by
    calc 6 * (C₁ * Pa * R0) * Δ * Ng ^ (-(AF + 5)) =
          (6 * C₁ * Pa * Ng ^ (-(AF + 5))) * (R0 * Δ) := by ring
      _ ≤ Real.sqrt γ * (R0 * Δ) :=
          mul_le_mul_of_nonneg_right hX (mul_nonneg hR0 hΔ0)
      _ = _ := by ring
  have heF : 6 * (C₁ * Pa * R0 ^ 2) * Δ * Ng ^ (-(AF + 5)) ≤
      Real.sqrt F0 * R0 * Δ := by
    have h1 : R0 ^ 2 ≤ R0 * (Real.sqrt V * Real.sqrt F0) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hRsF hR0
    have h2 : 0 ≤ 6 * C₁ * Pa * Δ * Ng ^ (-(AF + 5)) := by positivity
    calc 6 * (C₁ * Pa * R0 ^ 2) * Δ * Ng ^ (-(AF + 5)) =
          (6 * C₁ * Pa * Δ * Ng ^ (-(AF + 5))) * R0 ^ 2 := by ring
      _ ≤ (6 * C₁ * Pa * Δ * Ng ^ (-(AF + 5))) *
            (R0 * (Real.sqrt V * Real.sqrt F0)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = (6 * C₁ * Pa * Real.sqrt V *
            Ng ^ (-(AF + 5))) * (Real.sqrt F0 * R0 * Δ) := by ring
      _ ≤ 1 * (Real.sqrt F0 * R0 * Δ) :=
          mul_le_mul_of_nonneg_right hsm1
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR0) hΔ0)
      _ = _ := one_mul _
  have hXR : 6 * d ^ 2 *
      (C₁ * Pa * R0) ^ 2 * Δ ^ 2 ≤ γ * F0 * Δ := by
    rw [hdV]
    have hγF : 0 ≤ γ * F0 * Δ := mul_nonneg (mul_nonneg hγ0.le hF0) hΔ0
    have hV3 : V ^ 3 ≤ V ^ 4 :=
      pow_le_pow_right₀ hV1 (by norm_num)
    have hQ : 0 ≤ 6 * C₁ ^ 2 * Pa ^ 2 * Δ := by positivity
    calc 6 * V ^ 2 * (C₁ * Pa * R0) ^ 2 * Δ ^ 2 =
          (6 * C₁ ^ 2 * Pa ^ 2 * Δ) * V ^ 2 *
            Δ * R0 ^ 2 := by ring
      _ ≤ (6 * C₁ ^ 2 * Pa ^ 2 * Δ) * V ^ 2 *
            Δ * (V * γ * F0) := by gcongr
      _ = (6 * C₁ ^ 2 * Pa ^ 2 * Δ * V ^ 3) *
            (γ * F0 * Δ) := by ring
      _ ≤ (6 * C₁ ^ 2 * Pa ^ 2 * Δ * V ^ 4) *
            (γ * F0 * Δ) := by gcongr
      _ = (6 * C₁ ^ 2 * Pa ^ 2 * V ^ 4 * Δ) *
            (γ * F0 * Δ) := by ring
      _ ≤ 1 * (γ * F0 * Δ) := mul_le_mul_of_nonneg_right hsm2 hγF
      _ = _ := one_mul _
  have hXF : 6 * d ^ 2 *
      (C₁ * Pa * R0 ^ 2) ^ 2 * Δ ^ 2 ≤
        γ * F0 ^ 2 * Δ := by
    rw [hdV]
    have hγF : 0 ≤ γ * F0 ^ 2 * Δ := by positivity
    have hR4 : (R0 ^ 2) ^ 2 ≤ V ^ 2 * γ * F0 ^ 2 := by
      have h1 : (R0 ^ 2) ^ 2 ≤ (V * γ * F0) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hRF 2
      have h2 : γ ^ 2 ≤ γ := by nlinarith
      have h3 : 0 ≤ V ^ 2 * F0 ^ 2 := by positivity
      calc (R0 ^ 2) ^ 2 ≤ (V * γ * F0) ^ 2 := h1
        _ = V ^ 2 * F0 ^ 2 * γ ^ 2 := by ring
        _ ≤ V ^ 2 * F0 ^ 2 * γ := mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    calc 6 * V ^ 2 * (C₁ * Pa * R0 ^ 2) ^ 2 *
          Δ ^ 2 =
          (6 * C₁ ^ 2 * Pa ^ 2 * Δ) * V ^ 2 *
            Δ * (R0 ^ 2) ^ 2 := by ring
      _ ≤ (6 * C₁ ^ 2 * Pa ^ 2 * Δ) * V ^ 2 *
            Δ * (V ^ 2 * γ * F0 ^ 2) := by gcongr
      _ = (6 * C₁ ^ 2 * Pa ^ 2 * V ^ 4 * Δ) *
            (γ * F0 ^ 2 * Δ) := by ring
      _ ≤ 1 * (γ * F0 ^ 2 * Δ) := mul_le_mul_of_nonneg_right hsm2 hγF
      _ = _ := one_mul _
  have hsγ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hvarR := dyn_var_le hRv hSR hSR0 hbR hv0 hvβ hvΔ
    hΔ1 hd1 hXR
  have hvarF := dyn_var_le hFv hSF hSF0 hbF hv0 hvβ hvΔ
    hΔ1 hd1 hXF
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dyn_meanR (β := β) hRm rfl hgR hlR herrR heR hΔ0 (by linarith)
      hR0 hsγ0 hrem
  · exact dyn_meanF (β := β) hFm rfl hgF hlF herrF heF hΔ0 (by linarith)
      (Real.sqrt_nonneg _) hR0 hsγ0 (Real.rpow_nonneg hF0 _) (Real.sqrt_nonneg _)
      hrem
  · refine hvarR.trans ?_
    have h0 : 0 ≤ F0 * γ * Δ := mul_nonneg (mul_nonneg hF0 hγ0.le) hΔ0
    have h1 := mul_le_mul_of_nonneg_right hmax1 h0
    calc 4 * Δ * (Cs₁ * γ * F0) + γ * F0 * Δ = 4 * (Cs₁ * (F0 * γ * Δ)) + F0 * γ * Δ := by ring
      _ ≤ 4 * (max Cs₁ Cs₂ * (F0 * γ * Δ)) + F0 * γ * Δ := by linarith
      _ ≤ (4 * max Cs₁ Cs₂ + 1) * F0 * γ * Δ + rem := by linarith
  · refine hvarF.trans ?_
    have h0 : 0 ≤ F0 ^ 2 * γ * Δ := by positivity
    have h1 := mul_le_mul_of_nonneg_right hmax2 h0
    calc 4 * Δ * (Cs₂ * γ * F0 ^ 2) + γ * F0 ^ 2 * Δ =
          4 * (Cs₂ * (F0 ^ 2 * γ * Δ)) + F0 ^ 2 * γ * Δ := by ring
      _ ≤ 4 * (max Cs₁ Cs₂ * (F0 ^ 2 * γ * Δ)) + F0 ^ 2 * γ * Δ := by linarith
      _ ≤ (4 * max Cs₁ Cs₂ + 1) * F0 ^ 2 * γ * Δ + rem := by linarith

end Sizes

/-! ### The step of (18.6) -/

/-- P-D: one grid step of `R' = ‖RGξ‖₂²` and `F = ‖RGξ‖⁴_{4,c}` for a fixed real input `ξ`
of norm at most one chosen at the start node: conditional drifts and variances of (18.6) with
remainder `δ^{3/2}V^{C'}(R' + F^{1/2})`, no hypothesis on `F/R'²`; the increments are taken
on the event `A` (alive and in the guard at the node). -/
theorem dynamics_step (gp : GuardPar) (hgp : 0 < gp.q ∧ gp.q < 1 ∧ 1 ≤ gp.J ∧ 1 ≤ gp.Ac)
    (aH D : ℝ) :
    ∃ Cs C' : ℝ, 0 < Cs ∧ ∃ AF0 : ℝ, ∀ AF : ℝ, AF0 ≤ AF → ∃ N0 : ℝ,
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (r : Run l n Ωs) (Ng : ℝ)
      (ξ : GridSpace (Site l) n Ωs → Site l → ℂ) (j : ℕ),
      RunHyps r gp aH Ng N0 AF D → Measurable[gridPast r.k₀] ξ →
      (∀ ω x, (ξ ω x).im = 0) →
      (∀ ω, ∑ x, ‖ξ ω x‖ ^ 2 ≤ 1) →
      let μ := gridMeasure P
      let R' : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => Rq (r.dat ω i) (ξ ω)
      let F : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => Fq (r.dat ω i) (ξ ω)
      let dt := r.t (j + 1) - r.t j
      let rem : GridSpace (Site l) n Ωs → ℝ := fun ω =>
        r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ C' *
          (R' j ω + Real.sqrt (F j ω))
      let A := {ω : GridSpace (Site l) n Ωs | (r.st ω j).1 = true ∧
        (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)}
      let mR := μ[A.indicator (fun ω => R' (j + 1) ω - R' j ω) | gridPast (r.k₀ + j)]
      let mF := μ[A.indicator (fun ω => F (j + 1) ω - F j ω) | gridPast (r.k₀ + j)]
      ∀ᵐ ω ∂μ, ω ∈ A →
        |mR ω| ≤ Cs * R' j ω * Real.sqrt r.γ * dt + rem ω ∧
        mF ω ≤ (-F j ω + Cs * Real.sqrt (F j ω) * R' j ω +
          Cs * Real.sqrt r.γ * F j ω ^ (3 / 4 : ℝ) * Real.sqrt (R' j ω)) * dt + rem ω ∧
        μ[A.indicator (fun ω => (R' (j + 1) ω - R' j ω - mR ω) ^ 2) |
            gridPast (r.k₀ + j)] ω ≤
          Cs * F j ω * r.γ * dt + rem ω ∧
        μ[A.indicator (fun ω => (F (j + 1) ω - F j ω - mF ω) ^ 2) |
            gridPast (r.k₀ + j)] ω ≤
          Cs * F j ω ^ 2 * r.γ * dt + rem ω := by

  classical
  obtain ⟨Cs₁, hCs₁, hgR⟩ := dynamics_genR gp hgp
  obtain ⟨Cs₂, hCs₂, hgF⟩ := dynamics_genF gp hgp
  obtain ⟨c, hc, a₀, a, C, hcap⟩ := dynamics_caps gp.q ⟨hgp.1.le, hgp.2.1⟩ aH
  have hmax1 : Cs₁ ≤ max Cs₁ Cs₂ := le_max_left _ _
  have hmax2 : Cs₂ ≤ max Cs₁ Cs₂ := le_max_right _ _
  refine ⟨4 * max Cs₁ Cs₂ + 1, 0, by linarith, max a₀ 0 + max a 0 + 1, fun AF hAF => ?_⟩
  refine ⟨max (max 2 (1 / c)) (6 * max C 1 ^ 2 + 6 * max C 1), ?_⟩
  intro l _ n Ωs _ P _ r Ng ξ j hRH hξ hreal hnorm μ R' F dt rem A mR mF
  have hRH' := hRH
  obtain ⟨hgpr, hB, hz, hBase, hGS, hE, hgn⟩ := hRH'
  obtain ⟨hγ0, hγ1, hγV, hN0, hVNg, hmesh, hx1, htrunc, hxNg⟩ := hGS
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    nlinarith
  have hNg1 : 1 ≤ Ng := hl1.trans hVNg
  have hAF1 : 1 ≤ AF := by
    have := le_max_right a₀ 0
    have := le_max_right a 0
    linarith
  have hR0 : ∀ i ω, 0 ≤ R' i ω := fun i ω =>
    show 0 ≤ Rq (r.dat ω i) (ξ ω) from dynGenR_Rq_nonneg _ _
  have hF0 : ∀ i ω, 0 ≤ F i ω := fun i ω =>
    show 0 ≤ Fq (r.dat ω i) (ξ ω) from
      dynGenR_Fq_nonneg _ (one_div_pos.2 hγ0) (mul_pos hγ0 (Real.exp_pos _)).le _
  by_cases hk : r.k₀ + j < n
  swap
  · -- after the last node nothing moves
    have hst : ∀ ω, r.dat ω (j + 1) = r.dat ω j := fun ω => by
      unfold Run.dat
      rw [dyn_st_end r ω j hk, dyn_t_end r j hk]
    have hRe : ∀ ω, R' (j + 1) ω = R' j ω := fun ω =>
      show Rq (r.dat ω (j + 1)) (ξ ω) = Rq (r.dat ω j) (ξ ω) by rw [hst ω]
    have hFe : ∀ ω, F (j + 1) ω = F j ω := fun ω =>
      show Fq (r.dat ω (j + 1)) (ξ ω) = Fq (r.dat ω j) (ξ ω) by rw [hst ω]
    have hdt : dt = 0 := show r.t (j + 1) - r.t j = 0 by rw [dyn_t_end r j hk, sub_self]
    have hv : r.g.stepVarN r.γ (r.k₀ + j) = 0 := by simp [GridNodes.stepVarN, hk]
    have hrem : ∀ ω, rem ω = 0 := fun ω => by
      show r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ (0 : ℝ) *
        (R' j ω + Real.sqrt (F j ω)) = 0
      rw [hv, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
    have hmR : mR = 0 := by
      show μ[A.indicator (fun ω => R' (j + 1) ω - R' j ω) | gridPast (r.k₀ + j)] = 0
      have : A.indicator (fun ω => R' (j + 1) ω - R' j ω) = 0 := by
        funext ω
        simp [hRe]
      rw [this, condExp_zero]
    have hmF : mF = 0 := by
      show μ[A.indicator (fun ω => F (j + 1) ω - F j ω) | gridPast (r.k₀ + j)] = 0
      have : A.indicator (fun ω => F (j + 1) ω - F j ω) = 0 := by
        funext ω
        simp [hFe]
      rw [this, condExp_zero]
    have hvR : μ[A.indicator (fun ω => (R' (j + 1) ω - R' j ω - mR ω) ^ 2) |
        gridPast (r.k₀ + j)] = 0 := by
      have : A.indicator (fun ω => (R' (j + 1) ω - R' j ω - mR ω) ^ 2) = 0 := by
        funext ω
        simp [hRe, hmR]
      rw [this, condExp_zero]
    have hvF : μ[A.indicator (fun ω => (F (j + 1) ω - F j ω - mF ω) ^ 2) |
        gridPast (r.k₀ + j)] = 0 := by
      have : A.indicator (fun ω => (F (j + 1) ω - F j ω - mF ω) ^ 2) = 0 := by
        funext ω
        simp [hFe, hmF]
      rw [this, condExp_zero]
    refine ae_of_all _ fun ω _ => ?_
    rw [hvR, hvF, hmR, hmF, hdt, hrem ω]
    simp
  -- one genuine step: times, step variance and sizes
  have hn1 : 1 ≤ n := by omega
  have hs0 : 0 ≤ r.t j := chain_time_nonneg _ _
  have hsV : r.t j ≤ 1 + Real.log ((l : ℝ) ^ 2) := (i9_time_le_end r.g _).trans hgn
  obtain ⟨hlt, hstepM⟩ := i9_step r.g hk
  have hdt : dt = gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j) := rfl
  have hΔ0 : 0 ≤ dt := by rw [hdt]; linarith
  have hΔM : dt ≤ Ng ^ (-(2 * AF + 36)) := by rw [hdt]; exact hstepM.trans hmesh
  have hΔ1 : dt ≤ 1 := hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hNg1 (by linarith))
  have hv : r.g.stepVarN r.γ (r.k₀ + j) = remVar r.γ (r.t j) * (1 - Real.exp (-dt)) := by
    rw [dyn_stepVar r.g r.γ hk, hdt]
    unfold remVar Run.t
    rw [show -gridTime r.g (r.k₀ + j + 1) = -gridTime r.g (r.k₀ + j) +
      -(gridTime r.g (r.k₀ + j + 1) - gridTime r.g (r.k₀ + j)) by ring, Real.exp_add]
    ring
  have hβ0 : 0 < remVar r.γ (r.t j) := mul_pos hγ0 (Real.exp_pos _)
  have hβγ : remVar r.γ (r.t j) ≤ r.γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
    nlinarith
  have he1 : 0 ≤ 1 - Real.exp (-dt) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔ0)
    linarith
  have he2 : 1 - Real.exp (-dt) ≤ dt := by linarith [Real.add_one_le_exp (-dt)]
  have hv0 : 0 ≤ r.g.stepVarN r.γ (r.k₀ + j) := by rw [hv]; exact mul_nonneg hβ0.le he1
  have hvβ : r.g.stepVarN r.γ (r.k₀ + j) ≤ remVar r.γ (r.t j) * dt := by
    rw [hv]
    exact mul_le_mul_of_nonneg_left he2 hβ0.le
  have hvΔ : r.g.stepVarN r.γ (r.k₀ + j) ≤ dt := hvβ.trans (by nlinarith)
  have hβv : |r.g.stepVarN r.γ (r.k₀ + j) - remVar r.γ (r.t j) * dt| ≤ r.γ * dt ^ 2 := by
    rw [hv]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -dt)
      (by rw [abs_neg, abs_of_nonneg hΔ0]; exact hΔ1)
    have e : remVar r.γ (r.t j) * (1 - Real.exp (-dt)) - remVar r.γ (r.t j) * dt =
        -(remVar r.γ (r.t j) * (Real.exp (-dt) - 1 - -dt)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos hβ0]
    calc remVar r.γ (r.t j) * |Real.exp (-dt) - 1 - -dt| ≤ remVar r.γ (r.t j) * (-dt) ^ 2 :=
          mul_le_mul_of_nonneg_left h hβ0.le
      _ ≤ r.γ * dt ^ 2 := by rw [neg_sq]; exact mul_le_mul_of_nonneg_right hβγ (sq_nonneg _)
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by simp [Site, ZMod.card, sq]
  have hcard1 : 1 ≤ Fintype.card (Site l) := Fintype.card_pos
  have hgT := dyn_gT hn1 hcard1 (by rw [hcard]; exact hVNg) hx1 hxNg htrunc
  have hNC : 6 * max C 1 ^ 2 + 6 * max C 1 ≤ Ng := (le_max_right _ _).trans hN0
  have hcN : 1 / c ≤ Ng := ((le_max_right 2 _).trans (le_max_left _ _)).trans hN0
  obtain ⟨hsm1, hsm2⟩ := dyn_small hNg1 hl1 hVNg (le_max_right a 0) (le_max_right C 1)
    (by linarith [le_max_right a₀ 0]) hΔ0 hΔM hNC
  obtain ⟨hΔr, hvr⟩ := dyn_ball (a₀ := a₀) hNg1 hl1 hVNg hc hcN (by linarith [le_max_right a 0])
    hΔ0 hΔM
    hv0 hvΔ (by linarith) hxNg
  have hP0 : 0 ≤ ((l : ℝ) ^ 2) ^ max a 0 := Real.rpow_nonneg (by linarith) _
  -- the state, the input and the event `A`
  set θ : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ) :=
    fun ω => (⟨r.H0 ω, hB.2 ω⟩, ξ ω) with hθdef
  have hθ : Measurable[gridPast (r.k₀ + j)] θ := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
    exact (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk.prodMk
      (hξ.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl)
  obtain ⟨hZm, hAm, -, -⟩ := run_adapted gp aH D l n Ωs r Ng _ AF ξ j hRH hξ
  obtain ⟨hΦR, hΦF⟩ := dyn_Φ_meas (l := l) r.E r.γ hγ0
  have hcapA : ∀ ω ∈ A,
      JointCap (fun p => Rq (stateData' (r.H0 ω) r.E r.γ p) (ξ ω)) ((r.st ω j).2) (r.t j)
        (c * ((l : ℝ) ^ 2) ^ (-a₀)) (max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * R' j ω) ∧
      JointCap (fun p => Fq (stateData' (r.H0 ω) r.E r.γ p) (ξ ω)) ((r.st ω j).2) (r.t j)
        (c * ((l : ℝ) ^ 2) ^ (-a₀)) (max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * R' j ω ^ 2) ∧
      R' j ω ^ 2 ≤ (l : ℝ) ^ 2 * r.γ * F j ω ∧ R' j ω ≤ (l : ℝ) ^ 2 / remVar r.γ (r.t j) ∧
      (r.st ω j).2 ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40
        ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j) := by
    intro ω hω
    have hω' : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := hω
    have hg : (r.st ω j).2 ∈ respGuardSet' (r.H0 ω) r.E r.γ gp.q gp.J gp.Ac gp.KV gp.K40
        ((l : ℝ) ^ 2) 40 r.g (r.k₀ + j) := by
      rw [← hgpr]
      exact hω'.2
    obtain ⟨jR, jF, -, hRF⟩ := hcap l (r.H0 ω) r.E r.γ ((l : ℝ) ^ 2) (r.t j) ((r.st ω j).2) (ξ ω)
      (hBase ω) hE hγ0 hγ1 hl1 hγV le_rfl hs0 hsV ⟨hg.1, hg.2.1.1, hg.2.2⟩
    have hPa : ((l : ℝ) ^ 2) ^ a ≤ ((l : ℝ) ^ 2) ^ max a 0 :=
      Real.rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
    have hPa0 : 0 ≤ ((l : ℝ) ^ 2) ^ a := Real.rpow_nonneg (by linarith) _
    have hCP : C * ((l : ℝ) ^ 2) ^ a ≤ max C 1 * ((l : ℝ) ^ 2) ^ max a 0 :=
      mul_le_mul (le_max_left _ _) hPa hPa0 (zero_le_one.trans (le_max_right C 1))
    have hKR : C * ((l : ℝ) ^ 2) ^ a * R' j ω ≤ max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * R' j ω :=
      mul_le_mul_of_nonneg_right hCP (hR0 j ω)
    have hKF : C * ((l : ℝ) ^ 2) ^ a * R' j ω ^ 2 ≤
        max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * R' j ω ^ 2 :=
      mul_le_mul_of_nonneg_right hCP (sq_nonneg _)
    refine ⟨fun Z' s' h1 h2 =>
        ⟨(jR Z' s' h1 h2).1, fun i hi => ((jR Z' s' h1 h2).2 i hi).trans hKR⟩,
      fun Z' s' h1 h2 => ⟨(jF Z' s' h1 h2).1, fun i hi => ((jF Z' s' h1 h2).2 i hi).trans hKF⟩,
      hRF, dyn_Rq_le (hB.2 ω) hγ0 hg.1 hg.2.2 (hnorm ω), hg⟩
  have hRb : ∀ ω ∈ A, R' j ω ≤ (l : ℝ) ^ 2 / remVar r.γ (r.t j) := fun ω hω =>
    (hcapA ω hω).2.2.2.1
  -- the increments on `A`
  have ht : r.t j + dt = r.t (j + 1) := show r.t j + (r.t (j + 1) - r.t j) = _ by ring
  have hDR : ∀ ω ∈ A, R' (j + 1) ω - R' j ω =
      Rq (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2 +
        (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
          Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0), r.t j + dt))
        (ξ ω) - Rq (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) (ξ ω) := by
    intro ω hω
    have hω' : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := hω
    show Rq (r.dat ω (j + 1)) (ξ ω) - Rq (r.dat ω j) (ξ ω) = _
    unfold Run.dat
    rw [dyn_st_succ r ω j hk hω'.1 hω'.2, ht]
  have hDF : ∀ ω ∈ A, F (j + 1) ω - F j ω =
      Fq (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2 +
        (if ω.2.1 ⟨r.k₀ + j, hk⟩ ∈ gaussFreezeSet r.x then
          Real.sqrt (r.g.stepVarN r.γ (r.k₀ + j)) • ω.2.1 ⟨r.k₀ + j, hk⟩ else 0), r.t j + dt))
        (ξ ω) - Fq (stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)) (ξ ω) := by
    intro ω hω
    have hω' : (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) := hω
    show Fq (r.dat ω (j + 1)) (ξ ω) - Fq (r.dat ω j) (ξ ω) = _
    unfold Run.dat
    rw [dyn_st_succ r ω j hk hω'.1 hω'.2, ht]
  -- the frozen step for `R'` and for `F`
  have hcR := dyn_core P ⟨r.k₀ + j, hk⟩ θ hθ (fun ω => (r.st ω j).2) hZm A hAm
    (fun θ' p => Rq (stateData' θ'.1.1 r.E r.γ p) θ'.2) hΦR hΔ0 hv0 hx1 hΔr hvr
    (fun ω => max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * R' j ω) (fun ω hω => (hcapA ω hω).1)
    (Kb := max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * ((l : ℝ) ^ 2 / remVar r.γ (r.t j)))
    (fun ω hω => mul_le_mul_of_nonneg_left (hRb ω hω) (by positivity))
    (fun ω => R' (j + 1) ω - R' j ω) hDR
  have hcF := dyn_core P ⟨r.k₀ + j, hk⟩ θ hθ (fun ω => (r.st ω j).2) hZm A hAm
    (fun θ' p => Fq (stateData' θ'.1.1 r.E r.γ p) θ'.2) hΦF hΔ0 hv0 hx1 hΔr hvr
    (fun ω => max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * R' j ω ^ 2) (fun ω hω => (hcapA ω hω).2.1)
    (Kb := max C 1 * ((l : ℝ) ^ 2) ^ max a 0 * ((l : ℝ) ^ 2 / remVar r.γ (r.t j)) ^ 2)
    (fun ω hω => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR0 j ω) (hRb ω hω) 2) (by positivity))
    (fun ω => F (j + 1) ω - F j ω) hDF
  filter_upwards [hcR, hcF] with ω hRω hFω hωA
  obtain ⟨hRm, hRv⟩ := hRω hωA
  obtain ⟨hFm, hFv⟩ := hFω hωA
  obtain ⟨jR, jF, hRF, -, hg⟩ := hcapA ω hωA
  have gR := hgR l n (r.H0 ω) r.E r.γ r.g (r.k₀ + j) ((r.st ω j).2) (ξ ω) (hB.2 ω) hγ0 hγ1 hg
    (hreal ω)
  have gF := hgF l n (r.H0 ω) r.E r.γ r.g (r.k₀ + j) ((r.st ω j).2) (ξ ω) (hB.2 ω) hγ0 hγ1 hg
    (hreal ω)
  have hr00 : (0 : ℝ) ≤ c * ((l : ℝ) ^ 2) ^ (-a₀) := hΔ0.trans hΔr
  obtain ⟨-, -, -, cR4, cR5⟩ := jointCap_step _ _ _ _ _ dt 0 jR hΔ0 hΔr hr00
  obtain ⟨-, -, -, cF4, cF5⟩ := jointCap_step _ _ _ _ _ dt 0 jF hΔ0 hΔr hr00
  have hlR := dyn_lap_le ((cR5 _ (Metric.mem_closedBall_self le_rfl)).2 2 (by simp))
  have hlF := dyn_lap_le ((cF5 _ (Metric.mem_closedBall_self le_rfl)).2 2 (by simp))
  have hrem : 0 ≤ rem ω := by
    show 0 ≤ r.g.stepVarN r.γ (r.k₀ + j) ^ (3 / 2 : ℝ) * ((l : ℝ) ^ 2) ^ (0 : ℝ) *
      (R' j ω + Real.sqrt (F j ω))
    have := hR0 j ω
    have := Real.rpow_nonneg hv0 (3 / 2 : ℝ)
    positivity
  exact dyn_assemble (hR0 j ω) (hF0 j ω) hγ0 hγ1 hγV hl1 hNg1 (by linarith) hΔ0 hΔM hv0 hvβ
    hvΔ hβv hcard hVNg hgT (le_max_right C 1) hP0 hsm1 hsm2 hRF hrem hCs₁ hRm gR.1 hlR hRv
    (dyn_grad_shift _ _ cR4) (Finset.sum_nonneg fun _ _ => sq_nonneg _) gR.2 hFm gF.1 hlF hFv
    (dyn_grad_shift _ _ cF4) (Finset.sum_nonneg fun _ _ => sq_nonneg _) gF.2

end Anderson2D.Unif
