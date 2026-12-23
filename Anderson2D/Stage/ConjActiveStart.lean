module

public import Anderson2D.Stage.ConjActiveDil
public import Anderson2D.Stage.RowBarrier

/-!
# The active conjugation at the stage starts

The Hilbert cap of §14.6 at the beginning of the stages: the choice of `L₁` for which the trace
estimate over one unit of time closes, the bound at the state before the first correction from the
hopping matrix (beginning of §14.5), and the passage of the bounds (14.15) [wa:active] through a
join by the weighted change (15.5) [co:weighted].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Norms on counting vectors -/

private theorem cs_wNorm_nonneg {p : ℝ} {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (u : Site l → ℂ) : 0 ≤ wNorm p c u :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem cs_wNorm_two (c : Site l → ℝ) (u : Site l → ℂ) :
    wNorm 2 c u = Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  unfold wNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  norm_num

private theorem cs_wNorm_four (c : Site l → ℝ) (hc : ∀ x, 0 < c x) (u : Site l → ℂ) :
    wNorm 4 c u ^ 4 = ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 := by
  have e : ∀ a, c a ^ (1 - (4 : ℝ) / 2) * ‖u a‖ ^ (4 : ℝ) = (c a)⁻¹ * ‖u a‖ ^ 4 := fun a => by
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hS : 0 ≤ ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.2 (hc a).le) (by positivity)
  unfold wNorm
  simp only [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

/-- `‖u‖_{4,c} ≤ B` from `Σ c⁻¹|u|⁴ ≤ B⁴`. -/
private theorem cs_wNorm_four_le {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {u : Site l → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∑ a, (c a)⁻¹ * ‖u a‖ ^ 4 ≤ B ^ 4) : wNorm 4 c u ≤ B :=
  le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hB (by rw [cs_wNorm_four c hc]; exact h)

private theorem cs_wNorm_add {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (u v : Site l → ℂ) :
    wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have e : ∀ u : Site l → ℂ, wNorm 4 c u =
      (∑ x, (c x ^ (-(1 / 4) : ℝ) * ‖u x‖) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := fun u => by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (hc x).le _) (norm_nonneg _), ← Real.rpow_mul (hc x).le]
    norm_num
  rw [e, e, e]
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg (p := 4) Finset.univ (by norm_num)
    (f := fun x => c x ^ (-(1 / 4) : ℝ) * ‖u x‖) (g := fun x => c x ^ (-(1 / 4) : ℝ) * ‖v x‖)
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _))
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)))
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (mul_nonneg
    (Real.rpow_nonneg (hc x).le _) (norm_nonneg _)) _) (Finset.sum_le_sum fun x _ => ?_)
    (by norm_num)
  have h0 := Real.rpow_nonneg (hc x).le (-(1 / 4) : ℝ)
  refine Real.rpow_le_rpow (mul_nonneg h0 (norm_nonneg _)) ?_ (by norm_num)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0

private theorem cs_wNorm_mono {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {u v : Site l → ℂ} {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ a, ‖u a‖ ≤ q * ‖v a‖) : wNorm 4 c u ≤ q * wNorm 4 c v := by
  refine cs_wNorm_four_le hc (mul_nonneg hq (cs_wNorm_nonneg hc v)) ?_
  rw [mul_pow, cs_wNorm_four c hc, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc (c x)⁻¹ * ‖u x‖ ^ 4 ≤ (c x)⁻¹ * (q * ‖v x‖) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h x) 4)
          (inv_nonneg.2 (hc x).le)
    _ = _ := by ring

private theorem cs_norm_eq (u : Site l → ℂ) :
    scalar_norm u = Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  rw [scalar_norm, EuclideanSpace.norm_eq]

private theorem cs_norm_nonneg (u : Site l → ℂ) : 0 ≤ scalar_norm u := norm_nonneg _

private theorem cs_norm_add (u v : Site l → ℂ) :
    scalar_norm (u + v) ≤ scalar_norm u + scalar_norm v := by
  unfold scalar_norm
  exact norm_add_le _ _

private theorem cs_norm_sub (u v : Site l → ℂ) :
    scalar_norm (u - v) ≤ scalar_norm u + scalar_norm v := by
  unfold scalar_norm
  exact norm_sub_le _ _

private theorem cs_norm_mono {u v : Site l → ℂ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ a, ‖u a‖ ≤ q * ‖v a‖) : scalar_norm u ≤ q * scalar_norm v := by
  rw [cs_norm_eq, cs_norm_eq]
  refine Real.sqrt_le_left (mul_nonneg hq (Real.sqrt_nonneg _)) |>.2 ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2

/-- `‖M‖ ≤ t` in the form `‖Mu‖ ≤ t‖u‖`. -/
private theorem cs_op_iff {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe M t ↔ ∀ u, scalar_norm (M *ᵥ u) ≤ t * scalar_norm u := by
  have hS : ∀ u : Site l → ℂ, 0 ≤ ∑ a, ‖u a‖ ^ 2 := fun u =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun h u => ?_, fun h u => ?_⟩
  · rw [cs_norm_eq, cs_norm_eq]
    refine Real.sqrt_le_left (mul_nonneg ht (Real.sqrt_nonneg _)) |>.2 ?_
    rw [mul_pow, Real.sq_sqrt (hS u)]
    exact h u
  · have h1 := pow_le_pow_left₀ (cs_norm_nonneg _) (h u) 2
    rwa [cs_norm_eq, cs_norm_eq, mul_pow, Real.sq_sqrt (hS _), Real.sq_sqrt (hS _)] at h1

private theorem cs_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem cs_op_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  rw [cs_op_iff (add_nonneg hs ht)]
  intro u
  rw [add_mulVec]
  linarith [cs_norm_add (M *ᵥ u) (N *ᵥ u), (cs_op_iff hs).1 hM u, (cs_op_iff ht).1 hN u,
    add_mul s t (scalar_norm u)]

/-- Diagonal factors with entries at most `p` and `q` in modulus. -/
private theorem cs_op_diag {M : Matrix (Site l) (Site l) ℂ} {e f : Site l → ℂ} {p q t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (he : ∀ x, ‖e x‖ ≤ p) (hf : ∀ x, ‖f x‖ ≤ q)
    (hM : OpNormLe M t) : OpNormLe (diagonal e * M * diagonal f) (p * q * t) := by
  rw [cs_op_iff (by positivity)]
  intro u
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h1 : scalar_norm (diagonal e *ᵥ (M *ᵥ (diagonal f *ᵥ u))) ≤
      p * scalar_norm (M *ᵥ (diagonal f *ᵥ u)) := cs_norm_mono hp fun a => by
    rw [mulVec_diagonal, norm_mul]
    exact mul_le_mul_of_nonneg_right (he a) (norm_nonneg _)
  have h2 : scalar_norm (diagonal f *ᵥ u) ≤ q * scalar_norm u := cs_norm_mono hq fun a => by
    rw [mulVec_diagonal, norm_mul]
    exact mul_le_mul_of_nonneg_right (hf a) (norm_nonneg _)
  calc _ ≤ p * (t * (q * scalar_norm u)) := by
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hp)
        exact ((cs_op_iff ht).1 hM _).trans (mul_le_mul_of_nonneg_left h2 ht)
    _ = _ := by ring

/-! ### The conjugated matrix under a change of the weight -/

/-- The entries of `T = WCW⁻¹`. -/
private theorem cs_T_apply (d : RespData l) (φ : Site l → ℝ) (z x : Site l) :
    conjActiveCol_T d φ z x = ((Real.exp (φ z - φ x) : ℝ) : ℂ) * d.C z x := by
  rw [conjActiveCol_T, mul_diagonal, diagonal_mul, sub_eq_add_neg, Real.exp_add]
  push_cast
  ring

/-- Two exponents that differ by at most `a`: the norms of the conjugated matrices differ by the
factor `e^{2a}`, the cost of removing the regularization of the weight (beginning of §14.5). -/
theorem conjActiveStart_weight (d : RespData l) {φ φ' : Site l → ℝ} {a L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x, |φ' x - φ x| ≤ a) (hT : OpNormLe (conjActiveCol_T d φ) L) :
    OpNormLe (conjActiveCol_T d φ') (Real.exp (2 * a) * L) := by
  have e : conjActiveCol_T d φ' = diagonal (fun x => ((Real.exp (φ' x - φ x) : ℝ) : ℂ)) *
      conjActiveCol_T d φ * diagonal (fun x => ((Real.exp (φ x - φ' x) : ℝ) : ℂ)) := by
    ext z x
    rw [mul_diagonal, diagonal_mul, cs_T_apply, cs_T_apply]
    rw [show φ' z - φ' x = (φ' z - φ z) + (φ z - φ x) + (φ x - φ' x) by ring, Real.exp_add,
      Real.exp_add]
    push_cast
    ring
  rw [e, show Real.exp (2 * a) = Real.exp a * Real.exp a by rw [← Real.exp_add]; ring_nf]
  refine cs_op_diag (Real.exp_pos _).le (Real.exp_pos _).le hL (fun x => ?_) (fun x => ?_) hT
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (h x))
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_sub_comm]
    exact h x

/-- The matrix `T` from the matrix `M` of the trace estimate with a frozen scale `r`: if
`βy ≤ κr²`, then `‖T‖ ≤ κ‖M‖` (§14.6). -/
theorem conjActiveStart_scale (d : RespData l) (hd : RootState d) {φ r : Site l → ℝ} {κ L : ℝ}
    (hr : ∀ x, 0 < r x) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hs : ∀ x, d.β * d.y x ≤ κ * r x ^ 2)
    (hM : OpNormLe (conjActiveDil_M d φ r) L) : OpNormLe (conjActiveCol_T d φ) (κ * L) := by
  obtain ⟨hβ, -, H, E, -, hν, -⟩ := id hd
  have hy : ∀ x, 0 < d.y x := hν.2.2
  have hD0 : ∀ x, 0 < conjActiveDil_D d r x := fun x =>
    div_pos (Real.sqrt_pos.2 (mul_pos hβ (hy x))) (hr x)
  have hD : ∀ x, ‖((conjActiveDil_D d r x : ℝ) : ℂ)‖ ≤ Real.sqrt κ := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hD0 x).le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [conjActiveDil_D, div_pow, Real.sq_sqrt (mul_pos hβ (hy x)).le,
      div_le_iff₀ (pow_pos (hr x) 2)]
    exact hs x
  have e : conjActiveCol_T d φ = diagonal (fun x => ((conjActiveDil_D d r x : ℝ) : ℂ)) *
      conjActiveDil_M d φ r * diagonal (fun x => ((conjActiveDil_D d r x : ℝ) : ℂ)) := by
    ext a b
    rw [mul_diagonal, diagonal_mul, conjActiveDil_M_apply d hβ hy φ r hr]
    have h1 := Complex.ofReal_ne_zero.2 (hD0 a).ne'
    have h2 := Complex.ofReal_ne_zero.2 (hD0 b).ne'
    push_cast
    field_simp
  rw [e]
  have h := cs_op_diag (Real.sqrt_nonneg κ) (Real.sqrt_nonneg κ) hL hD hD hM
  rwa [Real.mul_self_sqrt hκ] at h

/-- The interpolation of the Hilbert bound at a fraction `ϑ` of an exponent with the contraction
`‖C‖ ≤ 1` (§14.6, §8.4.3). -/
theorem conjActiveStart_frac (d : RespData l) (hd : RootState d) {φ : Site l → ℝ} {ϑ B : ℝ}
    (hϑ : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hB : 0 ≤ B) (h : OpNormLe (conjActiveCol_T d φ) B) :
    OpNormLe (conjActiveCol_T d fun x => ϑ * φ x) (B ^ ϑ) := by
  have e : ∀ θ : ℝ, conjActiveCol_T d (fun x => θ * φ x) =
      Dg (fun x => Real.exp (φ x)) θ * d.C * Dg (fun x => Real.exp (φ x)) (-θ) := fun θ => by
    unfold conjActiveCol_T Dg
    congr 2
    · congr 1
      funext x
      rw [← Real.exp_mul, mul_comm]
    · funext x
      rw [← Real.exp_mul]
      congr 2
      ring
  have e1 := e 1
  simp only [one_mul] at e1
  have h1 := threeLines_conj d.C (fun x => Real.exp (φ x)) ϑ 1 B (fun x => Real.exp_pos _)
    ⟨hϑ, hϑ1⟩ zero_le_one hB (conjActiveCol_contract d hd) (by rw [← e1]; exact h)
  rw [Real.one_rpow, one_mul, ← e ϑ] at h1
  exact h1

/-! ### The choice of `L₁` -/

/-- The choice of `L₁` in §14.6 for the frozen constants `κ` and `H_*` of the trace estimate: a
start bound `L_s ≥ 16` at the beginning of each unit window with `L₁ = 4κL_se^{2H_*}`, such that the
moving weight brings the bound back to `L_s/2` after one unit of time. -/
theorem conjActiveStart_L1 (κ Hs b : ℝ) (hκ : 1 ≤ κ) (hHs : 0 ≤ Hs) (hb : 0 < b) :
    ∃ L₁ Ls : ℝ, 16 ≤ Ls ∧ Ls ≤ L₁ ∧ 4 * κ * Ls * Real.exp (2 * Hs) = L₁ ∧
      L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2 := by
  set ε := Real.exp (-(3 * b / 16)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set A := 4 * κ * Real.exp (2 * Hs) with hA
  have hA1 : 1 ≤ A := by
    have := Real.one_le_exp (show 0 ≤ 2 * Hs by linarith)
    nlinarith
  have hA0 : 0 < A := by linarith
  set Ls := max 16 ((2 * A ^ ε) ^ (1 - ε)⁻¹) with hLs
  have h16 : 16 ≤ Ls := le_max_left _ _
  have hL0 : 0 < Ls := by linarith
  refine ⟨A * Ls, Ls, h16, le_mul_of_one_le_left hL0.le hA1, by rw [hA]; ring, ?_⟩
  rw [Real.mul_rpow hA0.le hL0.le]
  have h2 : 2 * A ^ ε ≤ Ls ^ (1 - ε) := by
    calc 2 * A ^ ε = ((2 * A ^ ε) ^ (1 - ε)⁻¹) ^ (1 - ε) :=
          (Real.rpow_inv_rpow (by positivity) (by linarith)).symm
      _ ≤ Ls ^ (1 - ε) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
  have h3 : Ls ^ ε * Ls ^ (1 - ε) = Ls := by
    rw [← Real.rpow_add hL0, add_sub_cancel, Real.rpow_one]
  have h4 : 0 ≤ Ls ^ ε := by positivity
  nlinarith

/-- One unit window of §14.6: from `‖M‖ ≤ 4L_se^{H_*(s−i)}` for the exponent frozen at `i`, the
bound `‖WCW⁻¹‖ ≤ L₁` at the moving rate for `s ∈ [i, i + 2]`, and the bound `L_s/2` for
`s ≥ i + 1`. The constants are those of `conjActiveStart_L1`. -/
theorem conjActiveStart_window (di ds : RespData l) (hd : RootState ds) (hhi : 0 < di.h)
    {ζm 𝔟 s₀ s₁ i s a b σ κ Hs L₁ Ls : ℝ} {F r : Site l → ℝ} (hF : LipOne F) (hζm : 0 < ζm)
    (h𝔟 : 0 < 𝔟) (hb : 0 < b) (his : i ≤ s) (hsi : s ≤ i + 2)
    (hh : ds.h = di.h * Real.exp (-(s - i))) (hr : ∀ x, 0 < r x) (hκ : 1 ≤ κ) (hHs : 0 ≤ Hs)
    (hscale : ∀ x, ds.β * ds.y x ≤ κ * r x ^ 2) (hLs : 16 ≤ Ls)
    (hL : 4 * κ * Ls * Real.exp (2 * Hs) = L₁)
    (hL2 : L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2)
    (hM : OpNormLe (conjActiveDil_M ds
      (conjActiveCol_phi di a (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F) r)
      (4 * Ls * Real.exp (Hs * (s - i)))) :
    OpNormLe (conjActiveCol_T ds
        (conjActiveCol_phi di a (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F)) L₁ ∧
      OpNormLe (conjActiveCol_T ds
        (conjActiveCol_phi ds a (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F)) L₁ ∧
      (i + 1 ≤ s → OpNormLe (conjActiveCol_T ds
        (conjActiveCol_phi ds a (zetaRamp ζm s₁ s) b (capLen 𝔟 s₀ s) σ F)) (Ls / 2)) := by
  have hexp := Real.exp_pos (Hs * (s - i))
  have h1 := conjActiveStart_scale ds hd hr (by linarith) (by positivity) hscale hM
  have hle : Real.exp (Hs * (s - i)) ≤ Real.exp (2 * Hs) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : OpNormLe (conjActiveCol_T ds
      (conjActiveCol_phi di a (zetaRamp ζm s₁ i) b (capLen 𝔟 s₀ i) σ F)) L₁ := by
    refine cs_op_mono (by positivity) ?_ h1
    rw [← hL]
    calc κ * (4 * Ls * Real.exp (Hs * (s - i))) ≤ κ * (4 * Ls * Real.exp (2 * Hs)) := by gcongr
      _ = _ := by ring
  have hL1 : 1 ≤ L₁ := by
    have := Real.one_le_exp (show 0 ≤ 2 * Hs by linarith)
    rw [← hL]
    have h3 : 1 ≤ 4 * κ * Ls := by nlinarith
    nlinarith
  obtain ⟨ϑ, hϑ0, hϑ, he⟩ := conjActiveCol_moving (s₀ := s₀) (s₁ := s₁) (a := a) (σ := σ) di ds hF
    hhi hζm h𝔟 hb his hh
  have hϑ1 : ϑ ≤ 1 := hϑ.trans (Real.exp_le_one_iff.2 (by
    have : 0 ≤ 3 * b * (s - i) / 16 := by
      have : 0 ≤ s - i := by linarith
      positivity
    linarith))
  have h3 := conjActiveStart_frac ds hd hϑ0 hϑ1 (by linarith) h2
  rw [← he] at h3
  refine ⟨h2, cs_op_mono (by positivity) ?_ h3, fun h => cs_op_mono (by positivity) ?_ h3⟩
  · calc L₁ ^ ϑ ≤ L₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hϑ1
      _ = L₁ := Real.rpow_one _
  · refine (Real.rpow_le_rpow_of_exponent_le hL1 (hϑ.trans (Real.exp_le_exp.2 ?_))).trans hL2
    nlinarith

/-! ### The state before the first correction -/

/-- Each entry of the hopping matrix is bounded by the four shift indicators. -/
private theorem cs_hop_entry (x z : Site l) :
    ‖hopping l x z‖ ≤
      ((if z = x + (1, 0) then 1 else 0) + (if z = x - (1, 0) then 1 else 0) +
        (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0) : ℝ) := by
  simp only [hopping, Matrix.of_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> split_ifs <;> simp

/-- The absolute row sums of the hopping matrix are at most `4`. -/
private theorem cs_hop_row (x : Site l) : ∑ z, ‖hopping l x z‖ ≤ 4 := by
  calc ∑ z, ‖hopping l x z‖
      ≤ ∑ z, ((if z = x + (1, 0) then 1 else 0) + (if z = x - (1, 0) then 1 else 0) +
          (if z = x + (0, 1) then 1 else 0) + (if z = x - (0, 1) then 1 else 0) : ℝ) :=
        Finset.sum_le_sum fun z _ => cs_hop_entry x z
    _ = 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        norm_num

private theorem cs_hop_symm (x z : Site l) : ‖hopping l x z‖ = ‖hopping l z x‖ := by
  have h := (Anderson2D.Probe.realSym_hopping (l := l)).1.apply z x
  rw [← h, norm_star]

/-- The hopping matrix joins only sites at distance at most one. -/
private theorem cs_hop_dist (x z : Site l) (h : hopping l x z ≠ 0) : torusDist x z ≤ 1 := by
  have hcyc : ∀ a b : ZMod l, cyclicDist a b ≤ (b - a).val := fun a b => min_le_right _ _
  have hval1 : (1 : ZMod l).val ≤ 1 := by
    rcases Nat.lt_or_ge 1 l with h | h
    · have : Fact (1 < l) := ⟨h⟩
      rw [ZMod.val_one]
    · rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  have hc : ∀ a b : ZMod l, (b = a + 1 ∨ b = a - 1 ∨ b = a) → cyclicDist a b ≤ 1 := by
    intro a b hab
    rcases hab with rfl | rfl | rfl
    · exact (hcyc _ _).trans (by simpa using hval1)
    · have : cyclicDist a (a - 1) ≤ (a - (a - 1)).val := min_le_left _ _
      exact this.trans (by simpa using hval1)
    · exact (hcyc _ _).trans (by simp)
  simp only [hopping, Matrix.of_apply] at h
  unfold torusDist
  by_cases h1 : z = x + (1, 0)
  · subst h1
    exact max_le (hc _ _ (Or.inl rfl)) (hc _ _ (Or.inr (Or.inr (by simp))))
  by_cases h2 : z = x - (1, 0)
  · subst h2
    exact max_le (hc _ _ (Or.inr (Or.inl rfl))) (hc _ _ (Or.inr (Or.inr (by simp))))
  by_cases h3 : z = x + (0, 1)
  · subst h3
    exact max_le (hc _ _ (Or.inr (Or.inr (by simp)))) (hc _ _ (Or.inl rfl))
  by_cases h4 : z = x - (0, 1)
  · subst h4
    exact max_le (hc _ _ (Or.inr (Or.inr (by simp)))) (hc _ _ (Or.inr (Or.inl rfl)))
  simp [h1, h2, h3, h4] at h

/-- A matrix with entries at most `η` times those of the hopping matrix has norm at most `4η`. -/
private theorem cs_hop_op {N : Matrix (Site l) (Site l) ℂ} {η : ℝ}
    (hN : ∀ x z, ‖N x z‖ ≤ η * ‖hopping l x z‖) : OpNormLe N (4 * η) := by
  intro u
  have h1 : ∀ x, ‖(N *ᵥ u) x‖ ^ 2 ≤ η ^ 2 * (4 * ∑ z, ‖hopping l x z‖ * ‖u z‖ ^ 2) := fun x => by
    have h2 : ‖(N *ᵥ u) x‖ ≤ η * ∑ z, ‖hopping l x z‖ * ‖u z‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN x z) (norm_nonneg _)
    have h3 : (∑ z, ‖hopping l x z‖ * ‖u z‖) ^ 2 ≤ 4 * ∑ z, ‖hopping l x z‖ * ‖u z‖ ^ 2 := by
      have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun z => Real.sqrt ‖hopping l x z‖) (fun z => Real.sqrt ‖hopping l x z‖ * ‖u z‖)
      simp only [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), mul_pow,
        Real.sq_sqrt (norm_nonneg _)] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (cs_hop_row x)
        (Finset.sum_nonneg fun z _ => by positivity))
    calc _ ≤ (η * ∑ z, ‖hopping l x z‖ * ‖u z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  calc ∑ x, ‖(N *ᵥ u) x‖ ^ 2 ≤ ∑ x, η ^ 2 * (4 * ∑ z, ‖hopping l x z‖ * ‖u z‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = η ^ 2 * 4 * ∑ z, (∑ x, ‖hopping l z x‖) * ‖u z‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [cs_hop_symm]
    _ ≤ η ^ 2 * 4 * ∑ z, 4 * ‖u z‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (cs_hop_row z) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `|(1 + u)^b − (1 + v)^b| ≤ |u − v|` for `u, v ≥ 0` and `0 ≤ b ≤ 1`. -/
private theorem cs_reg_lip {u v b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |(1 + u) ^ b - (1 + v) ^ b| ≤ |u - v| := by
  have key : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → (1 + u) ^ b - (1 + v) ^ b ≤ u - v := fun {u v} hv h => by
    have hv1 : 0 < 1 + v := by linarith
    have hq : 1 ≤ (1 + u) / (1 + v) := (one_le_div hv1).2 (by linarith)
    have h1 : ((1 + u) / (1 + v)) ^ b ≤ (1 + u) / (1 + v) := by
      calc _ ≤ ((1 + u) / (1 + v)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq hb1
        _ = _ := Real.rpow_one _
    have h2 : (1 + u) ^ b = (1 + v) ^ b * ((1 + u) / (1 + v)) ^ b := by
      rw [← Real.mul_rpow hv1.le (by positivity), mul_div_cancel₀ _ hv1.ne']
    have h3 : (1 + v) ^ b ≤ 1 + v := by
      calc _ ≤ (1 + v) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
        _ = _ := Real.rpow_one _
    have h4 : 0 ≤ (1 + v) ^ b := by positivity
    have h5 : (1 + v) * ((1 + u) / (1 + v) - 1) = u - v := by field_simp; ring
    rw [h2]
    calc _ = (1 + v) ^ b * (((1 + u) / (1 + v)) ^ b - 1) := by ring
      _ ≤ (1 + v) ^ b * ((1 + u) / (1 + v) - 1) := by gcongr
      _ ≤ (1 + v) * ((1 + u) / (1 + v) - 1) :=
          mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = _ := h5
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (by linarith) (by linarith) hb)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key hv h
  · rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (by linarith) (by linarith) hb)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key hu h

/-- The regularization `(1 + u)^b − 1` of `u^b` costs at most one. -/
private theorem cs_reg_cost {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |u ^ b - ((1 + u) ^ b - 1)| ≤ 1 := by
  have h1 : u ^ b ≤ (1 + u) ^ b := Real.rpow_le_rpow hu (by linarith) hb
  have h2 := Real.rpow_add_le_add_rpow zero_le_one hu hb hb1
  rw [Real.one_rpow] at h2
  rw [abs_le]
  constructor <;> linarith

/-- The Combes–Thomas step at the beginning of §14.5: for a root state with base the hopping matrix,
an exponent `ψ` with increments at most `t ≤ 1` over one step and
`16tY/β ≤ 1/2`, `‖e^ψCe^{−ψ}‖ ≤ 2`, when `y ≥ 1/2`. -/
private theorem cs_combes (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (hY : 0 < Y)
    (hd : RootState (baseData (hopping l) E γ Y p ν))
    (hy : ∀ x, 1 / 2 ≤ (baseData (hopping l) E γ Y p ν).y x) (ψ : Site l → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hψ : ∀ x z, torusDist x z ≤ 1 → |ψ x - ψ z| ≤ t)
    (hs : 16 * t * Y / (baseData (hopping l) E γ Y p ν).β ≤ 1 / 2) :
    OpNormLe (conjActiveCol_T (baseData (hopping l) E γ Y p ν) ψ) 2 := by
  set d := baseData (hopping l) E γ Y p ν with hdef
  set P := fieldPencil (respHam' (hopping l) p.1) E (remVar γ p.2) ν with hP
  have hβ : 0 < d.β := hd.1
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hPu : IsUnit P.det := by
    obtain ⟨-, -, H, E', -, hν, hGd⟩ := id hd
    by_contra hn
    have hz : d.G = 0 := by rw [hG, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit d.G.det := by rw [hGd]; exact isUnit_nonsing_inv_det _ hν.1
    rw [hz] at hGu
    simp at hGu
  have hβy : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hβ (by linarith [hy x])
  set r : Site l → ℝ := fun x => Real.sqrt (d.β * d.y x) with hr
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (hβy x)
  have hrC : ∀ x, ((r x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hr0 x).ne'
  -- the inverse of `C`
  set M : Matrix (Site l) (Site l) ℂ :=
    diagonal (fun x => (((r x)⁻¹ : ℝ) : ℂ)) * ((Y : ℂ) • P) *
      diagonal (fun x => (((r x)⁻¹ : ℝ) : ℂ)) with hMdef
  have hCr : d.C = diagonal (fun x => ((r x : ℝ) : ℂ)) * d.G *
      diagonal (fun x => ((r x : ℝ) : ℂ)) := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul]
    simp only [hr]
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (-(Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ)) * hsq
  have hrr : diagonal (fun x => ((r x : ℝ) : ℂ)) * diagonal (fun x => (((r x)⁻¹ : ℝ) : ℂ)) =
      (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    push_cast
    exact mul_inv_cancel₀ (hrC x)
  have hGP : d.G * ((Y : ℂ) • P) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hPu, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hY0, one_smul]
  have hCM : d.C * M = 1 := by
    rw [hCr, hMdef]
    calc _ = diagonal (fun x => ((r x : ℝ) : ℂ)) * (d.G *
          (diagonal (fun x => ((r x : ℝ) : ℂ)) * diagonal (fun x => (((r x)⁻¹ : ℝ) : ℂ))) *
          ((Y : ℂ) • P)) * diagonal (fun x => (((r x)⁻¹ : ℝ) : ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hrr, Matrix.mul_one, hGP, Matrix.mul_one, hrr]
  have hMC : M * d.C = 1 := mul_eq_one_comm.1 hCM
  -- the conjugated inverse
  set W : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((Real.exp (ψ x) : ℝ) : ℂ) with hW
  set W' : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((Real.exp (-ψ x) : ℝ) : ℂ) with hW'
  have hWW : W' * W = 1 := by
    rw [hW, hW', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hWW' : W * W' = 1 := mul_eq_one_comm.1 hWW
  set T := conjActiveCol_T d ψ with hT
  have hTW : T = W * d.C * W' := rfl
  set N := W * M * W' - M with hN
  have hNT : (N + M) * T = 1 := by
    rw [hN, sub_add_cancel, hTW]
    calc _ = W * (M * (W' * W) * d.C) * W' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWW, Matrix.mul_one, hMC, Matrix.mul_one, hWW']
  have hTeq : T = d.C - d.C * (N * T) := by
    have h1 : d.C * ((N + M) * T) = d.C := by rw [hNT, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc d.C M T, hCM, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq' h1
  -- the size of the commutator
  have hNx : ∀ x z, ‖N x z‖ ≤ 4 * t * Y / d.β * ‖hopping l x z‖ := by
    intro x z
    have e1 : N x z = (((r x)⁻¹ * (r z)⁻¹ * Y * (Real.exp (ψ x - ψ z) - 1) : ℝ) : ℂ) *
        P x z := by
      rw [hN, hMdef, hW, hW', Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_diagonal,
        diagonal_mul, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg (ψ x), Real.exp_add]
      push_cast
      ring
    by_cases hxz : x = z
    · subst hxz
      rw [e1]
      simp only [sub_self, Real.exp_zero, mul_zero, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    have e2 : P x z = hopping l x z := by
      simp [hP, fieldPencil, respHam', hxz]
    rw [e1, e2, norm_mul, Complex.norm_real]
    by_cases h0 : hopping l x z = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := hψ x z (cs_hop_dist x z h0)
    have h2 : |Real.exp (ψ x - ψ z) - 1| ≤ 2 * t :=
      (Real.abs_exp_sub_one_le (h1.trans ht1)).trans (by linarith)
    have h3 : ∀ x, (r x)⁻¹ ≤ (Real.sqrt (d.β / 2))⁻¹ := fun x =>
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by nlinarith [hy x]))
    have h4 : (Real.sqrt (d.β / 2))⁻¹ * (Real.sqrt (d.β / 2))⁻¹ = 2 / d.β := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_div]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by
      have := (hr0 x).le; have := (hr0 z).le; positivity)]
    calc (r x)⁻¹ * (r z)⁻¹ * Y * |Real.exp (ψ x - ψ z) - 1| ≤
          (Real.sqrt (d.β / 2))⁻¹ * (Real.sqrt (d.β / 2))⁻¹ * Y * (2 * t) := by
            have h5 := mul_le_mul (h3 x) (h3 z) (inv_nonneg.2 (hr0 z).le) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h5 hY.le) h2 (abs_nonneg _)
              (by positivity)
      _ = _ := by rw [h4]; ring
  have hNop : OpNormLe N (1 / 2) := by
    refine cs_op_mono (by positivity) ?_ (cs_hop_op hNx)
    calc 4 * (4 * t * Y / d.β) = 16 * t * Y / d.β := by ring
      _ ≤ 1 / 2 := hs
  rw [cs_op_iff (by norm_num)]
  intro v
  have h1 : T *ᵥ v = d.C *ᵥ (v - N *ᵥ (T *ᵥ v)) := by
    conv_lhs => rw [hTeq]
    rw [sub_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]
  have h2 := (cs_op_iff zero_le_one).1 (conjActiveCol_contract d hd) (v - N *ᵥ (T *ᵥ v))
  rw [← h1] at h2
  have h3 := (cs_op_iff (by norm_num)).1 hNop (T *ᵥ v)
  have h4 := cs_norm_sub v (N *ᵥ (T *ᵥ v))
  linarith

/-- The threshold of the start bound: `256Y ≤ 𝔟^d` for `Y ≤ C₀(2 + log 𝔪)` and `𝔪` large. -/
private theorem cs_start_large (C₀ Ab : ℝ) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
      256 * (C₀ * (2 + Real.log 𝔪)) ≤ 𝔟 ^ dExp := by
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  have hAb0 : 0 < Ab := by linarith
  set e := dExp / Ab with he
  have he0 : 0 < e := by positivity
  have h1 := (isLittleO_log_rpow_atTop (half_pos he0)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 768 * C₀ ≤ x ^ (e / 2) :=
    (tendsto_rpow_atTop (half_pos he0)).eventually_ge_atTop _
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((h1.and h2).and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨max M 1, le_max_right _ _, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hM 𝔪 ((le_max_left _ _).trans h𝔪)
  have h0 : 0 < 𝔪 := by linarith
  have hl : Real.log 𝔪 ≤ 𝔪 ^ (e / 2) := by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at h3
    exact (le_abs_self _).trans h3
  have h6 : 1 ≤ 𝔪 ^ (e / 2) := Real.one_le_rpow h5 (by positivity)
  have h7 : 𝔪 ^ e ≤ 𝔟 ^ dExp := by
    calc 𝔪 ^ e ≤ (𝔟 ^ Ab) ^ e := Real.rpow_le_rpow h0.le h𝔪𝔟 he0.le
      _ = 𝔟 ^ dExp := by
          rw [← Real.rpow_mul h𝔟.le, he, mul_div_cancel₀ _ hAb0.ne']
  have h8 : 𝔪 ^ e = 𝔪 ^ (e / 2) * 𝔪 ^ (e / 2) := by
    rw [← Real.rpow_add h0, add_halves]
  refine le_trans ?_ h7
  rw [h8]
  calc 256 * (C₀ * (2 + Real.log 𝔪)) ≤ 256 * (C₀ * (3 * 𝔪 ^ (e / 2))) := by gcongr; linarith
    _ = 768 * C₀ * 𝔪 ^ (e / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)

/-- The Hilbert bound at the state before the first correction (beginning of §14.5, §14.6): at
`s₀ = d log 𝔟`, for every root state with base the hopping matrix and `y ≥ 1/2`, every rate
`a ≤ 1/2`, `ζ ≤ 1` and both signs, `‖WCW⁻¹‖ ≤ 6` for `𝔪` large. -/
theorem conjActiveStart_pre0 (c₀ C₀ Ab : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (E Y : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ), c₀ ≤ Y →
      Y ≤ C₀ * (2 + Real.log 𝔪) →
      let s₀ := dExp * Real.log 𝔟
      let d := baseData (hopping l) E (1 / 𝔪) Y (Z, s₀) ν
      RootState d → (∀ x, 1 / 2 ≤ d.y x) →
      ∀ (a ζ b : ℝ) (F : Site l → ℝ) (σ : ℝ), 0 ≤ a → a ≤ 1 / 2 → 0 < ζ → ζ ≤ 1 → 0 < b → b ≤ 1 →
        LipOne F → (σ = 1 ∨ σ = -1) →
        OpNormLe (conjActiveCol_T d (conjActiveCol_phi d a ζ b (capLen 𝔟 s₀ s₀) σ F)) 6 := by
  obtain ⟨𝔪₀, h1𝔪₀, hlarge⟩ := cs_start_large C₀ Ab hC₀ hAb
  refine ⟨𝔪₀, h1𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ E Y Z ν hcY hYC s₀ d hd hy a ζ b F σ ha ha1 hζ hζ1 hb hb1 hF hσ
  have h1 : 1 ≤ 𝔪 := h1𝔪₀.trans h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have hY : 0 < Y := hc₀.trans_le hcY
  have hdE : (0 : ℝ) < dExp := by norm_num [dExp]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 𝔟 ^ dExp := ⟨_, rfl⟩
  have hD0 : 0 < D := hD ▸ Real.rpow_pos_of_pos h𝔟 _
  have hYD : 256 * Y ≤ D := by
    rw [hD]
    exact (mul_le_mul_of_nonneg_left hYC (by norm_num)).trans (hlarge 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟)
  have h1𝔟 : 1 ≤ 𝔟 := by
    by_contra hcon
    have h2 : 𝔟 ^ Ab < 1 := Real.rpow_lt_one h𝔟.le (not_le.1 hcon) (by linarith)
    linarith
  have h1D : 1 ≤ D := hD ▸ Real.one_le_rpow h1𝔟 hdE.le
  have hD2 : D ≤ 2 * 𝔪 := by
    calc D ≤ 𝔟 ^ (1 : ℝ) := hD ▸ Real.rpow_le_rpow_of_exponent_le h1𝔟 (by norm_num [dExp])
      _ = 𝔟 := Real.rpow_one _
      _ ≤ _ := h𝔟2
  have hYm : Y ≤ 𝔪 := by linarith
  have hexp : Real.exp (-s₀) = D⁻¹ := by
    rw [Real.exp_neg, hD, Real.rpow_def_of_pos h𝔟]
    change (Real.exp (dExp * Real.log 𝔟))⁻¹ = _
    rw [mul_comm]
  have hβ : d.β = Y ^ 2 * (D⁻¹ / 𝔪) := by
    change Y ^ 2 * (1 / 𝔪 * Real.exp (-s₀)) = _
    rw [hexp]
    ring
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hdh : d.h = Y ^ 3 * D⁻¹ / 𝔪 ^ 2 := by
    rw [RespData.h, hβ]
    change _ / (1 / (1 / 𝔪 * Y)) = _
    field_simp
  have hR : capLen 𝔟 s₀ s₀ = D := by
    unfold capLen
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, ← hD, max_eq_right h1D]
  rw [hR]
  have hq := Real.sqrt_nonneg d.h
  have hq2 : Real.sqrt d.h ^ 2 = d.h := Real.sq_sqrt (by rw [hdh]; positivity)
  -- one step of the regularized exponent
  set t := a * (Real.sqrt d.h / D) with ht
  have ht0 : 0 ≤ t := by positivity
  have hsq1 : Real.sqrt d.h ≤ 1 := by
    rw [Real.sqrt_le_one, hdh, div_le_one (by positivity)]
    calc Y ^ 3 * D⁻¹ = Y ^ 2 * (Y * D⁻¹) := by ring
      _ ≤ 𝔪 ^ 2 * 1 := by
          have h2 : Y * D⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hD0]; linarith
          gcongr
      _ = 𝔪 ^ 2 := mul_one _
  have ht1 : t ≤ 1 := by
    have h2 : Real.sqrt d.h / D ≤ 1 := (div_le_one hD0).2 (hsq1.trans h1D)
    calc t ≤ 1 / 2 * 1 := mul_le_mul ha1 h2 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hs : 16 * t * Y / d.β ≤ 1 / 2 := by
    rw [div_le_iff₀ hβ0]
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc (16 * t * Y) ^ 2 = 256 * a ^ 2 * Real.sqrt d.h ^ 2 / D ^ 2 * Y ^ 2 := by
          rw [ht]; field_simp; ring
      _ = 256 * a ^ 2 * (Y ^ 5 * D⁻¹ / (𝔪 ^ 2 * D ^ 2)) := by
          rw [hq2, hdh]; field_simp
      _ ≤ 256 * (1 / 2) ^ 2 * (Y ^ 5 * D⁻¹ / (𝔪 ^ 2 * D ^ 2)) := by gcongr
      _ = 1 / 4 * (256 * Y) * (Y ^ 4 * D⁻¹ / (𝔪 ^ 2 * D ^ 2)) := by ring
      _ ≤ 1 / 4 * D * (Y ^ 4 * D⁻¹ / (𝔪 ^ 2 * D ^ 2)) := by gcongr
      _ = (1 / 2 * d.β) ^ 2 := by rw [hβ]; field_simp; ring
  have habs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hζb : 0 ≤ ζ ^ b ∧ ζ ^ b ≤ 1 := ⟨by positivity, Real.rpow_le_one hζ.le hζ1 hb.le⟩
  have hu : ∀ x, 0 ≤ F x * Real.sqrt d.h / D := fun x => by
    have := hF.1 x
    positivity
  set ψ : Site l → ℝ := fun x => σ * (a * ζ ^ b) * ((1 + F x * Real.sqrt d.h / D) ^ b - 1) with hψ
  have haζ : 0 ≤ a * ζ ^ b ∧ a * ζ ^ b ≤ a :=
    ⟨mul_nonneg ha hζb.1, mul_le_of_le_one_right ha hζb.2⟩
  have hψ1 : ∀ x z, torusDist x z ≤ 1 → |ψ x - ψ z| ≤ t := by
    intro x z hxz
    have e : ψ x - ψ z = σ * (a * ζ ^ b) * ((1 + F x * Real.sqrt d.h / D) ^ b -
        (1 + F z * Real.sqrt d.h / D) ^ b) := by rw [hψ]; ring
    rw [e, abs_mul, abs_mul, habs, one_mul, abs_of_nonneg haζ.1]
    refine mul_le_mul haζ.2 ((cs_reg_lip (hu x) (hu z) hb.le hb1).trans ?_) (abs_nonneg _) ha
    rw [show F x * Real.sqrt d.h / D - F z * Real.sqrt d.h / D =
      (F x - F z) * (Real.sqrt d.h / D) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ Real.sqrt d.h / D by positivity)]
    refine mul_le_of_le_one_left (by positivity) ((hF.2 x z).trans ?_)
    exact_mod_cast hxz
  have h2 := cs_combes E (1 / 𝔪) Y (Z, s₀) ν hY hd hy ψ ht0 ht1 hψ1 hs
  have h3 : ∀ x, |conjActiveCol_phi d a ζ b D σ F x - ψ x| ≤ 1 / 2 := by
    intro x
    have e : conjActiveCol_phi d a ζ b D σ F x - ψ x = σ * (a * ζ ^ b) *
        ((F x * Real.sqrt d.h / D) ^ b - ((1 + F x * Real.sqrt d.h / D) ^ b - 1)) := by
      rw [hψ]; unfold conjActiveCol_phi; ring
    rw [e, abs_mul, abs_mul, habs, one_mul, abs_of_nonneg haζ.1]
    calc _ ≤ 1 / 2 * 1 := mul_le_mul (haζ.2.trans ha1) (cs_reg_cost (hu x) hb.le hb1)
          (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  refine cs_op_mono (by positivity) ?_ (conjActiveStart_weight d (by norm_num) h3 h2)
  have h4 := Real.exp_one_lt_d9
  rw [show (2 * (1 / 2) : ℝ) = 1 by norm_num]
  linarith

/-! ### The bounds after a join -/

/-- `|C_xz|² = Kc_x𝒫_xz` in both orientations. -/
private theorem cs_C_sq (d : RespData l) (hd : RootState d) (x z : Site l) :
    ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z ∧ ‖d.C z x‖ ^ 2 = d.m * d.mass x * d.P x z := by
  obtain ⟨-, -, hrev, -, hc, -, -⟩ := field_markov d hd
  have hm := hd.2.1
  have key : ∀ x z, ‖d.C x z‖ ^ 2 = d.m * d.mass x * d.P x z := fun x z => by
    have h1 := (hc x).ne'
    have h2 := (hc z).ne'
    simp only [RespData.P, RespData.D]
    field_simp
  refine ⟨key x z, ?_⟩
  rw [key z x, mul_assoc, ← hrev x z, ← mul_assoc]

/-- `C_ω` at `ω = 1` is `C` at a positive solution. -/
private theorem cs_passive_one (d : RespData l) (hd : RootState d) : passiveC d.C 1 = d.C := by
  obtain ⟨hβ, -, H, E, -, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have e : d.C = diagonal (fun a => (d.β : ℂ) * (Real.sqrt (d.y a) : ℂ)) * d.G *
      diagonal (fun a => (Real.sqrt (d.y a) : ℂ)) := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    rfl
  have hs : ∀ a, (Real.sqrt (d.y a) : ℂ) ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy a)).ne'
  have hGu : IsUnit d.G.det := by
    rw [hG]
    exact isUnit_nonsing_inv_det _ hν.1
  have hu : IsUnit d.C.det := by
    rw [e, det_mul, det_mul, det_diagonal, det_diagonal]
    refine (IsUnit.mul ?_ hGu).mul ?_
    · exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 hβ.ne') (hs a))
    · exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => hs a)
  simp [passiveC, Matrix.nonsing_inv_nonsing_inv d.C hu]

/-- The exponent depends on the state only through `h = β/K`. -/
private theorem cs_phi_congr {d d' : RespData l} (hh : d'.h = d.h) (a ζ b R σ : ℝ)
    (F : Site l → ℝ) :
    conjActiveCol_phi d' a ζ b R σ F = conjActiveCol_phi d a ζ b R σ F := by
  funext x
  unfold conjActiveCol_phi
  rw [hh]

/-- The Hilbert cap after a join (§14.6, joins): by (15.5) [co:weighted] at the width one and the
coefficient `aζ^b`, `‖WC⁺W⁻¹‖ ≤ ‖WCW⁻¹‖ + ξ`. -/
theorem conjActiveStart_joinCap (d d' : RespData l) (hd : RootState d) (hd' : RootState d')
    (hh : d'.h = d.h) {c : Site l → ℝ} (hc : ∀ x, 0 < c x) {a ζ b R ξ A L : ℝ} (hL : 0 ≤ L)
    (hJ : JumpWeighted' c d d' ξ A (a * ζ ^ b) b R) {F : Site l → ℝ} (hF : LipOne F) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hT : OpNormLe (conjActiveCol_T d (conjActiveCol_phi d a ζ b R σ F)) L) :
    OpNormLe (conjActiveCol_T d' (conjActiveCol_phi d' a ζ b R σ F)) (L + ξ) := by
  obtain ⟨⟨t₁, t₂, ht, ht1, hop, hcol⟩, -, -⟩ := hJ
  have ht2 : 0 ≤ t₂ := (cs_wNorm_nonneg hc _).trans (hcol 0)
  have h := hop 1 le_rfl F hF σ hσ
  rw [cs_passive_one d hd, cs_passive_one d' hd', Complex.ofReal_one, one_smul] at h
  have e : conjActiveCol_T d' (conjActiveCol_phi d' a ζ b R σ F) =
      conjActiveCol_T d (conjActiveCol_phi d a ζ b R σ F) +
        expWeight d (a * ζ ^ b) b R σ F * (d'.C - d.C) * expWeight d (a * ζ ^ b) b R (-σ) F := by
    rw [cs_phi_congr hh, ← conjActiveCol_conjW d d, ← conjActiveCol_conjW d d']
    unfold conjW
    noncomm_ring
  rw [e]
  exact cs_op_mono (by linarith) (by linarith) (cs_op_add hL ht1 hT h)

/-- The bounds (14.15) [wa:active] after a join (§14.6, joins): from the bounds with constants
`2, t/2` at the state before the join in both signs and from the weighted change of the columns in
(15.5) [co:weighted] with the masses `c⁺` at the coefficient `eaζ^b`, the bounds with constants
`4, t` after the join, when `c ≤ 3c⁺/2`, `4ξA ≤ t` and `8K^{1/4}√ξ ≤ t`. -/
theorem conjActiveStart_joinBound (d d' : RespData l) (hd : RootState d) (hd' : RootState d')
    (hm : d'.m = d.m) (hh : d'.h = d.h) {a ζ b R ξ A t : ℝ} (ha : 0 ≤ a) (hζ : 0 < ζ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hR : 0 < R) (hξ1 : ξ ≤ 1 / 2)
    (hmass : ∀ x, d.mass x ≤ 3 / 2 * d'.mass x)
    (hJ : JumpWeighted' d'.mass d d' ξ A (a * ζ ^ b) b R)
    (hJe : JumpWeighted' d'.mass d d' ξ A (Real.exp 1 * (a * ζ ^ b)) b R)
    (htA : 4 * (ξ * A) ≤ t) (htξ : 8 * (d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ) ≤ t)
    {F : Site l → ℝ} (hF : LipOne F)
    (hB : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ConjActiveCol_Bound d.mass d.m 2 (1 / 2 * t)
      (conjActiveCol_T d (conjActiveCol_phi d a ζ b R σ F))) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ConjActiveCol_Bound d'.mass d'.m 4 t
      (conjActiveCol_T d' (conjActiveCol_phi d' a ζ b R σ F)) := by
  have hK : 0 < d.m := hd.2.1
  have hc : ∀ x, 0 < d.mass x := (field_markov d hd).2.2.2.2.1
  have hc' : ∀ x, 0 < d'.mass x := (field_markov d' hd').2.2.2.2.1
  obtain ⟨⟨r₁, r₂, hr, hr1, hop, hY2⟩, hY4, -⟩ := hJ
  obtain ⟨⟨u₁, u₂, hu, hu1, -, hU2⟩, hU4, -⟩ := hJe
  have hr2 : 0 ≤ r₂ := (cs_wNorm_nonneg hc' _).trans (hY2 0)
  have hu2 : u₂ ≤ ξ := by linarith
  have hξ0 : 0 ≤ ξ := by linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) htξ
  rw [hm]
  set φ : ℝ → Site l → ℝ := fun σ => conjActiveCol_phi d a ζ b R σ F with hφ
  have hφ' : ∀ σ, conjActiveCol_phi d' a ζ b R σ F = φ σ := fun σ => cs_phi_congr hh a ζ b R σ F
  -- the normalized columns of the two states
  set w : Site l → Site l → ℂ := fun x =>
    setWeight d (Real.exp 1 * (a * ζ ^ b)) b R {x} *ᵥ (colY d' x - colY d x) with hw
  have hq' : ∀ x, 0 < Real.sqrt (d.m * d'.mass x) := fun x =>
    Real.sqrt_pos.2 (mul_pos hK (hc' x))
  have hq : ∀ x, 0 < Real.sqrt (d.m * d.mass x) := fun x => Real.sqrt_pos.2 (mul_pos hK (hc x))
  have hwt : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ x z, φ σ z - φ σ x ≤
      Real.exp 1 * (a * ζ ^ b) * (rhoSet d z {x} / R) ^ b := by
    intro σ hσ x z
    have hcmp : ζ * Real.sqrt d.h / R ≤ Real.exp 1 * (ζ * Real.sqrt d.h / R) :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)
    have h1 := (le_abs_self _).trans
      (conjActiveCol_phi_lip d d hF ha le_rfl hζ hζ hR hR hb hb1 hσ hcmp z x)
    refine h1.trans (le_of_eq ?_)
    have e : rhoSet d z {x} = d.rho z x := by simp [rhoSet]
    rw [e, rDist, Real.mul_rpow hζ.le (by unfold RespData.rho; positivity)]
    ring
  -- the split of a conjugated column
  have hsplit : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ x, ∃ v : Site l → ℂ, (∀ z, ‖v z‖ ≤ 1 * ‖w x z‖) ∧
      (fun z => conjActiveCol_T d' (φ σ) z x) = fun z =>
        ((Real.sqrt (d.m * d'.mass x) : ℝ) : ℂ) *
          ((((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) * conjActiveCol_T d (φ σ) z x + v z) := by
    intro σ hσ x
    refine ⟨fun z => ((Real.exp (φ σ z - φ σ x) : ℝ) : ℂ) * (colY d' x z - colY d x z),
      fun z => ?_, ?_⟩
    · rw [hw, one_mul, norm_mul]
      simp only [setWeight, mulVec_diagonal, Pi.sub_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hwt σ hσ x z)) (norm_nonneg _)
    · funext z
      have h1 := Complex.ofReal_ne_zero.2 (hq' x).ne'
      have h2 := Complex.ofReal_ne_zero.2 (hq x).ne'
      rw [cs_T_apply, cs_T_apply]
      simp only [colY, hm]
      push_cast
      field_simp
      ring
  have hw2 : ∀ x, scalar_norm (w x) ≤ ξ := fun x => by
    rw [cs_norm_eq, ← cs_wNorm_two d'.mass]
    exact (hU2 x).trans hu2
  -- the squared columns
  have hcol : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ x,
      ∑ z, ‖conjActiveCol_T d' (φ σ) z x‖ ^ 2 ≤ 4 * (d.m * d'.mass x) := by
    intro σ hσ x
    obtain ⟨v, hv, e⟩ := hsplit σ hσ x
    have h1 : scalar_norm (fun z => conjActiveCol_T d (φ σ) z x) ≤
        3 / 2 * Real.sqrt (d.m * d.mass x) := by
      rw [cs_norm_eq]
      refine Real.sqrt_le_left (by have := (hq x).le; positivity) |>.2 ?_
      rw [mul_pow, Real.sq_sqrt (mul_pos hK (hc x)).le]
      have := (hB σ hσ).1 x
      nlinarith [mul_pos hK (hc x)]
    have h2 : scalar_norm (fun z => conjActiveCol_T d' (φ σ) z x) ≤
        Real.sqrt (d.m * d'.mass x) * 2 := by
      rw [e]
      refine (cs_norm_mono (hq' x).le (v := fun z =>
        (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) * conjActiveCol_T d (φ σ) z x + v z)
        fun z => ?_).trans (mul_le_mul_of_nonneg_left ?_ (hq' x).le)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq' x).le]
      · have h3 := cs_norm_add (fun z => (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) *
          conjActiveCol_T d (φ σ) z x) v
        have h4 : scalar_norm (fun z => (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) *
            conjActiveCol_T d (φ σ) z x) ≤ (Real.sqrt (d.m * d.mass x))⁻¹ *
              scalar_norm (fun z => conjActiveCol_T d (φ σ) z x) :=
          cs_norm_mono (inv_nonneg.2 (hq x).le) fun z => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hq x).le)]
        have h5 : (Real.sqrt (d.m * d.mass x))⁻¹ *
            scalar_norm (fun z => conjActiveCol_T d (φ σ) z x) ≤ 3 / 2 := by
          rw [inv_mul_le_iff₀ (hq x)]
          linarith
        have h6 := cs_norm_mono zero_le_one hv
        have h7 := hw2 x
        change scalar_norm ((fun z => (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) *
          conjActiveCol_T d (φ σ) z x) + v) ≤ 2
        linarith
    have h3 := pow_le_pow_left₀ (cs_norm_nonneg _) h2 2
    rw [cs_norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (mul_pos hK (hc' x)).le] at h3
    linarith
  rw [hφ']
  -- the bounds at the state before the join in the new masses
  have hBm := conjActiveCol_bound_mass hc hc' hK.le zero_le_two (by positivity)
    (by norm_num) hmass (hB σ hσ)
  refine ⟨hcol σ hσ, fun v => ?_, fun x => ?_⟩
  · set N := conjActiveCol_T d' (φ σ) - conjActiveCol_T d (φ σ) with hN
    have hNop : OpNormLe N ξ := by
      have h := hop 1 le_rfl F hF σ hσ
      rw [cs_passive_one d hd, cs_passive_one d' hd', Complex.ofReal_one, one_smul] at h
      have e : N = expWeight d (a * ζ ^ b) b R σ F * (d'.C - d.C) *
          expWeight d (a * ζ ^ b) b R (-σ) F := by
        rw [hN, hφ]
        simp only
        rw [← conjActiveCol_conjW d d, ← conjActiveCol_conjW d d']
        unfold conjW
        noncomm_ring
      rw [e]
      exact cs_op_mono hr1 (by linarith) h
    have hrowT : ∀ (e : RespData l), RootState e → ∀ z,
        ∑ x, ‖conjActiveCol_T e (φ σ) z x‖ ^ 2 = ∑ x, ‖conjActiveCol_T e (φ (-σ)) x z‖ ^ 2 := by
      intro e he z
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : φ (-σ) x - φ (-σ) z = φ σ z - φ σ x := by
        simp only [hφ, conjActiveCol_phi]
        ring
      rw [cs_T_apply, cs_T_apply, norm_mul, norm_mul, mul_pow, mul_pow, (cs_C_sq e he x z).1,
        (cs_C_sq e he x z).2, h1]
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> simp [h]
    have hrow : ∀ z, ∑ x, ‖N z x‖ ^ 2 ≤ 16 * (d.m * d'.mass z) := by
      intro z
      have h1 := hcol (-σ) hσ' z
      have h2 := (hB (-σ) hσ').1 z
      rw [← hrowT d' hd' z] at h1
      rw [← hrowT d hd z] at h2
      have h3 : ∀ x, ‖N z x‖ ^ 2 ≤ 2 * ‖conjActiveCol_T d' (φ σ) z x‖ ^ 2 +
          2 * ‖conjActiveCol_T d (φ σ) z x‖ ^ 2 := fun x => by
        have h4 := norm_sub_le (conjActiveCol_T d' (φ σ) z x) (conjActiveCol_T d (φ σ) z x)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        rw [hN, Matrix.sub_apply]
        nlinarith [sq_nonneg (‖conjActiveCol_T d' (φ σ) z x‖ - ‖conjActiveCol_T d (φ σ) z x‖)]
      have h4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h3 x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
      have h5 := mul_le_mul_of_nonneg_left (hmass z) hK.le
      have h6 := mul_pos hK (hc' z)
      nlinarith
    set V := ∑ x, ‖v x‖ ^ 2 with hV
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN4 : wNorm 4 d'.mass (N *ᵥ v) ≤ 2 * (d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ) * Real.sqrt V := by
      refine cs_wNorm_four_le hc' (by positivity) ?_
      have e : (2 * (d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ) * Real.sqrt V) ^ 4 =
          16 * d.m * V * (ξ ^ 2 * V) := by
        have h1 : (d.m ^ (1 / 4 : ℝ)) ^ 4 = d.m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]; norm_num
        have h2 : Real.sqrt ξ ^ 4 = ξ ^ 2 := by
          rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hξ0]
        have h3 : Real.sqrt V ^ 4 = V ^ 2 := by
          rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hV0]
        rw [mul_pow, mul_pow, mul_pow, h1, h2, h3]
        ring
      rw [e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hNop v) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have h1 : ‖(N *ᵥ v) z‖ ^ 2 ≤ 16 * (d.m * d'.mass z) * V := by
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun b _ => norm_mul _ _)) 2).trans ?_
        exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
          (mul_le_mul_of_nonneg_right (hrow z) hV0)
      calc (d'.mass z)⁻¹ * ‖(N *ᵥ v) z‖ ^ 4 =
            (d'.mass z)⁻¹ * ‖(N *ᵥ v) z‖ ^ 2 * ‖(N *ᵥ v) z‖ ^ 2 := by ring
        _ ≤ (d'.mass z)⁻¹ * (16 * (d.m * d'.mass z) * V) * ‖(N *ᵥ v) z‖ ^ 2 := by
            have := (inv_pos.2 (hc' z)).le
            gcongr
        _ = _ := by
            have := (hc' z).ne'
            field_simp
    have e : conjActiveCol_T d' (φ σ) *ᵥ v = conjActiveCol_T d (φ σ) *ᵥ v + N *ᵥ v := by
      rw [hN, sub_mulVec]
      abel
    rw [e]
    have h1 := hBm.2.1 v
    have h2 := mul_le_mul_of_nonneg_right htξ (Real.sqrt_nonneg V)
    refine (cs_wNorm_add hc' _ _).trans ((add_le_add h1 hN4).trans ?_)
    linarith
  · obtain ⟨v, hv, e⟩ := hsplit σ hσ x
    rw [e]
    have hY : wNorm 4 d'.mass (fun z => (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) *
        conjActiveCol_T d (φ σ) z x) ≤ 3 / 4 * t := by
      have h1 := (hB σ hσ).2.2 x
      have h2 := conjActiveCol_bound_mass (T := conjActiveCol_T d (φ σ)) hc hc' hK.le zero_le_two
        (by positivity) (by norm_num) hmass (hB σ hσ)
      have h3 := cs_wNorm_mono hc' (inv_nonneg.2 (hq x).le)
        (u := fun z => (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) * conjActiveCol_T d (φ σ) z x)
        (v := fun z => conjActiveCol_T d (φ σ) z x) fun z => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hq x).le)]
      have h4 : wNorm 4 d'.mass (fun z => conjActiveCol_T d (φ σ) z x) ≤
          3 / 2 * wNorm 4 d.mass (fun z => conjActiveCol_T d (φ σ) z x) := by
        refine cs_wNorm_four_le hc' (mul_nonneg (by norm_num) (cs_wNorm_nonneg hc _)) ?_
        rw [mul_pow, cs_wNorm_four _ hc, Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h5 : (d'.mass z)⁻¹ ≤ 3 / 2 * (d.mass z)⁻¹ := by
          rw [← div_eq_mul_inv, inv_le_comm₀ (hc' z) (div_pos (by norm_num) (hc z)), inv_div,
            div_le_iff₀ (by norm_num)]
          linarith [hmass z]
        have h6 := inv_pos.2 (hc z)
        linarith
      refine h3.trans ?_
      rw [inv_mul_le_iff₀ (hq x)]
      linarith
    have hv4 : wNorm 4 d'.mass v ≤ 1 / 4 * t := by
      have h1 := cs_wNorm_mono hc' zero_le_one hv
      rw [one_mul] at h1
      have h2 := hU4 x
      exact h1.trans (h2.trans (by linarith))
    refine (cs_wNorm_mono hc' (hq' x).le (v := (fun z =>
      (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) * conjActiveCol_T d (φ σ) z x) + v)
      fun z => ?_).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq' x).le, Pi.add_apply]
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hq' x).le
      have := cs_wNorm_add hc' (fun z => (((Real.sqrt (d.m * d.mass x))⁻¹ : ℝ) : ℂ) *
        conjActiveCol_T d (φ σ) z x) v
      linarith

/-- A fixed power of `𝔟` exceeds a constant for `𝔪 ≤ 𝔟^{A_b}` large. -/
private theorem cs_pow_large (Ab e M : ℝ) (hAb : 1 ≤ Ab) (he : 0 < e) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 ^ e := by
  have hAb0 : 0 < Ab := by linarith
  have he0 : 0 < e / Ab := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop he0).eventually_ge_atTop M)
  refine ⟨max N 1, le_max_right _ _, fun 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 => ?_⟩
  have h0 : 0 < 𝔪 := by linarith [(le_max_right N 1).trans h𝔪]
  calc M ≤ 𝔪 ^ (e / Ab) := hN 𝔪 ((le_max_left _ _).trans h𝔪)
    _ ≤ (𝔟 ^ Ab) ^ (e / Ab) := Real.rpow_le_rpow h0.le h𝔪𝔟 he0.le
    _ = 𝔟 ^ e := by rw [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb0.ne']

/-- The active conjugation bounds at a stage start (§14.6, joins). Let `d` be the state before a
join, with its row test (14.11) [wa:high] and the Hilbert cap `L_s/2` at the ramp value `ζ₁`, and
let `d⁺` be the state after the join. If the join outputs (15.3) [co:active] and
(15.5) [co:weighted] hold, `ζ ≤ ζ₁` and `a_acζ^b ≤ a_endκ_w/(6400A_b)`, then the Hilbert cap at
`d⁺` at the rate `a_ac` and the ramp value `ζ` is `L_s`, and the bounds (14.15) [wa:active] hold
there at every rate up to `a_ac` with every Hilbert cap `L₁ ≥ L_s`. -/
theorem conjActiveStart_join (Ab B₀ τ b δ : ℝ) (hAb : 1 ≤ Ab) (hB₀ : 0 ≤ B₀) (hτ : 0 < τ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d d' : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) (A B : ℝ → ℝ)
      (ζ₁ ζ s₀ s Λ θ CB CA aEnd Ccol Ls : ℝ) (Fam : Set (Site l → ℝ)),
    ConjActiveCol_State d 𝔪 𝔟 B₀ → RootState d' → d'.m = d.m → d'.β = d.β →
    (∀ x, 1 / 2 ≤ d.y x) → 0 < ζ → ζ ≤ ζ₁ → CapHyp A B d.m 𝔟 s₀ Λ θ CB CA → s₀ ≤ s →
    JoinOK 𝔟 Ab aEnd b A s₀ d d' ℰ s →
    conjActiveCol_aac Ab B₀ τ b δ * ζ ^ b ≤ aEnd * kwExp / (6400 * Ab) →
    (∀ x, ∑ z, rowWt δ ζ₁ b τ (rDist d (capLen 𝔟 s₀ s) x z) ^ 2 * d.P x z ≤ 1) →
    (∀ F ∈ Fam, LipOne F) → 2 ≤ Ccol → 2 ≤ Ls →
    (∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d
      (conjActiveCol_phi d (conjActiveCol_aac Ab B₀ τ b δ) ζ₁ b (capLen 𝔟 s₀ s) σ F)) (Ls / 2)) →
    (∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d'
      (conjActiveCol_phi d' (conjActiveCol_aac Ab B₀ τ b δ) ζ b (capLen 𝔟 s₀ s) σ F)) Ls) ∧
    ∀ L₁ : ℝ, Ls ≤ L₁ → ActiveConjLine d' Fam 𝔟 (conjActiveCol_aac Ab B₀ τ b δ) ζ b
      (capLen 𝔟 s₀ s) Ccol L₁ := by
  have hd0 : (0 : ℝ) < dExp := by norm_num [dExp]
  have hj0 : (0 : ℝ) < bjExp := by norm_num [bjExp]
  obtain ⟨M₁, hM1, hw⟩ := conjActiveCol_weight Ab B₀ τ b δ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨M₂, -, h2⟩ := cs_pow_large Ab (49 * dExp / 50000) 2 hAb (by positivity)
  obtain ⟨M₃, -, h3⟩ := cs_pow_large Ab bjExp 100 hAb hj0
  obtain ⟨M₄, -, h4⟩ := cs_pow_large Ab (bjExp / 2 - dExp / 1000) 8 hAb
    (by norm_num [bjExp, dExp])
  refine ⟨max M₁ (max M₂ (max M₃ M₄)), hM1.trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l _ d d' ℰ A B ζ₁ ζ s₀ s Λ θ CB CA aEnd Ccol Ls Fam hS hd' hm hβ hy hζ hζζ
    hcap hs hJ hP2 hrow hFam hCcol hLs hop
  have g1 := (le_max_left _ _).trans h𝔪
  have g2 := (le_max_right _ _).trans h𝔪
  have h2' := h2 𝔪 𝔟 ((le_max_left _ _).trans g2) h𝔟 h𝔪𝔟
  have h3' := h3 𝔪 𝔟 ((le_max_left _ _).trans ((le_max_right _ _).trans g2)) h𝔟 h𝔪𝔟
  have h4' := h4 𝔪 𝔟 ((le_max_right _ _).trans ((le_max_right _ _).trans g2)) h𝔟 h𝔪𝔟
  have hd := hS.1
  have hK1 : 1 ≤ d.m := hS.2.1
  have hK : 0 < d.m := by linarith
  have hh : d'.h = d.h := by rw [RespData.h, RespData.h, hm, hβ]
  have h1𝔟 : 1 ≤ 𝔟 := by
    by_contra hcon
    have := Real.rpow_lt_one h𝔟.le (not_le.1 hcon) hj0
    linarith
  set a := conjActiveCol_aac Ab B₀ τ b δ with ha
  have ha0 : 0 < a := (conjActiveCol_aac_pos hAb hB₀ hτ hδ).1
  set R := capLen 𝔟 s₀ s with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hζ₁ : 0 < ζ₁ := hζ.trans_le hζζ
  obtain ⟨-, hact, -, hwt⟩ := hJ
  set ξ := 𝔟 ^ (-bjExp) with hξ
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos h𝔟 _
  have hξ1 : ξ ≤ 1 / 100 := by
    rw [hξ, Real.rpow_neg h𝔟.le, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set Q := aEnd * kwExp / (1600 * Ab) with hQ
  have hrate : ∀ a' : ℝ, 0 ≤ a' → a' ≤ a → Real.exp 1 * (a' * ζ ^ b) ≤ Q := by
    intro a' h0 h1
    have h5 : a' * ζ ^ b ≤ a * ζ ^ b := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h6 : Q = 4 * (aEnd * kwExp / (6400 * Ab)) := by rw [hQ]; field_simp; ring
    have h7 := Real.exp_one_lt_d9
    have h8 : 0 ≤ a' * ζ ^ b := by positivity
    rw [h6]
    nlinarith
  have hrate' : ∀ a' : ℝ, 0 ≤ a' → a' ≤ a → a' * ζ ^ b ≤ Q := fun a' h0 h1 =>
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)).trans (hrate a' h0 h1)
  have hc : ∀ x, 0 < d.mass x := (field_markov d hd).2.2.2.2.1
  have hc' : ∀ x, 0 < d'.mass x := (field_markov d' hd').2.2.2.2.1
  -- the masses
  have hmass : ∀ x, d.mass x ≤ 3 / 2 * d'.mass x := by
    intro x
    obtain ⟨⟨⟨t₁, t₂, ht, ht2, hG, -⟩, -, -⟩, -, -⟩ := hact
    have hν : ∀ e : RespData l, RootState e → e.ν x = e.G x x := fun e he => by
      obtain ⟨-, -, H, E, -, h5, h6⟩ := he
      rw [h6]
      exact h5.2.1 x
    have h5 : |d'.y x - d.y x| ≤ ξ := by
      have h6 := (Complex.abs_im_le_norm (d'.ν x - d.ν x))
      rw [hν d hd, hν d' hd'] at h6
      have h7 := h6.trans ((hG x x).trans (by linarith : t₁ ≤ ξ))
      rw [Complex.sub_im, ← hν d hd, ← hν d' hd'] at h7
      exact h7
    have h6 := (abs_le.1 h5).1
    have h7 := hy x
    have hh0 : 0 ≤ d.h := div_nonneg hd.1.le hK.le
    rw [RespData.mass, RespData.mass, hh]
    have h8 : d.y x ^ 2 ≤ 3 / 2 * d'.y x ^ 2 := by nlinarith
    calc d.h * d.y x ^ 2 ≤ d.h * (3 / 2 * d'.y x ^ 2) := mul_le_mul_of_nonneg_left h8 hh0
      _ = _ := by ring
  -- the sizes
  set t := d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) with ht
  have hsq : 8 * Real.sqrt ξ ≤ 𝔟 ^ (-(dExp / 1000)) := by
    have e1 : Real.sqrt ξ = 𝔟 ^ (-(bjExp / 2)) := by
      rw [Real.sqrt_eq_rpow, hξ, ← Real.rpow_mul h𝔟.le]
      congr 1
      ring
    have e2 : 𝔟 ^ (-(dExp / 1000)) = 𝔟 ^ (bjExp / 2 - dExp / 1000) * 𝔟 ^ (-(bjExp / 2)) := by
      rw [← Real.rpow_add h𝔟]
      congr 1
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h4' (by positivity)
  have hK4 : 0 < d.m ^ (1 / 4 : ℝ) := by positivity
  have htξ : 8 * (d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ) ≤ t := by
    rw [ht]
    nlinarith
  have hA0 : 0 ≤ A s := (Real.rpow_nonneg h𝔟.le _).trans (hcap.2.1 s hs).1
  have hξA : ξ * A s ≤ d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have h5 : ξ * A s ^ 4 ≤ d.m := by
      refine (hcap.2.1 s hs).2.1.trans ((hcap.2.1 s hs).2.2.2.trans ?_)
      exact mul_le_of_le_one_right hK.le
        (Real.rpow_le_one_of_one_le_of_nonpos h1𝔟 (by linarith))
    have e1 : (d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ) ^ 4 = d.m * ξ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (d.m ^ (1 / 4 : ℝ)), ← Real.rpow_mul hK.le,
        show Real.sqrt ξ ^ 4 = (Real.sqrt ξ ^ 2) ^ 2 by ring, Real.sq_sqrt hξ0.le]
      norm_num
    rw [e1]
    calc (ξ * A s) ^ 4 = ξ ^ 3 * (ξ * A s ^ 4) := by ring
      _ ≤ ξ ^ 3 * d.m := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ ξ ^ 2 * d.m := by
          refine mul_le_mul_of_nonneg_right ?_ hK.le
          exact pow_le_pow_of_le_one hξ0.le (by linarith) (by norm_num)
      _ = _ := by ring
  have htA : 4 * (ξ * A s) ≤ t := by
    have : 0 ≤ d.m ^ (1 / 4 : ℝ) * Real.sqrt ξ := by positivity
    linarith
  -- the cap at the ramp value `ζ`
  have hratio : 0 ≤ (ζ / ζ₁) ^ b ∧ (ζ / ζ₁) ^ b ≤ 1 :=
    ⟨by positivity, Real.rpow_le_one (by positivity) ((div_le_one hζ₁).2 hζζ) hb.le⟩
  have hop' : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (conjActiveCol_T d (conjActiveCol_phi d a ζ b R σ F)) (Ls / 2) := by
    intro F hF σ hσ
    have h5 := conjActiveStart_frac d hd hratio.1 hratio.2 (by linarith) (hop F hF σ hσ)
    have e : (fun x => (ζ / ζ₁) ^ b * conjActiveCol_phi d a ζ₁ b R σ F x) =
        conjActiveCol_phi d a ζ b R σ F := by
      funext x
      unfold conjActiveCol_phi
      rw [Real.div_rpow hζ.le hζ₁.le]
      have := (Real.rpow_pos_of_pos hζ₁ b).ne'
      field_simp
    rw [e] at h5
    refine cs_op_mono (by positivity) ?_ h5
    calc (Ls / 2) ^ ((ζ / ζ₁) ^ b) ≤ (Ls / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hratio.2
      _ = Ls / 2 := Real.rpow_one _
  have hcapd : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      OpNormLe (conjActiveCol_T d' (conjActiveCol_phi d' a ζ b R σ F)) Ls := fun F hF σ hσ =>
    cs_op_mono (by linarith) (by linarith) (conjActiveStart_joinCap d d' hd hd' hh hc'
      (by linarith) (hwt (a * ζ ^ b) (by positivity) (hrate' a ha0.le le_rfl)).2 (hFam F hF) hσ
      (hop' F hF σ hσ))
  refine ⟨hcapd, fun L₁ hL₁ => ?_⟩
  refine conjActiveCol_line d' hd' Fam h𝔟 h2' ha0 hCcol (by linarith) ?_ fun F hF σ hσ =>
    cs_op_mono (by linarith) hL₁ (hcapd F hF σ hσ)
  intro a' h0 h1 F hF σ hσ
  have hcmp : ζ * Real.sqrt d.h / R ≤ Real.exp 1 * (ζ₁ * Real.sqrt d.h / R) := by
    have h5 : ζ * Real.sqrt d.h / R ≤ ζ₁ * Real.sqrt d.h / R := by gcongr
    exact h5.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one))
  rw [hm]
  have h5 := conjActiveStart_joinBound d d' hd hd' hm hh h0 hζ hb hb1 hR (by linarith) hmass
    (hwt (a' * ζ ^ b) (by positivity) (hrate' a' h0 h1)).2
    (hwt (Real.exp 1 * (a' * ζ ^ b)) (by positivity) (hrate a' h0 h1)).2 htA htξ (hFam F hF)
    (fun σ hσ => hw 𝔪 𝔟 g1 h𝔟 h𝔪𝔟 l d d ζ R ζ₁ R hS hζ hR hζ₁ hR hcmp hrow a' h0 h1 F
      (hFam F hF) σ hσ) hσ
  rwa [hm] at h5

/-! ### The states of the process at the joins -/

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The constants of the state before a join: `K = 𝔪/Y` and `β = Y²γe^{−s}` at its time. -/
theorem conjActiveStart_pre_data (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ) :
    (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).m = 1 / (1 / 𝔪 * m.im) ∧
      (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).β = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k r)) :=
  ⟨rfl, rfl⟩

/-- The two states at a join of the process (§14.1): if the field before the join is within `1/2` of
`m/Y` and the correction equation is solvable, then both states are positive solutions, the state
after the join is the continued state of Proposition 9 [co:jump], and `K` and `β` do not change. -/
theorem conjActiveStart_states (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r : ℕ)
    (hν : ∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2) :
    RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) ∧
      (∀ x, 1 / 2 ≤ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x) ∧
      (JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) →
        RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ∧
        stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r) =
          jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) ∧
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).m = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).m ∧
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).β = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).β) := by
  have hy : ∀ x, 1 / 2 ≤ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x := fun x => by
    linarith [(abs_le.1 (rowNode_y hY hν x)).1]
  have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome := by
    by_contra hn
    have h0 : stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r = none := by simpa using hn
    have h2 : (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y 0 = 0 := by
      simp [stagePreE, stagePreOfE, baseData, RespData.y, h0]
    have h3 := hy 0
    rw [h2] at h3
    norm_num at h3
  refine ⟨rowBarrier_preRS hs hk h𝔪 hY h𝔟 r hroot, hy, fun hj => ?_⟩
  have hlt := hk (Nat.lt_add_one r)
  have hdat := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl hlt
  have hcor : ∀ j ω, stageCorrE (oneCell ℰ) j ω = ℰ j ω := fun j ω => stageCorrE_oneCell ℰ hs j ω
  have hcor' : stageCorrE (oneCell ℰ) = ℰ := funext fun j => funext fun ω => hcor j ω
  have hjoin : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r) =
      jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟) := by
    have h1 := stageData_join E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY ω r
      (by rw [stagePreRoot_eq_E, hcor']; exact hroot)
      (by rw [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs, hcor]; exact hj)
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs, ← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs,
      hcor] at h1
  refine ⟨?_, hjoin, ?_, ?_⟩
  · rw [← hdat]
    refine rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪 hY h𝔟 r (k r) le_rfl hlt.le ?_
    rw [rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot hj]
    rfl
  · rw [hjoin, jumpState, dite_eq_left hj]
  · rw [hjoin, jumpState, dite_eq_left hj]

/-- The Hilbert bound `6` at the state of the process before the first join, whose base is the
hopping matrix and whose time is `s₀ = d log 𝔟` (beginning of §14.5, §14.6). -/
theorem conjActiveStart_pre0_stage (c₀ C₀ Ab : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 1 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (E ρ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) →
      (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → gridTime g (k 0) = dExp * Real.log 𝔟 →
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2) →
      ∀ (a ζ b : ℝ) (F : Site l → ℝ) (σ : ℝ), 0 ≤ a → a ≤ 1 / 2 → 0 < ζ → ζ ≤ 1 → 0 < b → b ≤ 1 →
        LipOne F → (σ = 1 ∨ σ = -1) →
        OpNormLe (conjActiveCol_T (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0)
          (conjActiveCol_phi (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) a ζ b
            (capLen 𝔟 (gridTime g (k 0)) (gridTime g (k 0))) σ F)) 6 := by
  obtain ⟨𝔪₀, h1, h⟩ := conjActiveStart_pre0 c₀ C₀ Ab hc₀ hC₀ hAb
  refine ⟨𝔪₀, h1, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ n Ωs _ E ρ m g ℰ k ω hcY hYC hs hk ht hν a ζ b F σ ha ha1 hζ hζ1
    hb hb1 hF hσ
  obtain ⟨hRS, hy, -⟩ := conjActiveStart_states E 𝔪 𝔟 ρ m g ℰ k ω hs hk (by linarith)
    (hc₀.trans_le hcY) h𝔟 0 hν
  have hbase : stageBaseE m.im ℰ ω 0 = hopping l := by simp [stageBaseE]
  have e : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 = baseData (hopping l) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, dExp * Real.log 𝔟)
      ((stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).getD 0) := by
    simp only [stagePreE, stagePreOfE, hbase, ht]
  rw [e] at hRS hy ⊢
  rw [ht]
  exact h 𝔪 𝔟 h𝔪 (by linarith) h𝔟2 h𝔪𝔟 l E m.im _ _ hcY hYC hRS hy a ζ b F σ ha ha1 hζ hζ1 hb hb1
    hF hσ

end Process

end Anderson2D.Stage
