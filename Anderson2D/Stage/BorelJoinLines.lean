module

public import Anderson2D.Evol.LateSmoothSteps
public import Anderson2D.Stage.PassDiagNode

/-!
# The lines of a join state near a state with the lines

The incoming state of a join is one grid step after a node of the run of its stage (§14.9 of
Proposition 8 [wa:prop]).  Two positive solutions whose `C⁻¹` differ by `S C⁻¹ S + D₁ + i(S² − 1)`
with diagonal `S, D₁` close to `1, 0` have close resolvents `C_ω` at every width `ω ≥ 1`, and the
hypotheses of Proposition 9 [co:jump] on the gap, the form, the moment `J₀`, the mixed norms and the
passive diagonals pass from one to the other with a fixed loss of constants.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The resolvents of a positive solution -/

private theorem bjl_det {R : Matrix (Site l) (Site l) ℂ} (hR : R.IsHermitian) {w : ℝ}
    (hw : 0 < w) : IsUnit (R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
  have h1 : (star v ⬝ᵥ (R *ᵥ v)).im = 0 := hR.im_star_dotProduct_mulVec_self v
  have h2 : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [hv, dotProduct_smul, h2] at h1
  simp only [smul_eq_mul, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add] at h1
  have h3 : ∑ a, ‖v a‖ ^ 2 = 0 := (mul_eq_zero.1 h1).resolve_left hw.ne'
  refine hv0 (funext fun a => ?_)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg ‖v a‖).1 h3 a
    (Finset.mem_univ a)
  simpa using h4

/-- At a positive solution `C⁻¹ = R − i` with `R` Hermitian, and `C_1 = C`. -/
private theorem bjl_inv (d : RespData l) (hd : RootState d) :
    (∃ R : Matrix (Site l) (Site l) ℂ, R.IsHermitian ∧
      d.C⁻¹ = R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) ∧ passiveC d.C 1 = d.C := by
  obtain ⟨R, hR, hC, -⟩ := passDiagNode_rootState d hd
  have hdet : IsUnit (R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ)).det := by
    simpa using bjl_det hR one_pos
  have hCi : d.C⁻¹ = R - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hC, nonsing_inv_nonsing_inv _ hdet]
  refine ⟨⟨R, hR, hCi⟩, ?_⟩
  have h1 : passiveC d.C 1 = (d.C⁻¹)⁻¹ := by
    unfold passiveC
    norm_num
  rw [h1, hCi, ← hC]

private theorem bjl_passive (d : RespData l) (hd : RootState d) {w : ℝ} (hw : 1 ≤ w) :
    IsUnit (d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) •
      (1 : Matrix (Site l) (Site l) ℂ)).det := by
  obtain ⟨⟨R, hR, hC⟩, -⟩ := bjl_inv d hd
  have e : d.C⁻¹ - (Complex.I * ((w - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      R - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have e1 : (Complex.I * (w : ℂ)) = Complex.I + Complex.I * ((w - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hC, e1, add_smul, sub_sub]
  rw [e]
  exact bjl_det hR (by linarith)

open scoped Matrix.Norms.L2Operator in
private theorem bjl_norm_passive (d : RespData l) (hd : RootState d) {w : ℝ} (hw : 1 ≤ w) :
    ‖passiveC d.C w‖ ≤ 1 / w :=
  lateSmoothSteps_norm_le (one_div_nonneg.2 (by linarith))
    ((field_markov d hd).2.2.2.2.2.2 w hw)

open scoped Matrix.Norms.L2Operator in
/-- Two positive solutions with `C'⁻¹ = S C⁻¹ S + D₁ + i(S² − 1)`, where the diagonals satisfy
`|S − 1| ≤ η` and `|D₁| ≤ η ≤ 1/4`, have `‖C'_ω − C_ω‖ ≤ 12η` at every width `ω ≥ 1`. -/
theorem BorelJoinLines_close (d d' : RespData l) (hd : RootState d) (hd' : RootState d')
    (S D1 : Site l → ℝ) {η : ℝ} (hη : η ≤ 1 / 4) (hS : ∀ x, |S x - 1| ≤ η)
    (hD : ∀ x, |D1 x| ≤ η)
    (h : d'.C⁻¹ = diagonal (fun x => (S x : ℂ)) * d.C⁻¹ * diagonal (fun x => (S x : ℂ)) +
      diagonal (fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1)))
    {w : ℝ} (hw : 1 ≤ w) : ‖passiveC d'.C w - passiveC d.C w‖ ≤ 12 * η := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hS (0, 0))
  have hw0 : 0 < w := by linarith
  set Sm : Matrix (Site l) (Site l) ℂ := diagonal fun x => (S x : ℂ) with hSm
  set Si : Matrix (Site l) (Site l) ℂ := diagonal fun x => (((S x)⁻¹ : ℝ) : ℂ) with hSi
  set F : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => (D1 x : ℂ) + Complex.I * ((S x : ℂ) ^ 2 - 1) with hF
  set A := d.C⁻¹ with hA
  set A' := d'.C⁻¹ with hA'
  set c : ℂ := Complex.I * ((w - 1 : ℝ) : ℂ) with hc
  set P := passiveC d.C w with hP
  set P' := passiveC d'.C w with hP'
  have hPd : P = (A - c • 1)⁻¹ := rfl
  have hP'd : P' = (A' - c • 1)⁻¹ := rfl
  have hu : IsUnit (A - c • (1 : Matrix (Site l) (Site l) ℂ)).det := bjl_passive d hd hw
  have hu' : IsUnit (A' - c • (1 : Matrix (Site l) (Site l) ℂ)).det := bjl_passive d' hd' hw
  have hPn : ‖P‖ ≤ 1 / w := bjl_norm_passive d hd hw
  have hP'n : ‖P'‖ ≤ 1 / w := bjl_norm_passive d' hd' hw
  have hw1 : 1 / w ≤ 1 := (div_le_one hw0).2 hw
  have hSpos : ∀ x, 0 < S x := fun x => by
    have := (abs_le.1 (hS x)).1
    linarith
  -- the resolvent identities
  have hres : P' - P = -(P' * (A' - A) * P) := by
    have e : A' - A = (A' - c • 1) - (A - c • 1) := by abel
    rw [e, Matrix.mul_sub, Matrix.sub_mul, hP'd, nonsing_inv_mul _ hu', Matrix.one_mul, hPd,
      Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one, neg_sub]
  have hAP : A * P = 1 + c • P := by
    have h1 : (A - c • 1) * P = 1 := by rw [hPd]; exact mul_nonsing_inv _ hu
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add] at h1
    exact h1
  have hPA' : P' * A' = 1 + c • P' := by
    have h1 : P' * (A' - c • 1) = 1 := by rw [hP'd]; exact nonsing_inv_mul _ hu'
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add] at h1
    exact h1
  have hSS : Sm * Si = 1 := by
    rw [hSm, hSi, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun x => ?_)
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hSpos x).ne', Complex.ofReal_one]
  have hSA : Sm * A = (A' - F) * Si := by
    rw [h, add_sub_cancel_right, Matrix.mul_assoc (Sm * A), hSS, Matrix.mul_one]
  have hPSA : P' * (Sm * A) = (1 + c • P' - P' * F) * Si := by
    rw [hSA, ← Matrix.mul_assoc, Matrix.mul_sub, hPA']
  have hsplit : A' - A = (Sm - 1) * A + Sm * A * (Sm - 1) + F := by
    rw [h]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hmain : P' * (A' - A) * P = P' * (Sm - 1) * (1 + c • P) +
      (1 + c • P' - P' * F) * Si * ((Sm - 1) * P) + P' * F * P := by
    rw [hsplit, ← hAP, ← hPSA]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  -- the norms
  have hn1 : ‖(1 : Matrix (Site l) (Site l) ℂ)‖ ≤ 1 := norm_one.le
  have hcn : ‖c‖ ≤ w - 1 := by
    rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hcP : ∀ Q : Matrix (Site l) (Site l) ℂ, ‖Q‖ ≤ 1 / w → ‖c • Q‖ ≤ 1 := fun Q hQ => by
    refine (norm_smul_le _ _).trans ((mul_le_mul hcn hQ (norm_nonneg _) (by linarith)).trans ?_)
    rw [mul_one_div, div_le_one hw0]
    linarith
  have hSm1 : ‖Sm - 1‖ ≤ η := by
    have e : Sm - 1 = diagonal fun x => (((S x - 1 : ℝ)) : ℂ) := by
      rw [hSm, ← diagonal_one, diagonal_sub]
      refine congrArg diagonal (funext fun x => ?_)
      push_cast
      ring
    rw [e, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hη0]
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hS x
  have hSin : ‖Si‖ ≤ 2 := by
    rw [hSi, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_two]
    intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hSpos x).le)]
    have h1 := (abs_le.1 (hS x)).1
    have h2 : (1 / 2 : ℝ) ≤ S x := by linarith
    have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h2
    norm_num at h3
    exact h3
  have hFn : ‖F‖ ≤ 4 * η := by
    rw [hF, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have h1 : |S x ^ 2 - 1| ≤ 3 * η := by
      have e : S x ^ 2 - 1 = (S x - 1) * (S x + 1) := by ring
      have h2 := (abs_le.1 (hS x)).2
      have h3 : |S x + 1| ≤ 3 := by
        rw [abs_of_nonneg (by linarith [hSpos x])]
        linarith
      rw [e, abs_mul, mul_comm 3 η]
      exact mul_le_mul (hS x) h3 (abs_nonneg _) hη0
    refine (norm_add_le _ _).trans ?_
    have e : ((S x : ℂ) ^ 2 - 1) = (((S x ^ 2 - 1 : ℝ)) : ℂ) := by push_cast; ring
    rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hD x]
  have t1 : ‖P' * (Sm - 1) * (1 + c • P)‖ ≤ 2 * η := by
    have h1 : ‖P' * (Sm - 1)‖ ≤ 1 * η :=
      (norm_mul_le _ _).trans (mul_le_mul (hP'n.trans hw1) hSm1 (norm_nonneg _) zero_le_one)
    have h2 : ‖1 + c • P‖ ≤ 2 :=
      (norm_add_le _ _).trans ((add_le_add hn1 (hcP P hPn)).trans_eq (by norm_num))
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have t2 : ‖(1 + c • P' - P' * F) * Si * ((Sm - 1) * P)‖ ≤ 6 * η := by
    have hPF : ‖P' * F‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul (hP'n.trans hw1) hFn (norm_nonneg _)
        zero_le_one).trans (by linarith))
    have h1 : ‖1 + c • P' - P' * F‖ ≤ 3 :=
      (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add hn1 (hcP P' hP'n))) hPF).trans_eq (by norm_num))
    have h2 : ‖(Sm - 1) * P‖ ≤ η * 1 :=
      (norm_mul_le _ _).trans (mul_le_mul hSm1 (hPn.trans hw1) (norm_nonneg _) hη0)
    have h3 : ‖(1 + c • P' - P' * F) * Si‖ ≤ 3 * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul h1 hSin (norm_nonneg _) (by norm_num))
    refine (norm_mul_le _ _).trans ((mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)).trans_eq ?_)
    ring
  have t3 : ‖P' * F * P‖ ≤ 4 * η := by
    have h1 : ‖P' * F‖ ≤ 1 * (4 * η) :=
      (norm_mul_le _ _).trans (mul_le_mul (hP'n.trans hw1) hFn (norm_nonneg _) zero_le_one)
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 (hPn.trans hw1) (norm_nonneg _)
      (by positivity)).trans_eq ?_)
    ring
  rw [hres, norm_neg, hmain]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3).trans_eq ?_
  ring

/-! ### Two near positive solutions -/

/-- Two positive solutions at one mass scale `K ≥ 1` with masses at least `μ` at the first one,
whose masses and resolvents `C_ω`, `ω ≥ 1`, differ by at most `δ`, where `200 δ l⁴ ≤ μ⁴`. -/
structure BorelJoinLines_Near (d d' : RespData l) (δ μ : ℝ) : Prop where
  /-- The first state is a positive solution. -/
  root : RootState d
  /-- The second state is a positive solution. -/
  root' : RootState d'
  /-- The mass scales agree. -/
  m_eq : d'.m = d.m
  /-- The mass scale is at least one. -/
  one_le : 1 ≤ d.m
  /-- The lower bound of the masses is positive. -/
  μ_pos : 0 < μ
  /-- The lower bound of the masses is at most one. -/
  μ_le : μ ≤ 1
  /-- The distance is small against the lower bound of the masses and the number of sites. -/
  small : 200 * δ * (l : ℝ) ^ 4 ≤ μ ^ 4
  /-- The masses of the first state are at least `μ`. -/
  low : ∀ a, μ ≤ d.mass a
  /-- The masses differ by at most `δ`. -/
  mass : ∀ a, |d'.mass a - d.mass a| ≤ δ
  /-- The resolvents differ by at most `δ` at every entry. -/
  res : ∀ w : ℝ, 1 ≤ w → ∀ a b, ‖passiveC d'.C w a b - passiveC d.C w a b‖ ≤ δ

variable {d d' : RespData l} {δ μ : ℝ}

private theorem bjl_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]
  push_cast
  ring

private theorem bjl_one_le_l : (1 : ℝ) ≤ (l : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)

private theorem bjl_basic (h : BorelJoinLines_Near d d' δ μ) :
    0 ≤ δ ∧ 200 * δ ≤ μ ∧ 200 * δ * (l : ℝ) ^ 2 ≤ μ ^ 4 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h.mass (0, 0))
  have hl : (1 : ℝ) ≤ (l : ℝ) := bjl_one_le_l
  have h4 : (1 : ℝ) ≤ (l : ℝ) ^ 4 := one_le_pow₀ hl
  have h24 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 4 := pow_le_pow_right₀ hl (by norm_num)
  have h1 : 200 * δ ≤ μ ^ 4 :=
    (le_mul_of_one_le_right (by positivity) h4).trans h.small
  refine ⟨hδ, h1.trans ?_, ?_⟩
  · exact pow_le_of_le_one h.μ_pos.le h.μ_le (by norm_num)
  · exact (mul_le_mul_of_nonneg_left h24 (by positivity)).trans h.small

private theorem bjl_mass' (h : BorelJoinLines_Near d d' δ μ) (a : Site l) :
    μ / 2 ≤ d'.mass a ∧ d'.mass a ≤ 2 * d.mass a ∧ d.mass a ≤ 2 * d'.mass a := by
  obtain ⟨hδ, h200, -⟩ := bjl_basic h
  have h1 := abs_le.1 (h.mass a)
  have h2 := h.low a
  have h3 := h.μ_pos
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2]

private theorem bjl_C (h : BorelJoinLines_Near d d' δ μ) (a b : Site l) :
    ‖d'.C a b - d.C a b‖ ≤ δ := by
  have h1 := h.res 1 le_rfl a b
  rwa [(bjl_inv d h.root).2, (bjl_inv d' h.root').2] at h1

open scoped Matrix.Norms.L2Operator in
private theorem bjl_C_le (e : RespData l) (he : RootState e) (a b : Site l) : ‖e.C a b‖ ≤ 1 := by
  have h1 := bjl_norm_passive e he le_rfl
  rw [(bjl_inv e he).2, div_one] at h1
  exact (lateSmoothSteps_entry_le _ a b).trans h1

private theorem bjl_mass_le (e : RespData l) (he : RootState e) (hm : 1 ≤ e.m) (a : Site l) :
    e.mass a ≤ 1 := by
  obtain ⟨-, -, -, -, h⟩ := passDiagNode_rootState e he
  have hpos : 0 < e.mass a := (field_markov e he).2.2.2.2.1 a
  have h1 : (passiveN e.C 1 a a).re ≤ 1 := by
    have e1 : (passiveN e.C 1 a a).re = (e.C a a).im := by
      have e2 : passiveN e.C 1 a a =
          (2 * Complex.I)⁻¹ * (e.C a a - (starRingEnd ℂ) (e.C a a)) := by
        rw [passiveN, (bjl_inv e he).2]
        rfl
      rw [e2, Complex.sub_conj]
      have : (2 * Complex.I)⁻¹ * (((2 * (e.C a a).im : ℝ) : ℂ) * Complex.I) =
          (((e.C a a).im : ℝ) : ℂ) := by
        push_cast
        field_simp
      rw [this, Complex.ofReal_re]
    rw [e1]
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (bjl_C_le e he a a))
  rw [h a] at h1
  exact (le_mul_of_one_le_left hpos.le hm).trans h1

/-! ### The analytic gap -/

private theorem bjl_Q (e : RespData l) (he : RootState e) (x z : Site l) :
    analyticQ e.G e.β x z =
      e.C x z ^ 2 / (((e.m * (Real.sqrt (e.mass x) * Real.sqrt (e.mass z))) : ℝ) : ℂ) := by
  have hβ := he.1
  have hm := he.2.1
  have hy : ∀ x, 0 < e.y x := fun x => by
    obtain ⟨-, -, H, E, -, hroot, -⟩ := he
    exact hroot.2.2 x
  have hsm : ∀ x, Real.sqrt (e.mass x) = Real.sqrt (e.β / e.m) * e.y x := fun x => by
    rw [RespData.mass, RespData.h, Real.sqrt_mul (div_nonneg hβ.le hm.le),
      Real.sqrt_sq (hy x).le]
  have hden : e.m * (Real.sqrt (e.mass x) * Real.sqrt (e.mass z)) = e.β * e.y x * e.y z := by
    rw [hsm, hsm]
    have h := Real.mul_self_sqrt (div_nonneg hβ.le hm.le)
    have e1 : e.m * (Real.sqrt (e.β / e.m) * e.y x * (Real.sqrt (e.β / e.m) * e.y z)) =
        e.m * (Real.sqrt (e.β / e.m) * Real.sqrt (e.β / e.m)) * e.y x * e.y z := by ring
    rw [e1, h, mul_div_cancel₀ _ hm.ne']
  have hsq : ∀ x, ((Real.sqrt (e.y x) : ℂ)) ^ 2 = (e.y x : ℂ) := fun x => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hy x).le]
  have hβc : (e.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hyc : ∀ x, (e.y x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hy x).ne'
  have hC : e.C x z ^ 2 = (e.β : ℂ) ^ 2 * (e.y x : ℂ) * e.G x z ^ 2 * (e.y z : ℂ) := by
    simp only [RespData.C, of_apply]
    rw [mul_pow, mul_pow, mul_pow, hsq, hsq]
  rw [hden, hC]
  simp only [analyticQ, of_apply]
  push_cast
  field_simp [hyc x, hyc z]

private theorem bjl_schur {M : Matrix (Site l) (Site l) ℂ} {ε : ℝ}
    (h : ∀ a b, ‖M a b‖ ≤ ε) : OpNormLe M ((l : ℝ) ^ 2 * ε) := by
  intro x
  have h1 : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ ε ^ 2 * ((l : ℝ) ^ 2 * ∑ b, ‖x b‖ ^ 2) := by
    intro a
    have h2 : ‖(M *ᵥ x) a‖ ≤ ε * ∑ b, ‖x b‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖x b‖)
    rwa [Finset.card_univ, bjl_card] at h4
  refine (Finset.sum_le_sum fun a _ => h1 a).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bjl_card]
  ring

/-- The analytic gap passes from `1/4` to `1/2`. -/
theorem BorelJoinLines_gap (h : BorelJoinLines_Near d d' δ μ)
    (hq : OpNormLe (analyticQ d.G d.β) (1 / 4)) : OpNormLe (analyticQ d'.G d'.β) (1 / 2) := by
  obtain ⟨hδ, h200, hs⟩ := bjl_basic h
  have hμ := h.μ_pos
  have hm := h.one_le
  have hm0 : 0 < d.m := by linarith
  have hent : ∀ x z, ‖(analyticQ d'.G d'.β - analyticQ d.G d.β) x z‖ ≤ 20 * δ / μ ^ 3 := by
    intro x z
    rw [Matrix.sub_apply, bjl_Q d' h.root', bjl_Q d h.root, h.m_eq]
    set p := Real.sqrt (d.mass x) * Real.sqrt (d.mass z) with hp
    set p' := Real.sqrt (d'.mass x) * Real.sqrt (d'.mass z) with hp'
    have hpq : ∀ e : RespData l, (∀ a, 0 ≤ e.mass a) → (∀ a, e.mass a ≤ 1) → ∀ ν : ℝ, 0 ≤ ν →
        (∀ a, ν ≤ e.mass a) → ν ≤ Real.sqrt (e.mass x) * Real.sqrt (e.mass z) ∧
          Real.sqrt (e.mass x) * Real.sqrt (e.mass z) ≤ 1 := by
      intro e h0 h1 ν hν hlow
      have h2 : ∀ a, Real.sqrt ν ≤ Real.sqrt (e.mass a) := fun a => Real.sqrt_le_sqrt (hlow a)
      refine ⟨?_, ?_⟩
      · have h3 := mul_le_mul (h2 x) (h2 z) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt hν] at h3
      · exact (mul_le_mul (Real.sqrt_le_one.2 (h1 x)) (Real.sqrt_le_one.2 (h1 z))
          (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h0 : ∀ a, 0 ≤ d.mass a := fun a => hμ.le.trans (h.low a)
    have h0' : ∀ a, 0 ≤ d'.mass a := fun a =>
      (by positivity : (0 : ℝ) ≤ μ / 2).trans (bjl_mass' h a).1
    have h1 : ∀ a, d.mass a ≤ 1 := bjl_mass_le d h.root h.one_le
    have h1' : ∀ a, d'.mass a ≤ 1 := bjl_mass_le d' h.root' (h.m_eq ▸ h.one_le)
    obtain ⟨hpl, hpu⟩ := hpq d h0 h1 μ hμ.le h.low
    obtain ⟨hpl', hpu'⟩ := hpq d' h0' h1' (μ / 2) (by positivity) fun a => (bjl_mass' h a).1
    rw [← hp] at hpl hpu
    rw [← hp'] at hpl' hpu'
    have hp0 : 0 < p := hμ.trans_le hpl
    have hp'0 : 0 < p' := (by positivity : (0 : ℝ) < μ / 2).trans_le hpl'
    -- the change of the product of the square roots
    have hpp : |p - p'| ≤ 3 * δ / μ := by
      have hsq : p ^ 2 = d.mass x * d.mass z := by
        rw [hp, mul_pow, Real.sq_sqrt (h0 x), Real.sq_sqrt (h0 z)]
      have hsq' : p' ^ 2 = d'.mass x * d'.mass z := by
        rw [hp', mul_pow, Real.sq_sqrt (h0' x), Real.sq_sqrt (h0' z)]
      have h2 : |p ^ 2 - p' ^ 2| ≤ 2 * δ := by
        have e : p ^ 2 - p' ^ 2 = -((d'.mass x - d.mass x) * d'.mass z +
            d.mass x * (d'.mass z - d.mass z)) := by
          rw [hsq, hsq']
          ring
        rw [e, abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (h0' z), abs_of_nonneg (h0 x), two_mul]
        refine add_le_add ?_ ?_
        · exact (mul_le_mul (h.mass x) (h1' z) (h0' z) hδ).trans_eq (mul_one _)
        · exact (mul_le_mul (h1 x) (h.mass z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have e : p ^ 2 - p' ^ 2 = (p - p') * (p + p') := by ring
      rw [e, abs_mul, abs_of_pos (add_pos hp0 hp'0)] at h2
      have h3 : |p - p'| * μ ≤ 2 * δ :=
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h2
      rw [le_div_iff₀ hμ]
      linarith
    have hC := bjl_C h x z
    have hC1 := bjl_C_le d h.root x z
    have hC1' := bjl_C_le d' h.root' x z
    have hsqC : ‖d'.C x z ^ 2 - d.C x z ^ 2‖ ≤ 2 * δ := by
      have e : d'.C x z ^ 2 - d.C x z ^ 2 = (d'.C x z - d.C x z) * (d'.C x z + d.C x z) := by
        ring
      rw [e, norm_mul]
      refine (mul_le_mul hC ((norm_add_le _ _).trans (add_le_add hC1' hC1)) (norm_nonneg _)
        hδ).trans_eq ?_
      ring
    have hcast : ∀ q : ℝ, 0 < q → ((d.m * q : ℝ) : ℂ) ≠ 0 := fun q hq =>
      Complex.ofReal_ne_zero.2 (mul_pos hm0 hq).ne'
    have e : d'.C x z ^ 2 / ((d.m * p' : ℝ) : ℂ) - d.C x z ^ 2 / ((d.m * p : ℝ) : ℂ) =
        (d'.C x z ^ 2 - d.C x z ^ 2) / ((d.m * p' : ℝ) : ℂ) +
          d.C x z ^ 2 * (((p - p') / (d.m * p * p') : ℝ) : ℂ) := by
      have hp0c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
      have hp'0c : (p' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp'0.ne'
      have hmc : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0.ne'
      push_cast
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have t1 : ‖(d'.C x z ^ 2 - d.C x z ^ 2) / ((d.m * p' : ℝ) : ℂ)‖ ≤ 4 * δ / μ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hm0 hp'0).le]
      have h2 : μ / 2 ≤ d.m * p' := hpl'.trans (le_mul_of_one_le_left hp'0.le hm)
      refine (div_le_div₀ (by positivity) hsqC (by positivity) h2).trans_eq ?_
      field_simp
      ring
    have t2 : ‖d.C x z ^ 2 * (((p - p') / (d.m * p * p') : ℝ) : ℂ)‖ ≤ 6 * δ / μ ^ 3 := by
      have h2 : μ * (μ / 2) ≤ d.m * p * p' :=
        mul_le_mul (hpl.trans (le_mul_of_one_le_left hp0.le hm)) hpl' (by positivity)
          (mul_pos hm0 hp0).le
      have h3 : ‖d.C x z ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hC1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos (mul_pos hm0 hp0) hp'0)]
      refine (mul_le_mul h3 (div_le_div₀ (by positivity) hpp (by positivity) h2)
        (by positivity) zero_le_one).trans_eq ?_
      field_simp
      ring
    refine (add_le_add t1 t2).trans ?_
    have h4 : 4 * δ / μ ≤ 4 * δ / μ ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_of_le_one hμ.le h.μ_le (by norm_num))
    have h5 : (0 : ℝ) ≤ 10 * δ / μ ^ 3 := by positivity
    have h6 : 4 * δ / μ ^ 3 + 6 * δ / μ ^ 3 + 10 * δ / μ ^ 3 = 20 * δ / μ ^ 3 := by ring
    linarith
  have hsmall : (l : ℝ) ^ 2 * (20 * δ / μ ^ 3) ≤ 1 / 4 := by
    have h1 : 20 * δ * (l : ℝ) ^ 2 * 4 ≤ μ ^ 3 := by
      have h2 : μ ^ 4 ≤ μ ^ 3 := pow_le_pow_of_le_one hμ.le h.μ_le (by norm_num)
      have h3 : 0 ≤ δ * (l : ℝ) ^ 2 := by positivity
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hE := bjl_schur hent
  intro x
  have h1 := hq x
  have h2 := hE x
  have h3 : ∀ a, ‖(analyticQ d'.G d'.β *ᵥ x) a‖ ^ 2 ≤
      2 * ‖(analyticQ d.G d.β *ᵥ x) a‖ ^ 2 +
        2 * ‖((analyticQ d'.G d'.β - analyticQ d.G d.β) *ᵥ x) a‖ ^ 2 := by
    intro a
    have e : (analyticQ d'.G d'.β *ᵥ x) a = (analyticQ d.G d.β *ᵥ x) a +
        ((analyticQ d'.G d'.β - analyticQ d.G d.β) *ᵥ x) a := by
      rw [sub_mulVec, Pi.sub_apply]
      ring
    rw [e]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((analyticQ d.G d.β *ᵥ x) a)
      (((analyticQ d'.G d'.β - analyticQ d.G d.β) *ᵥ x) a)) 2
    refine h4.trans ?_
    nlinarith [sq_nonneg (‖(analyticQ d.G d.β *ᵥ x) a‖ -
      ‖((analyticQ d'.G d'.β - analyticQ d.G d.β) *ᵥ x) a‖)]
  have hX : 0 ≤ ∑ a, ‖x a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : ((l : ℝ) ^ 2 * (20 * δ / μ ^ 3)) ^ 2 ≤ (1 / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsmall 2
  have h6 := h2.trans (mul_le_mul_of_nonneg_right h5 hX)
  refine (Finset.sum_le_sum fun a _ => h3 a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-! ### The Dirichlet form -/

private theorem bjl_ward (e : RespData l) (he : RootState e) :
    (∀ a b, e.T0 a b = e.T0 b a) ∧ ∀ a, ∑ b, e.T0 a b = e.mass a := by
  obtain ⟨-, hrow, hrev, -, hmass, -⟩ := field_markov e he
  have hm := he.2.1
  have hP : ∀ x z, e.mass x * e.P x z = e.T0 x z := fun x z => by
    have h1 := (hmass x).ne'
    have h2 := (hmass z).ne'
    have h3 := hm.ne'
    rw [RespData.P, RespData.D, RespData.T0]
    field_simp
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · rw [← hP, ← hP, hrev]
  · simp_rw [← hP, ← Finset.mul_sum, hrow, mul_one]

private theorem bjl_form (e : RespData l) (f : Site l → ℝ) :
    f ⬝ᵥ (e.Lap *ᵥ f) = (∑ a, e.mass a * f a ^ 2) - ∑ a, ∑ b, f a * e.T0 a b * f b := by
  rw [RespData.Lap, sub_mulVec, dotProduct_sub]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_diagonal]
    ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    change f a * ∑ b, e.T0 a b * f b = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

private theorem bjl_form_const (e : RespData l) (he : RootState e) (f : Site l → ℝ) (c : ℝ) :
    (fun x => f x - c) ⬝ᵥ (e.Lap *ᵥ fun x => f x - c) = f ⬝ᵥ (e.Lap *ᵥ f) := by
  obtain ⟨hsym, hrow⟩ := bjl_ward e he
  have hr : ∀ a, ∑ b, e.T0 a b * (f b - c) = (∑ b, e.T0 a b * f b) - e.mass a * c := fun a => by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow]
  have hcol : ∑ a, ∑ b, e.T0 a b * f b = ∑ b, e.mass b * f b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [← hrow b]
    exact Finset.sum_congr rfl fun a _ => hsym a b
  have hsum : ∀ g : Site l → ℝ, ∑ a, ∑ b, g a * e.T0 a b * g b =
      ∑ a, g a * ∑ b, e.T0 a b * g b := fun g => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [bjl_form, bjl_form, hsum, hsum]
  simp_rw [hr]
  have h1 : ∑ a, (f a - c) * ((∑ b, e.T0 a b * f b) - e.mass a * c) =
      (∑ a, f a * ∑ b, e.T0 a b * f b) - (c * ∑ a, ∑ b, e.T0 a b * f b) -
        (c * ∑ a, e.mass a * f a) + c ^ 2 * ∑ a, e.mass a := by
    simp only [Finset.mul_sum (a := c), Finset.mul_sum (a := c ^ 2), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← Finset.mul_sum]
    ring
  have h2 : ∑ a, e.mass a * (f a - c) ^ 2 =
      (∑ a, e.mass a * f a ^ 2) - (2 * c * ∑ a, e.mass a * f a) + c ^ 2 * ∑ a, e.mass a := by
    simp only [Finset.mul_sum (a := 2 * c), Finset.mul_sum (a := c ^ 2), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, hcol]
  ring

/-- The lower form bound passes: if `3/4 R ≼ ℒ`, `R' ≼ R`, the form of `R` is at least `g` times
the squared distance to constants and `12 δ l² ≤ g`, then `1/2 R' ≼ ℒ'`. -/
theorem BorelJoinLines_lap (h : BorelJoinLines_Near d d' δ μ)
    {R R' : Matrix (Site l) (Site l) ℝ} {g : ℝ} (hlow : LoewnerLe ((3 / 4 : ℝ) • R) d.Lap)
    (hanti : LoewnerLe R' R)
    (hgap : ∀ f : Site l → ℝ,
      g * ∑ x, (f x - (∑ y, f y) / (l : ℝ) ^ 2) ^ 2 ≤ f ⬝ᵥ (R *ᵥ f))
    (hg : 12 * δ * (l : ℝ) ^ 2 ≤ g) : LoewnerLe ((1 / 2 : ℝ) • R') d'.Lap := by
  intro f
  obtain ⟨hδ, -, -⟩ := bjl_basic h
  set c : ℝ := (∑ y, f y) / (l : ℝ) ^ 2 with hc
  set u : Site l → ℝ := fun x => f x - c with hu
  have h1 := hlow f
  have h2 := hanti f
  have h3 := hgap f
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  have hE : f ⬝ᵥ (d.Lap *ᵥ f) = u ⬝ᵥ (d.Lap *ᵥ u) := (bjl_form_const d h.root f c).symm
  have hE' : f ⬝ᵥ (d'.Lap *ᵥ f) = u ⬝ᵥ (d'.Lap *ᵥ u) := (bjl_form_const d' h.root' f c).symm
  set U : ℝ := ∑ x, u x ^ 2 with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiff : u ⬝ᵥ (d.Lap *ᵥ u) - 3 * δ * (l : ℝ) ^ 2 * U ≤ u ⬝ᵥ (d'.Lap *ᵥ u) := by
    rw [bjl_form, bjl_form]
    have t1 : (∑ a, d.mass a * u a ^ 2) - δ * U ≤ ∑ a, d'.mass a * u a ^ 2 := by
      rw [hU, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := (abs_le.1 (h.mass a)).1
      linarith
    have hT : ∀ a b, |d'.T0 a b - d.T0 a b| ≤ 2 * δ := by
      intro a b
      rw [RespData.T0, RespData.T0, h.m_eq, ← sub_div, abs_div,
        abs_of_pos (show (0 : ℝ) < d.m by linarith [h.one_le])]
      refine (div_le_self (abs_nonneg _) h.one_le).trans ?_
      have e : ‖d'.C a b‖ ^ 2 - ‖d.C a b‖ ^ 2 =
          (‖d'.C a b‖ - ‖d.C a b‖) * (‖d'.C a b‖ + ‖d.C a b‖) := by ring
      rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine (mul_le_mul ((abs_norm_sub_norm_le _ _).trans (bjl_C h a b))
        (add_le_add (bjl_C_le d' h.root' a b) (bjl_C_le d h.root a b))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ).trans_eq ?_
      ring
    have t2 : ∑ a, ∑ b, u a * d'.T0 a b * u b ≤
        (∑ a, ∑ b, u a * d.T0 a b * u b) + 2 * δ * (l : ℝ) ^ 2 * U := by
      have h4 : (∑ a, ∑ b, u a * d'.T0 a b * u b) - (∑ a, ∑ b, u a * d.T0 a b * u b) ≤
          ∑ a, ∑ b, 2 * δ * (|u a| * |u b|) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        have e : u a * d'.T0 a b * u b - u a * d.T0 a b * u b =
            (d'.T0 a b - d.T0 a b) * (u a * u b) := by ring
        rw [e]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hT a b) (by positivity)
      have h5 : ∑ a, ∑ b, 2 * δ * (|u a| * |u b|) = 2 * δ * (∑ a, |u a|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      have h6 : (∑ a, |u a|) ^ 2 ≤ (l : ℝ) ^ 2 * U := by
        have h7 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |u a|)
        simp only [sq_abs] at h7
        rwa [Finset.card_univ, bjl_card] at h7
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two hδ)
      linarith
    have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ bjl_one_le_l
    have h9 : δ * U ≤ δ * (l : ℝ) ^ 2 * U :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hδ hl1) hU0
    linarith
  have h4 : 12 * δ * (l : ℝ) ^ 2 * U ≤ g * U := mul_le_mul_of_nonneg_right hg hU0
  change g * U ≤ _ at h3
  rw [hE] at h1
  rw [hE']
  linarith

/-! ### The moment `J₀` -/

/-- The moment `J₀` grows by at most the factor `8` and by `μ`. -/
theorem BorelJoinLines_J (h : BorelJoinLines_Near d d' δ μ) :
    d'.J 0 ≤ 8 * d.J 0 + μ := by
  obtain ⟨hδ, h200, hs⟩ := bjl_basic h
  have hμ := h.μ_pos
  have hm := h.one_le
  have hm0 : 0 < d.m := by linarith
  have hterm : ∀ (e : RespData l), (∀ a, 0 < e.mass a) → 0 < e.m → ∀ a b : Site l,
      e.mass b * e.rho a b ^ (2 * 0) * e.D a b ^ 2 =
        ‖e.C a b‖ ^ 4 / (e.m ^ 2 * e.mass a ^ 2 * e.mass b) := by
    intro e he hm a b
    have h1 := (he a).ne'
    have h2 := (he b).ne'
    have h3 := hm.ne'
    rw [mul_zero, pow_zero, mul_one, RespData.D]
    field_simp
  have hmass : ∀ a, 0 < d.mass a := fun a => hμ.trans_le (h.low a)
  have hmass' : ∀ a, 0 < d'.mass a := fun a =>
    (by positivity : (0 : ℝ) < μ / 2).trans_le (bjl_mass' h a).1
  refine ciSup_le fun a => ?_
  have hJ : ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  have hb : ∀ b, d'.mass b * d'.rho a b ^ (2 * 0) * d'.D a b ^ 2 ≤
      8 * (d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2) + 120 * δ / μ ^ 3 := by
    intro b
    rw [hterm d' hmass' (h.m_eq ▸ hm0), hterm d hmass hm0, h.m_eq]
    have hC1 := bjl_C_le d h.root a b
    have hC1' := bjl_C_le d' h.root' a b
    have h4 : ‖d'.C a b‖ ^ 4 ≤ ‖d.C a b‖ ^ 4 + 15 * δ := by
      have h5 : ‖d'.C a b‖ ≤ ‖d.C a b‖ + δ := by
        have := (norm_le_norm_add_norm_sub' (d'.C a b) (d.C a b))
        linarith [bjl_C h a b]
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 4
      have h7 : (‖d.C a b‖ + δ) ^ 4 ≤ ‖d.C a b‖ ^ 4 + 15 * δ := by
        have hx0 := norm_nonneg (d.C a b)
        have hδ1 : δ ≤ 1 := by linarith [h.μ_le]
        set x := ‖d.C a b‖
        have e : (x + δ) ^ 4 = x ^ 4 + δ * (4 * x ^ 3 + 6 * x ^ 2 * δ + 4 * x * δ ^ 2 +
          δ ^ 3) := by ring
        rw [e, mul_comm 15 δ]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hδ)
        have h8 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hC1
        have h9 : x ^ 2 * δ ≤ 1 :=
          (mul_le_mul (pow_le_one₀ hx0 hC1) hδ1 hδ zero_le_one).trans_eq (one_mul 1)
        have h10 : x * δ ^ 2 ≤ 1 :=
          (mul_le_mul hC1 (pow_le_one₀ hδ hδ1) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have h11 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ hδ1
        linarith
      exact h6.trans h7
    set M := d.m ^ 2 * d.mass a ^ 2 * d.mass b with hM
    set M' := d.m ^ 2 * d'.mass a ^ 2 * d'.mass b with hM'
    have hM0 : 0 < M := mul_pos (mul_pos (pow_pos hm0 2) (pow_pos (hmass a) 2)) (hmass b)
    have hM'0 : 0 < M' := mul_pos (mul_pos (pow_pos hm0 2) (pow_pos (hmass' a) 2)) (hmass' b)
    have hMM : M ≤ 8 * M' := by
      have h5 : d.mass a ^ 2 * d.mass b ≤ (2 * d'.mass a) ^ 2 * (2 * d'.mass b) :=
        mul_le_mul (pow_le_pow_left₀ (hmass a).le (bjl_mass' h a).2.2 2) (bjl_mass' h b).2.2
          (hmass b).le (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg d.m)
      rw [hM, hM']
      linear_combination h6
    have hμM : μ ^ 3 ≤ M := by
      have h5 : μ ^ 2 * μ ≤ d.mass a ^ 2 * d.mass b :=
        mul_le_mul (pow_le_pow_left₀ hμ.le (h.low a) 2) (h.low b) hμ.le (sq_nonneg _)
      have h6 : (1 : ℝ) ≤ d.m ^ 2 := one_le_pow₀ hm
      have h7 := le_mul_of_one_le_left (mul_nonneg (sq_nonneg (d.mass a)) (hmass b).le) h6
      rw [hM, mul_assoc, pow_succ μ 2]
      exact h5.trans h7
    have h12 : ‖d'.C a b‖ ^ 4 / M' ≤ 8 * ((‖d.C a b‖ ^ 4 + 15 * δ) / M) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hM'0 hM0]
      have h13 := mul_le_mul h4 hMM hM0.le (by positivity)
      linear_combination h13
    refine h12.trans ?_
    have h14 : δ / M ≤ δ / μ ^ 3 := div_le_div_of_nonneg_left hδ (pow_pos hμ 3) hμM
    have e1 : 8 * ((‖d.C a b‖ ^ 4 + 15 * δ) / M) = 8 * (‖d.C a b‖ ^ 4 / M) + 120 * (δ / M) := by
      ring
    rw [e1, mul_div_assoc 120]
    linarith
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    bjl_card]
  have h15 : (l : ℝ) ^ 2 * (120 * δ / μ ^ 3) ≤ μ := by
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hμ 3)]
    have h16 : 0 ≤ δ * (l : ℝ) ^ 2 := by positivity
    have e : μ * μ ^ 3 = μ ^ 4 := by ring
    rw [e]
    linarith
  linarith

/-! ### The mixed norms -/

/-- A mixed norm passes to matrices whose entries differ by at most `δ`, with the bound
`2t + 1`. -/
theorem BorelJoinLines_mix (h : BorelJoinLines_Near d d' δ μ)
    {M M' : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ a b, ‖M' a b - M a b‖ ≤ δ) (hmix : MixLe d.mass M t) :
    MixLe d'.mass M' (2 * t + 1) := by
  intro x
  obtain ⟨hδ, h200, hs⟩ := bjl_basic h
  have hμ := h.μ_pos
  have hmass : ∀ a, 0 < d.mass a := fun a => hμ.trans_le (h.low a)
  have hmass' : ∀ a, 0 < d'.mass a := fun a =>
    (by positivity : (0 : ℝ) < μ / 2).trans_le (bjl_mass' h a).1
  have e4 : ∀ c : Site l → ℝ, (∀ a, 0 < c a) → ∀ v : Site l → ℂ,
      wNorm 4 c v = (∑ a, |c a ^ (-(1 / 4) : ℝ) * ‖v a‖| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) := by
    intro c hc v
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc a).le _) (norm_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (hc a).le _) (norm_nonneg _), ← Real.rpow_mul (hc a).le]
    norm_num
  set N := wNorm (4 / 3) d.mass x with hN
  set N' := wNorm (4 / 3) d'.mass x with hN'
  have hS0 : ∀ c : Site l → ℝ, (∀ a, 0 < c a) →
      0 ≤ ∑ a, c a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := fun c hc =>
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hN'0 : 0 ≤ N' := Real.rpow_nonneg (hS0 _ hmass') _
  have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    rw [← Real.rpow_add two_pos]
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have hNN : N ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * N' := by
    have h1 : ∑ a, d.mass a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) ≤
        (2 : ℝ) ^ (1 / 3 : ℝ) *
          ∑ a, d'.mass a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num, ← mul_assoc,
        ← Real.mul_rpow zero_le_two (hmass' a).le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hmass a).le (bjl_mass' h a).2.2 (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 := Real.rpow_le_rpow (hS0 _ hmass) h1
      (show (0 : ℝ) ≤ 1 / (4 / 3) by norm_num)
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (hS0 _ hmass'),
      ← Real.rpow_mul zero_le_two] at h2
    rw [show (1 / 3 : ℝ) * (1 / (4 / 3)) = 1 / 4 by norm_num] at h2
    exact h2
  -- the entries of `x`
  have hx : ∀ b, ‖x b‖ ≤ 2 * N' / μ := by
    intro b
    have h1 : d'.mass b ^ (1 / 3 : ℝ) * ‖x b‖ ^ (4 / 3 : ℝ) ≤
        ∑ a, d'.mass a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ) := by
      have h2 := Finset.single_le_sum
        (f := fun a => d'.mass a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ))
        (fun a _ => mul_nonneg (Real.rpow_nonneg (hmass' a).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (Finset.mem_univ b)
      simp only [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num] at h2 ⊢
      exact h2
    have h3 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hmass' b).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) h1 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    rw [Real.mul_rpow (Real.rpow_nonneg (hmass' b).le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (hmass' b).le, ← Real.rpow_mul (norm_nonneg _),
      show (1 / 3 : ℝ) * (3 / 4) = 1 / 4 by norm_num,
      show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one] at h3
    have h4 : (∑ a, d'.mass a ^ (1 - (4 / 3 : ℝ) / 2) * ‖x a‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
        N' := by
      rw [hN', wNorm, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num]
    rw [h4] at h3
    have h5 : μ / 2 ≤ d'.mass b ^ (1 / 4 : ℝ) := by
      have h6 : μ / 2 ≤ (μ / 2) ^ (1 / 4 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (μ / 2)]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith [h.μ_le])
          (by norm_num)
      exact h6.trans (Real.rpow_le_rpow (by positivity) (bjl_mass' h b).1 (by norm_num))
    have h7 : μ / 2 * ‖x b‖ ≤ N' :=
      (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans h3
    rw [le_div_iff₀ hμ]
    linarith
  -- the first part
  have h1 : wNorm 4 d'.mass (M *ᵥ x) ≤ 2 * t * N' := by
    have h2 : wNorm 4 d'.mass (M *ᵥ x) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * wNorm 4 d.mass (M *ᵥ x) := by
      rw [wNorm, wNorm,
        ← Real.mul_rpow zero_le_two (Finset.sum_nonneg fun a _ =>
          mul_nonneg (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _))]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
        mul_nonneg (Real.rpow_nonneg (hmass' a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
        (by norm_num)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
        ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      have h3 := inv_anti₀ (div_pos (hmass a) two_pos)
        (show d.mass a / 2 ≤ d'.mass a by linarith [(bjl_mass' h a).2.2])
      rwa [inv_div, div_eq_mul_inv] at h3
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (hmix x)
      (Real.rpow_nonneg (zero_le_two (α := ℝ)) (1 / 4))
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_left hNN
      (mul_nonneg (Real.rpow_nonneg (zero_le_two (α := ℝ)) (1 / 4)) ht)
    have h5 := mul_le_mul_of_nonneg_right h214 (mul_nonneg ht hN'0)
    linear_combination h4 + h5
  -- the error
  have h2 : wNorm 4 d'.mass ((M' - M) *ᵥ x) ≤ N' := by
    set ε : ℝ := (l : ℝ) ^ 2 * (δ * (2 * N' / μ)) with hε
    have hε0 : 0 ≤ ε := by positivity
    have h3 : ∀ a, ‖((M' - M) *ᵥ x) a‖ ≤ ε := by
      intro a
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ b : Site l, ‖(M' - M) a b * x b‖ ≤ δ * (2 * N' / μ) := fun b => by
        rw [norm_mul, Matrix.sub_apply]
        exact mul_le_mul (hM a b) (hx b) (norm_nonneg _) hδ
      refine (Finset.sum_le_sum fun b _ => h4 b).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bjl_card]
    have h5 : ∑ a, d'.mass a ^ (1 - (4 : ℝ) / 2) * ‖((M' - M) *ᵥ x) a‖ ^ (4 : ℝ) ≤
        N' ^ (4 : ℝ) := by
      have h6 : ∀ a : Site l, d'.mass a ^ (1 - (4 : ℝ) / 2) * ‖((M' - M) *ᵥ x) a‖ ^ (4 : ℝ) ≤
          2 / μ * ε ^ 4 := by
        intro a
        rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (h3 a) 4)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
        have h7 := inv_anti₀ (by positivity) (bjl_mass' h a).1
        rwa [inv_div] at h7
      refine (Finset.sum_le_sum fun a _ => h6 a).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bjl_card,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      set L : ℝ := (l : ℝ) ^ 2 with hL
      have hL1 : 1 ≤ L := one_le_pow₀ bjl_one_le_l
      have hkey : 32 * δ ^ 4 * L ^ 5 ≤ μ ^ 5 := by
        have h8 : 200 * δ * L ^ 2 ≤ μ ^ 4 := by
          have e : L ^ 2 = (l : ℝ) ^ 4 := by
            rw [hL]
            ring
          rw [e]
          exact h.small
        have h9 := pow_le_pow_left₀ (by positivity) h8 4
        have h10 : 32 * δ ^ 4 * L ^ 5 ≤ (200 * δ * L ^ 2) ^ 4 := by
          have e : (200 * δ * L ^ 2) ^ 4 = 200 ^ 4 * δ ^ 4 * L ^ 8 := by ring
          rw [e]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hδ 4))
            (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity) (by positivity)
        have h11 : (μ ^ 4) ^ 4 ≤ μ ^ 5 := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hμ.le h.μ_le (by norm_num)
        exact h10.trans (h9.trans h11)
      have e : L * (2 / μ * ε ^ 4) = 32 * δ ^ 4 * L ^ 5 / μ ^ 5 * N' ^ 4 := by
        rw [hε]
        field_simp
        ring
      rw [e]
      refine mul_le_of_le_one_left (pow_nonneg hN'0 4) ?_
      exact (div_le_one (pow_pos hμ 5)).2 hkey
    have h12 := Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
      mul_nonneg (Real.rpow_nonneg (hmass' a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) h5
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul hN'0, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h12
    exact h12
  have h3 : wNorm 4 d'.mass (M' *ᵥ x) ≤
      wNorm 4 d'.mass (M *ᵥ x) + wNorm 4 d'.mass ((M' - M) *ᵥ x) := by
    rw [e4 _ hmass', e4 _ hmass', e4 _ hmass']
    refine le_trans ?_ (Real.Lp_add_le Finset.univ _ _ (show (1 : ℝ) ≤ 4 by norm_num))
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
    have hc := Real.rpow_nonneg (hmass' a).le (-(1 / 4) : ℝ)
    rw [abs_of_nonneg (mul_nonneg hc (norm_nonneg _)),
      abs_of_nonneg (add_nonneg (mul_nonneg hc (norm_nonneg _)) (mul_nonneg hc (norm_nonneg _))),
      ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have e : (M' *ᵥ x) a = (M *ᵥ x) a + ((M' - M) *ᵥ x) a := by
      rw [sub_mulVec, Pi.sub_apply]
      ring
    rw [e]
    exact norm_add_le _ _
  refine h3.trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-! ### The passive diagonals and the incoming matrix -/

private theorem bjl_passiveN (h : BorelJoinLines_Near d d' δ μ) {w : ℝ} (hw : 1 ≤ w)
    (a b : Site l) : ‖passiveN d'.C w a b - passiveN d.C w a b‖ ≤ δ := by
  have e : passiveN d'.C w a b - passiveN d.C w a b = (2 * Complex.I)⁻¹ *
      ((passiveC d'.C w a b - passiveC d.C w a b) -
        (starRingEnd ℂ) (passiveC d'.C w b a - passiveC d.C w b a)) := by
    simp only [passiveN, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      map_sub, Complex.star_def]
    ring
  rw [e, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h1 := h.res w hw a b
  have h2 := h.res w hw b a
  have h3 := norm_sub_le (passiveC d'.C w a b - passiveC d.C w a b)
    ((starRingEnd ℂ) (passiveC d'.C w b a - passiveC d.C w b a))
  rw [RCLike.norm_conj] at h3
  linarith

/-- The mixed norm of `C` passes with the bound `2t + 1`. -/
theorem BorelJoinLines_mixC (h : BorelJoinLines_Near d d' δ μ) {t : ℝ} (ht : 0 ≤ t)
    (hmix : MixLe d.mass d.C t) : MixLe d'.mass d'.C (2 * t + 1) :=
  BorelJoinLines_mix h ht (bjl_C h) hmix

/-- The mixed norm of the passive matrix `N_ω` passes with the bound `2t + 1`. -/
theorem BorelJoinLines_mixN (h : BorelJoinLines_Near d d' δ μ) {w t : ℝ} (hw : 1 ≤ w)
    (ht : 0 ≤ t) (hmix : MixLe d.mass (passiveN d.C w) t) :
    MixLe d'.mass (passiveN d'.C w) (2 * t + 1) :=
  BorelJoinLines_mix h ht (bjl_passiveN h hw) hmix

/-- The passive diagonal at a width `ω ≥ 1` passes with the bound `2K + 1`. -/
theorem BorelJoinLines_diag (h : BorelJoinLines_Near d d' δ μ) {w K : ℝ} (hw : 1 ≤ w)
    (hK : 0 ≤ K) (x : Site l) (hx : (passiveN d.C w x x).re / (d.m * d.mass x) ≤ K) :
    (passiveN d'.C w x x).re / (d'.m * d'.mass x) ≤ 2 * K + 1 := by
  obtain ⟨hδ, h200, -⟩ := bjl_basic h
  have hμ := h.μ_pos
  have hm := h.one_le
  have hm0 : 0 < d.m := by linarith
  have hmass : 0 < d.mass x := hμ.trans_le (h.low x)
  have hmass' : 0 < d'.mass x :=
    (by positivity : (0 : ℝ) < μ / 2).trans_le (bjl_mass' h x).1
  have h1 : (passiveN d'.C w x x).re ≤ (passiveN d.C w x x).re + δ := by
    have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm
      (passiveN d'.C w x x - passiveN d.C w x x))
    rw [Complex.sub_re] at h2
    linarith [bjl_passiveN h hw x x]
  rw [div_le_iff₀ (mul_pos hm0 hmass)] at hx
  rw [h.m_eq, div_le_iff₀ (mul_pos hm0 hmass')]
  have h2 : K * (d.m * d.mass x) ≤ 2 * K * (d.m * d'.mass x) := by
    have h3 := mul_le_mul_of_nonneg_left (bjl_mass' h x).2.2 (mul_nonneg hK hm0.le)
    linear_combination h3
  have h4 : δ ≤ d.m * d'.mass x := by
    have h5 := (bjl_mass' h x).1
    have h6 := le_mul_of_one_le_left hmass'.le hm
    linarith
  have e : (2 * K + 1) * (d.m * d'.mass x) = 2 * K * (d.m * d'.mass x) + d.m * d'.mass x := by
    ring
  rw [e]
  linarith

end Anderson2D.Stage
