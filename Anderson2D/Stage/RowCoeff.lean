module

public import Anderson2D.Stage.StepTests
public import Anderson2D.Stage.BaseAnalytic
public import Anderson2D.Stage.BaseAnalyticQ
public import Anderson2D.Stage.BaseExpand

/-!
# The row coefficients

The coefficients of (14.6) [wa:triangular] along a base branch for `ε ≤ 1`, with the base form
of (8.4) and the absolute row sums of `R_Q` in field coordinates.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Calculus

variable {l : ℕ} [NeZero l]

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem rc_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem rc_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
/-- The noise of a constant vanishes. -/
private theorem rc_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

/-- The generator of a constant vanishes. -/
private theorem rc_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

/-- The noise is additive. -/
private theorem rc_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((rc_sZ hF).differentiableAt (by norm_num))
    ((rc_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

/-- The generator is additive. -/
private theorem rc_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (rc_sS hF) (rc_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (rc_sZ hF) (rc_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The noise of a finite sum. -/
private theorem rc_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rc_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rc_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

/-- The generator of a finite sum. -/
private theorem rc_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rc_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rc_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

end Calculus

/-! ### The noise and drift of `𝒬` along a base branch -/

section Branch

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

/-- The noise of `𝒬_xz` in the data of a state (§14.1, the conjugation of (13.12) [cl:analytic]
by `diag y`): `2C_xzN(j)_xz/(𝔪c_x) + 𝒬_xz(Im u(j)_z − Im u(j)_x)`. -/
def rowCoeff_nQ (d : RespData l) (j x z : Site l) : ℂ :=
  2 * d.C x z * d.Nxi j x z / ((d.m * d.mass x : ℝ) : ℂ) +
    d.Qd x z * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ)

/-- The drift error `R_𝒬 = 𝓛𝒬 + 𝒬 − 𝒬²` of `𝒬_xz` in the data of a state (§14.1, the
conjugation of (13.12) [cl:analytic] by `diag y`, with `𝒱 = diag v + B` and
`N(j) = N⁰(j) + N¹(j)`). -/
def rowCoeff_RQ (d : RespData l) (x z : Site l) : ℂ :=
  (2 * (d.C * d.Vc * d.C) x z * d.C x z + ∑ j, (d.Nxi j x z ^ 2 - d.N0 j x z ^ 2)) /
      ((d.m * d.mass x : ℝ) : ℂ) +
    d.Qd x z * (((d.v z).im - (d.v x).im + (∑ j, (d.u j x).im ^ 2) -
      (∑ j, (d.u j x).im * (d.u j z).im) : ℝ) : ℂ) +
    ∑ j, 2 * d.C x z * d.Nxi j x z * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) /
      ((d.m * d.mass x : ℝ) : ℂ)

omit [NeZero l] in
/-- The algebra of the product rule for `𝒬K = C²` with `K = βy_x²`: the noise and drift of `𝒬`
from those of `C`, `y_x` and `β` of (13.2) [cl:coeff]. -/
private theorem rc_alg {ι : Type*} [Fintype ι] (C A Qd K gQ vx vz : ℂ) (hK : K ≠ 0)
    (w w' N nQ : ι → ℂ) (hQK : Qd * K = C * C)
    (hn : ∀ j, nQ j * K + Qd * (K * (w j + w j)) =
      (N j + (w j + w' j) / 2 * C) * C + C * (N j + (w j + w' j) / 2 * C))
    (hg : gQ * K + Qd * (K * (-1 + vx + vx + ∑ i, w i * w i)) + ∑ j, nQ j * (K * (w j + w j)) =
      (-C + A + ((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8) * C +
          (∑ i, (w i + w' i) * N i) / 2) * C +
        C * (-C + A + ((vx + vz) / 2 - (∑ i, (w i - w' i) ^ 2) / 8) * C +
          (∑ i, (w i + w' i) * N i) / 2) +
        ∑ j, (N j + (w j + w' j) / 2 * C) * (N j + (w j + w' j) / 2 * C)) :
    (∀ j, nQ j = 2 * C * N j / K + Qd * (w' j - w j)) ∧
      gQ = -Qd + (2 * A * C + ∑ j, N j ^ 2) / K + Qd * (vz - vx + (∑ j, w j ^ 2) -
        (∑ j, w j * w' j)) + ∑ j, 2 * C * N j * (w' j - w j) / K := by
  have hn' : ∀ j, nQ j * K = 2 * C * N j + Qd * K * (w' j - w j) := fun j => by
    linear_combination hn j - (w j + w' j) * hQK
  refine ⟨fun j => by field_simp; linear_combination hn' j, ?_⟩
  have F1 : ∑ j, nQ j * (K * (w j + w j)) =
      4 * C * (∑ j, w j * N j) + 2 * (Qd * K) * ((∑ j, w j * w' j) - ∑ j, w j ^ 2) := by
    have e : ∀ j, nQ j * (K * (w j + w j)) =
        4 * C * (w j * N j) + 2 * (Qd * K) * (w j * w' j - w j ^ 2) := fun j => by
      rw [show nQ j * (K * (w j + w j)) = (nQ j * K) * (2 * w j) by ring, hn' j]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have F2 : ∑ j, (N j + (w j + w' j) / 2 * C) * (N j + (w j + w' j) / 2 * C) =
      (∑ j, N j ^ 2) + C * ((∑ j, w j * N j) + ∑ j, w' j * N j) +
        C * C / 4 * ((∑ j, w j ^ 2) + 2 * (∑ j, w j * w' j) + ∑ j, w' j ^ 2) := by
    have e : ∀ j, (N j + (w j + w' j) / 2 * C) * (N j + (w j + w' j) / 2 * C) =
        N j ^ 2 + C * (w j * N j) + C * (w' j * N j) + C * C / 4 * (w j ^ 2) +
          C * C / 4 * (2 * (w j * w' j)) + C * C / 4 * (w' j ^ 2) := fun j => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have F3 : ∑ i, (w i - w' i) ^ 2 = (∑ j, w j ^ 2) - 2 * (∑ j, w j * w' j) + ∑ j, w' j ^ 2 := by
    have e : ∀ j, (w j - w' j) ^ 2 = w j ^ 2 - 2 * (w j * w' j) + w' j ^ 2 := fun j => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have F4 : ∑ i, (w i + w' i) * N i = (∑ j, w j * N j) + ∑ j, w' j * N j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have F5 : ∑ i, w i * w i = ∑ j, w j ^ 2 := Finset.sum_congr rfl fun j _ => by ring
  have F6 : ∑ j, 2 * C * N j * (w' j - w j) / K =
      2 * C * ((∑ j, w' j * N j) - ∑ j, w j * N j) / K := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [F1, F2, F3, F4, F5] at hg
  have key : gQ * K = -(Qd * K) + (2 * A * C + ∑ j, N j ^ 2) +
      Qd * K * (vz - vx + (∑ j, w j ^ 2) - (∑ j, w j * w' j)) +
      2 * C * ((∑ j, w' j * N j) - ∑ j, w j * N j) := by
    linear_combination hg + (2 - vx - vz - ∑ j, w j * w' j) * hQK
  rw [F6]
  field_simp
  linear_combination key

/-- `𝒬_xz·𝔪c_x = C_xz²` for data with `𝔪 ≠ 0` and `y > 0`. -/
private theorem rc_QK (d : RespData l) (hm : d.m ≠ 0) (hy : ∀ w, 0 < d.y w) (x z : Site l) :
    d.Qd x z * ((d.m * d.mass x : ℝ) : ℂ) = d.C x z ^ 2 := by
  have sx : ((Real.sqrt (d.y x) : ℝ) : ℂ) ^ 2 = ((d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hy x).le]
  have sz : ((Real.sqrt (d.y z) : ℝ) : ℂ) ^ 2 = ((d.y z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hy z).le]
  have hyx : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
  have hm' : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  simp only [RespData.Qd, RespData.C, RespData.mass, RespData.h, of_apply]
  push_cast
  field_simp
  rw [sx, sz]
  ring

/-- `∑ⱼN⁰(j)_xz² = (𝒬²)_xz·𝔪c_x`: squaring `−C[Z]C` gives `𝒬²` (§13.2, the proof of
(13.12) [cl:analytic]). -/
private theorem rc_N0sq (d : RespData l) (hm : 0 < d.m) (hy : ∀ w, 0 < d.y w)
    (hc : ∀ w, 0 < d.mass w) (x z : Site l) :
    ∑ j, d.N0 j x z ^ 2 = (d.Qd * d.Qd) x z * ((d.m * d.mass x : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := rc_QK d hm.ne' hy x k
  have h2 := rc_QK d hm.ne' hy k z
  have hk : 0 < d.m * d.mass k := mul_pos hm (hc k)
  have hsq : ((Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) ^ 2 = ((d.m * d.mass k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hk.le]
  have hk0 : ((Real.sqrt (d.m * d.mass k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hk).ne'
  have hk1 : ((d.m * d.mass k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  simp only [RespData.N0, Matrix.neg_apply, loc_mdm, RespData.Zdir, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [neg_sq, mul_pow, mul_pow, ← h1, ← h2]
  push_cast at hsq ⊢
  field_simp
  rw [hsq]
  ring

/-- The noise and drift of `βy_ay_b` at a state of `BranchState'`:
`d(βy_ay_b)(j) = βy_ay_b(Im u(j)_a + Im u(j)_b)` and
`𝓛(βy_ay_b) = βy_ay_b(−1 + Im v_a + Im v_b + ∑ⱼ Im u(j)_a Im u(j)_b)` ((13.2) [cl:coeff]). -/
private theorem rc_Kcalc {E γ Y a C₀ 𝔟 : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p j =
      (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) *
        ((((baseBranch H0 E γ Y ν p).u j x).im + ((baseBranch H0 E γ Y ν p).u j z).im : ℝ) : ℂ)) ∧
    gen γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p =
      (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) *
        ((-1 + ((baseBranch H0 E γ Y ν p).v x).im + ((baseBranch H0 E γ Y ν p).v z).im +
          ∑ i, ((baseBranch H0 E γ Y ν p).u i x).im *
            ((baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) := by
  have ⟨_, hγ, hY, _, hν, hp, _⟩ := hst
  have S := loc_smooth hγ hY hν hp
  have h1 := gen_prod_rule hγ S.2.2.2 (S.2.2.1 x)
  have h1s : ContDiffAt ℝ 2 (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
      (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p := S.2.2.2.mul (S.2.2.1 x)
  have h2 := gen_prod_rule hγ h1s (S.2.2.1 z)
  have R := fun j => loc_resp hst j x z
  have Rz := fun j => loc_resp hst j z x
  refine ⟨h1s.mul (S.2.2.1 z), fun j => ?_, ?_⟩
  · rw [h2.1 j, h1.1 j, (R j).2.2.1, (R j).1, (Rz j).1]
    push_cast
    ring
  · have hb : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ)) p j = 0 :=
      fun j => (R j).2.2.1
    have hn1 : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * ((((baseBranch H0 E γ Y ν p).y x *
          ((baseBranch H0 E γ Y ν p).u j x).im : ℝ)) : ℂ) := fun j => by
      rw [h1.1 j, hb, (R j).1]
      ring
    have hyz : ∀ j, noiseCoef γ (fun p' => (((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ)) p j =
        ((((baseBranch H0 E γ Y ν p).y z * ((baseBranch H0 E γ Y ν p).u j z).im : ℝ)) : ℂ) :=
      fun j => (Rz j).1
    rw [h2.2, h1.2, (R x).2.2.2.1, (R x).2.1, (Rz x).2.1]
    simp only [hb, hn1, hyz, zero_mul, Finset.sum_const_zero, add_zero]
    have e : ∑ j, (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * ((((baseBranch H0 E γ Y ν p).y x *
        ((baseBranch H0 E γ Y ν p).u j x).im : ℝ)) : ℂ) * ((((baseBranch H0 E γ Y ν p).y z *
        ((baseBranch H0 E γ Y ν p).u j z).im : ℝ)) : ℂ) =
        (((baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p).y z : ℝ) : ℂ) * ((∑ i, ((baseBranch H0 E γ Y ν p).u i x).im *
          ((baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    push_cast
    ring

open Filter Topology in
/-- The noise and drift of `𝒬_xz` at a state of `BranchState'` (§14.1, the conjugation of
(13.12) [cl:analytic] by `diag y`): `d𝒬_xz(j) = rowCoeff_nQ` and `𝓛𝒬 = −𝒬 + 𝒬² + R_𝒬`. -/
private theorem rc_Qcalc {E γ Y a C₀ 𝔟 : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) p ∧
    (∀ j, noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) p j =
      rowCoeff_nQ (baseBranch H0 E γ Y ν p) j x z) ∧
    gen γ (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) p =
      -(baseBranch H0 E γ Y ν p).Qd x z +
        ((baseBranch H0 E γ Y ν p).Qd * (baseBranch H0 E γ Y ν p).Qd) x z +
        rowCoeff_RQ (baseBranch H0 E γ Y ν p) x z := by
  have ⟨hRS, hγ, hY, _, hν, hp, hinv, _⟩ := hst
  have S := loc_smooth hγ hY hν hp
  set d := baseBranch H0 E γ Y ν p with hd
  have hy0 := (loc_wardU hRS hγ hY hν hp).2.2
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ0 : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hc : ∀ w, 0 < d.mass w := fun w => mul_pos (div_pos hβ0 hm) (pow_pos (hy0 w) 2)
  -- `𝒬_xz` as a function of the state
  have hQfun : (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) = fun p' =>
      (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (baseBranch H0 E γ Y ν p').G x z ^ 2 *
        ((((baseBranch H0 E γ Y ν p').y z : ℝ) : ℂ) *
          (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)⁻¹) := by
    funext p'
    simp only [RespData.Qd, of_apply]
    push_cast
    ring
  have hyx0 : (((baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (hy0 x).ne'
  have hQs : ContDiffAt ℝ 2 (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) p := by
    rw [hQfun]
    exact (S.2.2.2.mul ((S.2.1 x z).pow 2)).mul ((S.2.2.1 z).mul ((S.2.2.1 x).inv hyx0))
  have hK := rc_Kcalc hst x x
  -- `𝒬_xz·βy_x² = C_xz²` near `p`
  have hU : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hid : ∀ p' ∈ U, (baseBranch H0 E γ Y ν p').Qd x z *
      ((((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) =
      (baseBranch H0 E γ Y ν p').C x z * (baseBranch H0 E γ Y ν p').C x z := fun p' hp' => by
    have hy := (loc_wardU hRS hγ hY hν hp').2.2
    have hm' : (baseBranch H0 E γ Y ν p').m ≠ 0 := by
      change 1 / (γ * Y) ≠ 0
      positivity
    have h := rc_QK (baseBranch H0 E γ Y ν p') hm' hy x z
    have hK' : (((baseBranch H0 E γ Y ν p').m * (baseBranch H0 E γ Y ν p').mass x : ℝ) : ℂ) =
        (((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) *
          (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) := by
      have hm'' : (((baseBranch H0 E γ Y ν p').m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm'
      simp only [RespData.mass, RespData.h]
      push_cast
      field_simp
    rw [hK'] at h
    rw [h]
    ring
  have hev : (fun p' => (baseBranch H0 E γ Y ν p').Qd x z *
      ((((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ))) =ᶠ[𝓝 p]
      fun p' => (baseBranch H0 E γ Y ν p').C x z * (baseBranch H0 E γ Y ν p').C x z :=
    hU.mono hid
  have PR := gen_prod_rule hγ hQs hK.1
  have PC := gen_prod_rule hγ (S.1 x z) (S.1 x z)
  have hK0 : ((d.β : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) ≠ 0 := by
    have := hy0 x
    simp only [ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
    exact ⟨⟨hβ0.ne', (hy0 x).ne'⟩, (hy0 x).ne'⟩
  have hKm : ((d.m * d.mass x : ℝ) : ℂ) =
      ((d.β : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) := by
    have hm'' : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    simp only [RespData.mass, RespData.h]
    push_cast
    field_simp
  have hnC := fun j => (loc_resp hst j x z).2.2.2.2.1
  have hgC := (loc_resp hst x x z).2.2.2.2.2
  have K := rc_alg (d.C x z) ((d.C * d.Vc * d.C) x z) (d.Qd x z)
    (((d.β : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ))
    (gen γ (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) p) (((d.v x).im : ℝ) : ℂ)
    (((d.v z).im : ℝ) : ℂ) hK0 (fun i => (((d.u i x).im : ℝ) : ℂ))
    (fun i => (((d.u i z).im : ℝ) : ℂ)) (fun i => d.Nxi i x z)
    (fun j => noiseCoef γ (fun p' => (baseBranch H0 E γ Y ν p').Qd x z) p j) (hid p hp)
    (fun j => by
      have h := PR.1 j
      rw [loc_nz_congr γ hev j, PC.1 j, hK.2.1 j, hnC j] at h
      push_cast at h
      linear_combination -h)
    (by
      have h := PR.2
      rw [loc_gen_congr γ hev, PC.2, hK.2.2, hgC] at h
      simp only [hK.2.1, hnC] at h
      push_cast at h
      linear_combination -h)
  refine ⟨hQs, fun j => ?_, ?_⟩
  · rw [K.1 j, rowCoeff_nQ, hKm]
    push_cast
    ring
  · rw [K.2, rowCoeff_RQ, ← hKm]
    have hN := rc_N0sq d hm hy0 hc x z
    have hK1 : ((d.m * d.mass x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos hm (hc x)).ne'
    have e1 : ∑ j, (d.Nxi j x z ^ 2 - d.N0 j x z ^ 2) = (∑ j, d.Nxi j x z ^ 2) -
        (d.Qd * d.Qd) x z * ((d.m * d.mass x : ℝ) : ℂ) := by
      rw [Finset.sum_sub_distrib, hN]
    rw [e1]
    have hm1 : ((d.m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hc1 : ((d.mass x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc x).ne'
    push_cast
    field_simp
    ring

end Branch

/-! ### Row bounds at a state -/

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- `|∑_b a_bδ_b|² ≤ (∑_b|a_b|)·∑_b|a_b||δ_b|²`. -/
private theorem rc_wcs {ι : Type*} [Fintype ι] (a δ : ι → ℂ) :
    ‖∑ b, a b * δ b‖ ^ 2 ≤ (∑ b, ‖a b‖) * ∑ b, ‖a b‖ * ‖δ b‖ ^ 2 := by
  have h1 : ‖∑ b, a b * δ b‖ ≤ ∑ b, Real.sqrt ‖a b‖ * (Real.sqrt ‖a b‖ * ‖δ b‖) :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => by
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖a b‖)
    (fun b => Real.sqrt ‖a b‖ * ‖δ b‖)
  simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

omit [NeZero l] in
/-- Cauchy–Schwarz over pairs: `(∑_a∑_b f g)² ≤ (∑_a∑_b f²)(∑_a∑_b g²)`. -/
private theorem rc_cs_dbl {α β : Type*} [Fintype α] [Fintype β] (f g : α → β → ℝ) :
    (∑ a, ∑ b, f a b * g a b) ^ 2 ≤ (∑ a, ∑ b, f a b ^ 2) * ∑ a, ∑ b, g a b ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : α × β => f q.1 q.2)
    (fun q : α × β => g q.1 q.2)
  simp only [← Fintype.sum_prod_type'] at h ⊢
  exact h

omit [NeZero l] in
/-- From `S² ≤ A·B` with `A, B ≥ 0`: `S ≤ √A·√B`. -/
private theorem rc_le_sqrt {S A B : ℝ} (hA : 0 ≤ A) (h : S ^ 2 ≤ A * B) :
    S ≤ Real.sqrt A * Real.sqrt B := by
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self S).trans (Real.abs_le_sqrt h)

/-- `|𝒬_xz| = |C_xz|²/(𝔪c_x)` for data with `𝔪 > 0`, `c > 0`, `y > 0`. -/
private theorem rc_Qnorm (d : RespData l) (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hy : ∀ w, 0 < d.y w) (x z : Site l) :
    ‖d.Qd x z‖ = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have h := congrArg norm (rc_QK d hm.ne' hy x z)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hm (hc x)).le, norm_pow] at h
  rw [eq_div_iff (mul_pos hm (hc x)).ne', h]

/-- The rows of `|𝒬|` sum to `1` (Ward, (5.11)). -/
private theorem rc_Qrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hy : ∀ w, 0 < d.y w) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (x : Site l) :
    ∑ z, ‖d.Qd x z‖ = 1 := by
  simp only [rc_Qnorm d hm hc hy, ← Finset.sum_div, hrow x]
  exact div_self (mul_pos hm (hc x)).ne'

/-- `N(j) = N⁰(j) + C[u(j)]C` when `I − 𝒬` is invertible. -/
private theorem rc_Nsplit (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j x z : Site l) :
    d.Nxi j x z = d.N0 j x z + (d.C * diagonal (d.u j) * d.C) x z := by
  simp only [RespData.Nxi, RespData.N0, Matrix.neg_apply, loc_mdm]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [loc_u_eq d hdet]
  ring

/-- Rows of a sandwich: `∑_b|(C[η]C)_ab|² ≤ ∑_k|C_ak|²|η_k|²`. -/
private theorem rc_row_sand (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (η : Site l → ℂ) (a : Site l) :
    ∑ b, ‖(d.C * diagonal η * d.C) a b‖ ^ 2 ≤ ∑ k, ‖d.C a k‖ ^ 2 * ‖η k‖ ^ 2 := by
  have h := hop (fun k => d.C a k * η k)
  rw [one_pow, one_mul] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [loc_mdm]
    simp only [mulVec, dotProduct]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k b]; ring
  · exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_pow]

/-- The rows of the noise of `C`: `∑_z∑ⱼ|N⁰(j)_xz|² = 𝔪c_x`, `∑_z∑ⱼ|N¹(j)_xz|² ≤ s𝔪c_x` and
`∑_z∑ⱼ|N(j)_xz|² ≤ 2(1 + s)𝔪c_x` for `∑ⱼ|u(j)_x|² ≤ s`. -/
private theorem rc_Nrows (d : RespData l) {s : ℝ} (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (x : Site l) :
    ∑ z, ∑ j, ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x ∧
      ∑ z, ∑ j, ‖(d.C * diagonal (d.u j) * d.C) x z‖ ^ 2 ≤ s * (d.m * d.mass x) ∧
      ∑ z, ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ 2 * (1 + s) * (d.m * d.mass x) := by
  have h0 : ∑ z, ∑ j, ‖d.N0 j x z‖ ^ 2 = d.m * d.mass x := by
    rw [Finset.sum_comm, ← hrow x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [loc_N0norm d hm hc, ← Finset.sum_div, ← Finset.mul_sum]
    have e : ∑ z, ‖d.C j z‖ ^ 2 = d.m * d.mass j := hrow j
    rw [e]
    have := (hc j).ne'
    have := hm.ne'
    field_simp
  have h1 : ∑ z, ∑ j, ‖(d.C * diagonal (d.u j) * d.C) x z‖ ^ 2 ≤ s * (d.m * d.mass x) := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ z, ‖(d.C * diagonal (d.u j) * d.C) x z‖ ^ 2 ≤
          ∑ j, ∑ k, ‖d.C x k‖ ^ 2 * ‖d.u j k‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => rc_row_sand d hsym hop (d.u j) x
      _ = ∑ k, ‖d.C x k‖ ^ 2 * ∑ j, ‖d.u j k‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ ≤ ∑ k, ‖d.C x k‖ ^ 2 * s := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hu k) (sq_nonneg _)
      _ = s * (d.m * d.mass x) := by rw [← Finset.sum_mul, hrow x, mul_comm]
  refine ⟨h0, h1, ?_⟩
  calc ∑ z, ∑ j, ‖d.Nxi j x z‖ ^ 2 ≤ ∑ z, ∑ j, (2 * ‖d.N0 j x z‖ ^ 2 +
        2 * ‖(d.C * diagonal (d.u j) * d.C) x z‖ ^ 2) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun j _ => by
          rw [rc_Nsplit d hdet]
          exact loc_sq_add _ _
    _ = 2 * (∑ z, ∑ j, ‖d.N0 j x z‖ ^ 2) +
        2 * ∑ z, ∑ j, ‖(d.C * diagonal (d.u j) * d.C) x z‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (1 + s) * (d.m * d.mass x) := by rw [h0]; linarith

omit [NeZero l] in
/-- `∑ⱼ(Im u(j)_z − Im u(j)_x)² ≤ 4s` for `∑ⱼ|u(j)_·|² ≤ s`. -/
private theorem rc_du {ι : Type*} [Fintype ι] (u : ι → Site l → ℂ) {s : ℝ}
    (hu : ∀ x, ∑ i, ‖u i x‖ ^ 2 ≤ s) (x z : Site l) :
    ∑ j, ((u j z).im - (u j x).im) ^ 2 ≤ 4 * s := by
  have h : ∀ j, ((u j z).im - (u j x).im) ^ 2 ≤ 2 * ‖u j z‖ ^ 2 + 2 * ‖u j x‖ ^ 2 := fun j => by
    have a1 : |(u j z).im| ≤ ‖u j z‖ := Complex.abs_im_le_norm _
    have a2 : |(u j x).im| ≤ ‖u j x‖ := Complex.abs_im_le_norm _
    have b1 : (u j z).im ^ 2 ≤ ‖u j z‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b2 : (u j x).im ^ 2 ≤ ‖u j x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
    nlinarith [sq_nonneg ((u j z).im + (u j x).im)]
  calc ∑ j, ((u j z).im - (u j x).im) ^ 2 ≤ ∑ j, (2 * ‖u j z‖ ^ 2 + 2 * ‖u j x‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => h j
    _ = 2 * (∑ j, ‖u j z‖ ^ 2) + 2 * ∑ j, ‖u j x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * s := by linarith [hu z, hu x]

omit [NeZero l] in
/-- From `S² ≤ X·K²` with `X, K ≥ 0`: `S ≤ √X·K`. -/
private theorem rc_le_sqrtK {S X K : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K) (h : S ^ 2 ≤ X * K ^ 2) :
    S ≤ Real.sqrt X * K := by
  have := rc_le_sqrt hX h
  rwa [Real.sqrt_sq hK] at this

/-- The noise of `𝒬` against a bounded vector (§14.1, the row standard deviation of
(14.6) [wa:triangular] from (13.8) [cl:mixed]): for `|w| ≤ W`,
`∑ⱼ|(d𝒬(j)w)_x|² ≤ (16C₀²ε^{2/3} + 8s)W²`. -/
private theorem rc_noise_act (d : RespData l) {C₀ s W : ℝ} (hm : 0 < d.m)
    (hc : ∀ w, 0 < d.mass w) (hy : ∀ w, 0 < d.y w)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s)
    (hM : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (x : Site l) (w : Site l → ℂ) (hW : ∀ z, ‖w z‖ ≤ W) :
    ∑ j, ‖∑ z, rowCoeff_nQ d j x z * w z‖ ^ 2 ≤
      (16 * C₀ ^ 2 * (d.J 0 / d.m) ^ (2 / 3 : ℝ) + 8 * s) * W ^ 2 := by
  set ε := d.J 0 / d.m with hεd
  set K := d.m * d.mass x with hKd
  have hK : 0 < K := mul_pos hm (hc x)
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW x)
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu x)
  set T1 : Site l → ℂ := fun j => ∑ z, d.Nxi j x z * (d.C x z * w z) with hT1
  set T2 : Site l → ℂ := fun j => ∑ z, d.Qd x z * ((((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * w z)
    with hT2
  have e : ∀ j, ∑ z, rowCoeff_nQ d j x z * w z = ((2 / K : ℝ) : ℂ) * T1 j + T2 j := fun j => by
    simp only [rowCoeff_nQ, hT1, hT2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, hKd]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      push_cast
      field_simp
    · exact Finset.sum_congr rfl fun z _ => by ring
  have h1 : ∑ j, ‖T1 j‖ ^ 2 ≤ 2 * C₀ ^ 2 * K * ε ^ (2 / 3 : ℝ) * (K * W ^ 2) := by
    have := loc_int d hm hc hS hM hJ hε x (fun z => d.C x z * w z)
    refine this.trans ?_
    have hq : ∑ z, ‖d.C x z * w z‖ ^ 2 ≤ K * W ^ 2 := by
      calc ∑ z, ‖d.C x z * w z‖ ^ 2 ≤ ∑ z, ‖d.C x z‖ ^ 2 * W ^ 2 :=
            Finset.sum_le_sum fun z _ => by
              rw [norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW z) 2)
                (sq_nonneg _)
        _ = K * W ^ 2 := by rw [← Finset.sum_mul, hrow x]
    have hc0 : 0 ≤ 2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) := by
      have := hc x
      have := Real.rpow_nonneg hε (2 / 3 : ℝ)
      positivity
    calc 2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) * ∑ z, ‖d.C x z * w z‖ ^ 2 ≤
          2 * C₀ ^ 2 * d.m * d.mass x * ε ^ (2 / 3 : ℝ) * (K * W ^ 2) :=
          mul_le_mul_of_nonneg_left hq hc0
      _ = _ := by rw [hKd]; ring
  have h2 : ∑ j, ‖T2 j‖ ^ 2 ≤ 4 * s * W ^ 2 := by
    have hr := rc_Qrow d hm hc hy hrow x
    calc ∑ j, ‖T2 j‖ ^ 2 ≤ ∑ j, ∑ z, ‖d.Qd x z‖ *
          ‖(((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * w z‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            have := rc_wcs (fun z => d.Qd x z)
              (fun z => (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * w z)
            rw [hr, one_mul] at this
            exact this
      _ ≤ ∑ j, ∑ z, ‖d.Qd x z‖ * (((d.u j z).im - (d.u j x).im) ^ 2 * W ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hW z) 2)
              (sq_nonneg _)
      _ = ∑ z, ‖d.Qd x z‖ * W ^ 2 * ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ z, ‖d.Qd x z‖ * W ^ 2 * (4 * s) := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (rc_du d.u hu x z) (by positivity)
      _ = 4 * s * W ^ 2 := by rw [← Finset.sum_mul, ← Finset.sum_mul, hr]; ring
  have hK2 : ‖((2 / K : ℝ) : ℂ)‖ ^ 2 = 4 / K ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
    norm_num
  calc ∑ j, ‖∑ z, rowCoeff_nQ d j x z * w z‖ ^ 2 ≤
        ∑ j, (2 * (4 / K ^ 2 * ‖T1 j‖ ^ 2) + 2 * ‖T2 j‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => by
          rw [e j]
          refine (loc_sq_add _ _).trans (le_of_eq ?_)
          rw [norm_mul, mul_pow, hK2]
    _ = 8 / K ^ 2 * (∑ j, ‖T1 j‖ ^ 2) + 2 * ∑ j, ‖T2 j‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 8 / K ^ 2 * (2 * C₀ ^ 2 * K * ε ^ (2 / 3 : ℝ) * (K * W ^ 2)) + 2 * (4 * s * W ^ 2) := by
        have : 0 ≤ 8 / K ^ 2 := by positivity
        nlinarith
    _ = (16 * C₀ ^ 2 * ε ^ (2 / 3 : ℝ) + 8 * s) * W ^ 2 := by
        field_simp
        ring

/-- The contraction of the noise of `𝒬` with a noise vector (§14.1, the double insertions of
(14.6) [wa:triangular]): for `∑ⱼ|F(j)_z|² ≤ σ`, `|∑ⱼ(d𝒬(j)F(j))_x|² ≤ (16 + 24s)σ`. -/
private theorem rc_cross (d : RespData l) {s σ : ℝ} (hm : 0 < d.m)
    (hc : ∀ w, 0 < d.mass w) (hy : ∀ w, 0 < d.y w) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hdet : IsUnit (1 - d.Qd).det) (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (x : Site l)
    (F : Site l → Site l → ℂ) (hσ : 0 ≤ σ) (hF : ∀ z, ∑ j, ‖F j z‖ ^ 2 ≤ σ) :
    ‖∑ j, ∑ z, rowCoeff_nQ d j x z * F j z‖ ^ 2 ≤ (16 + 24 * s) * σ := by
  set K := d.m * d.mass x with hKd
  have hK : 0 < K := mul_pos hm (hc x)
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu x)
  obtain ⟨-, -, hNx⟩ := rc_Nrows d hm hc hsym hop hrow hdet hu x
  have hr := rc_Qrow d hm hc hy hrow x
  set P1 : ℂ := ∑ z, ∑ j, d.C x z * d.Nxi j x z * F j z with hP1
  set P2 : ℂ := ∑ z, ∑ j, d.Qd x z * ((((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * F j z)
    with hP2
  have e : ∑ j, ∑ z, rowCoeff_nQ d j x z * F j z = ((2 / K : ℝ) : ℂ) * P1 + P2 := by
    rw [Finset.sum_comm, hP1, hP2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rowCoeff_nQ, hKd]
    push_cast
    field_simp
  have h1 : ‖P1‖ ^ 2 ≤ 2 * (1 + s) * σ * K ^ 2 := by
    have hn : ‖P1‖ ≤ ∑ z, ∑ j, (‖d.C x z‖ * ‖F j z‖) * ‖d.Nxi j x z‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_mul]; ring)))
    have hcs := rc_cs_dbl (fun z j => ‖d.C x z‖ * ‖F j z‖) (fun z j => ‖d.Nxi j x z‖)
    have hA : ∑ z, ∑ j, (‖d.C x z‖ * ‖F j z‖) ^ 2 ≤ K * σ := by
      calc ∑ z, ∑ j, (‖d.C x z‖ * ‖F j z‖) ^ 2 = ∑ z, ‖d.C x z‖ ^ 2 * ∑ j, ‖F j z‖ ^ 2 :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ z, ‖d.C x z‖ ^ 2 * σ := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hF z) (sq_nonneg _)
        _ = K * σ := by rw [← Finset.sum_mul, hrow x]
    have h0 : 0 ≤ ∑ z, ∑ j, (‖d.C x z‖ * ‖F j z‖) * ‖d.Nxi j x z‖ :=
      Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => by positivity
    calc ‖P1‖ ^ 2 ≤ (∑ z, ∑ j, (‖d.C x z‖ * ‖F j z‖) * ‖d.Nxi j x z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ (K * σ) * (2 * (1 + s) * K) := hcs.trans (mul_le_mul hA hNx
          (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          (by positivity))
      _ = 2 * (1 + s) * σ * K ^ 2 := by ring
  have h2 : ‖P2‖ ^ 2 ≤ 4 * s * σ := by
    have hn : ‖P2‖ ≤ ∑ z, ∑ j, (Real.sqrt ‖d.Qd x z‖ * |(d.u j z).im - (d.u j x).im|) *
        (Real.sqrt ‖d.Qd x z‖ * ‖F j z‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans
        (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := Real.mul_self_sqrt (norm_nonneg (d.Qd x z))
      linear_combination (-(|(d.u j z).im - (d.u j x).im| * ‖F j z‖)) * this
    have hcs := rc_cs_dbl (fun z j => Real.sqrt ‖d.Qd x z‖ * |(d.u j z).im - (d.u j x).im|)
      (fun z j => Real.sqrt ‖d.Qd x z‖ * ‖F j z‖)
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _), sq_abs] at hcs
    have hA : ∑ z, ∑ j, ‖d.Qd x z‖ * ((d.u j z).im - (d.u j x).im) ^ 2 ≤ 4 * s := by
      calc ∑ z, ∑ j, ‖d.Qd x z‖ * ((d.u j z).im - (d.u j x).im) ^ 2 =
            ∑ z, ‖d.Qd x z‖ * ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ z, ‖d.Qd x z‖ * (4 * s) := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (rc_du d.u hu x z) (norm_nonneg _)
        _ = 4 * s := by rw [← Finset.sum_mul, hr, one_mul]
    have hB : ∑ z, ∑ j, ‖d.Qd x z‖ * ‖F j z‖ ^ 2 ≤ σ := by
      calc ∑ z, ∑ j, ‖d.Qd x z‖ * ‖F j z‖ ^ 2 = ∑ z, ‖d.Qd x z‖ * ∑ j, ‖F j z‖ ^ 2 :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ z, ‖d.Qd x z‖ * σ := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hF z) (norm_nonneg _)
        _ = σ := by rw [← Finset.sum_mul, hr, one_mul]
    have h0 : 0 ≤ ∑ z, ∑ j, (Real.sqrt ‖d.Qd x z‖ * |(d.u j z).im - (d.u j x).im|) *
        (Real.sqrt ‖d.Qd x z‖ * ‖F j z‖) :=
      Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => by positivity
    calc ‖P2‖ ^ 2 ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := hcs
      _ ≤ 4 * s * σ := mul_le_mul hA hB
          (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => by positivity)
          (by positivity)
  have hK2 : ‖((2 / K : ℝ) : ℂ)‖ ^ 2 = 4 / K ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow]
    norm_num
  rw [e]
  refine (loc_sq_add _ _).trans ?_
  rw [norm_mul, mul_pow, hK2]
  have h3 : 4 / K ^ 2 * ‖P1‖ ^ 2 ≤ 8 * (1 + s) * σ := by
    calc 4 / K ^ 2 * ‖P1‖ ^ 2 ≤ 4 / K ^ 2 * (2 * (1 + s) * σ * K ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * (1 + s) * σ := by field_simp; ring
  nlinarith

/-- The absolute row sums of `R_𝒬` (§14.1, the drift of `𝒬` up to absolute row sums, from
(13.12) [cl:analytic]): for `‖C𝒱C‖` rows at most `t√(𝔪c)` and `|v| ≤ V`,
`∑_z|R_𝒬,xz| ≤ 2t + 2V + 3s + 2√s + 2√(8s(1 + s))`. -/
private theorem rc_Rrow (d : RespData l) {s t Vs : ℝ} (hm : 0 < d.m)
    (hc : ∀ w, 0 < d.mass w) (hy : ∀ w, 0 < d.y w) (hsym : ∀ x z, d.C z x = d.C x z)
    (hop : OpNormLe d.C 1) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (hdet : IsUnit (1 - d.Qd).det) (hu : ∀ x, ∑ i, ‖d.u i x‖ ^ 2 ≤ s) (ht : 0 ≤ t)
    (hA : ∀ x, ∑ z, ‖(d.C * d.Vc * d.C) x z‖ ^ 2 ≤ t ^ 2 * (d.m * d.mass x))
    (hv : ∀ x, ‖d.v x‖ ≤ Vs) (x : Site l) :
    ∑ z, ‖rowCoeff_RQ d x z‖ ≤
      2 * t + 2 * Vs + 3 * s + 2 * Real.sqrt s + 2 * Real.sqrt (8 * s * (1 + s)) := by
  set K := d.m * d.mass x with hKd
  have hK : 0 < K := mul_pos hm (hc x)
  have hs : 0 ≤ s := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hu x)
  obtain ⟨hN0, hN1, hNx⟩ := rc_Nrows d hm hc hsym hop hrow hdet hu x
  have hr := rc_Qrow d hm hc hy hrow x
  have hKn : ‖((K : ℝ) : ℂ)‖ = K := by rw [Complex.norm_real, Real.norm_of_nonneg hK.le]
  set A := d.C * d.Vc * d.C with hAd
  set N1 : Site l → Matrix (Site l) (Site l) ℂ := fun j => d.C * diagonal (d.u j) * d.C with hN1d
  -- the four pieces
  set Ta : Site l → ℝ := fun z => 2 * (‖A x z‖ * ‖d.C x z‖) / K with hTa
  set Tb : Site l → ℝ := fun z => (2 * (∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖) +
    ∑ j, ‖N1 j x z‖ ^ 2) / K with hTb
  set Tc : Site l → ℝ := fun z => ‖d.Qd x z‖ * (2 * Vs + 2 * s) with hTc
  set Td : Site l → ℝ := fun z => 2 * (∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) *
    ‖d.Nxi j x z‖) / K with hTd
  have hpt : ∀ z, ‖rowCoeff_RQ d x z‖ ≤ Ta z + Tb z + Tc z + Td z := fun z => by
    rw [rowCoeff_RQ, add_div]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_div, hKn, norm_mul, norm_mul, Complex.norm_ofNat, hTa]
      exact le_of_eq (by ring)
    · rw [norm_div, hKn, hTb]
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hK.le
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [rc_Nsplit d hdet]
      have e : (d.N0 j x z + N1 j x z) ^ 2 - d.N0 j x z ^ 2 =
          2 * d.N0 j x z * N1 j x z + N1 j x z ^ 2 := by ring
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      ring
    · rw [norm_mul, hTc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      have a1 : |(d.v z).im - (d.v x).im| ≤ 2 * Vs := by
        have b1 := (Complex.abs_im_le_norm (d.v z)).trans (hv z)
        have b2 := (Complex.abs_im_le_norm (d.v x)).trans (hv x)
        have := abs_sub (d.v z).im (d.v x).im
        linarith
      have a2 : |∑ j, (d.u j x).im ^ 2| ≤ s := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        refine (Finset.sum_le_sum fun j _ => ?_).trans (hu x)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
      have a3 : |∑ j, (d.u j x).im * (d.u j z).im| ≤ s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ j, |(d.u j x).im * (d.u j z).im| ≤ (‖d.u j x‖ ^ 2 + ‖d.u j z‖ ^ 2) / 2 :=
          fun j => by
            rw [abs_mul]
            have c1 := Complex.abs_im_le_norm (d.u j x)
            have c2 := Complex.abs_im_le_norm (d.u j z)
            nlinarith [abs_nonneg (d.u j x).im, abs_nonneg (d.u j z).im,
              sq_nonneg (‖d.u j x‖ - ‖d.u j z‖)]
        refine (Finset.sum_le_sum fun j _ => this j).trans ?_
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith [hu x, hu z]
      have := abs_add_three ((d.v z).im - (d.v x).im) (∑ j, (d.u j x).im ^ 2)
        (-∑ j, (d.u j x).im * (d.u j z).im)
      rw [abs_neg] at this
      calc |(d.v z).im - (d.v x).im + (∑ j, (d.u j x).im ^ 2) -
              (∑ j, (d.u j x).im * (d.u j z).im)|
            = |(d.v z).im - (d.v x).im + (∑ j, (d.u j x).im ^ 2) +
              -∑ j, (d.u j x).im * (d.u j z).im| := by rw [sub_eq_add_neg]
        _ ≤ 2 * Vs + 2 * s := by linarith
    · simp only [hTd]
      rw [Finset.mul_sum, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
      rw [norm_div, hKn, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs]
      ring
  -- the row sums of the pieces
  have sa : ∑ z, Ta z ≤ 2 * t := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖A x z‖)
      (fun z => ‖d.C x z‖)
    have h1 : (∑ z, ‖A x z‖ * ‖d.C x z‖) ^ 2 ≤ t ^ 2 * K ^ 2 := by
      refine hcs.trans ?_
      rw [hrow x, ← hKd]
      nlinarith [hA x]
    have h2 := rc_le_sqrtK (sq_nonneg t) hK.le h1
    rw [Real.sqrt_sq ht] at h2
    simp only [hTa, ← Finset.sum_div, ← Finset.mul_sum]
    rw [div_le_iff₀ hK]
    linarith
  have sb : ∑ z, Tb z ≤ 2 * Real.sqrt s + s := by
    have hcs := rc_cs_dbl (fun z j => ‖d.N0 j x z‖) (fun z j => ‖N1 j x z‖)
    have h1 : (∑ z, ∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖) ^ 2 ≤ s * K ^ 2 := by
      refine hcs.trans ?_
      rw [hN0]
      nlinarith [hN1]
    have h2 := rc_le_sqrtK hs hK.le h1
    simp only [hTb, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [div_le_iff₀ hK]
    nlinarith [hN1]
  have sc : ∑ z, Tc z ≤ 2 * Vs + 2 * s := by
    simp only [hTc, ← Finset.sum_mul, hr, one_mul, le_refl]
  have sd : ∑ z, Td z ≤ 2 * Real.sqrt (8 * s * (1 + s)) := by
    have hcs := rc_cs_dbl (fun z j => ‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|)
      (fun z j => ‖d.Nxi j x z‖)
    have hA' : ∑ z, ∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) ^ 2 ≤ 4 * s * K := by
      calc ∑ z, ∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) ^ 2 =
            ∑ z, ‖d.C x z‖ ^ 2 * ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, sq_abs]
        _ ≤ ∑ z, ‖d.C x z‖ ^ 2 * (4 * s) := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (rc_du d.u hu x z) (sq_nonneg _)
        _ = 4 * s * K := by rw [← Finset.sum_mul, hrow x]; ring
    have h1 : (∑ z, ∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) * ‖d.Nxi j x z‖) ^ 2 ≤
        8 * s * (1 + s) * K ^ 2 := by
      refine hcs.trans ?_
      calc _ ≤ (4 * s * K) * (2 * (1 + s) * K) := mul_le_mul hA' hNx
            (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
            (by positivity)
        _ = 8 * s * (1 + s) * K ^ 2 := by ring
    have h2 := rc_le_sqrtK (by positivity) hK.le h1
    simp only [hTd, ← Finset.sum_div, ← Finset.mul_sum]
    rw [div_le_iff₀ hK]
    linarith
  calc ∑ z, ‖rowCoeff_RQ d x z‖ ≤ ∑ z, (Ta z + Tb z + Tc z + Td z) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = (∑ z, Ta z) + (∑ z, Tb z) + (∑ z, Tc z) + ∑ z, Td z := by
        simp only [Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-! ### The inverse on fields in supremum norm -/

omit [NeZero l] in
/-- Minkowski in `L²(c)`: `∑c|f + g|² ≤ (F + G)²` for `∑c|f|² ≤ F²`, `∑c|g|² ≤ G²`. -/
private theorem rc_mink {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ a, 0 ≤ c a)
    (f g : ι → ℂ) {F G : ℝ} (hF0 : 0 ≤ F) (hG0 : 0 ≤ G) (hF : ∑ a, c a * ‖f a‖ ^ 2 ≤ F ^ 2)
    (hG : ∑ a, c a * ‖g a‖ ^ 2 ≤ G ^ 2) : ∑ a, c a * ‖f a + g a‖ ^ 2 ≤ (F + G) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => Real.sqrt (c a) * ‖f a‖)
    (fun a => Real.sqrt (c a) * ‖g a‖)
  simp only [mul_pow, Real.sq_sqrt (hc _)] at hcs
  have e : ∀ a, Real.sqrt (c a) * ‖f a‖ * (Real.sqrt (c a) * ‖g a‖) = c a * (‖f a‖ * ‖g a‖) :=
    fun a => by
      have := Real.mul_self_sqrt (hc a)
      linear_combination (‖f a‖ * ‖g a‖) * this
  simp only [e] at hcs
  have hX : ∑ a, c a * (‖f a‖ * ‖g a‖) ≤ F * G := by
    have h1 : (∑ a, c a * (‖f a‖ * ‖g a‖)) ^ 2 ≤ (F * G) ^ 2 := by
      refine hcs.trans ?_
      rw [mul_pow]
      exact mul_le_mul hF hG (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
        (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hF0 hG0)).2
  calc ∑ a, c a * ‖f a + g a‖ ^ 2 ≤ ∑ a, (c a * ‖f a‖ ^ 2 + 2 * (c a * (‖f a‖ * ‖g a‖)) +
        c a * ‖g a‖ ^ 2) := Finset.sum_le_sum fun a _ => by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f a) (g a)) 2
          have h2 := hc a
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    _ = (∑ a, c a * ‖f a‖ ^ 2) + 2 * (∑ a, c a * (‖f a‖ * ‖g a‖)) + ∑ a, c a * ‖g a‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (F + G) ^ 2 := by nlinarith

/-- `‖𝒬‖_{L²(c)} ≤ 1/4` gives `‖𝒮‖_{L²(c)} ≤ 4/3` when `I − 𝒬` is invertible. -/
private theorem rc_invS (d : RespData l) (hc : ∀ a, 0 ≤ d.mass a) (hdet : IsUnit (1 - d.Qd).det)
    (hQ : L2cLe d.mass d.Qd (1 / 4)) : L2cLe d.mass d.S (4 / 3) := by
  intro f
  have hS1 : d.S = 1 + d.Qd * d.S := by
    have e : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
    rw [sub_mul, one_mul] at e
    rw [← e]
    abel
  have hgf : d.S *ᵥ f = f + d.Qd *ᵥ (d.S *ᵥ f) := by
    conv_lhs => rw [hS1]
    rw [add_mulVec, one_mulVec, mulVec_mulVec]
  set g := d.S *ᵥ f with hg
  set F := Real.sqrt (∑ a, d.mass a * ‖f a‖ ^ 2) with hF
  set G := Real.sqrt (∑ a, d.mass a * ‖g a‖ ^ 2) with hG
  have hF2 : F ^ 2 = ∑ a, d.mass a * ‖f a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
  have hG2 : G ^ 2 = ∑ a, d.mass a * ‖g a‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (hc a) (sq_nonneg _))
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hQg : ∑ a, d.mass a * ‖(d.Qd *ᵥ g) a‖ ^ 2 ≤ (G / 4) ^ 2 := by
    refine (hQ g).trans (le_of_eq ?_)
    rw [← hG2]
    ring
  have hm := rc_mink d.mass hc f (d.Qd *ᵥ g) hF0 (by positivity) hF2.ge hQg
  have e : ∑ a, d.mass a * ‖f a + (d.Qd *ᵥ g) a‖ ^ 2 = G ^ 2 := by
    rw [hG2]
    conv_rhs => rw [hgf]
    rfl
  rw [e] at hm
  have h1 : G ≤ F + G / 4 := (abs_le_of_sq_le_sq' hm (by positivity)).2
  have h2 : G ≤ 4 / 3 * F := by linarith
  rw [← hG2, ← hF2]
  nlinarith

/-- `L²(c)` bounds compose. -/
private theorem rc_L2c_mul {c : Site l → ℝ} {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ}
    (hA : L2cLe c A a) (hB : L2cLe c B b) : L2cLe c (A * B) (a * b) := by
  intro f
  rw [← mulVec_mulVec]
  refine (hA _).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB f) (sq_nonneg a)

/-- `L²(c)` bounds of powers. -/
private theorem rc_L2c_pow {c : Site l → ℝ} {A : Matrix (Site l) (Site l) ℂ} {a : ℝ}
    (hA : L2cLe c A a) (k : ℕ) : L2cLe c (A ^ k) (a ^ k) := by
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact rc_L2c_mul ih hA

/-- Rows of `|A|` summing to at most `1` keep `‖A^kw‖_∞ ≤ W`. -/
private theorem rc_pow_sup (A : Matrix (Site l) (Site l) ℂ) (hA : ∀ x, ∑ b, ‖A x b‖ ≤ 1)
    (w : Site l → ℂ) {W : ℝ} (hw : ∀ x, ‖w x‖ ≤ W) (k : ℕ) (x : Site l) :
    ‖(A ^ k *ᵥ w) x‖ ≤ W := by
  induction k generalizing x with
  | zero => simpa using hw x
  | succ k ih =>
    have hW : 0 ≤ W := (norm_nonneg _).trans (hw x)
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc ‖(A *ᵥ (A ^ k *ᵥ w)) x‖ ≤ ∑ b, ‖A x b‖ * ‖(A ^ k *ᵥ w) b‖ := by
          simp only [mulVec, dotProduct]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
      _ ≤ ∑ b, ‖A x b‖ * W := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (ih b) (norm_nonneg _)
      _ = (∑ b, ‖A x b‖) * W := (Finset.sum_mul _ _ _).symm
      _ ≤ W := mul_le_of_le_one_left hW (hA x)

/-- `|g_a| ≤ ‖B‖` for `g_a = (CBC)_aa/(𝔪c_a)` ((5.12)), with `C` symmetric and
`∑_b|C_ab|² = 𝔪c_a`. -/
private theorem rc_gd (d : RespData l) {tB : ℝ} (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hsym : ∀ x z, d.C z x = d.C x z) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x)
    (htB : 0 ≤ tB) (hB : OpNormLe d.B tB) (a : Site l) : ‖d.gd a‖ ≤ tB := by
  set K := d.m * d.mass a with hKd
  have hK : 0 < K := mul_pos hm (hc a)
  set r : Site l → ℂ := fun k => d.C k a with hr
  have e : (d.C * d.B * d.C) a a = ∑ k, d.C a k * (d.B *ᵥ r) k := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, mulVec, dotProduct, hr]
  have h1 : ‖(d.C * d.B * d.C) a a‖ ^ 2 ≤ K * (tB ^ 2 * K) := by
    rw [e]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖d.C a k‖)
      (fun k => ‖(d.B *ᵥ r) k‖)
    have hBr := hB r
    have hr2 : ∑ k, ‖r k‖ ^ 2 = K := by
      rw [hKd, ← hrow a]
      exact Finset.sum_congr rfl fun k _ => by rw [hr, hsym]
    rw [hr2] at hBr
    calc ‖∑ k, d.C a k * (d.B *ᵥ r) k‖ ^ 2 ≤ (∑ k, ‖d.C a k‖ * ‖(d.B *ᵥ r) k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun k _ => norm_mul _ _)) 2
      _ ≤ _ := hcs
      _ ≤ K * (tB ^ 2 * K) := by
          rw [hrow a]
          exact mul_le_mul_of_nonneg_left hBr hK.le
  have h2 : ‖(d.C * d.B * d.C) a a‖ ≤ tB * K :=
    (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_of_nonneg hK.le, div_le_iff₀ hK]
  exact h2

/-- The inverse on fields in supremum norm (§14.1: Markov domination through `O(1 + log l)`
powers and Hilbert contraction thereafter): for `y ∈ [1/2, 3/2]`, `‖𝒬‖_{L²(c)} ≤ 1/4` and
`|g| ≤ g₀`, `|v_x| ≤ (log l + 5)g₀` with `v = 𝒮g` of (5.12). -/
private theorem rc_vsup (d : RespData l) {g0 : ℝ} (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hy : ∀ w, 0 < d.y w) (hy12 : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hdet : IsUnit (1 - d.Qd).det)
    (hQ : L2cLe d.mass d.Qd (1 / 4)) (hg : ∀ a, ‖d.gd a‖ ≤ g0) (x : Site l) :
    ‖d.v x‖ ≤ (Real.log l + 5) * g0 := by
  have hg0 : 0 ≤ g0 := (norm_nonneg _).trans (hg x)
  have hS := rc_invS d (fun a => (hc a).le) hdet hQ
  have hr : ∀ x, ∑ z, ‖d.Qd x z‖ ≤ 1 := fun x => (rc_Qrow d hm hc hy hrow x).le
  set n := ⌊Real.log l⌋₊ + 1 with hn
  -- `𝒮 = ∑_{k<n} 𝒬^k + 𝒮𝒬^n`
  have hsplit : d.S = (∑ k ∈ Finset.range n, d.Qd ^ k) + d.S * d.Qd ^ n := by
    have e1 : (1 - d.Qd) * ∑ k ∈ Finset.range n, d.Qd ^ k = 1 - d.Qd ^ n := mul_neg_geom_sum _ _
    have e2 : d.S * (1 - d.Qd) = 1 := nonsing_inv_mul _ hdet
    calc d.S = d.S * ((1 - d.Qd) * ∑ k ∈ Finset.range n, d.Qd ^ k) + d.S * d.Qd ^ n := by
          rw [e1, mul_sub, mul_one]; abel
      _ = _ := by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have hv : d.v x =
      (∑ k ∈ Finset.range n, (d.Qd ^ k *ᵥ d.gd) x) + ((d.S * d.Qd ^ n) *ᵥ d.gd) x := by
    simp only [RespData.v]
    conv_lhs => rw [hsplit]
    rw [add_mulVec, Pi.add_apply, Matrix.sum_mulVec, Finset.sum_apply]
  -- the powers below `n`
  have h1 : ‖∑ k ∈ Finset.range n, (d.Qd ^ k *ᵥ d.gd) x‖ ≤ n * g0 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range n, ‖(d.Qd ^ k *ᵥ d.gd) x‖ ≤ ∑ k ∈ Finset.range n, g0 :=
          Finset.sum_le_sum fun k _ => rc_pow_sup d.Qd hr d.gd hg k x
      _ = n * g0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the tail in `L²(c)`
  have hT := rc_L2c_mul hS (rc_L2c_pow hQ n) d.gd
  have hmass : ∀ a, d.mass a ≤ 9 * d.mass x := fun a => by
    simp only [RespData.mass]
    have hh : 0 < d.h := by
      have := hc x
      simp only [RespData.mass] at this
      exact pos_of_mul_pos_left this (sq_nonneg _)
    have ha := hy12 a
    have hx := hy12 x
    have : d.y a ^ 2 ≤ 9 * d.y x ^ 2 := by nlinarith
    nlinarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hpow : (l : ℝ) ≤ 4 ^ n := by
    have hlog : Real.log l < n := by
      rw [hn]
      push_cast
      exact Nat.lt_floor_add_one _
    have he : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    calc (l : ℝ) = Real.exp (Real.log l) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp n := Real.exp_le_exp.2 hlog.le
      _ = Real.exp 1 ^ n := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ 4 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he n
  have h2 : ‖((d.S * d.Qd ^ n) *ᵥ d.gd) x‖ ≤ 4 * g0 := by
    set w := (d.S * d.Qd ^ n) *ᵥ d.gd with hw
    have hx := hc x
    have hpt : d.mass x * ‖w x‖ ^ 2 ≤ ∑ a, d.mass a * ‖w a‖ ^ 2 :=
      Finset.single_le_sum (f := fun a => d.mass a * ‖w a‖ ^ 2)
        (fun a _ => mul_nonneg (hc a).le (sq_nonneg _)) (Finset.mem_univ x)
    have hgs : ∑ a, d.mass a * ‖d.gd a‖ ^ 2 ≤ (l : ℝ) ^ 2 * (9 * d.mass x) * g0 ^ 2 := by
      calc ∑ a, d.mass a * ‖d.gd a‖ ^ 2 ≤ ∑ _a : Site l, 9 * d.mass x * g0 ^ 2 :=
            Finset.sum_le_sum fun a _ => mul_le_mul (hmass a)
              (pow_le_pow_left₀ (norm_nonneg _) (hg a) 2) (sq_nonneg _) (by positivity)
        _ = (l : ℝ) ^ 2 * (9 * d.mass x) * g0 ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
            ring
    have h4 : ((4 : ℝ) ^ n) ^ 2 * ((1 / 4) ^ n) ^ 2 = 1 := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    have hl2 : (l : ℝ) ^ 2 * ((1 / 4) ^ n) ^ 2 ≤ 1 := by
      calc (l : ℝ) ^ 2 * ((1 / 4) ^ n) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 * ((1 / 4) ^ n) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hpow 2) (sq_nonneg _)
        _ = 1 := h4
    have h3 : d.mass x * ‖w x‖ ^ 2 ≤ d.mass x * (4 * g0) ^ 2 := by
      calc d.mass x * ‖w x‖ ^ 2 ≤ (4 / 3 * (1 / 4) ^ n) ^ 2 * ∑ a, d.mass a * ‖d.gd a‖ ^ 2 :=
            hpt.trans hT
        _ ≤ (4 / 3 * (1 / 4) ^ n) ^ 2 * ((l : ℝ) ^ 2 * (9 * d.mass x) * g0 ^ 2) :=
            mul_le_mul_of_nonneg_left hgs (sq_nonneg _)
        _ = 16 * d.mass x * g0 ^ 2 * ((l : ℝ) ^ 2 * ((1 / 4) ^ n) ^ 2) := by ring
        _ ≤ 16 * d.mass x * g0 ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = d.mass x * (4 * g0) ^ 2 := by ring
    have h5 : ‖w x‖ ^ 2 ≤ (4 * g0) ^ 2 := le_of_mul_le_mul_left h3 hx
    exact (abs_le_of_sq_le_sq' h5 (by positivity)).2
  have hnl : (n : ℝ) ≤ Real.log l + 1 := by
    rw [hn]
    push_cast
    have := Nat.floor_le (Real.log_nonneg hl)
    linarith
  rw [hv]
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-! ### The product rule for `𝒬^j1` -/

/-- The triangular recursion of (14.6) [wa:triangular] at a state: if `V₀ = 1`,
`V_{j+1} = AV_j`, the noises `N_{j+1}(i) = n_iV_j + AN_j(i)` and the drifts
`G_{j+1} = (−A + A² + R)V_j + AG_j + ∑ᵢn_iN_j(i)`, with rows of `|A|` and `|R|` summing to at most
`1` and `r`, `∑ᵢ|(n_iw)_x|² ≤ a` for `|w| ≤ 1` and `|∑ᵢ(n_iF_i)_x|² ≤ bσ` for `∑ᵢ|F_i|² ≤ σ`, then
`|V_j| ≤ 1`, `∑ᵢ|N_j(i)_x|² ≤ 4^ja` and `|G_j − j(−V_j + V_{j+1})| ≤ j(r + √(b4^ja))`. -/
private theorem rc_induct (A R : Matrix (Site l) (Site l) ℂ)
    (nA : Site l → Matrix (Site l) (Site l) ℂ)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ x, ∑ z, ‖A x z‖ ≤ 1)
    (hnA : ∀ x (w : Site l → ℂ), (∀ z, ‖w z‖ ≤ 1) → ∑ i, ‖(nA i *ᵥ w) x‖ ^ 2 ≤ a)
    (hX : ∀ x (F : Site l → Site l → ℂ) (σ : ℝ), 0 ≤ σ → (∀ z, ∑ i, ‖F i z‖ ^ 2 ≤ σ) →
      ‖∑ i, (nA i *ᵥ F i) x‖ ^ 2 ≤ b * σ)
    (hR : ∀ x, ∑ z, ‖R x z‖ ≤ r)
    (V : ℕ → Site l → ℂ) (NV : ℕ → Site l → Site l → ℂ) (GV : ℕ → Site l → ℂ)
    (hV0 : V 0 = fun _ => 1) (hN0 : ∀ i, NV 0 i = 0) (hG0 : GV 0 = 0)
    (hV : ∀ j, V (j + 1) = A *ᵥ V j)
    (hN : ∀ j i, NV (j + 1) i = nA i *ᵥ V j + A *ᵥ NV j i)
    (hG : ∀ j, GV (j + 1) = (-A + A * A + R) *ᵥ V j + A *ᵥ GV j + ∑ i, nA i *ᵥ NV j i)
    (j : ℕ) :
    (∀ x, ‖V j x‖ ≤ 1) ∧ (∀ x, ∑ i, ‖NV j i x‖ ^ 2 ≤ 4 ^ j * a) ∧
      ∀ x, ‖GV j x - (j : ℂ) * (-V j x + V (j + 1) x)‖ ≤
        j * (r + Real.sqrt (b * (4 ^ j * a))) := by
  have hr : 0 ≤ r := by
    have := hR 0
    exact (Finset.sum_nonneg fun z _ => norm_nonneg _).trans this
  -- `|(Aw)_x| ≤ max|w|`
  have hAw : ∀ (w : Site l → ℂ) (W : ℝ), (∀ z, ‖w z‖ ≤ W) → ∀ x, ‖(A *ᵥ w) x‖ ≤ W :=
    fun w W hw x => by simpa using rc_pow_sup A hA w hw 1 x
  have hRw : ∀ (w : Site l → ℂ), (∀ z, ‖w z‖ ≤ 1) → ∀ x, ‖(R *ᵥ w) x‖ ≤ r := fun w hw x => by
    calc ‖(R *ᵥ w) x‖ ≤ ∑ z, ‖R x z‖ * ‖w z‖ := by
          simp only [mulVec, dotProduct]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
      _ ≤ ∑ z, ‖R x z‖ := Finset.sum_le_sum fun z _ =>
          mul_le_of_le_one_right (norm_nonneg _) (hw z)
      _ ≤ r := hR x
  induction j with
  | zero =>
    refine ⟨fun x => by simp [hV0], fun x => by simp [hN0, ha], fun x => by simp [hG0]⟩
  | succ j ih =>
    obtain ⟨ihV, ihN, ihG⟩ := ih
    have hVj1 : ∀ x, ‖V (j + 1) x‖ ≤ 1 := fun x => by rw [hV j]; exact hAw _ 1 ihV x
    refine ⟨hVj1, fun x => ?_, fun x => ?_⟩
    · -- the noise
      have h1 : ∀ i, ‖NV (j + 1) i x‖ ^ 2 ≤
          2 * ‖(nA i *ᵥ V j) x‖ ^ 2 + 2 * ∑ z, ‖A x z‖ * ‖NV j i z‖ ^ 2 := fun i => by
        rw [hN j i, Pi.add_apply]
        refine (loc_sq_add _ _).trans ?_
        have hb : ‖(A *ᵥ NV j i) x‖ ^ 2 ≤ ∑ z, ‖A x z‖ * ‖NV j i z‖ ^ 2 := by
          have := rc_wcs (fun z => A x z) (NV j i)
          have hs : 0 ≤ ∑ z, ‖A x z‖ * ‖NV j i z‖ ^ 2 :=
            Finset.sum_nonneg fun z _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
          exact this.trans (mul_le_of_le_one_left hs (hA x))
        linarith
      have h2 := hnA x (V j) ihV
      have h3 : ∑ i, ∑ z, ‖A x z‖ * ‖NV j i z‖ ^ 2 ≤ 4 ^ j * a := by
        rw [Finset.sum_comm]
        calc ∑ z, ∑ i, ‖A x z‖ * ‖NV j i z‖ ^ 2 = ∑ z, ‖A x z‖ * ∑ i, ‖NV j i z‖ ^ 2 :=
              Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ z, ‖A x z‖ * (4 ^ j * a) := Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (ihN z) (norm_nonneg _)
          _ = (∑ z, ‖A x z‖) * (4 ^ j * a) := (Finset.sum_mul _ _ _).symm
          _ ≤ 4 ^ j * a := mul_le_of_le_one_left (by positivity) (hA x)
      calc ∑ i, ‖NV (j + 1) i x‖ ^ 2 ≤ ∑ i, (2 * ‖(nA i *ᵥ V j) x‖ ^ 2 +
            2 * ∑ z, ‖A x z‖ * ‖NV j i z‖ ^ 2) := Finset.sum_le_sum fun i _ => h1 i
        _ = 2 * (∑ i, ‖(nA i *ᵥ V j) x‖ ^ 2) + 2 * ∑ i, ∑ z, ‖A x z‖ * ‖NV j i z‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 2 * a + 2 * (4 ^ j * a) := by linarith
        _ ≤ 4 ^ (j + 1) * a := by
            have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
            rw [pow_succ]
            nlinarith
    · -- the drift
      set E : Site l → ℂ := fun z => GV j z - (j : ℂ) * (-V j z + V (j + 1) z) with hE
      have hE' : ∀ z, ‖E z‖ ≤ j * (r + Real.sqrt (b * (4 ^ j * a))) := ihG
      have hGE : GV j = (fun z => (j : ℂ) * (-V j z + V (j + 1) z)) + E := by
        funext z
        simp only [hE, Pi.add_apply]
        ring
      have hV2 : V (j + 2) = A *ᵥ V (j + 1) := hV (j + 1)
      have e : GV (j + 1) x - ((j + 1 : ℕ) : ℂ) * (-V (j + 1) x + V (j + 1 + 1) x) =
          (R *ᵥ V j) x + (A *ᵥ E) x + (∑ i, nA i *ᵥ NV j i) x := by
        rw [hG j, hGE, mulVec_add, hV2, hV j]
        simp only [Pi.add_apply, add_mulVec, neg_mulVec, ← mulVec_mulVec, Pi.neg_apply]
        have hlin : (A *ᵥ fun z => (j : ℂ) * (-V j z + (A *ᵥ V j) z)) =
            fun z => (j : ℂ) * (-(A *ᵥ V j) z + (A *ᵥ (A *ᵥ V j)) z) := by
          funext z
          simp only [mulVec, dotProduct, Finset.mul_sum, mul_add, mul_neg, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring_nf
        rw [hlin]
        push_cast
        ring
      have hX' := hX x (NV j) (4 ^ j * a) (by positivity) ihN
      have hXs : ‖(∑ i, nA i *ᵥ NV j i) x‖ ≤ Real.sqrt (b * (4 ^ j * a)) := by
        rw [Finset.sum_apply]
        exact (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt (by positivity)]; exact hX')
          (Real.sqrt_nonneg _)).2
      have hmono : Real.sqrt (b * (4 ^ j * a)) ≤ Real.sqrt (b * (4 ^ (j + 1) * a)) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hb)
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) ha
      rw [e]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) hXs).trans ?_
      have h1 := hRw (V j) ihV x
      have h2 := hAw E _ hE' x
      push_cast
      nlinarith [Real.sqrt_nonneg (b * (4 ^ j * a))]

/-- The rows of `C𝒱C`: `∑_z|(C𝒱C)_xz|² ≤ ‖𝒱‖²𝔪c_x`. -/
private theorem rc_Arow (d : RespData l) {t : ℝ} (hop : OpNormLe d.C 1)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hVc : OpNormLe d.Vc t) (x : Site l) :
    ∑ z, ‖(d.C * d.Vc * d.C) x z‖ ^ 2 ≤ t ^ 2 * (d.m * d.mass x) := by
  have hPT := loc_op_T (loc_op_mul hVc hop)
  rw [mul_one] at hPT
  have h := hPT (fun k => d.C x k)
  rw [hrow x] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.mul_assoc, mulVec, dotProduct, transpose_apply]
  rw [Matrix.mul_apply]
  simp only [mul_comm]

omit [NeZero l] in
/-- `√(8s(1 + s)) ≤ 3(√s + s)` for `s ≥ 0`. -/
private theorem rc_sqrt8 {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (8 * s * (1 + s)) ≤ 3 * (Real.sqrt s + s) := by
  have h1 := Real.sq_sqrt hs
  have h2 := Real.sqrt_nonneg s
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg h2 hs]

/-- `‖[v]‖ ≤ V` for `|v| ≤ V`. -/
private theorem rc_op_diag (v : Site l → ℂ) {V : ℝ} (hv : ∀ x, ‖v x‖ ≤ V) :
    OpNormLe (diagonal v) V := by
  intro x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

omit [NeZero l] in
/-- The powers of `ε ∈ [0, 1]` used for (14.6) [wa:triangular]: with `η = ε^{1/3}`,
`ε^{2/3} = η²`, `ε ≤ η²`, `√ε ≤ η`, `ε ≤ η` and `0 ≤ η ≤ 1`. -/
private theorem rc_eta {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ε ^ (2 / 3 : ℝ) = (ε ^ (1 / 3 : ℝ)) ^ 2 ∧ ε ≤ (ε ^ (1 / 3 : ℝ)) ^ 2 ∧
      Real.sqrt ε ≤ ε ^ (1 / 3 : ℝ) ∧ ε ≤ ε ^ (1 / 3 : ℝ) ∧ 0 ≤ ε ^ (1 / 3 : ℝ) ∧
      ε ^ (1 / 3 : ℝ) ≤ 1 := by
  have e2 : (ε ^ (1 / 3 : ℝ)) ^ 2 = ε ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have a1 : ε ≤ ε ^ (2 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have a2 : Real.sqrt ε ≤ ε ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) (by norm_num)
  have a3 : ε ≤ ε ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  refine ⟨e2.symm, by rw [e2]; exact a1, a2, a3, Real.rpow_nonneg h0 _, ?_⟩
  exact Real.rpow_le_one h0 h1 (by norm_num)

omit [NeZero l] in
/-- The drift constant of (14.6) [wa:triangular] in `η = ε^{1/3}`. -/
private theorem rc_arr {CW L se e η sc Z X : ℝ} (hCW : 0 ≤ CW) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hsc : 0 ≤ sc) (hse1 : se ≤ η) (he1 : e ≤ η) (hZ : Z ≤ sc * se)
    (hX : X ≤ 3 * (Z + CW * e)) :
    2 * (2 * ((L + 5) * (CW * se) + CW * se)) + 2 * ((L + 5) * (CW * se)) + 3 * (CW * e) +
        2 * Z + 2 * X ≤ (43 * CW + 8 * sc) * ((1 + L) * η) := by
  have h1 : CW * se ≤ CW * η := mul_le_mul_of_nonneg_left hse1 hCW
  have h2 : CW * e ≤ CW * η := mul_le_mul_of_nonneg_left he1 hCW
  have h3 : sc * se ≤ sc * η := mul_le_mul_of_nonneg_left hse1 hsc
  have h4 : L * (CW * se) ≤ L * (CW * η) := mul_le_mul_of_nonneg_left h1 hL
  have h5 : 0 ≤ L * (CW * η) := by positivity
  have h6 : 0 ≤ L * (sc * η) := by positivity
  nlinarith

omit [NeZero l] in
/-- The noise constant of (14.6) [wa:triangular] in `η = ε^{1/3}`. -/
private theorem rc_ara {CW e23 e η : ℝ} (hCW : 0 ≤ CW) (h23 : e23 = η ^ 2) (he : e ≤ η ^ 2) :
    (16 * (4 / 3) ^ 2 * e23 + 8 * (CW * e)) * 1 ^ 2 ≤ (29 + 8 * CW) * η ^ 2 := by
  have h1 : CW * e ≤ CW * η ^ 2 := mul_le_mul_of_nonneg_left he hCW
  rw [h23]
  nlinarith [sq_nonneg η]

omit [NeZero l] in
/-- The assembly of the constants `C_j = (j + 1)2^j(1 + a + r + ba)` of
(14.6) [wa:triangular]. -/
private theorem rc_arj (j : ℕ) {a b r η L aa bb rr : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hη : 0 ≤ η) (hL : 0 ≤ L) (haa0 : 0 ≤ aa) (haa : aa ≤ a * η ^ 2)
    (hbb : bb ≤ b) (hrr : rr ≤ r * ((1 + L) * η)) :
    (j : ℝ) * (rr + Real.sqrt (bb * (4 ^ j * aa))) ≤
        (j + 1) * 2 ^ j * (1 + a + r + b * a) * (1 + L) * η ∧
      (4 : ℝ) ^ j * aa ≤ ((j + 1) * 2 ^ j * (1 + a + r + b * a) * η) ^ 2 := by
  set T : ℝ := 2 ^ j with hT
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ^ j = T ^ 2 := by rw [hT, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hba : 0 ≤ b * a := mul_nonneg hb ha
  set K : ℝ := 1 + a + r + b * a with hK
  have hP : 0 ≤ (1 + L) * η := by positivity
  have hηP : η ≤ (1 + L) * η := by nlinarith
  have hsq : Real.sqrt (bb * (4 ^ j * aa)) ≤ T * (1 + b * a) * η := by
    rw [Real.sqrt_le_left (by positivity)]
    have hq : b * a ≤ (1 + b * a) ^ 2 := by nlinarith
    have e1 : bb * aa ≤ b * (a * η ^ 2) := mul_le_mul hbb haa haa0 hb
    calc bb * (4 ^ j * aa) = T ^ 2 * (bb * aa) := by rw [h4]; ring
      _ ≤ T ^ 2 * (b * (a * η ^ 2)) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = T ^ 2 * η ^ 2 * (b * a) := by ring
      _ ≤ T ^ 2 * η ^ 2 * (1 + b * a) ^ 2 := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (T * (1 + b * a) * η) ^ 2 := by ring
  constructor
  · have s1 : rr + Real.sqrt (bb * (4 ^ j * aa)) ≤ T * K * ((1 + L) * η) := by
      have q1 : T * (1 + b * a) * η ≤ T * (1 + b * a) * ((1 + L) * η) :=
        mul_le_mul_of_nonneg_left hηP (by positivity)
      have q2 : r * ((1 + L) * η) ≤ T * r * ((1 + L) * η) := by
        have : r ≤ T * r := le_mul_of_one_le_left hr hT1
        exact mul_le_mul_of_nonneg_right this hP
      have q3 : 0 ≤ T * a * ((1 + L) * η) := by positivity
      have e : T * K * ((1 + L) * η) = T * r * ((1 + L) * η) + T * (1 + b * a) * ((1 + L) * η) +
          T * a * ((1 + L) * η) := by rw [hK]; ring
      linarith
    have s2 : (j : ℝ) * (T * K * ((1 + L) * η)) ≤ (j + 1) * (T * K * ((1 + L) * η)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (j : ℝ) * (rr + Real.sqrt (bb * (4 ^ j * aa))) ≤ j * (T * K * ((1 + L) * η)) :=
          mul_le_mul_of_nonneg_left s1 hjn
      _ ≤ (j + 1) * (T * K * ((1 + L) * η)) := s2
      _ = (j + 1) * T * K * (1 + L) * η := by ring
  · have hq : a ≤ ((j + 1) * K) ^ 2 := by
      have h1 : 1 + a ≤ (j + 1) * K := by
        have : 1 + a ≤ K := by rw [hK]; linarith
        nlinarith
      nlinarith
    calc (4 : ℝ) ^ j * aa ≤ T ^ 2 * (a * η ^ 2) := by
          rw [h4]; exact mul_le_mul_of_nonneg_left haa (by positivity)
      _ = T ^ 2 * η ^ 2 * a := by ring
      _ ≤ T ^ 2 * η ^ 2 * ((j + 1) * K) ^ 2 := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((j + 1) * T * K * η) ^ 2 := by ring

end State

/-! ### The powers `𝒬^j1` along a base branch -/

section Powers

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

/-- `(𝒬^{j+1}1)_x = ∑_z 𝒬_xz(𝒬^j1)_z`. -/
private theorem rc_pow_succ (Q : Matrix (Site l) (Site l) ℂ) (j : ℕ) (x : Site l) :
    (Q ^ (j + 1) *ᵥ fun _ => (1 : ℂ)) x = ∑ z, Q x z * (Q ^ j *ᵥ fun _ => (1 : ℂ)) z := by
  rw [pow_succ', ← mulVec_mulVec]
  simp only [mulVec, dotProduct]

/-- The noise and drift of `𝒬^j1` along a base branch (§14.1, the product rule for `𝒬^j` in
(14.6) [wa:triangular]): with the row bounds `a`, `b`, `r` of the noise of `𝒬`, of its
contraction with a noise vector and of `R_𝒬`, `∑ᵢ|d(𝒬^j1)_x(i)|² ≤ 4^ja` and
`|𝓛(𝒬^j1)_x − j(−𝒬^j1 + 𝒬^{j+1}1)_x| ≤ j(r + √(b4^ja))`. -/
private theorem rc_main {E γ Y a' C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a' C₀ 𝔟 ν U p) {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ x, ∑ z, ‖(baseBranch H0 E γ Y ν p).Qd x z‖ ≤ 1)
    (hnA : ∀ x (w : Site l → ℂ), (∀ z, ‖w z‖ ≤ 1) →
      ∑ i, ‖∑ z, rowCoeff_nQ (baseBranch H0 E γ Y ν p) i x z * w z‖ ^ 2 ≤ a)
    (hX : ∀ x (F : Site l → Site l → ℂ) (σ : ℝ), 0 ≤ σ → (∀ z, ∑ i, ‖F i z‖ ^ 2 ≤ σ) →
      ‖∑ i, ∑ z, rowCoeff_nQ (baseBranch H0 E γ Y ν p) i x z * F i z‖ ^ 2 ≤ b * σ)
    (hR : ∀ x, ∑ z, ‖rowCoeff_RQ (baseBranch H0 E γ Y ν p) x z‖ ≤ r) (j : ℕ) :
    (∀ x, ∑ i, ‖noiseCoef γ (fun p' => ((baseBranch H0 E γ Y ν p').Qd ^ j *ᵥ
        fun _ => (1 : ℂ)) x) p i‖ ^ 2 ≤ 4 ^ j * a) ∧
      ∀ x, ‖gen γ (fun p' => ((baseBranch H0 E γ Y ν p').Qd ^ j *ᵥ fun _ => (1 : ℂ)) x) p -
        (j : ℂ) * (-((baseBranch H0 E γ Y ν p).Qd ^ j *ᵥ fun _ => (1 : ℂ)) x +
          ((baseBranch H0 E γ Y ν p).Qd ^ (j + 1) *ᵥ fun _ => (1 : ℂ)) x)‖ ≤
        j * (r + Real.sqrt (b * (4 ^ j * a))) := by
  have ⟨_, hγ, _⟩ := hst
  set d := baseBranch H0 E γ Y ν p with hd
  have QC := rc_Qcalc hst
  set vf : ℕ → (Site l → ℝ) × ℝ → Site l → ℂ := fun j p' =>
    (baseBranch H0 E γ Y ν p').Qd ^ j *ᵥ fun _ => (1 : ℂ) with hvf
  have hvs : ∀ j x, (fun p' => vf (j + 1) p' x) =
      fun p' => ∑ z, (baseBranch H0 E γ Y ν p').Qd x z * vf j p' z := fun j x => by
    funext p'
    exact rc_pow_succ _ j x
  have hsm : ∀ j x, ContDiffAt ℝ 2 (fun p' => vf j p' x) p := by
    intro j
    induction j with
    | zero => intro x; simpa [hvf] using contDiffAt_const
    | succ j ih =>
      intro x
      rw [hvs j x]
      exact ContDiffAt.sum fun z _ => (QC x z).1.mul (ih z)
  have hN : ∀ j i, (fun x => noiseCoef γ (fun p' => vf (j + 1) p' x) p i) =
      (of fun x z => rowCoeff_nQ d i x z) *ᵥ vf j p +
        d.Qd *ᵥ fun x => noiseCoef γ (fun p' => vf j p' x) p i := fun j i => by
    funext x
    rw [hvs j x, rc_nz_sum γ _ (fun z => (QC x z).1.mul (hsm j z)) i]
    simp only [Pi.add_apply, mulVec, dotProduct, of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [(gen_prod_rule hγ (QC x z).1 (hsm j z)).1 i, (QC x z).2.1 i]
  have hG : ∀ j, (fun x => gen γ (fun p' => vf (j + 1) p' x) p) =
      (-d.Qd + d.Qd * d.Qd + of fun x z => rowCoeff_RQ d x z) *ᵥ vf j p +
        d.Qd *ᵥ (fun x => gen γ (fun p' => vf j p' x) p) +
        ∑ i, (of fun x z => rowCoeff_nQ d i x z) *ᵥ
          fun x => noiseCoef γ (fun p' => vf j p' x) p i := fun j => by
    funext x
    rw [hvs j x, rc_gen_sum γ _ (fun z => (QC x z).1.mul (hsm j z))]
    have hpt : ∀ z, gen γ (fun p' => (baseBranch H0 E γ Y ν p').Qd x z * vf j p' z) p =
        (-d.Qd + d.Qd * d.Qd + of fun x z => rowCoeff_RQ d x z) x z * vf j p z +
          d.Qd x z * gen γ (fun p' => vf j p' z) p +
          ∑ i, rowCoeff_nQ d i x z * noiseCoef γ (fun p' => vf j p' z) p i := fun z => by
      rw [(gen_prod_rule hγ (QC x z).1 (hsm j z)).2, (QC x z).2.2]
      simp only [(QC x z).2.1, Matrix.add_apply, Matrix.neg_apply, of_apply]
      ring
    rw [Finset.sum_congr rfl fun z _ => hpt z, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct, of_apply]
    congr 1
    exact Finset.sum_comm
  have I := rc_induct d.Qd (of fun x z => rowCoeff_RQ d x z) (fun i => of fun x z =>
    rowCoeff_nQ d i x z) ha hb hA (fun x w hw => by simpa [mulVec, dotProduct] using hnA x w hw)
    (fun x F σ hσ hF => by simpa [mulVec, dotProduct] using hX x F σ hσ hF)
    (fun x => by simpa using hR x)
    (fun j => vf j p) (fun j i x => noiseCoef γ (fun p' => vf j p' x) p i)
    (fun j x => gen γ (fun p' => vf j p' x) p)
    (by funext x; simp [hvf]) (fun i => by funext x; simp [hvf, rc_nz_const])
    (by funext x; simp [hvf, rc_gen_const])
    (fun j => by funext x; exact rc_pow_succ _ j x) (fun j i => hN j i) (fun j => hG j) j
  exact ⟨I.2.1, I.2.2⟩

end Powers

/-! ### The state hypotheses of the base bundle -/

section Bundle

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem rc_herm (hH : RealSym H0) (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem rc_real (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem rc_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a base branch, the scaled data are those of a positive root of
`Y(H₀ + diag Z)` at `YE`. -/
private theorem rc_root {E γ Y : ℝ} (hRS : RealSym H0) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {p' : (Site l → ℝ) × ℝ}
    (hroot : IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) (ν p')) :
    ((Y : ℂ) • respHam' H0 p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam' H0 p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
        (baseBranch H0 E γ Y ν p').ν ∧
      (baseBranch H0 E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E)
        (baseBranch H0 E γ Y ν p').β (baseBranch H0 E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hroot
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν =
        (Y : ℂ) • fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2) (ν p') :=
    rc_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam' H0 p'.1) (Y * E) (baseBranch H0 E γ Y ν p').β
      (baseBranch H0 E γ Y ν p').ν)⁻¹ = (baseBranch H0 E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(rc_herm hRS _).smul (Complex.conj_ofReal Y), fun x z => ?_,
    ⟨?_, fun x => ?_, fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, rc_real hRS p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The base bundle at a state of the row coefficients (§14.1: the analytic bound `1/4` gives the
inverse cap `C₀ = 4/3`): a state of a base branch with `‖Q‖ ≤ 1/4` is a state of `BranchState'`
with `a = 1`, `C₀ = 4/3` and a size `𝔟` read off the state, and `‖𝒬‖_{L²(c)} ≤ 1/4`. -/
private theorem rc_bundle {E γ Y : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} (hRS : RealSym H0) (hγ : 0 < γ)
    (hY : 0 < Y) (hν : IsBranch' H0 E γ ν U) (hp : p ∈ U)
    (hQ : OpNormLe (analyticQ (baseBranch H0 E γ Y ν p).G (baseBranch H0 E γ Y ν p).β) (1 / 4)) :
    ∃ 𝔟 : ℝ, BranchState' H0 E γ Y 1 (4 / 3) 𝔟 ν U p ∧
      L2cLe (baseBranch H0 E γ Y ν p).mass (baseBranch H0 E γ Y ν p).Qd (1 / 4) := by
  set d := baseBranch H0 E γ Y ν p with hd
  obtain ⟨hH, hHr, hroot, hG⟩ := rc_root (E := E) (γ := γ) hRS hY (hν.2.2 p hp)
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have M := resp_markov hH hHr d hm hβ hroot hG (by norm_num) hQ
  obtain ⟨-, -, -, -, -, -, hc, -, hdet, hQc⟩ := M
  have hQ4 : L2cLe d.mass d.Qd (1 / 4) := hQc
  have hinv : InvBound d (4 / 3) := ⟨hdet, rc_invS d (fun a => (hc a).1.le) hdet hQ4⟩
  set 𝔟 : ℝ := 2 + (Fintype.card (Site l) : ℝ) + d.m + 1 / d.m +
    ∑ x, (d.mass x + 1 / d.mass x) with h𝔟
  have hsum : ∀ x, d.mass x + 1 / d.mass x ≤ ∑ x, (d.mass x + 1 / d.mass x) := fun x =>
    Finset.single_le_sum (f := fun x => d.mass x + 1 / d.mass x)
      (fun x _ => by have := (hc x).1; positivity) (Finset.mem_univ x)
  have hS0 : 0 ≤ ∑ x, (d.mass x + 1 / d.mass x) :=
    Finset.sum_nonneg fun x _ => by have := (hc x).1; positivity
  have hm1 : 0 < 1 / d.m := by positivity
  have hb1 : 1 < 𝔟 := by
    have : (0 : ℝ) ≤ Fintype.card (Site l) := Nat.cast_nonneg _
    linarith
  have hb0 : 0 < 𝔟 := by linarith
  have hinvb : ∀ q : ℝ, 0 < q → 1 / q ≤ 𝔟 → 𝔟 ^ (-(1 : ℝ)) ≤ q := fun q hq h => by
    rw [Real.rpow_neg_one]
    rw [one_div] at h
    calc 𝔟⁻¹ ≤ (q⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hq) h
      _ = q := inv_inv q
  refine ⟨𝔟, ⟨hRS, hγ, hY, hb1, hν, hp, hinv, ?_, ?_, ?_, ?_⟩, hQ4⟩
  · rw [Real.rpow_one]
    have : (0 : ℝ) ≤ d.m := hm.le
    linarith
  · intro x
    have hx := (hc x).1
    have hs := hsum x
    have h1 : 0 < 1 / d.mass x := by positivity
    refine ⟨hinvb _ hx (by linarith), ?_⟩
    rw [Real.rpow_one]
    linarith
  · exact hinvb _ hm (by linarith)
  · rw [Real.rpow_one]
    linarith

end Bundle

/-! ### The row coefficients -/

/-- The coefficients of (14.6) [wa:triangular] along a base branch, with the hypothesis
`ε ≤ 1` added to the statement of `wa_triangular_coeff`. -/
theorem wa_triangular_coeff' : ∃ Cj : ℕ → ℝ, (∀ j, 0 < Cj j) ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
    RealSym H0 → 0 < γ → 0 < Y → IsOpen U → ContDiffOn ℝ 3 ν U →
    (∀ p' ∈ U, IsPositiveRoot (respHam' H0 p'.1) E (remVar γ p'.2) (ν p')) → p ∈ U →
    let D : (Site l → ℝ) × ℝ → RespData l := fun p' => baseData H0 E γ Y p' (ν p')
    let ε := (D p).J 0 / (D p).m
    let u : ℕ → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun j p' =>
      diagonal ((D p').Qd ^ j *ᵥ fun _ => 1)
    OpNormLe (analyticQ (D p).G (D p).β) (1 / 4) → (∀ x, 1 / 2 ≤ (D p).y x ∧ (D p).y x ≤ 3 / 2) →
    ε ≤ 1 → ∀ j : ℕ, 1 ≤ j →
      (∀ x, ‖genM γ (u j) p x x - (j : ℂ) * (-(u j p x x) + u (j + 1) p x x)‖ ≤
        Cj j * (1 + Real.log l) * ε ^ (1 / 3 : ℝ)) ∧
      ∀ x, ∑ y, ‖noiseM γ (u j) p y x x‖ ^ 2 ≤ (Cj j * ε ^ (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨CW, hCW, hF⟩ := loc_facts (4 / 3) 1 (by norm_num) one_pos
  have ha0 : (0 : ℝ) ≤ 29 + 8 * CW := by positivity
  have hb0 : (0 : ℝ) ≤ 16 + 24 * CW := by positivity
  have hr0 : (0 : ℝ) ≤ 43 * CW + 8 * Real.sqrt CW := by positivity
  refine ⟨fun j => (j + 1) * 2 ^ j * (1 + (29 + 8 * CW) + (43 * CW + 8 * Real.sqrt CW) +
    (16 + 24 * CW) * (29 + 8 * CW)), fun j => by positivity, ?_⟩
  intro l _ H0 E γ Y ν U p hRS hγ hY hU hνs hroot hp D ε u hQ hy12 hε1 j _
  have hν : IsBranch' H0 E γ ν U := ⟨hU, hνs, hroot⟩
  obtain ⟨𝔟, hst, hQ4⟩ := rc_bundle hRS hγ hY hν hp hQ
  obtain ⟨hm, hc, hsym, hop, -, hrow, hdet, hS, hu, hB, hM, hJ, hε⟩ := hF l H0 E γ Y 𝔟 ν U p hst
  have hε0 : 0 ≤ ε := hε
  have hy := (loc_wardU hRS hγ hY hν hp).2.2
  obtain ⟨e23, e1, e12, e13, η0, -⟩ := rc_eta hε0 hε1
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hlog : 0 ≤ Real.log l := Real.log_nonneg hl
  have hsq : 0 ≤ CW * Real.sqrt ε := mul_nonneg hCW.le (Real.sqrt_nonneg _)
  have hg := rc_gd (baseBranch H0 E γ Y ν p) hm hc hsym hrow hsq hB
  have hv := rc_vsup (baseBranch H0 E γ Y ν p) hm hc hy hy12 hrow hdet hQ4 hg
  have hVs0 : 0 ≤ (Real.log l + 5) * (CW * Real.sqrt ε) := by positivity
  have hVc := loc_op_add hVs0 hsq (rc_op_diag _ hv) hB
  have hs : 0 ≤ CW * ε := mul_nonneg hCW.le hε0
  have hA : ∀ x, ∑ z, ‖(baseBranch H0 E γ Y ν p).Qd x z‖ ≤ 1 := fun x =>
    (rc_Qrow _ hm hc hy hrow x).le
  have M := rc_main hst (a := (16 * (4 / 3) ^ 2 * ε ^ (2 / 3 : ℝ) + 8 * (CW * ε)) * 1 ^ 2)
    (b := 16 + 24 * (CW * ε)) (by have := Real.rpow_nonneg hε0 (2 / 3 : ℝ); positivity)
    (by positivity) hA (fun x w hw => rc_noise_act _ hm hc hy hrow hS hu hM hJ hε x w hw)
    (fun x F σ hσ hF' => rc_cross _ hm hc hy hsym hop hrow hdet hu x F hσ hF')
    (fun x => rc_Rrow _ hm hc hy hsym hop hrow hdet hu (by positivity)
      (rc_Arow _ hop hrow hVc) hv x) j
  have h8 := rc_sqrt8 hs
  have hsqs : Real.sqrt (CW * ε) = Real.sqrt CW * Real.sqrt ε := Real.sqrt_mul hCW.le ε
  have hrr := rc_arr hCW.le hlog η0 (Real.sqrt_nonneg CW) e12 e13
    hsqs.le h8
  have haa := rc_ara hCW.le e23 e1
  have hbb : 16 + 24 * (CW * ε) ≤ 16 + 24 * CW := by
    nlinarith [mul_le_mul_of_nonneg_left hε1 hCW.le]
  have J := rc_arj j ha0 hb0 hr0 η0 hlog (by have := Real.rpow_nonneg hε0 (2 / 3 : ℝ); positivity)
    haa hbb hrr
  have e2 : ∀ k x, u k p x x = ((baseBranch H0 E γ Y ν p).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x :=
    fun k x => diagonal_apply_eq _ _
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have e1 : genM γ (u j) p x x =
        gen γ (fun p' => ((baseBranch H0 E γ Y ν p').Qd ^ j *ᵥ fun _ => (1 : ℂ)) x) p := by
      simp only [genM, of_apply, u, D, diagonal_apply_eq]
      rfl
    rw [e1, e2, e2]
    exact (M.2 x).trans J.1
  · have e1 : ∀ y, noiseM γ (u j) p y x x =
        noiseCoef γ (fun p' => ((baseBranch H0 E γ Y ν p').Qd ^ j *ᵥ fun _ => (1 : ℂ)) x) p y := by
      intro y
      simp only [noiseM, of_apply, u, D, diagonal_apply_eq]
      rfl
    simp only [e1]
    exact (M.1 x).trans J.2

end Anderson2D.Stage
