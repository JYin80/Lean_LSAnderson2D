module

public import AndersonEdge.Warm.CleanDrift
public import AndersonEdge.Warm.CleanStep
public import AndersonEdge.Warm.CleanMeas
public import Anderson2D.Stage.RowCoeff
public import Anderson2D.Evol.TypicalImproveSteps

/-!
# The row `𝒬1` on `[0, s₀]` (§17.3)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The generator and the noise of sums -/

section Calculus

variable {l : ℕ} [NeZero l]

private theorem cleanRow_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem cleanRow_sS {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

omit [NeZero l] in
private theorem cleanRow_nz_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) (j : Site l) :
    noiseCoef γ (fun _ => c) p j = 0 := by
  simp [noiseCoef]

private theorem cleanRow_gen_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    gen γ (fun _ => c) p = 0 := by
  simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]

private theorem cleanRow_nz_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) (j : Site l) :
    noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j := by
  simp only [noiseCoef]
  rw [fderiv_fun_add ((cleanRow_sZ hF).differentiableAt (by norm_num))
    ((cleanRow_sZ hG).differentiableAt (by norm_num))]
  simp [mul_add]

private theorem cleanRow_gen_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  simp only [gen]
  rw [deriv_fun_add (cleanRow_sS hF) (cleanRow_sS hG),
    show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
      from rfl, iteratedFDeriv_add_apply (cleanRow_sZ hF) (cleanRow_sZ hG)]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

private theorem cleanRow_nz_sum (γ : ℝ) {ι : Type*} (s : Finset ι)
    {F : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p)
    (j : Site l) :
    noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cleanRow_nz_const γ 0 p j
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [cleanRow_nz_add γ (hF i) (ContDiffAt.sum fun k _ => hF k) j, ih]

private theorem cleanRow_gen_sum (γ : ℝ) {ι : Type*} (s : Finset ι)
    {F : ι → (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cleanRow_gen_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [cleanRow_gen_add γ (hF i) (ContDiffAt.sum fun k _ => hF k), ih]

end Calculus

/-! ### The noise and drift of `𝒬` along a branch (§17.3) -/

section Branch

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}

omit [NeZero l] in
private theorem cleanRow_alg {ι : Type*} [Fintype ι] (C A Qd K gQ vx vz : ℂ) (hK : K ≠ 0)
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

/-- `𝒬_xz·𝔪c_x = C_xz²` for data with `𝔪 ≠ 0` and `y > 0` (§17.3). -/
private theorem cleanRow_QK (d : RespData l) (hm : d.m ≠ 0) (hy : ∀ w, 0 < d.y w) (x z : Site l) :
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

private theorem cleanRow_N0sq (d : RespData l) (hm : 0 < d.m) (hy : ∀ w, 0 < d.y w)
    (hc : ∀ w, 0 < d.mass w) (x z : Site l) :
    ∑ j, d.N0 j x z ^ 2 = (d.Qd * d.Qd) x z * ((d.m * d.mass x : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := cleanRow_QK d hm.ne' hy x k
  have h2 := cleanRow_QK d hm.ne' hy k z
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

/-- The noise and drift of `βy_ay_b` along a branch (§17.3). -/
private theorem cleanRow_Kcalc {E γ Y a C₀ 𝔟 : ℝ}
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

open scoped Topology in
/-- The noise and drift of `𝒬_xz` along a branch: `d𝒬_xz(j) = rowCoeff_nQ` and
`𝓛𝒬 = −𝒬 + 𝒬² + R_𝒬` (the first equation of the hierarchy of §17.3). -/
private theorem cleanRow_Qcalc {E γ Y a C₀ 𝔟 : ℝ}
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
  have hK := cleanRow_Kcalc hst x x
  have hU : ∀ᶠ p' in 𝓝 p, p' ∈ U := hν.1.mem_nhds hp
  have hid : ∀ p' ∈ U, (baseBranch H0 E γ Y ν p').Qd x z *
      ((((baseBranch H0 E γ Y ν p').β : ℝ) : ℂ) * (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ) *
        (((baseBranch H0 E γ Y ν p').y x : ℝ) : ℂ)) =
      (baseBranch H0 E γ Y ν p').C x z * (baseBranch H0 E γ Y ν p').C x z := fun p' hp' => by
    have hy := (loc_wardU hRS hγ hY hν hp').2.2
    have hm' : (baseBranch H0 E γ Y ν p').m ≠ 0 := by
      change 1 / (γ * Y) ≠ 0
      positivity
    have h := cleanRow_QK (baseBranch H0 E γ Y ν p') hm' hy x z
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
  have K := cleanRow_alg (d.C x z) ((d.C * d.Vc * d.C) x z) (d.Qd x z)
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
    have hN := cleanRow_N0sq d hm hy0 hc x z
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

/-! ### Row bounds at a state (§17.3) -/

section State

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
private theorem cleanRow_wcs {ι : Type*} [Fintype ι] (a δ : ι → ℂ) :
    ‖∑ b, a b * δ b‖ ^ 2 ≤ (∑ b, ‖a b‖) * ∑ b, ‖a b‖ * ‖δ b‖ ^ 2 := by
  have h1 : ‖∑ b, a b * δ b‖ ≤ ∑ b, Real.sqrt ‖a b‖ * (Real.sqrt ‖a b‖ * ‖δ b‖) :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => by
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖a b‖)
    (fun b => Real.sqrt ‖a b‖ * ‖δ b‖)
  simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

omit [NeZero l] in
private theorem cleanRow_csdbl {α β : Type*} [Fintype α] [Fintype β] (f g : α → β → ℝ) :
    (∑ a, ∑ b, f a b * g a b) ^ 2 ≤ (∑ a, ∑ b, f a b ^ 2) * ∑ a, ∑ b, g a b ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : α × β => f q.1 q.2)
    (fun q : α × β => g q.1 q.2)
  simp only [← Fintype.sum_prod_type'] at h ⊢
  exact h

omit [NeZero l] in
private theorem cleanRow_le_sqrtK {S X K : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (h : S ^ 2 ≤ X * K ^ 2) : S ≤ Real.sqrt X * K := by
  have h1 : S ≤ Real.sqrt (X * K ^ 2) := (le_abs_self S).trans (Real.abs_le_sqrt h)
  rwa [Real.sqrt_mul hX, Real.sqrt_sq hK] at h1

/-- `|𝒬_xz| = |C_xz|²/(𝔪c_x)` for data with `𝔪 > 0`, `c > 0`, `y > 0` (§17.3). -/
private theorem cleanRow_Qnorm (d : RespData l) (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hy : ∀ w, 0 < d.y w) (x z : Site l) :
    ‖d.Qd x z‖ = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have h := congrArg norm (cleanRow_QK d hm.ne' hy x z)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hm (hc x)).le, norm_pow] at h
  rw [eq_div_iff (mul_pos hm (hc x)).ne', h]

/-- The rows of `|𝒬|` sum to `1`, by the Ward identity (§17.3). -/
private theorem cleanRow_Qrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ w, 0 < d.mass w)
    (hy : ∀ w, 0 < d.y w) (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (x : Site l) :
    ∑ z, ‖d.Qd x z‖ = 1 := by
  simp only [cleanRow_Qnorm d hm hc hy, ← Finset.sum_div, hrow x]
  exact div_self (mul_pos hm (hc x)).ne'

private theorem cleanRow_Nsplit (d : RespData l) (hdet : IsUnit (1 - d.Qd).det) (j x z : Site l) :
    d.Nxi j x z = d.N0 j x z + (d.C * diagonal (d.u j) * d.C) x z := by
  simp only [RespData.Nxi, RespData.N0, Matrix.neg_apply, loc_mdm]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [loc_u_eq d hdet]
  ring

private theorem cleanRow_sand (d : RespData l) (hsym : ∀ x z, d.C z x = d.C x z)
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

private theorem cleanRow_Nrows (d : RespData l) {s : ℝ} (hm : 0 < d.m)
    (hc : ∀ w, 0 < d.mass w) (hsym : ∀ x z, d.C z x = d.C x z) (hop : OpNormLe d.C 1)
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
          Finset.sum_le_sum fun j _ => cleanRow_sand d hsym hop (d.u j) x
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
          rw [cleanRow_Nsplit d hdet]
          exact loc_sq_add _ _
    _ = 2 * (∑ z, ∑ j, ‖d.N0 j x z‖ ^ 2) +
        2 * ∑ z, ∑ j, ‖(d.C * diagonal (d.u j) * d.C) x z‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (1 + s) * (d.m * d.mass x) := by rw [h0]; linarith

omit [NeZero l] in
private theorem cleanRow_du {ι : Type*} [Fintype ι] (u : ι → Site l → ℂ) {s : ℝ}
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

/-- The noise of `𝒬` against a bounded vector (§17.3, the per-row standard deviation). -/
private theorem cleanRow_noise (d : RespData l) {C₀ s W : ℝ} (hm : 0 < d.m)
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
    have hr := cleanRow_Qrow d hm hc hy hrow x
    calc ∑ j, ‖T2 j‖ ^ 2 ≤ ∑ j, ∑ z, ‖d.Qd x z‖ *
          ‖(((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * w z‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => by
            have := cleanRow_wcs (fun z => d.Qd x z)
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
          mul_le_mul_of_nonneg_left (cleanRow_du d.u hu x z) (by positivity)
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

/-- The absolute row sums of the drift error `R_𝒬` (§17.3, "by absolute row sums"): for rows of
`C𝒱C` at most `t√(𝔪c)` and `|v| ≤ V`, `∑_z|R_𝒬,xz| ≤ 2t + 2V + 3s + 2√s + 2√(8s(1 + s))`. -/
private theorem cleanRow_Rrow (d : RespData l) {s t Vs : ℝ} (hm : 0 < d.m)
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
  obtain ⟨hN0, hN1, hNx⟩ := cleanRow_Nrows d hm hc hsym hop hrow hdet hu x
  have hr := cleanRow_Qrow d hm hc hy hrow x
  have hKn : ‖((K : ℝ) : ℂ)‖ = K := by rw [Complex.norm_real, Real.norm_of_nonneg hK.le]
  set A := d.C * d.Vc * d.C with hAd
  set N1 : Site l → Matrix (Site l) (Site l) ℂ := fun j => d.C * diagonal (d.u j) * d.C with hN1d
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
      rw [cleanRow_Nsplit d hdet]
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
  have sa : ∑ z, Ta z ≤ 2 * t := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖A x z‖)
      (fun z => ‖d.C x z‖)
    have h1 : (∑ z, ‖A x z‖ * ‖d.C x z‖) ^ 2 ≤ t ^ 2 * K ^ 2 := by
      refine hcs.trans ?_
      rw [hrow x, ← hKd]
      nlinarith [hA x]
    have h2 := cleanRow_le_sqrtK (sq_nonneg t) hK.le h1
    rw [Real.sqrt_sq ht] at h2
    simp only [hTa, ← Finset.sum_div, ← Finset.mul_sum]
    rw [div_le_iff₀ hK]
    linarith
  have sb : ∑ z, Tb z ≤ 2 * Real.sqrt s + s := by
    have hcs := cleanRow_csdbl (fun z j => ‖d.N0 j x z‖) (fun z j => ‖N1 j x z‖)
    have h1 : (∑ z, ∑ j, ‖d.N0 j x z‖ * ‖N1 j x z‖) ^ 2 ≤ s * K ^ 2 := by
      refine hcs.trans ?_
      rw [hN0]
      nlinarith [hN1]
    have h2 := cleanRow_le_sqrtK hs hK.le h1
    simp only [hTb, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [div_le_iff₀ hK]
    nlinarith [hN1]
  have sc : ∑ z, Tc z ≤ 2 * Vs + 2 * s := by
    simp only [hTc, ← Finset.sum_mul, hr, one_mul, le_refl]
  have sd : ∑ z, Td z ≤ 2 * Real.sqrt (8 * s * (1 + s)) := by
    have hcs := cleanRow_csdbl (fun z j => ‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|)
      (fun z j => ‖d.Nxi j x z‖)
    have hA' : ∑ z, ∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) ^ 2 ≤ 4 * s * K := by
      calc ∑ z, ∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) ^ 2 =
            ∑ z, ‖d.C x z‖ ^ 2 * ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 :=
            Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, sq_abs]
        _ ≤ ∑ z, ‖d.C x z‖ ^ 2 * (4 * s) := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (cleanRow_du d.u hu x z) (sq_nonneg _)
        _ = 4 * s * K := by rw [← Finset.sum_mul, hrow x]; ring
    have h1 : (∑ z, ∑ j, (‖d.C x z‖ * |(d.u j z).im - (d.u j x).im|) * ‖d.Nxi j x z‖) ^ 2 ≤
        8 * s * (1 + s) * K ^ 2 := by
      refine hcs.trans ?_
      calc _ ≤ (4 * s * K) * (2 * (1 + s) * K) := mul_le_mul hA' hNx
            (Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
            (by positivity)
        _ = 8 * s * (1 + s) * K ^ 2 := by ring
    have h2 := cleanRow_le_sqrtK (by positivity) hK.le h1
    simp only [hTd, ← Finset.sum_div, ← Finset.mul_sum]
    rw [div_le_iff₀ hK]
    linarith
  calc ∑ z, ‖rowCoeff_RQ d x z‖ ≤ ∑ z, (Ta z + Tb z + Tc z + Td z) :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = (∑ z, Ta z) + (∑ z, Tb z) + (∑ z, Tc z) + ∑ z, Td z := by
        simp only [Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-- The rows of `C𝒱C`: `∑_z|(C𝒱C)_xz|² ≤ ‖𝒱‖²𝔪c_x`. -/
private theorem cleanRow_Arow (d : RespData l) {t : ℝ} (hop : OpNormLe d.C 1)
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

end State

/-! ### The data of §17.2 and the base data -/

section Data

variable {l : ℕ} [NeZero l]

private theorem cleanRow_respHam (Z : Site l → ℝ) : respHam' (hopping l) Z = respHam Z := by
  simp only [respHam', respHam]

/-- The data of §17.2 are those of the base data with the mass scale `u/Y`. -/
private theorem cleanRow_edge (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    clData E u γ Y p ν = ⟨u / Y, (baseData (hopping l) E γ Y p ν).β,
      (baseData (hopping l) E γ Y p ν).G, (baseData (hopping l) E γ Y p ν).ν⟩ := by
  simp only [clData, baseData, cleanRow_respHam]

/-- The entries of `𝒬` in terms of `β`, `G` and `y = Im ν` (§17.3). -/
private theorem cleanRow_Qd (d : RespData l) : d.Qd = of fun a b =>
    (d.β : ℂ) * d.G a b ^ 2 * (((d.ν b).im / (d.ν a).im : ℝ) : ℂ) := rfl

private theorem cleanRow_Qedge (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E u γ Y p ν).Qd = (baseData (hopping l) E γ Y p ν).Qd := by
  rw [cleanRow_Qd (clData E u γ Y p ν), cleanRow_Qd (baseData (hopping l) E γ Y p ν),
    cleanRow_edge]

/-- `𝔪c_a = βy_a²` (§17.3). -/
private theorem cleanRow_mmass (d : RespData l) (hm : d.m ≠ 0) (a : Site l) :
    d.m * d.mass a = d.β * (d.ν a).im ^ 2 := by
  simp only [RespData.mass, RespData.h, RespData.y]
  field_simp

/-- `J₀/𝔪` does not involve the mass scale (§17.3). -/
private theorem cleanRow_J0 (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < (d.ν x).im) :
    d.J 0 / d.m = ⨆ a, ∑ b, ‖d.C a b‖ ^ 4 /
      ((d.β * (d.ν a).im ^ 2) ^ 2 * (d.β * (d.ν b).im ^ 2)) := by
  have e : ∀ a b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      d.m * (‖d.C a b‖ ^ 4 / ((d.β * (d.ν a).im ^ 2) ^ 2 * (d.β * (d.ν b).im ^ 2))) := by
    intro a b
    simp only [mul_zero, pow_zero, mul_one, RespData.D, RespData.mass, RespData.h, RespData.y]
    have := (hy a).ne'
    have := (hy b).ne'
    have := hβ.ne'
    have := hm.ne'
    field_simp
  simp only [RespData.J, e, ← Finset.mul_sum]
  rw [← Real.mul_iSup_of_nonneg hm.le, mul_div_cancel_left₀ _ hm.ne']

/-- Two states with the same `β`, `G`, `ν` have the same `𝒬`, `v`, `𝒱` and `J₀/𝔪`
(§17.3). -/
private theorem cleanRow_indep {d d' : RespData l} (hβ : d.β = d'.β) (hG : d.G = d'.G)
    (hν : d.ν = d'.ν) (hm : 0 < d.m) (hm' : 0 < d'.m) (hβ0 : 0 < d.β)
    (hy : ∀ x, 0 < (d.ν x).im) :
    d.Qd = d'.Qd ∧ d.v = d'.v ∧ d.J 0 / d.m = d'.J 0 / d'.m := by
  have hQ : d.Qd = d'.Qd := by rw [cleanRow_Qd d, cleanRow_Qd d', hβ, hG, hν]
  have hC : d.C = d'.C := by
    ext a b
    simp only [RespData.C, RespData.y, of_apply, hβ, hG, hν]
  have hmm : ∀ a, d.m * d.mass a = d'.m * d'.mass a := fun a => by
    rw [cleanRow_mmass d hm.ne' a, cleanRow_mmass d' hm'.ne' a, hβ, hν]
  have hZ : d.Zdir = d'.Zdir := by
    funext j a
    simp only [RespData.Zdir, hmm j]
  have hS : d.S = d'.S := by simp only [RespData.S, hQ]
  have hu : d.u = d'.u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hB : d.B = d'.B := by simp only [RespData.B, hu, hC, hZ]
  have hgd : d.gd = d'.gd := by
    funext a
    simp only [RespData.gd, hC, hB, hmm a]
  refine ⟨hQ, by simp only [RespData.v, hS, hgd], ?_⟩
  rw [cleanRow_J0 d hm hβ0 hy, cleanRow_J0 d' hm' (hβ ▸ hβ0) (hν ▸ hy), hC, hβ, hν]

/-- `𝒬`, `v` and `J₀/𝔪` of the data of §17.2 are those of the base data. -/
private theorem cleanRow_transfer {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (hν : ∀ x, 0 < (ν x).im) :
    (clData E u γ Y p ν).Qd = (baseData (hopping l) E γ Y p ν).Qd ∧
      (clData E u γ Y p ν).v = (baseData (hopping l) E γ Y p ν).v ∧
      (clData E u γ Y p ν).J 0 / (clData E u γ Y p ν).m =
        (baseData (hopping l) E γ Y p ν).J 0 / (baseData (hopping l) E γ Y p ν).m := by
  refine cleanRow_indep (by rw [cleanRow_edge]) (by rw [cleanRow_edge])
    (by rw [cleanRow_edge]) ?_ ?_ ?_ ?_
  · change 0 < u / Y
    exact div_pos hu hY
  · change 0 < 1 / (γ * Y)
    positivity
  · change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  · intro x
    change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hν x) hY

/-- A state of a branch of §17.2 is a state of the base branch of the hopping matrix. -/
private theorem cleanRow_state {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (h : BranchState E γ Y a C₀ 𝔟 ν U p) : BranchState' (hopping l) E γ Y a C₀ 𝔟 ν U p := by
  obtain ⟨hγ, hY, h𝔟, ⟨hU, hc, hr⟩, hp, hinv, hsize⟩ := h
  have e : baseBranch (hopping l) E γ Y ν p = branchCl E γ Y ν p := by
    simp only [baseBranch, branchCl, baseData, Anderson2D.Evol.clData, cleanRow_respHam]
  refine ⟨Anderson2D.Probe.realSym_hopping, hγ, hY, h𝔟, ⟨hU, hc, fun q hq => ?_⟩, hp,
    by rw [e]; exact hinv, by rw [e]; exact hsize⟩
  rw [cleanRow_respHam]
  exact hr q hq

/-- The data of §17.2 at a positive root are a root state, for `H = YH_ω` at the energy `YE`. -/
private theorem cleanRow_root {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ) (hY : 0 < Y)
    {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) : RootState (clData E u γ Y q ν) := by
  obtain ⟨hdet, hdiag, him⟩ := hr
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set d := clData E u γ Y q ν with hd
  have hβ : d.β = Y ^ 2 * remVar γ q.2 := rfl
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam q.1) E (remVar γ q.2) ν)⁻¹ := rfl
  have hν : d.ν = fun x => ν x / (Y : ℂ) := rfl
  have hP : fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) d.β d.ν =
      (Y : ℂ) • fieldPencil (respHam q.1) E (remVar γ q.2) ν := by
    rw [hβ, hν]
    ext x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
    · simp [fieldPencil, h]
  have hinv : (fieldPencil ((Y : ℂ) • respHam q.1) (Y * E) d.β d.ν)⁻¹ = d.G := by
    rw [hP, hG]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _)), div_pos hu hY,
    (Y : ℂ) • respHam q.1, Y * E, ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_⟩,
    ⟨?_, fun x => ?_, fun x => ?_⟩, hinv.symm⟩
  · simp [Complex.mul_im, gen_real q.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv, hG, hν, Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · rw [hν]
    simp only [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- At a root state the rows of `|𝒬|` sum to `1`, by the Ward identity (§17.3). -/
private theorem cleanRow_rootRows (d : RespData l) (hd : RootState d) (x : Site l) :
    ∑ z, ‖d.Qd x z‖ = 1 := by
  obtain ⟨hβ, hm, H, E, hH, hroot, hG⟩ := hd
  obtain ⟨hc, -, hrow⟩ := Anderson2D.Evol.typicalImproveSteps_wardC hH.1 hH.2 d hm hβ hroot hG
  exact cleanRow_Qrow d hm hc (fun w => hroot.2.2 w) hrow x

omit [NeZero l] in
/-- A matrix with absolute row sum `1` contracts the supremum norm on that row. -/
private theorem cleanRow_contract {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℂ} {x : ι}
    (hQ : ∑ z, ‖Q x z‖ = 1) {w : ι → ℂ} {t : ℝ} (hw : ∀ z, ‖w z‖ ≤ t) :
    ‖(Q *ᵥ w) x‖ ≤ t := by
  simp only [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z, ‖Q x z * w z‖ ≤ ∑ z, ‖Q x z‖ * t := Finset.sum_le_sum fun z _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hw z) (norm_nonneg _)
    _ = t := by rw [← Finset.sum_mul, hQ, one_mul]

end Data

/-- The row at time zero (§17.3): `‖𝒬1‖_∞ ≤ C/u`, from `|γF_n′(z₀)| ≤ C/u`. -/
theorem edgeRow_zero {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ} (hc : 0 < c)
    (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) (x : Site L) :
    ‖((clData (l := L) E u γ m.im (0, 0) (fun _ => m)).Qd *ᵥ fun _ => 1) x‖ ≤ C / u := by
  obtain ⟨hγ, -, -, -, -, -, -, -, hFR⟩ := h.base
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  set d := clData (l := L) E u γ m.im (0, 0) (fun _ => m) with hd
  have hfp := (typicalImproveSteps_freePencil E γ hγ m hFR).1
  have hr0 : remVar γ 0 = γ := by simp [remVar]
  have hβ : d.β = m.im ^ 2 * γ := by simp only [hd, clData, hr0]
  have hG : d.G = ((m.im⁻¹ : ℝ) : ℂ) • freeKernel L (freeZ γ E m) := by
    simp only [hd, clData, freeZ]
    rw [hfp]
  have hν : ∀ w, (d.ν w).im = 1 := fun w => by
    simp only [hd, clData]
    rw [Complex.div_ofReal_im, div_self hY.ne']
  have hQ : ∀ a b, d.Qd a b = (γ : ℂ) * freeKernel L (freeZ γ E m) a b ^ 2 := fun a b => by
    have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    rw [cleanRow_Qd]
    simp only [of_apply, hν, hβ, hG, Matrix.smul_apply, smul_eq_mul, div_one]
    push_cast
    field_simp
  have htr : ∀ b, freeKernel L (freeZ γ E m) x b = freeKernel L (freeZ γ E m) 0 (b - x) := by
    intro b
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  have hph : ∀ y : Site L, phase L 0 y = 1 := fun y => by
    simp [phase, AddChar.map_zero_eq_one]
  have e : (d.Qd *ᵥ fun _ => 1) x = freeQhat L γ (freeZ γ E m) 0 := by
    simp only [mulVec, dotProduct, mul_one, hQ, freeQhat, hph, htr]
    exact Equiv.sum_comp (Equiv.subRight x)
      (fun b => (γ : ℂ) * freeKernel L (freeZ γ E m) 0 b ^ 2)
  rw [e]
  exact h.free.deriv_le

/-- The row at a node (§17.3), `b = 𝒬1`, `ε = J₀/K ≤ 1`: the drift is `(𝒬 − I)b` up to
`C₂(1 + log u)(‖v‖_∞ + √ε)` in the supremum norm, and the bracket of each entry is at most
`C₂ε^{2/3}`. -/
theorem edgeRow_node (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₂ u₁ : ℝ, 0 < C₂ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E u γ m.im p ν₀
    let ε := d.J 0 / d.m
    let b := d.Qd *ᵥ fun _ => 1
    let F := comparisonNode_fn E u γ m.im ρ (fun d => diagonal (d.Qd *ᵥ fun _ => 1)) ν₀
    ε ≤ 1 → ∀ x : Site L,
      ‖genM γ F p x x - ((d.Qd *ᵥ b) x - b x)‖ ≤
        C₂ * (1 + Real.log u) * (supNorm d.v + Real.sqrt ε) ∧
      ∑ y, ‖noiseM γ F p y x x‖ ^ 2 ≤ C₂ * ε ^ (2 / 3 : ℝ) := by
  obtain ⟨u₀, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hm1]
    linarith [min_le_left 1 c]
  have ha : 0 < 4 * B₀ + 10 := by linarith
  obtain ⟨CW, hCW, hfacts⟩ := loc_facts (4 / min 1 c) (4 * B₀ + 10) hCa ha
  set K1 := 6 + 7 * CW + 2 * Real.sqrt CW + 2 * Real.sqrt (8 * CW * (1 + CW)) with hK1
  set K2 := 16 * (4 / min 1 c) ^ 2 + 8 * CW with hK2
  have hK10 : 0 < K1 := by
    have := Real.sqrt_nonneg CW
    have := Real.sqrt_nonneg (8 * CW * (1 + CW))
    rw [hK1]
    linarith
  refine ⟨max K1 K2, max u₀ 3, lt_max_of_lt_left hK10,
    fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar => ?_⟩
  intro ρ d ε b F hε x
  have huu : u₀ ≤ u := (le_max_left _ _).trans hu
  have hu3 : 3 ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨hγ, -⟩ := h.base
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  obtain ⟨hst, hνp, -⟩ := hbr u γ 𝔟 huu L E m h p ν₀ hs0 hsT hmar
  set ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (contStep E γ ρ q ν₀).getD 0 with hνdef
  change BranchState E γ m.im (4 * B₀ + 10) (4 / min 1 c) u ν _ p at hst
  change ν p = ν₀ at hνp
  have hst' := cleanRow_state hst
  obtain ⟨hRS, -, -, -, hbrn, hpU, -⟩ := hst'
  set dl := baseBranch (hopping L) E γ m.im ν p with hdl
  obtain ⟨hm, hc', hsym, hop, -, hrow, hdet, hS, hu', hB, hM, hJ, hε0⟩ :=
    hfacts L (hopping L) E γ m.im u ν _ p (cleanRow_state hst)
  rw [← hdl] at hm hc' hsym hop hrow hdet hS hu' hB hM hJ hε0
  have hy' : ∀ w, 0 < dl.y w := (loc_wardU hRS hγ hY hbrn hpU).2.2
  have hpos : ∀ w, 0 < (ν₀ w).im := fun w => by
    have := (hbrn.2.2 p hpU).2.2 w
    rwa [hνp] at this
  have hdlb : dl = baseData (hopping L) E γ m.im p ν₀ := by
    rw [hdl]
    change baseData (hopping L) E γ m.im p (ν p) = _
    rw [hνp]
  obtain ⟨hQdl, hvdl, hεdl⟩ := cleanRow_transfer (E := E) hu0 hγ hY p ν₀ hpos
  rw [← hdlb] at hQdl hvdl hεdl
  change d.Qd = dl.Qd at hQdl
  change d.v = dl.v at hvdl
  change ε = dl.J 0 / dl.m at hεdl
  have hFx : (fun q => F q x x) = fun q =>
      ∑ z, (baseBranch (hopping L) E γ m.im ν q).Qd x z := by
    funext q
    change (diagonal ((clData E u γ m.im q (ν q)).Qd *ᵥ fun _ => 1) :
      Matrix (Site L) (Site L) ℂ) x x = _
    rw [diagonal_apply_eq, cleanRow_Qedge]
    simp only [baseBranch, mulVec, dotProduct, mul_one]
  have QC := fun z => cleanRow_Qcalc (cleanRow_state hst) x z
  have hε0' : 0 ≤ ε := by rw [hεdl]; exact hε0
  have hsq : ε ≤ Real.sqrt ε := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsup : ∀ w, ‖dl.v w‖ ≤ supNorm dl.v := fun w =>
    le_ciSup (f := fun w => ‖dl.v w‖) (Finite.bddAbove_range _) w
  have hsup0 : 0 ≤ supNorm dl.v := Real.iSup_nonneg fun w => norm_nonneg _
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  constructor
  · have e1 : genM γ F p x x = gen γ (fun q => F q x x) p := by simp only [genM, of_apply]
    have e2 : gen γ (fun q => F q x x) p =
        ∑ z, (-dl.Qd x z + (dl.Qd * dl.Qd) x z + rowCoeff_RQ dl x z) := by
      rw [hFx, cleanRow_gen_sum γ _ (fun z => (QC z).1)]
      exact Finset.sum_congr rfl fun z _ => (QC z).2.2
    have e3 : (d.Qd *ᵥ b) x - b x = ∑ z, (-dl.Qd x z + (dl.Qd * dl.Qd) x z) := by
      change (d.Qd *ᵥ (d.Qd *ᵥ fun _ => 1)) x - (d.Qd *ᵥ fun _ => 1) x = _
      rw [hQdl, mulVec_mulVec, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp only [mulVec, dotProduct, mul_one]
      ring
    have e4 : genM γ F p x x - ((d.Qd *ᵥ b) x - b x) = ∑ z, rowCoeff_RQ dl x z := by
      rw [e1, e2, e3, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    set s := CW * ε with hs
    set t := 2 * (supNorm dl.v + CW * Real.sqrt ε) with ht
    have ht0 : 0 ≤ t := by positivity
    have hVc : OpNormLe dl.Vc t := by
      have h1 := loc_op_add (s := supNorm dl.v) (t := CW * Real.sqrt (dl.J 0 / dl.m)) hsup0
        (by positivity) (loc_op_diag dl.v) hB
      rw [ht, hεdl]
      exact h1
    have hR := cleanRow_Rrow dl (s := s) (t := t) (Vs := supNorm dl.v) hm hc' hy' hsym hop hrow
      hdet (fun w => by rw [hs, hεdl]; exact hu' w) ht0
      (cleanRow_Arow dl hop hrow hVc) hsup x
    have h1 : Real.sqrt s = Real.sqrt CW * Real.sqrt ε := by rw [hs, Real.sqrt_mul hCW.le]
    have h2 : Real.sqrt (8 * s * (1 + s)) ≤ Real.sqrt (8 * CW * (1 + CW)) * Real.sqrt ε := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [hs]
      have : 0 ≤ CW * ε := mul_nonneg hCW.le hε0'
      have : CW * ε ≤ CW := mul_le_of_le_one_right hCW.le hε
      calc 8 * (CW * ε) * (1 + CW * ε) ≤ 8 * (CW * ε) * (1 + CW) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 8 * CW * (1 + CW) * ε := by ring
    have h3 : s ≤ CW * Real.sqrt ε := mul_le_mul_of_nonneg_left hsq hCW.le
    have hbound : ‖∑ z, rowCoeff_RQ dl x z‖ ≤ K1 * (supNorm dl.v + Real.sqrt ε) := by
      refine (norm_sum_le _ _).trans (hR.trans ?_)
      have h4 : 0 ≤ (7 * CW + 2 * Real.sqrt CW + 2 * Real.sqrt (8 * CW * (1 + CW))) *
          supNorm dl.v := by positivity
      rw [h1, ht, hK1]
      nlinarith
    rw [e4, hvdl]
    refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc K1 = K1 * 1 := (mul_one _).symm
      _ ≤ max K1 K2 * (1 + Real.log u) :=
          mul_le_mul (le_max_left _ _) (by linarith) zero_le_one
            (hK10.le.trans (le_max_left _ _))
  · have e1 : ∀ y, noiseM γ F p y x x = ∑ z, rowCoeff_nQ dl y x z := fun y => by
      have h1 : noiseM γ F p y x x = noiseCoef γ (fun q => F q x x) p y := by
        simp only [noiseM, of_apply]
      rw [h1, hFx, cleanRow_nz_sum γ _ (fun z => (QC z).1)]
      exact Finset.sum_congr rfl fun z _ => (QC z).2.1 y
    have h1 := cleanRow_noise dl (s := CW * ε) (W := 1) hm hc' hy' hrow hS
      (fun w => by rw [hεdl]; exact hu' w) hM hJ hε0 x (fun _ => 1) (fun _ => by simp)
    rw [← hεdl] at h1
    simp only [mul_one, one_pow] at h1
    simp only [e1]
    refine h1.trans ?_
    have h23 : ε ≤ ε ^ (2 / 3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' hε0' hε (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have h5 : 8 * (CW * ε) ≤ 8 * CW * ε ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h23 (by positivity : (0 : ℝ) ≤ 8 * CW)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K1 K2)
      (Real.rpow_nonneg hε0' _))
    rw [hK2]
    linarith

/-- `‖𝒬^j1‖_∞ ≤ ‖𝒬1‖_∞` for `j ≥ 1` at a root state, because the moduli of the entries of `𝒬` are at
most those of `𝒫`, whose rows sum to one (§17.3). -/
theorem edgeRow_pow {L : ℕ} [NeZero L] (d : RespData L) (hd : RootState d) {t : ℝ}
    (h : ∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ t) (j : ℕ) (hj : 1 ≤ j) (x : Site L) :
    ‖(d.Qd ^ j *ᵥ fun _ => 1) x‖ ≤ t := by
  induction j, hj using Nat.le_induction generalizing x with
  | base =>
    rw [pow_one]
    exact h x
  | succ j _ ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact cleanRow_contract (cleanRow_rootRows d hd x) ih

/-! ### The sizes on the clean stage (§17.3) -/

section Numerics

/-- A term `A u^{−e}` is at most a quarter of `u^{−0.3}` when `4A ≤ u^{e−0.3}`. -/
private theorem cleanRow_quarter {u A e : ℝ} (hu : 0 < u) (h : 4 * A ≤ u ^ (e - 0.3)) :
    A * u ^ (-e) ≤ u ^ (-(0.3 : ℝ)) / 4 := by
  have h1 : u ^ (e - 0.3) * u ^ (-e) = u ^ (-(0.3 : ℝ)) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have h2 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hu.le (-e))
  rw [h1] at h2
  linarith

/-- The inequalities between powers of `u` used on the clean stage of §17.3, for all large `u`. -/
private theorem cleanRow_numerics (C C₂ C₃ K B DS : ℝ) (hB : 40 < B) (hDS : 0 < DS) :
    ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u →
      1 ≤ u ∧ K ≤ u ∧ 1 ≤ Real.log u ∧ Real.log u ≤ u ^ (0.001 : ℝ) ∧
      4 * C ≤ u ^ (0.0067 : ℝ) ∧
      C / u + (1 + 2 * Real.log u) * (4 * u ^ (-(0.32 : ℝ))) +
        4 * C₂ * C₃ * Real.log u ^ 3 * u ^ (-(0.495 : ℝ)) + 3 / u ≤ u ^ (-(0.3 : ℝ)) ∧
      2 * C₂ ≤ u ^ (0.009 : ℝ) ∧ 12 * u ^ (2 * B + 2 + DS) ≤ Real.exp (u ^ (0.01 : ℝ)) := by
  have hpow : ∀ (s K : ℝ), 0 < s → ∀ᶠ u : ℝ in atTop, K ≤ u ^ s := fun s K hs =>
    (tendsto_rpow_atTop hs).eventually_ge_atTop K
  have hlog : ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ (0.001 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).bound one_pos
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with u hu h1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
    exact hu
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop (max (max K 1) (Real.exp 1)), hlog,
    hpow 0.0067 (4 * C) (by norm_num), hpow 0.7 (4 * C) (by norm_num),
    hpow 0.019 48 (by norm_num), hpow 0.192 (16 * C₂ * C₃) (by norm_num),
    hpow 0.7 12 (by norm_num), hpow 0.009 (2 * C₂) (by norm_num),
    hpow 0.009 (Real.log 12 + (2 * B + 2 + DS)) (by norm_num)]
    with u hu hl h67 h70 h19 h192 h12 h9 h9'
  have hK : K ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have h1 : 1 ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have hΛ1 : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact (le_max_right _ _).trans hu
  have hsmall : (1 : ℝ) ≤ u ^ (0.001 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  refine ⟨h1, hK, hΛ1, hl, h67, ?_, h9, ?_⟩
  · have T1 : C / u ≤ u ^ (-(0.3 : ℝ)) / 4 := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      refine cleanRow_quarter hu0 ?_
      rw [show (1 : ℝ) - 0.3 = 0.7 by norm_num]
      exact h70
    have T2 : (1 + 2 * Real.log u) * (4 * u ^ (-(0.32 : ℝ))) ≤ u ^ (-(0.3 : ℝ)) / 4 := by
      rw [show (1 + 2 * Real.log u) * (4 * u ^ (-(0.32 : ℝ))) =
        (4 * (1 + 2 * Real.log u)) * u ^ (-(0.32 : ℝ)) by ring]
      refine cleanRow_quarter hu0 ?_
      have e : u ^ ((0.32 : ℝ) - 0.3) = u ^ (0.019 : ℝ) * u ^ (0.001 : ℝ) := by
        rw [← Real.rpow_add hu0]
        norm_num
      rw [e]
      calc 4 * (4 * (1 + 2 * Real.log u)) ≤ 48 * u ^ (0.001 : ℝ) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h19 (by positivity)
    have T3 : 4 * C₂ * C₃ * Real.log u ^ 3 * u ^ (-(0.495 : ℝ)) ≤ u ^ (-(0.3 : ℝ)) / 4 := by
      refine cleanRow_quarter hu0 ?_
      have e : u ^ ((0.495 : ℝ) - 0.3) = u ^ (0.192 : ℝ) * (u ^ (0.001 : ℝ)) ^ 3 := by
        rw [← Real.rpow_natCast (u ^ (0.001 : ℝ)) 3, ← Real.rpow_mul hu0.le,
          ← Real.rpow_add hu0]
        norm_num
      rw [e]
      have h3 : Real.log u ^ 3 ≤ (u ^ (0.001 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hl 3
      calc 4 * (4 * C₂ * C₃ * Real.log u ^ 3) = (16 * C₂ * C₃) * Real.log u ^ 3 := by ring
        _ ≤ _ := mul_le_mul h192 h3 (pow_nonneg (by linarith) 3) (by positivity)
    have T4 : 3 / u ≤ u ^ (-(0.3 : ℝ)) / 4 := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      refine cleanRow_quarter hu0 ?_
      rw [show (1 : ℝ) - 0.3 = 0.7 by norm_num]
      linarith
    linarith
  · have hx : 0 ≤ 2 * B + 2 + DS := by linarith
    have h12' : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
    have e : 12 * u ^ (2 * B + 2 + DS) =
        Real.exp (Real.log 12 + Real.log u * (2 * B + 2 + DS)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hu0]
    rw [e, Real.exp_le_exp]
    have e2 : u ^ (0.01 : ℝ) = u ^ (0.009 : ℝ) * u ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hu0]
      norm_num
    rw [e2]
    calc Real.log 12 + Real.log u * (2 * B + 2 + DS)
        ≤ (Real.log 12 + (2 * B + 2 + DS)) * u ^ (0.001 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hl hx
          have := mul_le_mul_of_nonneg_left hsmall h12'
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h9' (by positivity)

end Numerics

/-! ### Derivative bounds of `(𝒬1)_x` on a ball of states (§17.3) -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

private theorem cleanRow_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ‖L‖ ≤ 1) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact (mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) zero_le_one).trans_eq (one_mul T)

private theorem cleanRow_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have e : (fun q => f q + g q) = f + g := rfl
  rw [e, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

private theorem cleanRow_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := cleanRow_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

private theorem cleanRow_inv_derivs {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : δ ≤ t) {i : ℕ}
    (hi : i ≤ 3) :
    ‖iteratedFDerivWithin ℝ i (fun t : ℝ => t⁻¹) (Set.Ici δ) t‖ ≤ 6 * δ⁻¹ ^ 4 := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  have hca : ContDiffAt ℝ i (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ ht0.ne'
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici δ) hca ht,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
  have e : (fun t : ℝ => t⁻¹) = Inv.inv := rfl
  rw [e, iter_deriv_inv (𝕜 := ℝ) i t, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast, Real.norm_eq_abs, abs_of_pos (zpow_pos ht0 _)]
  have hf : (i.factorial : ℝ) ≤ 6 := by
    have : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    exact_mod_cast this.trans (by decide)
  have hz : t ^ (-1 - i : ℤ) ≤ δ⁻¹ ^ 4 := by
    have e' : t ^ (-1 - i : ℤ) = (t ^ (i + 1))⁻¹ := by
      rw [show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
        zpow_natCast]
    rw [e']
    have h1 : δ ^ (i + 1) ≤ t ^ (i + 1) := pow_le_pow_left₀ hδ.le ht _
    have h2 : (t ^ (i + 1))⁻¹ ≤ (δ ^ (i + 1))⁻¹ := inv_anti₀ (by positivity) h1
    have h3 : (δ ^ (i + 1))⁻¹ = δ⁻¹ ^ (i + 1) := by rw [inv_pow]
    have h4 : δ⁻¹ ^ (i + 1) ≤ δ⁻¹ ^ 4 :=
      pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hδ, hδ1⟩) (by omega)
    linarith
  exact mul_le_mul hf hz (zpow_pos ht0 _).le (by norm_num)

/-- The cap of the inverse of a real function bounded below by `δ ∈ (0, 1]`. -/
private theorem cleanRow_cap_inv {U : Set E'} (hU : IsOpen U) {f : E' → ℝ} {T δ : ℝ}
    (hf : branchStep_cap U f T) (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlow : ∀ q ∈ U, δ ≤ f q) :
    branchStep_cap U (fun q => (f q)⁻¹) (36 * T ^ 3 * δ⁻¹ ^ 4) := by
  have hne : ∀ q ∈ U, f q ≠ 0 := fun q hq => (lt_of_lt_of_le hδ (hlow q hq)).ne'
  have hc : ContDiffOn ℝ 3 (fun q => (f q)⁻¹) U := hf.2.1.inv hne
  refine ⟨by positivity, hc, fun q hq j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j hU hq]
  have hg : ContDiffOn ℝ 3 (fun t : ℝ => t⁻¹) (Set.Ici δ) := fun t ht =>
    (contDiffAt_inv ℝ (lt_of_lt_of_le hδ ht).ne').contDiffWithinAt
  have hst : Set.MapsTo f U (Set.Ici δ) := fun q hq => hlow q hq
  have h := norm_iteratedFDerivWithin_comp_le (g := fun t : ℝ => t⁻¹) (f := f) (n := j) (s := U)
    (t := Set.Ici δ) (x := q) (N := 3) hg hf.2.1 (by exact_mod_cast hj) (uniqueDiffOn_Ici δ)
    hU.uniqueDiffOn hst hq (C := 6 * δ⁻¹ ^ 4) (D := T)
    (fun i hi => cleanRow_inv_derivs hδ hδ1 (hlow q hq) (hi.trans hj))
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

/-- Derivative bounds of `∑_z A_z y_z / y_x`, `y = Im ν`, on a convex ball around `p`, from the
derivative bounds of `A` and `ν` and the values at `p`. -/
private theorem cleanRow_caps {ι : Type*} [Fintype ι] {W : Set E'} (hWo : IsOpen W)
    (hWc : Convex ℝ W) {p : E'} (hp : p ∈ W) {K r : ℝ} (hK : 0 ≤ K)
    (hr : ∀ q ∈ W, ‖q - p‖ ≤ r) (hKr : K * r ≤ 1 / 4) (A ν : ι → E' → ℂ)
    (hA : ∀ z, ContDiffOn ℝ 3 (A z) W) (hν : ∀ z, ContDiffOn ℝ 3 (ν z) W)
    (hAd : ∀ z, ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (A z) q‖ ≤ K)
    (hνd : ∀ z, ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (ν z) q‖ ≤ K)
    (hA0 : ∀ z, ‖A z p‖ ≤ 4) (hy0 : ∀ z, 1 / 2 ≤ (ν z p).im ∧ (ν z p).im ≤ 2) (x : ι) :
    branchStep_cap W (fun q => ∑ z, A z q * (((ν z q).im : ℝ) : ℂ) *
      ((((ν x q).im)⁻¹ : ℝ) : ℂ)) (Fintype.card ι * (589824 * (K + 5) ^ 5)) := by
  have hmvt : ∀ f : E' → ℂ, ContDiffOn ℝ 3 f W →
      (∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ K) →
      ∀ q ∈ W, ‖f q - f p‖ ≤ 1 / 4 := by
    intro f hf hfd q hq
    have h1 := hWc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := K)
      (fun w hw => (hf.contDiffAt (hWo.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw => by
        have := hfd w hw 1 (Finset.mem_Icc.2 ⟨le_rfl, by norm_num⟩)
        rwa [norm_iteratedFDeriv_one] at this) hp hq
    exact h1.trans ((mul_le_mul_of_nonneg_left (hr q hq) hK).trans hKr)
  have hAcap : ∀ z, branchStep_cap W (A z) (K + 5) := fun z => by
    refine ⟨by linarith, hA z, fun q hq j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      have h1 := hmvt (A z) (hA z) (hAd z) q hq
      have h2 := norm_le_norm_add_norm_sub' (A z q) (A z p)
      linarith [hA0 z]
    · exact (hAd z q hq j (Finset.mem_Icc.2 ⟨hj0, hj⟩)).trans (by linarith)
  have hyb : ∀ z, ∀ q ∈ W, 1 / 4 ≤ (ν z q).im ∧ |(ν z q).im| ≤ 9 / 4 := by
    intro z q hq
    have h1 := hmvt (ν z) (hν z) (hνd z) q hq
    have h2 : |(ν z q).im - (ν z p).im| ≤ 1 / 4 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans h1
    have h3 := abs_le.1 h2
    have h4 := hy0 z
    refine ⟨by linarith [h3.1], abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩⟩
  have hycap : ∀ z, branchStep_cap W (fun q => (ν z q).im) (K + 5) := fun z => by
    have h0 : branchStep_cap W (fun q => Complex.imCLM (ν z q)) (K + 5) := by
      have hc : ContDiffOn ℝ 3 (fun q => Complex.imCLM (ν z q)) W :=
        Complex.imCLM.contDiff.comp_contDiffOn (hν z)
      refine ⟨by linarith, hc, fun q hq j hj => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Complex.imCLM_apply]
        exact (hyb z q hq).2.trans (by linarith)
      · have hca : ContDiffAt ℝ 3 (ν z) q := (hν z).contDiffAt (hWo.mem_nhds hq)
        refine (Complex.imCLM.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
        have hL : ‖Complex.imCLM‖ ≤ 1 := Complex.imCLM.opNorm_le_bound zero_le_one fun w => by
          rw [one_mul]
          exact Complex.abs_im_le_norm w
        exact (mul_le_mul hL (hνd z q hq j (Finset.mem_Icc.2 ⟨hj0, hj⟩)) (norm_nonneg _)
          zero_le_one).trans (by linarith)
    exact h0
  have hcast : ∀ (f : E' → ℝ) (T : ℝ), branchStep_cap W f T →
      branchStep_cap W (fun q => ((f q : ℝ) : ℂ)) T := fun f T hf =>
    cleanRow_cap_clm hWo hf Complex.ofRealCLM
      (Complex.ofRealCLM.opNorm_le_bound zero_le_one fun t => by simp)
  have hinv : branchStep_cap W (fun q => ((ν x q).im)⁻¹) (9216 * (K + 5) ^ 3) := by
    refine be_cap_mono (cleanRow_cap_inv hWo (hycap x) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num) (fun q hq => (hyb x q hq).1)) (le_of_eq ?_)
    norm_num
    ring
  refine cleanRow_cap_sum hWo Finset.univ fun z _ => ?_
  have h1 := be_cap_mul hWo (hAcap z) (hcast _ _ (hycap z))
  have h2 := be_cap_mul hWo h1 (hcast _ _ hinv)
  exact be_cap_mono h2 (le_of_eq (by ring))

end Caps

/-! ### One grid step (§17.3) -/

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One grid step of an entry of a matrix function of the state that is `C³` on the step ball with
derivatives at most `K`: drift, first-order term and second-order chaos term, up to
`3VK(‖ΔZ‖³ + Δs^{3/2})`, `V = l²`. -/
private theorem cleanRow_taylor (g : GridNodes n) {γ r K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hr1 : r ≤ 1) (hK : 0 ≤ K) {ω : GridSpace (Site l) n Ωs} {k : ℕ} (hk : k < n)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {a b : Site l}
    (hF : ContDiffOn ℝ 3 (fun q => F q a b)
      {q | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r})
    (hFb : ∀ q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - gridX g γ k ω‖ + |q.2 - gridTime g k| < r},
      ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q => F q a b) q‖ ≤ K)
    (hball : ‖gridX g γ (k + 1) ω - gridX g γ k ω‖ + (gridTime g (k + 1) - gridTime g k) < r) :
    ‖F (gridX g γ (k + 1) ω, gridTime g (k + 1)) a b - F (gridX g γ k ω, gridTime g k) a b -
        ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) *
          genM γ F (gridX g γ k ω, gridTime g k) a b -
        (∑ y, ((gridX g γ (k + 1) ω - gridX g γ k ω) y : ℂ) *
          comparisonStep_lin F (gridX g γ k ω, gridTime g k) y a b) -
        ((g.stepVarN γ k / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω k y : ℂ)) ⬝ᵥ
          (comparisonStep_quad F (gridX g γ k ω, gridTime g k) a b *ᵥ
            fun y => (drawAt ω k y : ℂ)) -
          (comparisonStep_quad F (gridX g γ k ω, gridTime g k) a b).trace)‖ ≤
      3 * (l : ℝ) ^ 2 * K * (‖gridX g γ (k + 1) ω - gridX g γ k ω‖ ^ 3 +
        (gridTime g (k + 1) - gridTime g k) ^ (3 / 2 : ℝ)) := by
  set p : (Site l → ℝ) × ℝ := (gridX g γ k ω, gridTime g k) with hp
  set q : (Site l → ℝ) × ℝ := (gridX g γ (k + 1) ω, gridTime g (k + 1)) with hq
  set ΔZ := gridX g γ (k + 1) ω - gridX g γ k ω with hΔZ
  set Δs := gridTime g (k + 1) - gridTime g k with hΔs
  set w : Site l → ℂ := fun y => (drawAt ω k y : ℂ) with hw
  set H := comparisonStep_quad F p a b with hH
  set W : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < r} with hW
  obtain ⟨hWo, hWc⟩ := tsEvent_W p r
  obtain ⟨hv0, hvle, hvsub⟩ := tsEvent_stepVar g hγ0 k
  have hs0 : 0 ≤ p.2 := tsEvent_time_nonneg g k
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := tsEvent_V1
  have hΔs0 : 0 ≤ Δs := sub_nonneg.mpr (tsEvent_time_mono g (Nat.le_succ k))
  have hr0 : 0 < r := lt_of_le_of_lt (add_nonneg (norm_nonneg _) hΔs0) hball
  have hpW : p ∈ W := by
    simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
    exact hr0
  have hqW : q ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    have e : |q.2 - p.2| = Δs := abs_of_nonneg hΔs0
    rw [e]
    exact hball
  have hΔs1 : q.2 - p.2 ≤ 1 := by
    have := norm_nonneg ΔZ
    change Δs ≤ 1
    linarith
  have hv : |g.stepVarN γ k - remVar γ p.2 * (q.2 - p.2)| ≤ remVar γ p.2 * (q.2 - p.2) ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hvsub
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := q) (γ := γ)
    (K := K) (v := g.stepVarN γ k) hWo hWc hF hpW hqW
    (fun r hr => ⟨hFb r hr 2 (by simp), hFb r hr 3 (by simp)⟩) hγ0 hΔs0 hΔs1 hv
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) =
      ∑ y, (ΔZ y : ℂ) * comparisonStep_lin F p y a b := by
    change fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 ΔZ = _
    conv_lhs => rw [← Finset.univ_sum_single ΔZ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y (ΔZ y) = ΔZ y • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have hZ : ΔZ = fun y => Real.sqrt (g.stepVarN γ k) * drawAt ω k y := gridX_succ_sub g γ k hk ω
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => q.1 - p.1) =
      (g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) := by
    change iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => ΔZ) = _
    rw [iteratedFDeriv_two_apply, tsEvent_bilin, hZ]
    simp only [dotProduct, mulVec, Finset.mul_sum, H, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, w]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have hs : ((Real.sqrt (g.stepVarN γ k) : ℝ) : ℂ) * (Real.sqrt (g.stepVarN γ k) : ℝ) =
        (g.stepVarN γ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
    push_cast
    linear_combination (↑(drawAt ω k y) * ↑(drawAt ω k y') *
      (fderiv ℝ (fderiv ℝ fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)) (Pi.single y' 1)) * hs
  have e6 : H.trace = ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
      (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, H, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have hcard := tsEvent_card (l := l)
  have hβ1 : remVar γ p.2 ≤ 1 := by
    simp only [remVar]
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-p.2)]
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ0 (Real.exp_pos _).le
  have hR : 0 ≤ ‖ΔZ‖ ^ 3 + Δs ^ (3 / 2 : ℝ) := by positivity
  have hKK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ 3 * (l : ℝ) ^ 2 * K := by
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ hK
    nlinarith
  have eΔ : ((q.2 - p.2 : ℝ) : ℂ) = (Δs : ℂ) := rfl
  rw [eΔ] at ht
  calc _ = ‖F q a b - F p a b - (Δs : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (q.1 - p.1) -
        (1 / 2 : ℂ) * ((g.stepVarN γ k : ℂ) * (w ⬝ᵥ (H *ᵥ w)) -
          (g.stepVarN γ k : ℂ) * ∑ y, iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1
            (fun _ => Pi.single y 1))‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := ht
    _ ≤ _ := mul_le_mul_of_nonneg_right hKK hR

/-- The data of §17.2 at a node with `s ≤ log u`: the continuation from `ν₀` is `ν₀`, the data are
a root state, `1/2 ≤ y ≤ 2`, and `β|G|² ≤ 4` entrywise. -/
private theorem cleanRow_nodeData {E u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) {m : ℂ}
    (hY : 0 < m.im) {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} {ρ a C₀ : ℝ}
    {U : Set ((Site l → ℝ) × ℝ)}
    (hst : BranchState E γ m.im a C₀ u (fun q => (contStep E γ ρ q ν₀).getD 0) U p)
    (hνp : (contStep E γ ρ p ν₀).getD 0 = ν₀)
    (hy : ∀ x, 1 / 2 ≤ (clData E u γ m.im p ν₀).y x ∧ (clData E u γ m.im p ν₀).y x ≤ 2) :
    RootState (clData E u γ m.im p ν₀) ∧
      ∀ x z, ‖analyticQ (clData E u γ m.im p ν₀).G (clData E u γ m.im p ν₀).β x z‖ ≤ 4 := by
  obtain ⟨-, -, -, ⟨-, -, hr⟩, hp, -, -⟩ := hst
  have hroot := hr p hp
  simp only [hνp] at hroot
  have hRS := cleanRow_root (u := u) hu hγ hY hroot
  refine ⟨hRS, fun x z => ?_⟩
  set d := clData E u γ m.im p ν₀ with hd
  have h1 : ‖d.Qd x z‖ ≤ 1 := by
    have h2 := cleanRow_rootRows d hRS x
    have h3 := Finset.single_le_sum (f := fun z => ‖d.Qd x z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ z)
    linarith
  have hx := hy x
  have hz := hy z
  have hx0 : 0 < d.y x := by linarith [hx.1]
  have hz0 : 0 < d.y z := by linarith [hz.1]
  have e : analyticQ d.G d.β x z = d.Qd x z * ((d.y x / d.y z : ℝ) : ℂ) := by
    have e1 : d.Qd x z = (d.β : ℂ) * d.G x z ^ 2 * ((d.y z / d.y x : ℝ) : ℂ) := rfl
    have hx1 : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
    have hz1 : ((d.y z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz0.ne'
    rw [e1]
    simp only [analyticQ, of_apply]
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hz0.le)]
  have h4 : d.y x / d.y z ≤ 4 := by
    rw [div_le_iff₀ hz0]
    linarith [hx.2, hz.1]
  calc ‖d.Qd x z‖ * (d.y x / d.y z) ≤ 1 * 4 :=
        mul_le_mul h1 h4 (div_nonneg hx0.le hz0.le) zero_le_one
    _ = 4 := one_mul 4

end Step

/-! ### The recursion for `b = 𝒬1` on the grid (§17.3) -/

section Recursion

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The principal drift is `(Q − I)b` and `Q` is contractive in the supremum norm: a sequence with
`b_{k+1} = b_k + Δ_k((Q_k − I)b_k + e_k) + ξ_k + R_k` is bounded by its start, the drift errors,
the remainders and twice the largest partial sum of the noise. -/
private theorem cleanRow_recursion {ι : Type*} [Fintype ι] {n : ℕ} (b ξ e R : ℕ → ι → ℂ)
    (Q : ℕ → Matrix ι ι ℂ) (Δ ρ : ℕ → ℝ) {β e₀ M : ℝ}
    (hQ : ∀ k < n, ∀ x, ∑ z, ‖Q k x z‖ = 1) (hΔ : ∀ k < n, 0 ≤ Δ k ∧ Δ k ≤ 1)
    (hrec : ∀ k < n, ∀ x, b (k + 1) x =
      b k x + (Δ k : ℂ) * ((Q k *ᵥ b k) x - b k x + e k x) + ξ k x + R k x)
    (he : ∀ k < n, ∀ x, ‖e k x‖ ≤ e₀) (hR : ∀ k < n, ∀ x, ‖R k x‖ ≤ ρ k)
    (hM : ∀ k ≤ n, ∀ x, ‖∑ j ∈ Finset.range k, ξ j x‖ ≤ M) (h0 : ∀ x, ‖b 0 x‖ ≤ β) :
    ∀ k ≤ n, ∀ x, ‖b k x‖ ≤
      β + (∑ j ∈ Finset.range k, Δ j) * (2 * M + e₀) + (∑ j ∈ Finset.range k, ρ j) + M := by
  set N : ℕ → ι → ℂ := fun k x => ∑ j ∈ Finset.range k, ξ j x with hN
  have key : ∀ k ≤ n, ∀ x, ‖b k x - N k x‖ ≤
      β + (∑ j ∈ Finset.range k, Δ j) * (2 * M + e₀) + ∑ j ∈ Finset.range k, ρ j := by
    intro k
    induction k with
    | zero =>
      intro _ x
      simpa [hN] using h0 x
    | succ k ih =>
      intro hk x
      have hkn : k < n := hk
      have IH := ih hkn.le
      set α := β + (∑ j ∈ Finset.range k, Δ j) * (2 * M + e₀) + ∑ j ∈ Finset.range k, ρ j
        with hα
      set a : ι → ℂ := fun x => b k x - N k x with ha
      have eQ : (Q k *ᵥ b k) x = (Q k *ᵥ a) x + (Q k *ᵥ N k) x := by
        have e1 : b k = a + N k := by
          funext z
          simp only [ha, Pi.add_apply]
          ring
        rw [e1, mulVec_add, Pi.add_apply]
      have eN : N (k + 1) x = N k x + ξ k x := Finset.sum_range_succ (fun j => ξ j x) k
      have estep : b (k + 1) x - N (k + 1) x = ((1 - Δ k : ℝ) : ℂ) * a x +
          (Δ k : ℂ) * (Q k *ᵥ a) x +
          (Δ k : ℂ) * ((Q k *ᵥ N k) x - N k x + e k x) + R k x := by
        rw [hrec k hkn x, eN, eQ]
        simp only [ha]
        push_cast
        ring
      have h1 : ‖(Q k *ᵥ a) x‖ ≤ α := cleanRow_contract (hQ k hkn x) IH
      have h2 : ‖(Q k *ᵥ N k) x‖ ≤ M :=
        cleanRow_contract (hQ k hkn x) (fun z => hM k hkn.le z)
      have h3 : ‖(Q k *ᵥ N k) x - N k x + e k x‖ ≤ 2 * M + e₀ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (he k hkn x))
        have := hM k hkn.le x
        linarith
      have hΔ0 := (hΔ k hkn).1
      have hΔ1 : 0 ≤ 1 - Δ k := by linarith [(hΔ k hkn).2]
      have hn : ∀ (t : ℝ) (w : ℂ) (B : ℝ), 0 ≤ t → ‖w‖ ≤ B → ‖(t : ℂ) * w‖ ≤ t * B :=
        fun t w B ht hw => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
          exact mul_le_mul_of_nonneg_left hw ht
      rw [estep]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hn _ _ _ hΔ1 (IH x)) (hn _ _ _ hΔ0 h1)))
        (hn _ _ _ hΔ0 h3))) (hR k hkn x)).trans (le_of_eq ?_))
      simp only [Finset.sum_range_succ, hα]
      ring
  intro k hk x
  have h1 := key k hk x
  have h2 := hM k hk x
  have h3 := norm_le_norm_add_norm_sub' (b k x) (N k x)
  have h4 : ‖N k x‖ ≤ M := h2
  linarith

/-- A real-linear part of the noise terms of one grid step, in the form of the second-order Taylor
expansion, is a real Gaussian sum plus a real chaos. -/
private theorem cleanRow_incr_part (L : ℂ →ₗ[ℝ] ℝ) {v : ℝ} (w : Site l → ℝ) (lin : Site l → ℂ)
    (H : Matrix (Site l) (Site l) ℂ) :
    L ((∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * lin y) +
        ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace)) =
      Real.sqrt v * (∑ y, L (lin y) * w y) +
        v * (w ⬝ᵥ ((of fun y y' => L ((1 / 2 : ℂ) * H y y')) *ᵥ w) -
          Matrix.trace (of fun y y' => L ((1 / 2 : ℂ) * H y y'))) := by
  have e : (∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * lin y) +
      ((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace) =
      Real.sqrt v • (∑ y, w y • lin y) +
        v • ((∑ y, ∑ y', (w y * w y') • ((1 / 2 : ℂ) * H y y')) -
          (∑ y, (1 / 2 : ℂ) * H y y)) := by
    have e1 : Real.sqrt v • (∑ y, w y • lin y) =
        ∑ y, ((Real.sqrt v * w y : ℝ) : ℂ) * lin y := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [smul_smul, Complex.real_smul]
    have e2 : ∑ y, ∑ y', (w y * w y') • ((1 / 2 : ℂ) * H y y') =
        (1 / 2 : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ))) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Complex.real_smul]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      push_cast
      ring
    have e3 : ∑ y, (1 / 2 : ℂ) * H y y = (1 / 2 : ℂ) * H.trace := by
      rw [← Finset.mul_sum]
      rfl
    rw [e1, e2, e3, Complex.real_smul]
    push_cast
    ring
  have f1 : L (∑ y, w y • lin y) = ∑ y, L (lin y) * w y := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have f2 : L (∑ y, ∑ y', (w y * w y') • ((1 / 2 : ℂ) * H y y')) =
      w ⬝ᵥ ((of fun y y' => L ((1 / 2 : ℂ) * H y y')) *ᵥ w) := by
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have f3 : L (∑ y, (1 / 2 : ℂ) * H y y) =
      Matrix.trace (of fun y y' => L ((1 / 2 : ℂ) * H y y')) := by
    rw [map_sum]
    rfl
  rw [e, map_add, map_smul, map_smul, map_sub, f1, f2, f3, smul_eq_mul, smul_eq_mul]

/-- While the chaoses `∑v_j(g_{j,y}² − 1)` stay below `r²/16`, every step of the field is at most
`r/2`, and the sum of the third powers of the steps and of `Δs^{3/2}` is at most
`r(V + ∑Δs)`. -/
private theorem cleanRow_sizes {n : ℕ} (v Δ : ℕ → ℝ) (w : ℕ → Site l → ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hv : ∀ j < n, 0 ≤ v j ∧ v j ≤ Δ j)
    (hΔ : ∀ j < n, Δ j ≤ r ^ 2 / 8) (hvsum : ∑ j ∈ Finset.range n, v j ≤ 1)
    (hS : ∀ y, ∀ k ≤ n, |∑ j ∈ Finset.range k, v j * (w j y ^ 2 - 1)| < r ^ 2 / 16) :
    (∀ j < n, ‖fun y => Real.sqrt (v j) * w j y‖ ≤ r / 2) ∧
      ∑ j ∈ Finset.range n, (‖fun y => Real.sqrt (v j) * w j y‖ ^ 3 + Δ j ^ (3 / 2 : ℝ)) ≤
        r * ((Fintype.card (Site l) : ℝ) + ∑ j ∈ Finset.range n, Δ j) := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hsq : ∀ j < n, ∀ y, (Real.sqrt (v j) * w j y) ^ 2 = v j * w j y ^ 2 := fun j hj y => by
    rw [mul_pow, Real.sq_sqrt (hv j hj).1]
  have hstep : ∀ j < n, ∀ y, v j * w j y ^ 2 ≤ r ^ 2 / 4 := fun j hj y => by
    have h1 := abs_lt.1 (hS y (j + 1) hj)
    have h2 := abs_lt.1 (hS y j hj.le)
    rw [Finset.sum_range_succ] at h1
    have h3 := (hv j hj).2
    have h4 := hΔ j hj
    nlinarith [h1.2, h2.1]
  have hsmall : ∀ j < n, ‖fun y => Real.sqrt (v j) * w j y‖ ≤ r / 2 := fun j hj => by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun y => ?_
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    rw [hsq j hj]
    calc v j * w j y ^ 2 ≤ r ^ 2 / 4 := hstep j hj y
      _ = (r / 2) ^ 2 := by ring
  refine ⟨hsmall, ?_⟩
  have htot : ∀ y, ∑ j ∈ Finset.range n, v j * w j y ^ 2 ≤ 2 := fun y => by
    have h1 := abs_lt.1 (hS y n le_rfl)
    have e : ∑ j ∈ Finset.range n, v j * w j y ^ 2 =
        (∑ j ∈ Finset.range n, v j * (w j y ^ 2 - 1)) + ∑ j ∈ Finset.range n, v j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith [h1.2]
  have h3 : ∀ j < n, ‖fun y => Real.sqrt (v j) * w j y‖ ^ 3 ≤
      r / 2 * ∑ y, v j * w j y ^ 2 := fun j hj => by
    set a : ℝ := ‖fun y => Real.sqrt (v j) * w j y‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha2 : a ^ 2 ≤ ∑ y, v j * w j y ^ 2 := by
      have h5 : a ≤ Real.sqrt (∑ y, v j * w j y ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun y => ?_
        rw [Real.norm_eq_abs]
        refine Real.abs_le_sqrt ?_
        rw [hsq j hj]
        exact Finset.single_le_sum (f := fun y => v j * w j y ^ 2)
          (fun y _ => mul_nonneg (hv j hj).1 (sq_nonneg _)) (Finset.mem_univ y)
      have h6 : 0 ≤ ∑ y, v j * w j y ^ 2 :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hv j hj).1 (sq_nonneg _)
      have h7 := pow_le_pow_left₀ ha0 h5 2
      rwa [Real.sq_sqrt h6] at h7
    calc a ^ 3 = a * a ^ 2 := by ring
      _ ≤ r / 2 * ∑ y, v j * w j y ^ 2 :=
          mul_le_mul (hsmall j hj) ha2 (sq_nonneg _) (by linarith)
  have h4 : ∀ j < n, Δ j ^ (3 / 2 : ℝ) ≤ r * Δ j := fun j hj => by
    have hΔ0 : 0 ≤ Δ j := (hv j hj).1.trans (hv j hj).2
    have e : Δ j ^ (3 / 2 : ℝ) = Δ j * Real.sqrt (Δ j) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg hΔ0 zero_le_one (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [e, mul_comm r]
    refine mul_le_mul_of_nonneg_left ?_ hΔ0
    have h5 : Δ j ≤ r ^ 2 := (hΔ j hj).trans (by nlinarith)
    exact (Real.sqrt_le_sqrt h5).trans_eq (Real.sqrt_sq hr.le)
  calc ∑ j ∈ Finset.range n, (‖fun y => Real.sqrt (v j) * w j y‖ ^ 3 + Δ j ^ (3 / 2 : ℝ))
      ≤ ∑ j ∈ Finset.range n, (r / 2 * (∑ y, v j * w j y ^ 2) + r * Δ j) :=
        Finset.sum_le_sum fun j hj => add_le_add (h3 j (Finset.mem_range.1 hj))
          (h4 j (Finset.mem_range.1 hj))
    _ = r / 2 * (∑ y, ∑ j ∈ Finset.range n, v j * w j y ^ 2) +
          r * ∑ j ∈ Finset.range n, Δ j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ r / 2 * (∑ _y : Site l, (2 : ℝ)) + r * ∑ j ∈ Finset.range n, Δ j := by
        have := Finset.sum_le_sum (s := Finset.univ) fun y _ => htot y
        have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ r / 2)
        linarith
    _ = r * ((Fintype.card (Site l) : ℝ) + ∑ j ∈ Finset.range n, Δ j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Recursion

/-- A positive root within `ρ` of `ν₀` is the value of the continuation step. -/
private theorem cleanRow_contStep_unique {L : ℕ} [NeZero L] {E γ ρ : ℝ}
    {p : (Site L → ℝ) × ℝ} {ν₀ ν ν' : Site L → ℂ} (h : contStep E γ ρ p ν₀ = some ν)
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν') (hd : ∀ x, ‖ν' x - ν₀ x‖ ≤ ρ) :
    ν' = ν := by
  unfold contStep at h
  split_ifs at h with hu
  obtain rfl := Option.some.inj h
  exact hu.unique ⟨hr, hd⟩ hu.exists.choose_spec

set_option maxHeartbeats 400000 in
-- One proof holds the union bound and the recursion over the grid nodes.
/-- The rows on the whole clean stage (§17.3): outside probability `u^{−D_*}`, before the stop,
`‖𝒬^j1‖_∞ ≤ u^{−.3}` at every node of `[0, s₀]` and for every `j ≥ 1`. -/
theorem edge_row (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ¬ ∀ k : ℕ, k ≤ n → ∀ j : ℕ, 1 ≤ j → ∀ x,
        ‖((edgeDk E u γ ρ m g ω k).Qd ^ j *ᵥ fun _ => 1) x‖ ≤ u ^ (-(0.3 : ℝ))} ≤ u ^ (-DS) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨C₂, u₂, hC₂, hnode⟩ := edgeRow_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₃, u₃, hC₃, hstep⟩ := edgeStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₁, A₁, u₄, hC₁, hA₁, hcaps⟩ := edgeNode_caps c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₅, hbr⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨u₆, hmeas⟩ := edgeProc_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ 2
  obtain ⟨u₇, hlarge⟩ := edgeStep_large C Ab 1 hC hAb one_pos
  set a₁ : ℕ := ⌈A₁⌉₊ with ha₁
  obtain ⟨u₈, hnum⟩ := cleanRow_numerics C C₂ C₃ (9216 + 1769472 * (C₁ + 5) ^ 5 + C₁) B₀ DS
    hB₀ hDS
  refine ⟨20 * (a₁ : ℝ) + 40 + DS,
    max u₂ (max u₃ (max u₄ (max u₅ (max u₆ (max u₇ u₈))))), ?_⟩
  intro u γ 𝔟 hu L _ E m h n Ωs _ P _ g hlast hmesh ρ
  classical
  simp only [max_le_iff] at hu
  obtain ⟨hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩ := hu
  obtain ⟨h1u, hKu, hΛ1, hΛl, h4C, hsum, h2C₂, hexp⟩ := hnum u hu8
  obtain ⟨hγ, hγu, h𝔟0, h𝔟u, huAb, -, hu63, hLu, hFR⟩ := h.base
  obtain ⟨-, -, -, -, hs0Λ, -⟩ := hlarge u 𝔟 hu7 h𝔟0 h𝔟u huAb
  have hu0 : 0 < u := by linarith
  have hY : 0 < m.im := hc.trans_le h.free.im_ge
  have hYC : m.im ≤ C := h.free.im_le
  have hγ1 : γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1u hγ.le
    linarith
  have hρ0 : 0 < ρ := by
    have : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (NeZero.pos L)
      positivity
    exact Real.rpow_pos_of_pos this _
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have huV : u ≤ V := by
    have h1 : u ≤ u ^ 63 := le_self_pow₀ h1u (by norm_num)
    have h2 : γ * V ≤ V := mul_le_of_le_one_left (sq_nonneg _) hγ1
    linarith
  have hVu : V ≤ u ^ (2 * B₀ + 2) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg L) hLu 2
    rw [← Real.rpow_natCast (u ^ (B₀ + 1)) 2, ← Real.rpow_mul hu0.le] at h1
    refine h1.trans_eq ?_
    congr 1
    push_cast
    ring
  have hKV : 9216 + 1769472 * (C₁ + 5) ^ 5 + C₁ ≤ V := hKu.trans huV
  have h0C : (0 : ℝ) ≤ 1769472 * (C₁ + 5) ^ 5 := by
    have : (0 : ℝ) ≤ C₁ + 5 := by linarith
    positivity
  have hV9 : 9216 ≤ V := by linarith
  have hVC : 1769472 * (C₁ + 5) ^ 5 ≤ V := by linarith
  have hVC1 : C₁ ≤ V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hΛ0 : 0 ≤ Real.log u := by linarith
  have htime : ∀ k, gridTime g k ≤ dExp * Real.log 𝔟 := fun k =>
    (tsEvent_time_le g k).trans_eq hlast
  have htimeΛ : ∀ k, gridTime g k ≤ Real.log u := fun k => (htime k).trans hs0Λ
  have hlastΛ : g.time (Fin.last n) ≤ Real.log u := hlast.trans_le hs0Λ
  have ht0 : gridTime g 0 = 0 := by
    have e : (⟨min 0 n, Nat.lt_succ_of_le (min_le_right 0 n)⟩ : Fin (n + 1)) = 0 := by
      ext
      simp
    simp only [gridTime, e, g.time_zero]
  -- the size of `J₀/𝔪` on the stage
  set b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / u) with hb₀
  have hb00 : 0 < b₀ := by
    have : 0 < 𝔟 ^ (0.0032 : ℝ) := Real.rpow_pos_of_pos h𝔟0 _
    have : 0 < m.im / u := div_pos hY hu0
    positivity
  have hb0u : b₀ ≤ u ^ (-(0.99 : ℝ)) := by
    have e1 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) =
        𝔟 ^ (0.0032 + 7 * dExp : ℝ) := by
      rw [Real.rpow_add h𝔟0, Real.rpow_def_of_pos h𝔟0 (7 * dExp)]
      congr 2
      ring
    have h2 : 𝔟 ^ (0.0032 + 7 * dExp : ℝ) ≤ 2 * u ^ (0.0033 : ℝ) := by
      have hd : (0.0032 + 7 * dExp : ℝ) ≤ 0.0033 := by simp only [dExp]; norm_num
      have hd0 : (0 : ℝ) ≤ 0.0032 + 7 * dExp := by simp only [dExp]; norm_num
      have h3 := Real.rpow_le_rpow h𝔟0.le h𝔟u hd0
      have h4 := Real.rpow_le_rpow_of_exponent_le (x := 2 * u) (by linarith) hd
      have h5 : (2 * u) ^ (0.0033 : ℝ) = 2 ^ (0.0033 : ℝ) * u ^ (0.0033 : ℝ) :=
        Real.mul_rpow (by norm_num) hu0.le
      have h6 : (2 : ℝ) ^ (0.0033 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
          (by norm_num : (0.0033 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      exact (h3.trans h4).trans (h5.trans_le
        (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hu0.le _)))
    have h7 : b₀ ≤ 2 * (2 * u ^ (0.0033 : ℝ)) * (C / u) := by
      rw [hb₀, e1]
      have : 0 ≤ u ^ (0.0033 : ℝ) := Real.rpow_nonneg hu0.le _
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two)
        (div_le_div_of_nonneg_right hYC hu0.le) (div_pos hY hu0).le (by positivity)
    have h8 : 2 * (2 * u ^ (0.0033 : ℝ)) * (C / u) =
        (4 * C) * (u ^ (0.0033 : ℝ) * u ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      ring
    have h9 : u ^ (-(0.99 : ℝ)) =
        u ^ (0.0067 : ℝ) * (u ^ (0.0033 : ℝ) * u ^ (-1 : ℝ)) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
      norm_num
    rw [h9]
    refine h7.trans (h8.trans_le ?_)
    exact mul_le_mul_of_nonneg_right h4C
      (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _))
  have hb01 : b₀ ≤ 1 := hb0u.trans (Real.rpow_le_one_of_one_le_of_nonpos h1u (by norm_num))
  -- the observable `diag(𝒬1)` and its coefficients
  set X₁ : RespData L → Matrix (Site L) (Site L) ℂ := fun d => diagonal (d.Qd *ᵥ fun _ => 1)
    with hX₁
  have hX : X₁ ∈ cleanObs (l := L) 2 := by
    have e : X₁ = fun d => diagonal (d.Qd ^ (0 + 1) *ᵥ fun _ => 1) := by
      funext d
      simp only [hX₁, zero_add, pow_one]
    rw [e]
    exact List.mem_append_right _ (List.mem_map.2 ⟨0, List.mem_range.2 (by norm_num), rfl⟩)
  have hmeasX := hmeas u γ 𝔟 hu6 L E m h n Ωs g hlastΛ X₁ (Or.inr hX)
  -- a good node
  have hgood : ∀ (ω : GridSpace (Site L) n Ωs) (k : ℕ), EdgeNode E u γ 𝔟 c ρ m g ω k →
      ∃ ν₀ : Site L → ℂ, rootPath E γ ρ m g ω k = some ν₀ ∧
        comparisonNode_margin E u γ c m (gridX g γ k ω, gridTime g k) ν₀ ∧
        contStep E γ ρ (gridX g γ k ω, gridTime g k) ν₀ = some ν₀ := by
    intro ω k hE
    obtain ⟨⟨hsome, hmar⟩, -⟩ := hE
    obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 hsome
    have e : (rootPath E γ ρ m g ω k).getD 0 = ν₀ := by rw [hν₀]; rfl
    rw [e] at hmar
    refine ⟨ν₀, hν₀, hmar, ?_⟩
    obtain ⟨hst, hνp, hsomeU, -⟩ := hbr u γ 𝔟 hu5 L E m h (gridX g γ k ω, gridTime g k) ν₀
      (tsEvent_time_nonneg g k) (htimeΛ k) hmar
    have hpU := hst.2.2.2.2.1
    obtain ⟨ν', hν'⟩ := Option.isSome_iff_exists.1 (hsomeU _ hpU)
    change (contStep E γ ρ (gridX g γ k ω, gridTime g k) ν₀).getD 0 = ν₀ at hνp
    rw [hν'] at hνp ⊢
    exact congrArg some hνp
  -- derivative bounds of `(𝒬1)_x`
  set K_F : ℝ := V * (589824 * (C₁ * V ^ a₁ + 5) ^ 5) with hK_F
  have hKF0 : 0 ≤ K_F := by
    have : (0 : ℝ) ≤ C₁ * V ^ a₁ + 5 := by positivity
    positivity
  have hcap : ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
      comparisonNode_margin E u γ c m p ν₀ → ∀ x : Site L,
      branchStep_cap {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < (C₁ * V ^ (a₁ + 2))⁻¹}
        (fun q => comparisonNode_fn E u γ m.im ρ X₁ ν₀ q x x) K_F := by
    intro p ν₀ hs0 hsΛ hmar x
    set rF := (C₁ * V ^ (a₁ + 2))⁻¹ with hrF
    have hrF0 : 0 < rF := by positivity
    set W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < rF} with hW
    obtain ⟨hWo, hWc⟩ := tsEvent_W p rF
    have hpW : p ∈ W := by
      simp only [hW, Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
      exact hrF0
    have hsub : W ⊆ {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)} := by
      intro q hq
      change ‖q.1 - p.1‖ + |q.2 - p.2| < rF at hq
      refine lt_of_lt_of_le hq ?_
      have h1 : V ^ A₁ ≤ V ^ (a₁ + 2) := by
        rw [← Real.rpow_natCast V (a₁ + 2)]
        refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
        have : A₁ ≤ (a₁ : ℝ) := Nat.le_ceil A₁
        push_cast
        linarith
      rw [hrF, Real.rpow_neg hV0.le, one_div, ← mul_inv]
      exact inv_anti₀ (mul_pos hC₁0 (Real.rpow_pos_of_pos hV0 _))
        (mul_le_mul_of_nonneg_left h1 hC₁0.le)
    have hc' := (hcaps u γ 𝔟 hu4 L E m h p ν₀ hs0 hsΛ hmar).2
    have hA := hc' (fun d => analyticQ d.G d.β) (Or.inl (Or.inr (Or.inl rfl)))
    have hN := hc' (fun d => diagonal d.ν) (Or.inl (Or.inl rfl))
    have hK1 : C₁ * V ^ A₁ ≤ C₁ * V ^ a₁ := by
      refine mul_le_mul_of_nonneg_left ?_ hC₁0.le
      rw [← Real.rpow_natCast V a₁]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (Nat.le_ceil A₁)
    obtain ⟨hbst, hνp, -, hy, -⟩ := hbr u γ 𝔟 hu5 L E m h p ν₀ hs0 hsΛ hmar
    change (contStep E γ ρ p ν₀).getD 0 = ν₀ at hνp
    obtain ⟨-, hA4⟩ := cleanRow_nodeData hu0 hγ hY hbst hνp hy
    have key := cleanRow_caps (ι := Site L) hWo hWc hpW (K := C₁ * V ^ a₁) (r := rF)
      (by positivity)
      (fun q hq => by
        have h1 : ‖q - p‖ ≤ ‖q.1 - p.1‖ + |q.2 - p.2| := by
          rw [Prod.norm_def]
          exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
        change ‖q.1 - p.1‖ + |q.2 - p.2| < rF at hq
        exact h1.trans (le_of_lt hq))
      (by
        have e : C₁ * V ^ a₁ * rF = (V ^ 2)⁻¹ := by
          rw [hrF, pow_add]
          field_simp
        rw [e, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9216) hV9 2
        linarith only [h2])
      (fun z q => comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) ν₀ q x z)
      (fun z q => comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) ν₀ q z z)
      (fun z => ((hA x z).1).mono hsub) (fun z => ((hN z z).1).mono hsub)
      (fun z q hq j hj => ((hA x z).2 q (hsub hq) j hj).trans hK1)
      (fun z q hq j hj => ((hN z z).2 q (hsub hq) j hj).trans hK1)
      (fun z => by
        simp only [comparisonNode_fn, hνp]
        exact hA4 x z)
      (fun z => by
        simp only [comparisonNode_fn, hνp, diagonal_apply_eq]
        exact hy z) x
    have e : (fun q => comparisonNode_fn E u γ m.im ρ X₁ ν₀ q x x) = fun q => ∑ z,
        comparisonNode_fn E u γ m.im ρ (fun d => analyticQ d.G d.β) ν₀ q x z *
          (((comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) ν₀ q z z).im : ℝ) : ℂ) *
          ((((comparisonNode_fn E u γ m.im ρ (fun d => diagonal d.ν) ν₀ q x x).im)⁻¹ : ℝ) : ℂ) := by
      funext q
      simp only [comparisonNode_fn, hX₁, diagonal_apply_eq, mulVec, dotProduct, mul_one]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [cleanRow_Qd]
      simp only [of_apply, analyticQ]
      push_cast
      ring
    rw [e]
    have hcard : (Fintype.card (Site L) : ℝ) = V := tsEvent_card
    rw [hcard] at key
    exact key
  have hM_T : 3 * V * K_F ≤ V ^ (5 * a₁ + 3) := by
    have h1 : C₁ * V ^ a₁ + 5 ≤ (C₁ + 5) * V ^ a₁ := by
      have : (1 : ℝ) ≤ V ^ a₁ := one_le_pow₀ hV1
      rw [add_mul]
      linarith only [this]
    have h0 : (0 : ℝ) ≤ C₁ * V ^ a₁ + 5 := by positivity
    have h2 := pow_le_pow_left₀ h0 h1 5
    calc 3 * V * K_F ≤ 3 * V * (V * (589824 * ((C₁ + 5) * V ^ a₁) ^ 5)) := by
          rw [hK_F]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by norm_num)) hV0.le) (by positivity)
      _ = (1769472 * (C₁ + 5) ^ 5) * V ^ (5 * a₁ + 2) := by
          rw [mul_pow, ← pow_mul, pow_add, mul_comm a₁ 5]
          ring
      _ ≤ V * V ^ (5 * a₁ + 2) := mul_le_mul_of_nonneg_right hVC (by positivity)
      _ = V ^ (5 * a₁ + 3) := by rw [← pow_succ']
  have hKF3 : K_F ≤ V ^ (5 * a₁ + 3) := by
    refine le_trans ?_ hM_T
    exact le_mul_of_one_le_left hKF0 (by linarith only [hV1])
  -- the mesh
  have ha0 : (0 : ℝ) ≤ (a₁ : ℝ) := Nat.cast_nonneg a₁
  have hmeshV : g.mesh ≤ V ^ (-(20 * (a₁ : ℝ) + 40 + DS)) := hmesh
  have hmeshN : ∀ N : ℕ, (N : ℝ) ≤ 20 * (a₁ : ℝ) + 40 + DS → g.mesh ≤ (V ^ N)⁻¹ := by
    intro N hN
    refine hmeshV.trans ?_
    rw [← Real.rpow_natCast V N, ← Real.rpow_neg hV0.le]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hN)
  have hΔmesh : ∀ j < n, gridTime g (j + 1) - gridTime g j ≤ g.mesh := by
    intro j hj
    have e : gridTime g (j + 1) - gridTime g j =
        g.time (Fin.succ ⟨j, hj⟩) - g.time (Fin.castSucc ⟨j, hj⟩) := gridTime_succ_sub g ⟨j, hj⟩
    rw [e]
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Finite.bddAbove_range _) ⟨j, hj⟩
  set rs : ℝ := (V ^ (5 * a₁ + 8))⁻¹ with hrs
  have hrs0 : 0 < rs := by positivity
  have hrs1 : rs ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV1)
  have hrsF : rs ≤ (C₁ * V ^ (a₁ + 2))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    calc C₁ * V ^ (a₁ + 2) ≤ V * V ^ (a₁ + 2) :=
          mul_le_mul_of_nonneg_right hVC1 (by positivity)
      _ = V ^ (a₁ + 3) := by rw [← pow_succ']
      _ ≤ V ^ (5 * a₁ + 8) := pow_le_pow_right₀ hV1 (by omega)
  have hΔrs : ∀ j < n, gridTime g (j + 1) - gridTime g j ≤ rs ^ 2 / 8 := by
    intro j hj
    refine (hΔmesh j hj).trans ((hmeshN (10 * a₁ + 19) (by push_cast; linarith)).trans ?_)
    have e : rs ^ 2 / 8 = (V ^ (10 * a₁ + 16) * 8)⁻¹ := by
      rw [hrs, inv_pow, ← pow_mul, mul_inv, div_eq_mul_inv]
      congr 3
      ring
    rw [e]
    refine inv_anti₀ (by positivity) ?_
    rw [show 10 * a₁ + 19 = (10 * a₁ + 16) + 3 by ring, pow_add V (10 * a₁ + 16) 3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ V ^ (10 * a₁ + 16))
    have : (9216 : ℝ) ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9216) hV9 3
    linarith
  have hv : ∀ j, 0 ≤ g.stepVarN γ j ∧ g.stepVarN γ j ≤ γ * (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN γ j ≤ remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j) ∧
      0 ≤ gridTime g (j + 1) - gridTime g j := by
    intro j
    obtain ⟨hv0, hvle, -⟩ := tsEvent_stepVar g hγ.le j
    have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (tsEvent_time_mono g (Nat.le_succ j))
    refine ⟨hv0, hvle.trans (mul_le_mul_of_nonneg_right ?_ hΔ0), hvle, hΔ0⟩
    have h1 : Real.exp (-gridTime g j) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [tsEvent_time_nonneg g j])
    exact mul_le_of_le_one_right hγ.le h1
  have htel : ∀ k, ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) = gridTime g k :=
    fun k => by rw [Finset.sum_range_sub (fun j => gridTime g j) k, ht0, sub_zero]
  have hvsum : ∑ j ∈ Finset.range n, g.stepVarN γ j ≤ 1 := by
    calc ∑ j ∈ Finset.range n, g.stepVarN γ j
        ≤ ∑ j ∈ Finset.range n, γ * (gridTime g (j + 1) - gridTime g j) :=
          Finset.sum_le_sum fun j _ => (hv j).2.1
      _ = γ * gridTime g n := by rw [← Finset.mul_sum, htel]
      _ ≤ γ * u := mul_le_mul_of_nonneg_left
          ((htimeΛ n).trans (Real.log_le_self hu0.le)) hγ.le
      _ ≤ 1 := hγu
  have hvsq : ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 ≤ g.mesh := by
    refine (stepVar_sum_pow_le g hγ).1.trans (mul_le_of_le_one_left ?_ (pow_le_one₀ hγ.le hγ1))
    exact Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono.monotone k.castSucc_lt_succ.le)
  have hfinal : ∀ (A : ℝ) (N : ℕ), 0 ≤ A → N ≤ 20 * a₁ + 40 →
      3 * A ≤ V ^ (20 * a₁ + 40 - N) → A * V ^ N * g.mesh ≤ u ^ (-DS) / 3 := by
    intro A N hA hN hAV
    have h1 : g.mesh ≤ (V ^ (20 * a₁ + 40))⁻¹ * V ^ (-DS) := by
      refine hmeshV.trans_eq ?_
      rw [← Real.rpow_natCast V (20 * a₁ + 40), ← Real.rpow_neg hV0.le, ← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    have h2 : V ^ (-DS) ≤ u ^ (-DS) := Real.rpow_le_rpow_of_nonpos hu0 huV (by linarith)
    have h3 : A * V ^ N * (V ^ (20 * a₁ + 40))⁻¹ ≤ 1 / 3 := by
      have e : (V ^ (20 * a₁ + 40) : ℝ) = V ^ N * V ^ (20 * a₁ + 40 - N) := by
        rw [← pow_add, Nat.add_sub_cancel' hN]
      have hVN : (V : ℝ) ^ N ≠ 0 := pow_ne_zero _ hV0.ne'
      have e2 : A * V ^ N * (V ^ (20 * a₁ + 40))⁻¹ = A / V ^ (20 * a₁ + 40 - N) := by
        rw [e]
        field_simp
      rw [e2, div_le_iff₀ (pow_pos hV0 _)]
      linarith
    have h4 : 0 ≤ V ^ (-DS) := Real.rpow_nonneg hV0.le _
    calc A * V ^ N * g.mesh ≤ A * V ^ N * ((V ^ (20 * a₁ + 40))⁻¹ * V ^ (-DS)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (pow_nonneg hV0.le _))
      _ = (A * V ^ N * (V ^ (20 * a₁ + 40))⁻¹) * V ^ (-DS) := by ring
      _ ≤ 1 / 3 * u ^ (-DS) := mul_le_mul h3 h2 h4 (by norm_num)
      _ = u ^ (-DS) / 3 := by ring
  -- the three families of noise terms
  set part : Bool → ℂ →ₗ[ℝ] ℝ := fun b => bif b then Complex.imLm else Complex.reLm with hpart
  have hpartm : ∀ b, Measurable fun z => part b z := fun b => by
    cases b
    · exact Complex.measurable_re
    · exact Complex.measurable_im
  have hpartn : ∀ b z, |part b z| ≤ ‖z‖ := fun b z => by
    cases b
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  set a1 : Site L × Bool → ℕ → GridSpace (Site L) n Ωs → Site L → ℝ := fun κ j ω y =>
    if EdgeNode E u γ 𝔟 c ρ m g ω j then
      part κ.2 (comparisonStep_linProc E u γ c ρ m g X₁ j y ω κ.1 κ.1) else 0 with ha1
  set H2 : Site L × Bool → ℕ → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℝ :=
    fun κ j ω => if EdgeNode E u γ 𝔟 c ρ m g ω j then of fun y y' =>
      part κ.2 ((1 / 2 : ℂ) * comparisonStep_quadProc E u γ c ρ m g X₁ j κ.1 κ.1 ω y y')
      else 0 with hH2
  set H3 : Site L → ℕ → GridSpace (Site L) n Ωs → Matrix (Site L) (Site L) ℝ :=
    fun y _ _ => diagonal (Pi.single y 1) with hH3
  have hma1 : ∀ κ j, Measurable[gridPast j] (a1 κ j) := by
    intro κ j
    have hlin := (hmeasX j).1
    have hset := edgeNode_measurable (L := L) (n := n) (Ωs := Ωs) E u γ 𝔟 c ρ m g j
    let : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    refine Measurable.of_eval fun y => ?_
    refine Measurable.ite hset ?_ measurable_const
    exact (hpartm κ.2).comp
      ((measurable_pi_apply κ.1).comp ((measurable_pi_apply κ.1).comp (hlin y)))
  have hmH2 : ∀ κ j, Measurable[gridPast j] (H2 κ j) := by
    intro κ j
    have hq := (hmeasX j).2 κ.1 κ.1
    have hset := edgeNode_measurable (L := L) (n := n) (Ωs := Ωs) E u γ 𝔟 c ρ m g j
    let : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    refine Measurable.ite hset ?_ measurable_const
    refine Measurable.of_eval fun y => Measurable.of_eval fun y' => ?_
    exact (hpartm κ.2).comp (measurable_const.mul
      ((measurable_pi_apply y').comp ((measurable_pi_apply y).comp hq)))
  set r₁ : ℝ := u ^ (-(0.32 : ℝ)) with hr₁def
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos hu0 _
  have hbr23 : 0 < b₀ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hb00 _
  set σ : ℝ := Real.sqrt (Real.log u * C₂ * b₀ ^ (2 / 3 : ℝ)) with hσdef
  have hΛpos : 0 < Real.log u := by linarith
  have hσ : 0 < σ := Real.sqrt_pos.2 (mul_pos (mul_pos hΛpos hC₂) hbr23)
  have hσ2 : σ ^ 2 = Real.log u * C₂ * b₀ ^ (2 / 3 : ℝ) :=
    Real.sq_sqrt (mul_pos (mul_pos hΛpos hC₂) hbr23).le
  have hcap1 : ∀ κ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a1 κ j ω y ^ 2 ≤ σ ^ 2 := by
    intro κ ω
    have hj : ∀ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, a1 κ j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) * (C₂ * b₀ ^ (2 / 3 : ℝ)) := by
      intro j _
      have hΔ0 := (hv j).2.2.2
      by_cases hE : EdgeNode E u γ 𝔟 c ρ m g ω j
      swap
      · have h0 : ∀ y, a1 κ j ω y = 0 := fun y => by simp only [ha1, ite_eq_right hE]
        simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        exact mul_nonneg hΔ0 (mul_nonneg hC₂.le hbr23.le)
      obtain ⟨ν₀, hrk, hmar, -⟩ := hgood ω j hE
      obtain ⟨hε, -⟩ := hstep u γ 𝔟 hu3 L E m h n Ωs g hlastΛ ω j (htime j) hE
      have hdk : edgeDk E u γ ρ m g ω j =
          clData E u γ m.im (gridX g γ j ω, gridTime g j) ν₀ := by
        rw [edgeDk, hrk]
        rfl
      rw [hdk] at hε
      have hN := (hnode u γ 𝔟 hu2 L E m h (gridX g γ j ω, gridTime g j) ν₀
        (tsEvent_time_nonneg g j) (htimeΛ j) hmar (hε.trans hb01) κ.1).2
      have e : (rootPath E γ ρ m g ω j).getD 0 = ν₀ := by rw [hrk]; rfl
      set p : (Site L → ℝ) × ℝ := (gridX g γ j ω, gridTime g j) with hp
      set F := comparisonNode_fn E u γ m.im ρ X₁ ν₀ with hF
      have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
      have hnoise : ∀ y, ‖noiseM γ F p y κ.1 κ.1‖ ^ 2 = remVar γ p.2 *
          ‖comparisonStep_linProc E u γ c ρ m g X₁ j y ω κ.1 κ.1‖ ^ 2 := fun y => by
        have e1 : noiseM γ F p y κ.1 κ.1 = (Real.sqrt (remVar γ p.2) : ℂ) *
            comparisonStep_linProc E u γ c ρ m g X₁ j y ω κ.1 κ.1 := by
          rw [comparisonStep_linProc, ite_eq_left hE.1, e]
          rfl
        rw [e1, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hβ.le]
      have hε0 : 0 ≤ (clData E u γ m.im p ν₀).J 0 / (clData E u γ m.im p ν₀).m := by
        refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_)
          (div_pos hu0 hY).le
        refine mul_nonneg (mul_nonneg ?_ (by simp)) (sq_nonneg _)
        have : 0 ≤ (clData E u γ m.im p ν₀).h :=
          div_nonneg (mul_pos (pow_pos hY 2) hβ).le (div_pos hu0 hY).le
        exact mul_nonneg this (sq_nonneg _)
      have h1 : ∑ y, a1 κ j ω y ^ 2 ≤
          ∑ y, ‖comparisonStep_linProc E u γ c ρ m g X₁ j y ω κ.1 κ.1‖ ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have e2 : a1 κ j ω y =
            part κ.2 (comparisonStep_linProc E u γ c ρ m g X₁ j y ω κ.1 κ.1) := by
          simp only [ha1, ite_eq_left hE]
        rw [e2, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpartn _ _) 2
      have h2 : remVar γ p.2 *
          (∑ y, ‖comparisonStep_linProc E u γ c ρ m g X₁ j y ω κ.1 κ.1‖ ^ 2) ≤
          C₂ * b₀ ^ (2 / 3 : ℝ) := by
        rw [Finset.mul_sum]
        simp only [← hnoise]
        refine hN.trans (mul_le_mul_of_nonneg_left ?_ hC₂.le)
        exact Real.rpow_le_rpow hε0 hε (by norm_num)
      have h3 : 0 ≤ ∑ y, a1 κ j ω y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
      calc g.stepVarN γ j * ∑ y, a1 κ j ω y ^ 2
          ≤ (remVar γ p.2 * (gridTime g (j + 1) - gridTime g j)) * ∑ y, a1 κ j ω y ^ 2 :=
            mul_le_mul_of_nonneg_right (hv j).2.2.1 h3
        _ = (gridTime g (j + 1) - gridTime g j) * (remVar γ p.2 * ∑ y, a1 κ j ω y ^ 2) := by
            ring
        _ ≤ (gridTime g (j + 1) - gridTime g j) * (C₂ * b₀ ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left h1 hβ.le).trans h2) hΔ0
    refine (Finset.sum_le_sum hj).trans ?_
    rw [← Finset.sum_mul, htel, hσ2, mul_assoc]
    exact mul_le_mul_of_nonneg_right (htimeΛ n) (mul_nonneg hC₂.le hbr23.le)
  have hcap2 : ∀ κ j ω a b, |H2 κ j ω a b| ≤ K_F := by
    intro κ j ω y y'
    by_cases hE : EdgeNode E u γ 𝔟 c ρ m g ω j
    swap
    · simp only [hH2, ite_eq_right hE, Matrix.zero_apply, abs_zero]
      exact hKF0
    obtain ⟨ν₀, hrk, hmar, -⟩ := hgood ω j hE
    have e : (rootPath E γ ρ m g ω j).getD 0 = ν₀ := by rw [hrk]; rfl
    set p : (Site L → ℝ) × ℝ := (gridX g γ j ω, gridTime g j) with hp
    have hW := hcap p ν₀ (tsEvent_time_nonneg g j) (htimeΛ j) hmar κ.1
    have hWo := (tsEvent_W p ((C₁ * V ^ (a₁ + 2))⁻¹)).1
    have hpW : p ∈ {q : (Site L → ℝ) × ℝ |
        ‖q.1 - p.1‖ + |q.2 - p.2| < (C₁ * V ^ (a₁ + 2))⁻¹} := by
      simp only [Set.mem_ofPred_eq, sub_self, norm_zero, abs_zero, add_zero]
      positivity
    have h1 := typicalImproveSteps_quad_le hWo hW.2.1 hpW y y'
    have h2 := hW.2.2 p hpW 2 (by norm_num)
    have e1 : comparisonStep_quadProc E u γ c ρ m g X₁ j κ.1 κ.1 ω y y' =
        iteratedFDeriv ℝ 2 (fun Z => comparisonNode_fn E u γ m.im ρ X₁ ν₀ (Z, p.2) κ.1 κ.1) p.1
          ![Pi.single y 1, Pi.single y' 1] := by
      rw [comparisonStep_quadProc, ite_eq_left hE.1, e]
      rfl
    have e2 : H2 κ j ω y y' = part κ.2 ((1 / 2 : ℂ) *
        comparisonStep_quadProc E u γ c ρ m g X₁ j κ.1 κ.1 ω y y') := by
      simp only [hH2, ite_eq_left hE, of_apply]
    rw [e2]
    refine (hpartn _ _).trans ?_
    rw [norm_mul, e1]
    have h3 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    exact (mul_le_mul h3 (h1.trans h2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcap3 : ∀ (y : Site L) (j : ℕ) (ω : GridSpace (Site L) n Ωs) (a b : Site L),
      |H3 y j ω a b| ≤ 1 := by
    intro y j ω a b
    simp only [hH3, diagonal_apply, Pi.single_apply]
    split_ifs <;> norm_num
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  have hP1 := typicalImproveSteps_mart P g hγ a1 hma1 hσ hr₁.le hcap1
  have hP2 := typicalImproveSteps_chaos P g (γ := γ) hr₁ H2 hmH2 hcap2
  have hrs16 : 0 < rs ^ 2 / 16 := by positivity
  have hP3 := typicalImproveSteps_chaos P g (γ := γ) hrs16 H3 (fun _ _ => measurable_const) hcap3
  have hcard : (Fintype.card (Site L) : ℝ) = V := tsEvent_card
  have hcard2 : (Fintype.card (Site L × Bool) : ℝ) = 2 * V := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, hcard]
    push_cast
    ring
  have hB1 : 2 * (Fintype.card (Site L × Bool) : ℝ) * Real.exp (-r₁ ^ 2 / (2 * σ ^ 2)) ≤
      u ^ (-DS) / 3 := by
    have hexp1 : u ^ (0.01 : ℝ) ≤ r₁ ^ 2 / (2 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity), hσ2]
      have h1 : b₀ ^ (2 / 3 : ℝ) ≤ u ^ (-(0.66 : ℝ)) := by
        have := Real.rpow_le_rpow hb00.le hb0u (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul hu0.le] at this
        refine this.trans_eq ?_
        norm_num
      have h2 : r₁ ^ 2 = u ^ (-(0.64 : ℝ)) := by
        rw [hr₁def, ← Real.rpow_natCast (u ^ (-(0.32 : ℝ))) 2, ← Real.rpow_mul hu0.le]
        norm_num
      rw [h2]
      have h3 : 2 * C₂ * Real.log u * b₀ ^ (2 / 3 : ℝ) ≤
          u ^ (0.009 : ℝ) * u ^ (0.001 : ℝ) * u ^ (-(0.66 : ℝ)) :=
        mul_le_mul (mul_le_mul h2C₂ hΛl hΛ0 (Real.rpow_nonneg hu0.le _)) h1 hbr23.le
          (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _))
      calc u ^ (0.01 : ℝ) * (2 * (Real.log u * C₂ * b₀ ^ (2 / 3 : ℝ)))
          = u ^ (0.01 : ℝ) * (2 * C₂ * Real.log u * b₀ ^ (2 / 3 : ℝ)) := by ring
        _ ≤ u ^ (0.01 : ℝ) * (u ^ (0.009 : ℝ) * u ^ (0.001 : ℝ) * u ^ (-(0.66 : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hu0.le _)
        _ = u ^ (-(0.64 : ℝ)) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
            norm_num
    have hbig : 12 * u ^ (2 * B₀ + 2) * Real.exp (-(u ^ (0.01 : ℝ))) ≤ u ^ (-DS) := by
      have h1 := hexp
      rw [Real.rpow_add hu0] at h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), Real.rpow_neg hu0.le,
        inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      linarith
    have h4 : Real.exp (-r₁ ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(u ^ (0.01 : ℝ))) := by
      rw [neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg hexp1)
    have h5 := mul_le_mul hVu h4 (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _)
    rw [hcard2]
    linarith
  have hB2 : (Fintype.card (Site L × Bool) : ℝ) * (12 * (Fintype.card (Site L) : ℝ) ^ 4 * K_F ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r₁ ^ 2) ≤ u ^ (-DS) / 3 := by
    have h1 : (r₁ ^ 2)⁻¹ ≤ V := by
      have e : (r₁ ^ 2)⁻¹ = u ^ (0.64 : ℝ) := by
        rw [hr₁def, ← Real.rpow_natCast (u ^ (-(0.32 : ℝ))) 2, ← Real.rpow_mul hu0.le,
          ← Real.rpow_neg hu0.le]
        norm_num
      rw [e]
      have := Real.rpow_le_rpow_of_exponent_le h1u (by norm_num : (0.64 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this
      exact this.trans huV
    have h2 : K_F ^ 2 ≤ V ^ (10 * a₁ + 6) := by
      have := pow_le_pow_left₀ hKF0 hKF3 2
      rw [← pow_mul] at this
      refine this.trans_eq ?_
      congr 1
      ring
    have hmesh0 : 0 ≤ g.mesh :=
      (Finset.sum_nonneg fun j _ => sq_nonneg _).trans hvsq
    have h3 : K_F ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) * (r₁ ^ 2)⁻¹ ≤
        V ^ (10 * a₁ + 6) * g.mesh * V :=
      mul_le_mul (mul_le_mul h2 hvsq (Finset.sum_nonneg fun j _ => sq_nonneg _)
        (pow_nonneg hV0.le _)) h1 (inv_nonneg.2 (sq_nonneg _))
        (mul_nonneg (pow_nonneg hV0.le _) hmesh0)
    have h4 := hfinal 24 (10 * a₁ + 12) (by norm_num) (by omega) (by
      have : V ^ 1 ≤ V ^ (20 * a₁ + 40 - (10 * a₁ + 12)) := pow_le_pow_right₀ hV1 (by omega)
      rw [pow_one] at this
      linarith)
    rw [hcard2, hcard]
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 24 * V ^ 5)
    calc 2 * V * (12 * V ^ 4 * K_F ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / r₁ ^ 2)
        = 24 * V ^ 5 * (K_F ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) * (r₁ ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ 24 * V ^ 5 * (V ^ (10 * a₁ + 6) * g.mesh * V) := h5
      _ = 24 * V ^ (10 * a₁ + 12) * g.mesh := by
          rw [show 10 * a₁ + 12 = (10 * a₁ + 6) + 6 by ring, pow_add V (10 * a₁ + 6) 6]
          ring
      _ ≤ u ^ (-DS) / 3 := h4
  have hB3 : (Fintype.card (Site L) : ℝ) * (12 * (Fintype.card (Site L) : ℝ) ^ 4 * 1 ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) / (rs ^ 2 / 16) ^ 2) ≤ u ^ (-DS) / 3 := by
    have e : ((rs ^ 2 / 16) ^ 2)⁻¹ = 256 * V ^ (20 * a₁ + 32) := by
      rw [hrs, show 20 * a₁ + 32 = (5 * a₁ + 8) * 4 by ring, pow_mul V (5 * a₁ + 8) 4]
      have : (V ^ (5 * a₁ + 8) : ℝ) ≠ 0 := pow_ne_zero _ hV0.ne'
      field_simp
      ring
    have h4 := hfinal 3072 (20 * a₁ + 37) (by norm_num) (by omega) (by
      rw [show 20 * a₁ + 40 - (20 * a₁ + 37) = 3 by omega]
      have : (9216 : ℝ) ^ 3 ≤ V ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9216) hV9 3
      linarith)
    have h5 := mul_le_mul_of_nonneg_left hvsq
      (by positivity : (0 : ℝ) ≤ 3072 * V ^ (20 * a₁ + 37))
    rw [hcard, div_eq_mul_inv, e]
    calc V * (12 * V ^ 4 * 1 ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2) *
          (256 * V ^ (20 * a₁ + 32)))
        = 3072 * V ^ (20 * a₁ + 37) * ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 := by
          rw [show 20 * a₁ + 37 = (20 * a₁ + 32) + 5 by ring, pow_add V (20 * a₁ + 32) 5]
          ring
      _ ≤ _ := h5
      _ ≤ u ^ (-DS) / 3 := h4
  -- the good event
  refine le_trans (measureReal_mono (μ := gridMeasure P) (s₂ :=
    ({ω | ∃ κ, ∃ k ≤ n, r₁ ≤ |∑ j ∈ Finset.range k,
        Real.sqrt (g.stepVarN γ j) * ∑ y, a1 κ j ω y * drawAt ω j y|} ∪
      {ω | ∃ κ, ∃ k ≤ n, r₁ ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H2 κ j ω *ᵥ drawAt ω j) - Matrix.trace (H2 κ j ω))|}) ∪
      {ω | ∃ y, ∃ k ≤ n, rs ^ 2 / 16 ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (H3 y j ω *ᵥ drawAt ω j) - Matrix.trace (H3 y j ω))|}) ?_)
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (hP1.trans hB1) (hP2.trans hB2))) (hP3.trans hB3)).trans (by linarith)))
  rintro ω ⟨hstop, hbad⟩
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hnot
  obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
  apply hbad
  have hall : ∀ k ≤ n, EdgeNode E u γ 𝔟 c ρ m g ω k := fun k hk =>
    (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hstop k hk
  set ν : ℕ → Site L → ℂ := fun k => (rootPath E γ ρ m g ω k).getD 0 with hν
  have hnodes : ∀ k ≤ n, rootPath E γ ρ m g ω k = some (ν k) ∧
      comparisonNode_margin E u γ c m (gridX g γ k ω, gridTime g k) (ν k) ∧
      contStep E γ ρ (gridX g γ k ω, gridTime g k) (ν k) = some (ν k) := by
    intro k hk
    obtain ⟨ν₀, hrk, hmar, hcont⟩ := hgood ω k (hall k hk)
    have e : ν k = ν₀ := by simp only [hν, hrk, Option.getD_some]
    rw [e]
    exact ⟨hrk, hmar, hcont⟩
  set F : ℕ → (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ := fun k =>
    comparisonNode_fn E u γ m.im ρ X₁ (ν k) with hF
  set b : ℕ → Site L → ℂ := fun k => (edgeDk E u γ ρ m g ω k).Qd *ᵥ fun _ => 1 with hb
  have hFb : ∀ k ≤ n, ∀ x, F k (gridX g γ k ω, gridTime g k) x x = b k x := by
    intro k hk x
    have e : (contStep E γ ρ (gridX g γ k ω, gridTime g k) (ν k)).getD 0 = ν k := by
      rw [(hnodes k hk).2.2]
      rfl
    simp only [hF, comparisonNode_fn, e, hX₁, diagonal_apply_eq]
    rfl
  have hFsucc : ∀ k < n, ∀ x, F k (gridX g γ (k + 1) ω, gridTime g (k + 1)) x x =
      b (k + 1) x := by
    intro k hk x
    have e : rootPath E γ ρ m g ω (k + 1) =
        contStep E γ ρ (gridX g γ (k + 1) ω, gridTime g (k + 1)) (ν k) := by
      change (rootPath E γ ρ m g ω k).bind _ = _
      rw [(hnodes k hk.le).1]
      rfl
    simp only [hF, comparisonNode_fn, hX₁, diagonal_apply_eq, hb, edgeDk, e]
  set w : ℕ → Site L → ℝ := fun j => drawAt ω j with hw
  set lin : ℕ → Site L → Site L → ℂ := fun j x y =>
    comparisonStep_linProc E u γ c ρ m g X₁ j y ω x x with hlindef
  set H : ℕ → Site L → Matrix (Site L) (Site L) ℂ := fun j x =>
    comparisonStep_quadProc E u γ c ρ m g X₁ j x x ω with hHdef
  set ξ : ℕ → Site L → ℂ := fun j x =>
    (∑ y, ((Real.sqrt (g.stepVarN γ j) * w j y : ℝ) : ℂ) * lin j x y) +
      ((g.stepVarN γ j / 2 : ℝ) : ℂ) * ((fun y => (w j y : ℂ)) ⬝ᵥ (H j x *ᵥ fun y => (w j y : ℂ)) -
        (H j x).trace) with hξ
  set Δ : ℕ → ℝ := fun j => gridTime g (j + 1) - gridTime g j with hΔdef
  have hsizes := cleanRow_sizes (l := L) (n := n) (fun j => g.stepVarN γ j) Δ w hrs0 hrs1
    (fun j _ => ⟨(hv j).1, (hv j).2.1.trans (mul_le_of_le_one_left (hv j).2.2.2 hγ1)⟩)
    hΔrs hvsum (fun y k hk => by
      have h := h3 y k hk
      have e : ∀ j, drawAt ω j ⬝ᵥ (H3 y j ω *ᵥ drawAt ω j) - Matrix.trace (H3 y j ω) =
          w j y ^ 2 - 1 := fun j => by
        have e1 : drawAt ω j ⬝ᵥ (H3 y j ω *ᵥ drawAt ω j) = w j y ^ 2 := by
          simp only [hH3, dotProduct, mulVec_diagonal, Pi.single_apply, ite_mul, one_mul,
            zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hw, sq]
        have e2 : Matrix.trace (H3 y j ω) = 1 := by
          simp only [hH3, trace_diagonal, Finset.sum_pi_single', Finset.mem_univ, ite_true]
        rw [e1, e2]
      simpa only [e] using h)
  have hstepZ : ∀ j < n, gridX g γ (j + 1) ω - gridX g γ j ω =
      fun y => Real.sqrt (g.stepVarN γ j) * w j y := fun j hj => gridX_succ_sub g γ j hj ω
  set e₀ : ℝ := C₂ * (1 + Real.log u) * (C₃ * Real.log u * Real.sqrt b₀) with he₀
  set ρk : ℕ → ℝ := fun j => 3 * V * K_F *
    (‖fun y => Real.sqrt (g.stepVarN γ j) * w j y‖ ^ 3 + Δ j ^ (3 / 2 : ℝ)) with hρk
  set e : ℕ → Site L → ℂ := fun j x => genM γ (F j) (gridX g γ j ω, gridTime g j) x x -
    (((edgeDk E u γ ρ m g ω j).Qd *ᵥ b j) x - b j x) with hedef
  set R : ℕ → Site L → ℂ := fun j x => F j (gridX g γ (j + 1) ω, gridTime g (j + 1)) x x -
    F j (gridX g γ j ω, gridTime g j) x x -
    (Δ j : ℂ) * genM γ (F j) (gridX g γ j ω, gridTime g j) x x - ξ j x with hRdef
  have hroot : ∀ k ≤ n, RootState (edgeDk E u γ ρ m g ω k) := by
    intro k hk
    obtain ⟨hbst, hνp, -, hy, -⟩ := hbr u γ 𝔟 hu5 L E m h (gridX g γ k ω, gridTime g k) (ν k)
      (tsEvent_time_nonneg g k) (htimeΛ k) (hnodes k hk).2.1
    change (contStep E γ ρ (gridX g γ k ω, gridTime g k) (ν k)).getD 0 = ν k at hνp
    exact (cleanRow_nodeData hu0 hγ hY hbst hνp hy).1
  have hrec : ∀ k < n, ∀ x, b (k + 1) x = b k x +
      (Δ k : ℂ) * (((edgeDk E u γ ρ m g ω k).Qd *ᵥ b k) x - b k x + e k x) + ξ k x + R k x := by
    intro k hk x
    simp only [hedef, hRdef]
    rw [← hFsucc k hk x, ← hFb k hk.le x]
    ring
  have he : ∀ k < n, ∀ x, ‖e k x‖ ≤ e₀ := by
    intro k hk x
    obtain ⟨hε, hbq⟩ := hstep u γ 𝔟 hu3 L E m h n Ωs g hlastΛ ω k (htime k) (hall k hk.le)
    have hdk : edgeDk E u γ ρ m g ω k =
        clData E u γ m.im (gridX g γ k ω, gridTime g k) (ν k) := rfl
    rw [hdk] at hε hbq
    rw [← hb₀] at hε hbq
    have hN := ((hnode u γ 𝔟 hu2 L E m h (gridX g γ k ω, gridTime g k) (ν k)
      (tsEvent_time_nonneg g k) (htimeΛ k) (hnodes k hk.le).2.1 (hε.trans hb01)) x).1
    have h4 : supNorm (clData E u γ m.im (gridX g γ k ω, gridTime g k) (ν k)).v +
        Real.sqrt ((clData E u γ m.im (gridX g γ k ω, gridTime g k) (ν k)).J 0 /
          (clData E u γ m.im (gridX g γ k ω, gridTime g k) (ν k)).m) ≤
        C₃ * Real.log u * Real.sqrt b₀ := by
      have h5 : 0 ≤ opNorm (clData E u γ m.im (gridX g γ k ω, gridTime g k) (ν k)).Vc :=
        Real.sInf_nonneg fun t ht => ht.1
      unfold bQty at hbq
      linarith
    exact hN.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg hC₂.le (by linarith)))
  have hR : ∀ k < n, ∀ x, ‖R k x‖ ≤ ρk k := by
    intro k hk x
    set p : (Site L → ℝ) × ℝ := (gridX g γ k ω, gridTime g k) with hp
    have hW := hcap p (ν k) (tsEvent_time_nonneg g k) (htimeΛ k) (hnodes k hk.le).2.1 x
    have hsub : {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < rs} ⊆
        {q | ‖q.1 - p.1‖ + |q.2 - p.2| < (C₁ * V ^ (a₁ + 2))⁻¹} := fun q hq =>
      lt_of_lt_of_le hq hrsF
    have hball : ‖gridX g γ (k + 1) ω - gridX g γ k ω‖ +
        (gridTime g (k + 1) - gridTime g k) < rs := by
      rw [hstepZ k hk]
      have h4 := hsizes.1 k hk
      have h5 := hΔrs k hk
      have h6 : rs ^ 2 ≤ rs := by
        rw [sq]
        exact mul_le_of_le_one_left hrs0.le hrs1
      linarith
    have ht := cleanRow_taylor g (F := F k) (a := x) (b := x) (K := K_F) (r := rs) (ω := ω)
      hγ.le hγ1 hrs1 hKF0 hk (hW.2.1.mono hsub)
      (fun q hq i hi => hW.2.2 q (hsub hq) i (Finset.mem_Icc.1 hi).2) hball
    have hlin : ∀ y, lin k x y = comparisonStep_lin (F k) p y x x := fun y => by
      simp only [hlindef]
      rw [comparisonStep_linProc, ite_eq_left (hall k hk.le).1]
    have hH : H k x = comparisonStep_quad (F k) p x x := by
      simp only [hHdef]
      rw [comparisonStep_quadProc, ite_eq_left (hall k hk.le).1]
    have eξ : ξ k x = (∑ y, ((gridX g γ (k + 1) ω - gridX g γ k ω) y : ℂ) *
        comparisonStep_lin (F k) p y x x) + ((g.stepVarN γ k / 2 : ℝ) : ℂ) *
        ((fun y => (drawAt ω k y : ℂ)) ⬝ᵥ (comparisonStep_quad (F k) p x x *ᵥ
          fun y => (drawAt ω k y : ℂ)) - (comparisonStep_quad (F k) p x x).trace) := by
      simp only [hξ, hlin, hH]
      rw [hstepZ k hk]
    have e1 : R k x = F k (gridX g γ (k + 1) ω, gridTime g (k + 1)) x x - F k p x x -
        ((gridTime g (k + 1) - gridTime g k : ℝ) : ℂ) * genM γ (F k) p x x -
        (∑ y, ((gridX g γ (k + 1) ω - gridX g γ k ω) y : ℂ) *
          comparisonStep_lin (F k) p y x x) -
        ((g.stepVarN γ k / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω k y : ℂ)) ⬝ᵥ
          (comparisonStep_quad (F k) p x x *ᵥ fun y => (drawAt ω k y : ℂ)) -
          (comparisonStep_quad (F k) p x x).trace) := by
      simp only [hRdef, eξ, hΔdef, ← hp]
      ring
    rw [e1]
    refine ht.trans (le_of_eq ?_)
    rw [hstepZ k hk]
  have hMb : ∀ k ≤ n, ∀ x, ‖∑ j ∈ Finset.range k, ξ j x‖ ≤ 4 * r₁ := by
    intro k hk x
    have hpartsum : ∀ β : Bool, |part β (∑ j ∈ Finset.range k, ξ j x)| ≤ 2 * r₁ := by
      intro β
      have e1 : part β (∑ j ∈ Finset.range k, ξ j x) =
          (∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN γ j) *
            ∑ y, a1 (x, β) j ω y * drawAt ω j y) +
          ∑ j ∈ Finset.range k, g.stepVarN γ j *
            (drawAt ω j ⬝ᵥ (H2 (x, β) j ω *ᵥ drawAt ω j) - Matrix.trace (H2 (x, β) j ω)) := by
        rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ n := (Finset.mem_range.1 hj).le.trans hk
        have ea : ∀ y, a1 (x, β) j ω y = part β (lin j x y) := fun y => by
          simp only [ha1, hlindef, ite_eq_left (hall j hj')]
        have eH : H2 (x, β) j ω = of fun y y' => part β ((1 / 2 : ℂ) * H j x y y') := by
          simp only [hH2, hHdef, ite_eq_left (hall j hj')]
        simp only [hξ, cleanRow_incr_part, ea, eH, hw]
      rw [e1]
      exact (abs_add_le _ _).trans (by
        have a1' := (h1 (x, β) k hk).le
        have a2' := (h2 (x, β) k hk).le
        linarith)
    have h4 := hpartsum false
    have h5 := hpartsum true
    have h6 := Complex.norm_le_abs_re_add_abs_im (∑ j ∈ Finset.range k, ξ j x)
    have e2 : part false (∑ j ∈ Finset.range k, ξ j x) = (∑ j ∈ Finset.range k, ξ j x).re := rfl
    have e3 : part true (∑ j ∈ Finset.range k, ξ j x) = (∑ j ∈ Finset.range k, ξ j x).im := rfl
    rw [e2] at h4
    rw [e3] at h5
    linarith
  have h0 : ∀ x, ‖b 0 x‖ ≤ C / u := by
    intro x
    have hp0 : (gridX g γ 0 ω, gridTime g 0) = ((0 : Site L → ℝ), (0 : ℝ)) := by
      refine Prod.ext (funext fun y => ?_) ht0
      simp [gridX]
    have hroot0 := (typicalImproveSteps_freePencil E γ hγ m hFR).2
    have e0 : (fun _ : Site L => m) = ν 0 := by
      refine cleanRow_contStep_unique (ν₀ := fun _ => m)
        (p := (gridX g γ 0 ω, gridTime g 0)) (ρ := ρ) (γ := γ) (E := E)
        (hnodes 0 (Nat.zero_le n)).1 ?_ (fun _ => by rw [sub_self, norm_zero]; exact hρ0.le)
      rw [hp0]
      exact hroot0
    have e1 : edgeDk E u γ ρ m g ω 0 = clData E u γ m.im (0, 0) (fun _ => m) := by
      change clData E u γ m.im (gridX g γ 0 ω, gridTime g 0) (ν 0) = _
      rw [hp0, e0]
    simp only [hb, e1]
    exact edgeRow_zero hc hu0 h x
  have hrows : ∀ k < n, ∀ x, ∑ z, ‖(edgeDk E u γ ρ m g ω k).Qd x z‖ = 1 := fun k hk x =>
    cleanRow_rootRows _ (hroot k hk.le) x
  have hΔ01 : ∀ k < n, 0 ≤ Δ k ∧ Δ k ≤ 1 := fun k hk => by
    refine ⟨(hv k).2.2.2, (hΔrs k hk).trans ?_⟩
    have : rs ^ 2 ≤ 1 := pow_le_one₀ hrs0.le hrs1
    linarith
  have hbound := cleanRow_recursion (n := n) b ξ e R (fun k => (edgeDk E u γ ρ m g ω k).Qd) Δ ρk
    hrows hΔ01 hrec he hR hMb h0
  have hrow : ∀ k ≤ n, ∀ x, ‖b k x‖ ≤ u ^ (-(0.3 : ℝ)) := by
    intro k hk x
    refine (hbound k hk x).trans ?_
    have hS : ∑ j ∈ Finset.range k, Δ j = gridTime g k := htel k
    have hρ0' : ∀ j, 0 ≤ Δ j → 0 ≤ ρk j := fun j hj =>
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hV0.le) hKF0)
        (add_nonneg (pow_nonneg (norm_nonneg _) 3) (Real.rpow_nonneg hj _))
    have hρsum : ∑ j ∈ Finset.range k, ρk j ≤ 2 / u := by
      have h4 : ∑ j ∈ Finset.range k, ρk j ≤ ∑ j ∈ Finset.range n, ρk j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          fun j _ _ => hρ0' j (hv j).2.2.2
      have h5 : ∑ j ∈ Finset.range n, ρk j ≤
          3 * V * K_F * (rs * ((Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j)) := by
        simp only [hρk, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsizes.2 (mul_nonneg (by positivity) hKF0)
      have h6 : (Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j ≤ 2 * V := by
        have e6 : ∑ j ∈ Finset.range n, Δ j = gridTime g n := htel n
        rw [hcard, e6]
        have := (htimeΛ n).trans ((Real.log_le_self hu0.le).trans huV)
        linarith
      have h7 : 0 ≤ (Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j :=
        add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (hv j).2.2.2)
      have h8 : 3 * V * K_F * (rs * ((Fintype.card (Site L) : ℝ) + ∑ j ∈ Finset.range n, Δ j)) ≤
          V ^ (5 * a₁ + 3) * (rs * (2 * V)) :=
        mul_le_mul hM_T (mul_le_mul_of_nonneg_left h6 hrs0.le) (mul_nonneg hrs0.le h7)
          (pow_nonneg hV0.le _)
      have e7 : V ^ (5 * a₁ + 3) * (rs * (2 * V)) = 2 / V ^ 4 := by
        rw [hrs, show 5 * a₁ + 8 = (5 * a₁ + 3) + 5 by ring, pow_add V (5 * a₁ + 3) 5]
        have : (V ^ (5 * a₁ + 3) : ℝ) ≠ 0 := pow_ne_zero _ hV0.ne'
        have := hV0.ne'
        field_simp
      have h9 : 2 / V ^ 4 ≤ 2 / u :=
        div_le_div_of_nonneg_left (by norm_num) hu0
          (huV.trans (le_self_pow₀ hV1 (by norm_num)))
      exact h4.trans (h5.trans (h8.trans (e7.trans_le h9)))
    have hsqb : Real.sqrt b₀ ≤ u ^ (-(0.495 : ℝ)) := by
      have h4 : u ^ (-(0.99 : ℝ)) = (u ^ (-(0.495 : ℝ))) ^ 2 := by
        rw [← Real.rpow_natCast (u ^ (-(0.495 : ℝ))) 2, ← Real.rpow_mul hu0.le]
        norm_num
      refine (Real.sqrt_le_sqrt (hb0u.trans_eq h4)).trans_eq ?_
      exact Real.sqrt_sq (Real.rpow_nonneg hu0.le _)
    have he₀0 : 0 ≤ e₀ := mul_nonneg (mul_nonneg hC₂.le (by linarith))
      (mul_nonneg (mul_nonneg hC₃.le hΛ0) (Real.sqrt_nonneg _))
    have hΛe : Real.log u * e₀ ≤
        4 * C₂ * C₃ * Real.log u ^ 3 * u ^ (-(0.495 : ℝ)) := by
      have h4 : (1 + Real.log u) * Real.sqrt b₀ ≤ 2 * Real.log u * u ^ (-(0.495 : ℝ)) :=
        mul_le_mul (by linarith) hsqb (Real.sqrt_nonneg _) (by linarith)
      have h5 := mul_le_mul_of_nonneg_left h4
        (by positivity : (0 : ℝ) ≤ C₂ * C₃ * Real.log u ^ 2)
      have h6 : 0 ≤ C₂ * C₃ * Real.log u ^ 3 * u ^ (-(0.495 : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hu0.le _)
      calc Real.log u * e₀ = C₂ * C₃ * Real.log u ^ 2 * ((1 + Real.log u) * Real.sqrt b₀) := by
            rw [he₀]
            ring
        _ ≤ C₂ * C₃ * Real.log u ^ 2 * (2 * Real.log u * u ^ (-(0.495 : ℝ))) := h5
        _ ≤ _ := by
            have e8 : C₂ * C₃ * Real.log u ^ 2 * (2 * Real.log u * u ^ (-(0.495 : ℝ))) =
                2 * (C₂ * C₃ * Real.log u ^ 3 * u ^ (-(0.495 : ℝ))) := by ring
            rw [e8]
            linarith
    have hmain : (∑ j ∈ Finset.range k, Δ j) * (2 * (4 * r₁) + e₀) ≤
        Real.log u * (2 * (4 * r₁) + e₀) := by
      rw [hS]
      exact mul_le_mul_of_nonneg_right (htimeΛ k) (by linarith)
    have h23 : 2 / u ≤ 3 / u := div_le_div_of_nonneg_right (by norm_num) hu0.le
    have hfin : Real.log u * (2 * (4 * r₁) + e₀) + 4 * r₁ =
        (1 + 2 * Real.log u) * (4 * r₁) + Real.log u * e₀ := by ring
    linarith
  intro k hk j hj x
  exact edgeRow_pow (edgeDk E u γ ρ m g ω k) (hroot k hk) (hrow k hk) j hj x

end AndersonEdge
