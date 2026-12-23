module

public import Anderson2D.Stage.ConjPassiveCol
public import Anderson2D.Stage.BaseLocal
public import Anderson2D.Warm.Diagonal

/-!
# Passive conjugation: the frozen absorption and its dilation

The last assertion of (14.16) [wa:tworates], proof of §14.6. The absorption `y_i` of an earlier
state is held fixed in `G̃ = (G⁻¹ − iv[y_i])⁻¹` along a base branch, and the field is
`ω_iWR_iG̃R_iW⁻¹`, `W = e^{rφ}`, `R_i = diag √(β_iy_i)`, `ω_i = 1 + v/β_i`. The module states

* the noise and the drift of `G̃` and of the Hermitian dilation, with their paired insertions, and
  the covariance bound of the paired noise;
* the Neumann transfer between the moving and the frozen absorption, in both directions;
* the column bounds, the size of the drift insertion, and the hypotheses of (14.14) [wa:trace] for
  the dilation at a state of a base branch;
* caps of the derivatives of order at most three of the field on a ball of states.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

section Gen

open Filter Topology

variable {l : ℕ} [NeZero l]

/-- The entries of the inverse of a matrix function are as smooth as the entries of the matrix. -/
private theorem cpd_inv_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {K : V → Matrix κ κ ℂ} {p : V}
    (hK : ∀ a b, ContDiffAt ℝ n (fun q => K q a b) p) (hdet : IsUnit (K p).det) (a b : κ) :
    ContDiffAt ℝ n (fun q => (K q)⁻¹ a b) p := by
  have hd : ∀ M : V → Matrix κ κ ℂ, (∀ a b, ContDiffAt ℝ n (fun q => M q a b) p) →
      ContDiffAt ℝ n (fun q => (M q).det) p := fun M hM => by
    simp only [Matrix.det_apply]
    refine ContDiffAt.sum fun σ _ => ?_
    exact (contDiffAt_prod fun i _ => hM (σ i) i).const_smul _
  have hadj : ContDiffAt ℝ n (fun q => (K q).adjugate a b) p := by
    simp only [adjugate_apply]
    refine hd _ fun i j => ?_
    by_cases h : i = b
    · subst h
      simp only [updateRow_self]; exact contDiffAt_const
    · simp only [updateRow_ne h]; exact hK i j
  have hinv : ContDiffAt ℝ n (fun q => ((K q).det)⁻¹) p := (hd K hK).inv hdet.ne_zero
  have he : (fun q => (K q)⁻¹ a b) = fun q => ((K q).det)⁻¹ * (K q).adjugate a b := by
    funext q
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [he]; exact hinv.mul hadj

private theorem cpd_slice {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private theorem cpd_slice_s {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- The noise and the generator of a sum. -/
private theorem cpd_add (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G p) :
    (∀ j, noiseCoef γ (fun p' => F p' + G p') p j = noiseCoef γ F p j + noiseCoef γ G p j) ∧
      gen γ (fun p' => F p' + G p') p = gen γ F p + gen γ G p := by
  have hF1 := cpd_slice hF
  have hG1 := cpd_slice hG
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [fderiv_fun_add (hF1.differentiableAt (by norm_num)) (hG1.differentiableAt (by norm_num))]
    simp only [_root_.add_apply]; ring
  · simp only [gen]
    rw [deriv_fun_add (cpd_slice_s hF) (cpd_slice_s hG)]
    have h : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) + G (Z, p.2)) p.1 =
        iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 +
          iteratedFDeriv ℝ 2 (fun Z => G (Z, p.2)) p.1 :=
      iteratedFDeriv_add_apply hF1 hG1
    rw [h]
    simp only [_root_.add_apply, Finset.sum_add_distrib]; ring

/-- The noise and the generator of a constant vanish. -/
private theorem cpd_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    (∀ j, noiseCoef γ (fun _ => c) p j = 0) ∧ gen γ (fun _ => c) p = 0 := by
  refine ⟨fun j => by simp [noiseCoef], ?_⟩
  simp only [gen, deriv_const]
  have h : iteratedFDeriv ℝ 2 (fun _ : Site l → ℝ => c) p.1 = 0 := by
    rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl
  rw [h]; simp

/-- The noise and the generator of a constant multiple. -/
private theorem cpd_smul {γ : ℝ} (hγ : 0 < γ) (c : ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun p' => c * F p') p j = c * noiseCoef γ F p j) ∧
      gen γ (fun p' => c * F p') p = c * gen γ F p := by
  obtain ⟨h1, h2⟩ := gen_prod_rule hγ (contDiffAt_const (c := c)) hF
  obtain ⟨c1, c2⟩ := cpd_const γ c p
  refine ⟨fun j => by rw [h1, c1]; ring, ?_⟩
  rw [h2, c2]
  simp only [c1]; simp

/-- The noise and the generator of a finite sum. -/
private theorem cpd_sum (γ : ℝ) {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ∀ i, ContDiffAt ℝ 2 (F i) p) :
    (∀ j, noiseCoef γ (fun p' => ∑ i ∈ s, F i p') p j = ∑ i ∈ s, noiseCoef γ (F i) p j) ∧
      gen γ (fun p' => ∑ i ∈ s, F i p') p = ∑ i ∈ s, gen γ (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cpd_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    obtain ⟨a1, a2⟩ := cpd_add γ (hF i) (ContDiffAt.sum (s := s) fun i _ => hF i)
    exact ⟨fun j => by rw [a1, ih.1], by rw [a2, ih.2]⟩

/-- The noise and the generator of the coordinate `Z_a`. -/
private theorem cpd_coord (γ : ℝ) (p : (Site l → ℝ) × ℝ) (a : Site l) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 a : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' => ((p'.1 a : ℝ) : ℂ)) p j =
      if a = j then (Real.sqrt (remVar γ p.2) : ℂ) else 0) ∧
      gen γ (fun p' => ((p'.1 a : ℝ) : ℂ)) p = 0 := by
  set T : (Site l → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj a) with hT
  have hf : (fun Z : Site l → ℝ => ((Z a : ℝ) : ℂ)) = T := rfl
  refine ⟨(T.contDiff.comp contDiff_fst).contDiffAt, fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    rw [hf, T.fderiv]
    simp only [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, Pi.single_apply]
    split_ifs <;> simp
  · simp only [gen, deriv_const]
    rw [hf]
    have h : ∀ v : Site l → ℝ, iteratedFDeriv ℝ 2 T p.1 (fun _ => v) = 0 := fun v => by
      rw [iteratedFDeriv_two_apply]
      have : fderiv ℝ T = fun _ => T := funext fun x => T.fderiv
      rw [this]; simp
    simp [h]

/-- The noise and the generator of `β = γe^{−s}`. -/
private theorem cpd_rem (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p ∧
    (∀ j, noiseCoef γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p j = 0) ∧
      gen γ (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p = -(remVar γ p.2 : ℂ) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt,
    fun j => by simp [noiseCoef], ?_⟩
  have hr : HasDerivAt (fun s => remVar γ s) (-remVar γ p.2) p.2 := by
    have := ((Real.hasDerivAt_exp (-p.2)).comp p.2 (hasDerivAt_neg p.2)).const_mul γ
    convert this using 1
    · simp only [remVar, Function.comp_def]
    · simp only [remVar]; ring
  simp only [gen]
  rw [hr.ofReal_comp.deriv]
  have h : iteratedFDeriv ℝ 2 (fun _ : Site l → ℝ => ((remVar γ p.2 : ℝ) : ℂ)) p.1 = 0 := by
    rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl
  rw [h]; simp

/-- The noise and the generator of the inverse of a matrix function `K`:
`n_jK⁻¹ = −K⁻¹(n_jK)K⁻¹` and `𝓛K⁻¹ = −K⁻¹(𝓛K)K⁻¹ + ∑_j K⁻¹(n_jK)K⁻¹(n_jK)K⁻¹`. -/
theorem conjPassiveDil_inv {γ : ℝ} (hγ : 0 < γ) {K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} (hK : ∀ a b, ContDiffAt ℝ 2 (fun q => K q a b) p)
    (hdet : IsUnit (K p).det) (N : Site l → Matrix (Site l) (Site l) ℂ)
    (V : Matrix (Site l) (Site l) ℂ) (hN : ∀ j a b, noiseCoef γ (fun q => K q a b) p j = N j a b)
    (hV : ∀ a b, gen γ (fun q => K q a b) p = V a b) :
    (∀ a b, ContDiffAt ℝ 2 (fun q => (K q)⁻¹ a b) p) ∧
    (∀ j a b, noiseCoef γ (fun q => (K q)⁻¹ a b) p j = -((K p)⁻¹ * N j * (K p)⁻¹) a b) ∧
      ∀ a b, gen γ (fun q => (K q)⁻¹ a b) p =
        ((K p)⁻¹ * (-V + ∑ j, N j * (K p)⁻¹ * N j) * (K p)⁻¹) a b := by
  have hs : ∀ a b, ContDiffAt ℝ 2 (fun q => (K q)⁻¹ a b) p := fun a b =>
    cpd_inv_smooth (n := 2) hK hdet a b
  have hdetE : ∀ᶠ q in 𝓝 p, IsUnit (K q).det := by
    have hc : ContinuousAt (fun q => (K q).det) p := by
      have : ContinuousAt K p := by
        refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (hK a b).continuousAt
      exact (Continuous.matrix_det continuous_id).continuousAt.comp this
    exact (hc.eventually_ne hdet.ne_zero).mono fun q hq => isUnit_iff_ne_zero.2 hq
  have hone : ∀ a b, (fun q => ∑ x, K q a x * (K q)⁻¹ x b) =ᶠ[𝓝 p]
      fun _ => (1 : Matrix (Site l) (Site l) ℂ) a b := fun a b =>
    hdetE.mono fun q hq => by
      beta_reduce
      rw [← Matrix.mul_apply, mul_nonsing_inv _ hq]
  set Ki := (K p)⁻¹ with hKi
  have hKK : Ki * K p = 1 := nonsing_inv_mul _ hdet
  set Nn : Site l → Matrix (Site l) (Site l) ℂ := fun j => of fun a b =>
    noiseCoef γ (fun q => (K q)⁻¹ a b) p j with hNn
  set Vv : Matrix (Site l) (Site l) ℂ := of fun a b => gen γ (fun q => (K q)⁻¹ a b) p with hVv
  have hn : ∀ j, N j * Ki + K p * Nn j = 0 := fun j => by
    ext a b
    have h1 := loc_nz_congr γ (hone a b) j
    rw [(cpd_const γ _ p).1, (cpd_sum γ Finset.univ fun x => (hK a x).mul (hs x b)).1] at h1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
      Matrix.zero_apply, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(gen_prod_rule hγ (hK a x) (hs x b)).1 j, hN]; rfl
  have hNe : ∀ j, Nn j = -(Ki * N j * Ki) := fun j => by
    have h1 := congrArg (fun M => Ki * M) (hn j)
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hKK, Matrix.one_mul, Matrix.mul_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hg : V * Ki + K p * Vv + ∑ j, N j * Nn j = 0 := by
    ext a b
    have h1 := loc_gen_congr γ (hone a b)
    rw [(cpd_const γ _ p).2, (cpd_sum γ Finset.univ fun x => (hK a x).mul (hs x b)).2] at h1
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.zero_apply, ← h1]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(gen_prod_rule hγ (hK a x) (hs x b)).2, hV]
    simp only [hN]; rfl
  refine ⟨hs, fun j a b => ?_, fun a b => ?_⟩
  · have := congrFun (congrFun (hNe j) a) b
    simpa [hNn] using this
  · have h1 := congrArg (fun M => Ki * M) hg
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hKK, Matrix.one_mul, Matrix.mul_zero] at h1
    have h2 : Vv = Ki * (-V + ∑ j, N j * Ki * N j) * Ki := by
      have h3 : Ki * ∑ j, N j * Nn j = -(Ki * (∑ j, N j * Ki * N j) * Ki) := by
        simp only [hNe, Matrix.mul_neg, Finset.sum_neg_distrib, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_assoc]
      rw [h3] at h1
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
      have h4 : Ki * V * Ki + Vv = Ki * (∑ j, N j * Ki * N j) * Ki := by
        rw [← sub_eq_zero, sub_eq_add_neg]; exact h1
      rw [← h4]; abel
    have := congrFun (congrFun h2 a) b
    simpa [hVv] using this

end Gen

/-! ### The frozen absorption -/

section Frozen

open Filter Topology

variable {l : ℕ} [NeZero l]

/-- The resolvent with frozen additional absorption, `G̃ = (G⁻¹ − iv[y₀])⁻¹`, of §14.6. -/
def conjPassiveDil_G (d : RespData l) (v : ℝ) (y0 : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  (d.G⁻¹ - (Complex.I * (v : ℂ)) • diagonal fun x => ((y0 x : ℝ) : ℂ))⁻¹

/-- At a positive solution `G⁻¹ − iv[y₀]` is invertible and complex symmetric for `v ≥ 0`,
`y₀ > 0`. -/
theorem conjPassiveDil_unit (d : RespData l) (hd : RootState d) {v : ℝ} (hv : 0 ≤ v)
    {y0 : Site l → ℝ} (hy0 : ∀ x, 0 < y0 x) :
    IsUnit d.G.det ∧
    IsUnit (d.G⁻¹ - (Complex.I * (v : ℂ)) • diagonal fun x => ((y0 x : ℝ) : ℂ)).det ∧
      (conjPassiveDil_G d v y0)ᵀ = conjPassiveDil_G d v y0 := by
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  have hGi : d.G⁻¹ = fieldPencil H E d.β d.ν := by rw [hG, nonsing_inv_nonsing_inv _ hν.1]
  have hb : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have he : d.G⁻¹ - (Complex.I * (v : ℂ)) • diagonal (fun x => ((y0 x : ℝ) : ℂ)) =
      fieldPencil H E d.β (fun x => d.ν x + Complex.I * ((v / d.β * y0 x : ℝ) : ℂ)) := by
    rw [hGi]
    ext a b
    by_cases h : a = b
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [fieldPencil, h]
  have hpos : ∀ x, 0 < (d.ν x + Complex.I * ((v / d.β * y0 x : ℝ) : ℂ)).im := fun x => by
    have h1 := hν.2.2 x
    have h2 : 0 ≤ v / d.β * y0 x := mul_nonneg (div_nonneg hv hβ.le) (hy0 x).le
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul]
    linarith
  have hu : IsUnit (fieldPencil H E d.β
      (fun x => d.ν x + Complex.I * ((v / d.β * y0 x : ℝ) : ℂ))).det :=
    isUnit_iff_ne_zero.2 (root_det_ne_zero hH.1 hβ hpos)
  refine ⟨by rw [hG]; exact isUnit_nonsing_inv_det _ hν.1, by rw [he]; exact hu, ?_⟩
  ext a b
  rw [transpose_apply, conjPassiveDil_G, he]; exact root_resolvent_symm hH.1 hH.2 hu a b

variable {H0 : Matrix (Site l) (Site l) ℂ}

/-- The state (11.1) for a real symmetric base at a positive root is a positive solution. -/
theorem conjPassiveDil_root (hH : RealSym H0) {E γ Y : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (hν : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) (ν q)) :
    RootState (baseBranch H0 E γ Y ν q) ∧ (baseBranch H0 E γ Y ν q).G⁻¹ =
      (Y : ℂ) • fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) := by
  have hb : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) with hP
  have hscale : fieldPencil ((Y : ℂ) • respHam' H0 q.1) (Y * E) (Y ^ 2 * remVar γ q.2)
      (fun x => ν q x / (Y : ℂ)) = (Y : ℂ) • P := by
    ext x z
    by_cases h : x = z
    · subst h
      simp only [hP, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        diagonal_apply_eq, smul_eq_mul]
      push_cast; field_simp
    · simp [hP, fieldPencil, h]
  have hG : (baseBranch H0 E γ Y ν q).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hinv : ((Y : ℂ) • P)⁻¹ = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hν.1]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  have hr : ∀ x z, (respHam' H0 q.1 x z).im = 0 := fun x z => by
    by_cases h : x = z
    · subst h; simp [respHam', hH.2]
    · simp [respHam', h, hH.2]
  have hh : (respHam' H0 q.1).IsHermitian :=
    hH.1.add (isHermitian_diagonal_of_self_adjoint _ (by
      ext x; simp))
  refine ⟨⟨by change 0 < Y ^ 2 * remVar γ q.2; positivity,
    by change 0 < 1 / (γ * Y); positivity, (Y : ℂ) • respHam' H0 q.1, Y * E, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · refine Matrix.IsHermitian.ext fun x z => ?_
    have := hh.apply x z
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, this]
  · intro x z
    rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hr x z, mul_zero]
  · change IsUnit (fieldPencil ((Y : ℂ) • respHam' H0 q.1) (Y * E) (Y ^ 2 * remVar γ q.2)
      (fun x => ν q x / (Y : ℂ))).det
    rw [hscale, Matrix.det_smul]; exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hY')) hν.1
  · intro x
    change ν q x / (Y : ℂ) = (fieldPencil ((Y : ℂ) • respHam' H0 q.1) (Y * E)
      (Y ^ 2 * remVar γ q.2) (fun x => ν q x / (Y : ℂ)))⁻¹ x x
    rw [hscale, hinv, Matrix.smul_apply, smul_eq_mul, ← hν.2.1 x]
    push_cast; field_simp
  · intro x
    change 0 < (ν q x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]; exact div_pos (hν.2.2 x) hY
  · change _ = (fieldPencil ((Y : ℂ) • respHam' H0 q.1) (Y * E) (Y ^ 2 * remVar γ q.2)
      (fun x => ν q x / (Y : ℂ)))⁻¹
    rw [hscale, hinv, hG]
  · rw [hG, ← hinv, nonsing_inv_nonsing_inv]
    rw [Matrix.det_smul]; exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hY')) hν.1

/-- The noise and the drift of `G̃ = (G⁻¹ − iv[y₀])⁻¹` along a base branch, for a fixed `y₀`:
`dG̃(j) = −G̃D(j)G̃` and `𝓛G̃ = G̃(diag(β(yv − ν)) + ∑_j D(j)G̃D(j))G̃`, `D(j) = diag(βyξ(j))`
(§14.6, the lower left insertion for the frozen absorption). -/
theorem conjPassiveDil_frozen {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (hd : RootState (baseBranch H0 E γ Y ν p))
    {v : ℝ} (hv : 0 ≤ v) {y0 : Site l → ℝ} (hy0 : ∀ x, 0 < y0 x) :
    let d := baseBranch H0 E γ Y ν p
    let Gt := conjPassiveDil_G d v y0
    let N : Site l → Matrix (Site l) (Site l) ℂ := fun j =>
      diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x
    (∀ x z, ContDiffAt ℝ 2 (fun q => conjPassiveDil_G (baseBranch H0 E γ Y ν q) v y0 x z) p) ∧
    (∀ j x z, noiseCoef γ (fun q => conjPassiveDil_G (baseBranch H0 E γ Y ν q) v y0 x z) p j =
      -(Gt * N j * Gt) x z) ∧
    ∀ x z, gen γ (fun q => conjPassiveDil_G (baseBranch H0 E γ Y ν q) v y0 x z) p =
      (Gt * ((diagonal fun x => (d.β : ℂ) * ((d.y x : ℂ) * d.v x - d.ν x)) +
        ∑ j, N j * Gt * N j) * Gt) x z := by
  intro d Gt N
  have hst' := hst
  obtain ⟨hRS, hγ, hY, -, hν, hp, hinv, -⟩ := hst'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hr : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hyν : ∀ x, 0 < (ν p x).im := (hν.2.2 p hp).2.2
  have hy : ∀ x, d.y x = (ν p x).im / Y := fun x => Complex.div_ofReal_im _ _
  have hβ : d.β = Y ^ 2 * remVar γ p.2 := rfl
  set c : Matrix (Site l) (Site l) ℂ :=
    (Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) -
      (Complex.I * (v : ℂ)) • diagonal fun x => ((y0 x : ℝ) : ℂ) with hc
  set f : Site l → (Site l → ℝ) × ℝ → ℂ := fun x q =>
    (Y : ℂ) * ((q.1 x : ℝ) : ℂ) + (-(Y : ℂ)) * (((remVar γ q.2 : ℝ) : ℂ) * ν q x) with hf
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    (baseBranch H0 E γ Y ν q).G⁻¹ - (Complex.I * (v : ℂ)) • diagonal fun x => ((y0 x : ℝ) : ℂ)
    with hK
  have hKe : ∀ x z, (fun q => K q x z) =ᶠ[𝓝 p]
      fun q => c x z + (if x = z then 1 else 0) * f x q := fun x z => by
    filter_upwards [hν.1.mem_nhds hp] with q hq
    have hGi := (conjPassiveDil_root (Y := Y) hRS hγ hY (hν.2.2 q hq)).2
    simp only [hK, hGi, hc, hf]
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        diagonal_apply_eq, smul_eq_mul, one_apply_eq, ite_true]
      ring
    · simp [fieldPencil, respHam', h]
  have hνs : ∀ x, ContDiffAt ℝ 2 (fun q => ν q x) p := fun x =>
    (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le
      (by exact WithTop.coe_le_coe.mpr (by norm_num))
  have hrs := cpd_rem γ p
  have hfs : ∀ x, ContDiffAt ℝ 2 (f x) p := fun x =>
    (contDiffAt_const.mul (cpd_coord γ p x).1).add (contDiffAt_const.mul (hrs.1.mul (hνs x)))
  have hnf : ∀ j x, noiseCoef γ (f x) p j = (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x := fun j x => by
    rw [(cpd_add γ (contDiffAt_const.mul (cpd_coord γ p x).1)
      (contDiffAt_const.mul (hrs.1.mul (hνs x)))).1, (cpd_smul hγ _ (cpd_coord γ p x).1).1,
      (cpd_smul hγ _ (hrs.1.mul (hνs x))).1, (gen_prod_rule hγ hrs.1 (hνs x)).1, hrs.2.1,
      (cpd_coord γ p x).2.1, (baseBranch_coeff hst j x).1]
    have hu : d.u j x = d.Zdir j x - d.ξ j x := loc_u_eq d hinv.1 j x
    have hZ : (d.β : ℂ) * (d.y x : ℂ) * d.Zdir j x =
        (Y : ℂ) * (if x = j then (Real.sqrt (remVar γ p.2) : ℂ) else 0) := by
      simp only [RespData.Zdir]
      split_ifs with h
      · subst h
        have hm : 0 < d.m := hd.2.1
        have e1 : d.m * d.mass x = remVar γ p.2 * (ν p x).im ^ 2 := by
          simp only [RespData.mass, RespData.h, hy x, hβ]; field_simp
        rw [e1, Real.sqrt_mul hr.le, Real.sqrt_sq (hyν x).le, hy x, hβ]
        have h2 := (Real.sqrt_pos.2 hr).ne'
        have h3 := (hyν x).ne'
        have h4 : Real.sqrt (remVar γ p.2) * Real.sqrt (remVar γ p.2) = remVar γ p.2 :=
          Real.mul_self_sqrt hr.le
        norm_cast
        field_simp
        nlinarith
      · simp
    have h5 : (d.β : ℂ) * (d.y x : ℂ) = (Y : ℂ) * (remVar γ p.2 : ℂ) * (((ν p x).im : ℝ) : ℂ) := by
      rw [hy x, hβ]
      push_cast; field_simp
    have hu' : (baseBranch H0 E γ Y ν p).u j x = d.Zdir j x - d.ξ j x := hu
    rw [hu', ← hZ]
    linear_combination (d.Zdir j x - d.ξ j x) * h5
  have hgf : ∀ x, gen γ (f x) p = (d.β : ℂ) * (d.ν x - (d.y x : ℂ) * d.v x) := fun x => by
    rw [(cpd_add γ (contDiffAt_const.mul (cpd_coord γ p x).1)
      (contDiffAt_const.mul (hrs.1.mul (hνs x)))).2, (cpd_smul hγ _ (cpd_coord γ p x).1).2,
      (cpd_smul hγ _ (hrs.1.mul (hνs x))).2, (gen_prod_rule hγ hrs.1 (hνs x)).2, hrs.2.2,
      (cpd_coord γ p x).2.2, (baseBranch_coeff hst x x).2]
    simp only [hrs.2.1, zero_mul, Finset.sum_const_zero]
    have hdν : d.ν x = ν p x / (Y : ℂ) := rfl
    change _ = _
    rw [hy x, hβ, hdν]
    push_cast
    field_simp
    ring
  have hKs : ∀ x z, ContDiffAt ℝ 2 (fun q => K q x z) p := fun x z =>
    (contDiffAt_const.add (contDiffAt_const.mul (hfs x))).congr_of_eventuallyEq (hKe x z)
  have hKN : ∀ j x z, noiseCoef γ (fun q => K q x z) p j = N j x z := fun j x z => by
    rw [loc_nz_congr γ (hKe x z) j, (cpd_add γ contDiffAt_const (contDiffAt_const.mul (hfs x))).1,
      (cpd_const γ _ p).1, (cpd_smul hγ _ (hfs x)).1, hnf]
    by_cases h : x = z
    · subst h; simp [N]
    · simp [N, h]
  have hKV : ∀ x z, gen γ (fun q => K q x z) p =
      (diagonal fun x => (d.β : ℂ) * (d.ν x - (d.y x : ℂ) * d.v x)) x z := fun x z => by
    rw [loc_gen_congr γ (hKe x z), (cpd_add γ contDiffAt_const (contDiffAt_const.mul (hfs x))).2,
      (cpd_const γ _ p).2, (cpd_smul hγ _ (hfs x)).2, hgf]
    by_cases h : x = z
    · subst h; simp
    · simp [h]
  obtain ⟨h1, h2, h3⟩ := conjPassiveDil_inv hγ hKs (conjPassiveDil_unit d hd hv hy0).2.1 N _
    hKN hKV
  refine ⟨h1, h2, fun x z => (h3 x z).trans ?_⟩
  have e : -(diagonal fun x => (d.β : ℂ) * (d.ν x - (d.y x : ℂ) * d.v x)) =
      diagonal fun x => (d.β : ℂ) * ((d.y x : ℂ) * d.v x - d.ν x) := by
    ext x z
    by_cases h : x = z
    · subst h
      simp only [Matrix.neg_apply, diagonal_apply_eq]; ring
    · simp [h]
  rw [e]; rfl

end Frozen

/-! ### The Hermitian dilation of the conjugated field -/

section Dil

variable {l : ℕ} [NeZero l]

/-- The noise and the generator of a complex conjugate. -/
private theorem cpd_star (γ : ℝ) {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    (∀ j, noiseCoef γ (fun q => star (F q)) p j = star (noiseCoef γ F p j)) ∧
      gen γ (fun q => star (F q)) p = star (gen γ F p) := by
  set L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hL
  have h1 := cpd_slice hF
  have hLs : ∀ z : ℂ, L z = star z := fun z => rfl
  refine ⟨fun j => ?_, ?_⟩
  · simp only [noiseCoef]
    have h2 : fderiv ℝ (fun Z => star (F (Z, p.2))) p.1 =
        L.comp (fderiv ℝ (fun Z => F (Z, p.2)) p.1) :=
      (L.hasFDerivAt.comp p.1 (h1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [h2, ContinuousLinearMap.comp_apply, hLs, star_mul']; simp
  · simp only [gen]
    have h2 : deriv (fun s => star (F (p.1, s))) p.2 = star (deriv (fun s => F (p.1, s)) p.2) :=
      (L.hasFDerivAt.comp_hasDerivAt p.2 (cpd_slice_s hF).hasDerivAt).deriv
    have h3 : iteratedFDeriv ℝ 2 (fun Z => star (F (Z, p.2))) p.1 =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1) :=
      L.iteratedFDeriv_comp_left h1 (by norm_num)
    rw [h2, h3]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hLs,
      star_add, star_mul', star_sum]
    simp

/-- The product `diag(a) M diag(b)` with real diagonal factors. -/
def conjPassiveDil_T (a b : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l) (Site l) ℂ :=
  (diagonal fun x => ((a x : ℝ) : ℂ)) * M * diagonal fun x => ((b x : ℝ) : ℂ)

/-- The paired insertion with lower left block `X`. -/
def conjPassiveDil_ins (X : Matrix (Site l) (Site l) ℂ) :
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
  fromBlocks 0 Xᴴ X 0

omit [NeZero l] in
private theorem cpd_dil_mul (T X : Matrix (Site l) (Site l) ℂ) [Fintype (Site l)] :
    fromBlocks 0 T Tᴴ 0 * conjPassiveDil_ins X * fromBlocks 0 T Tᴴ 0 =
      fromBlocks 0 (T * X * T) (T * X * T)ᴴ 0 := by
  simp [conjPassiveDil_ins, fromBlocks_multiply, conjTranspose_mul, Matrix.mul_assoc]

/-- The dilation of `Z = diag(a) F diag(b)` for a matrix function `F` with noise `−F M(j) F` and
drift `F V F`: the paired insertions of §14.6, `n_jZ' = Z'B(j)Z'` and `𝓛Z' = Z'J'Z'`. -/
theorem conjPassiveDil_dil {γ : ℝ} (hγ : 0 < γ) {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p : (Site l → ℝ) × ℝ} {a b : Site l → ℝ} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (hF : ∀ x z, ContDiffAt ℝ 2 (fun q => F q x z) p)
    {N : Site l → Matrix (Site l) (Site l) ℂ} {V : Matrix (Site l) (Site l) ℂ}
    (hN : ∀ j x z, noiseCoef γ (fun q => F q x z) p j = -(F p * N j * F p) x z)
    (hV : ∀ x z, gen γ (fun q => F q x z) p = (F p * V * F p) x z) :
    let Z := fun q => dil (conjPassiveDil_T a b (F q))
    let ia : Site l → ℝ := fun x => (a x)⁻¹
    let ib : Site l → ℝ := fun x => (b x)⁻¹
    (∀ j v v', noiseCoef γ (fun q => Z q v v') p j =
      (Z p * conjPassiveDil_ins (-conjPassiveDil_T ib ia (N j)) * Z p) v v') ∧
    ∀ v v', gen γ (fun q => Z q v v') p =
      (Z p * conjPassiveDil_ins (conjPassiveDil_T ib ia V) * Z p) v v' := by
  intro Z ia ib
  have hab : ∀ X : Matrix (Site l) (Site l) ℂ, conjPassiveDil_T a b (F p) *
      conjPassiveDil_T ib ia X * conjPassiveDil_T a b (F p) =
      conjPassiveDil_T a b (F p * X * F p) := fun X => by
    have h1 : (diagonal fun x => ((b x : ℝ) : ℂ)) * (diagonal fun x => ((ib x : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext x
      simp only [ib]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hb x).ne', Complex.ofReal_one]
    have h2 : (diagonal fun x => ((ia x : ℝ) : ℂ)) * (diagonal fun x => ((a x : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext x
      simp only [ia]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ha x).ne', Complex.ofReal_one]
    unfold conjPassiveDil_T
    calc _ = (diagonal fun x => ((a x : ℝ) : ℂ)) * F p * ((diagonal fun x => ((b x : ℝ) : ℂ)) *
          (diagonal fun x => ((ib x : ℝ) : ℂ))) * X * ((diagonal fun x => ((ia x : ℝ) : ℂ)) *
          (diagonal fun x => ((a x : ℝ) : ℂ))) * F p * (diagonal fun x => ((b x : ℝ) : ℂ)) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hTe : ∀ q x z, conjPassiveDil_T a b (F q) x z = ((a x : ℂ) * (b z : ℂ)) * F q x z :=
    fun q x z => by
      simp only [conjPassiveDil_T, mul_diagonal, diagonal_mul]; ring
  have hTe' : ∀ (M : Matrix (Site l) (Site l) ℂ) x z,
      conjPassiveDil_T a b M x z = ((a x : ℂ) * (b z : ℂ)) * M x z := fun M x z => by
      simp only [conjPassiveDil_T, mul_diagonal, diagonal_mul]; ring
  have hTn : ∀ j x z, noiseCoef γ (fun q => conjPassiveDil_T a b (F q) x z) p j =
      conjPassiveDil_T a b (F p * -N j * F p) x z := fun j x z => by
    simp only [hTe]
    rw [(cpd_smul hγ _ (hF x z)).1, hN, hTe', Matrix.mul_neg, Matrix.neg_mul]
    simp only [Matrix.neg_apply]
  have hTg : ∀ x z, gen γ (fun q => conjPassiveDil_T a b (F q) x z) p =
      conjPassiveDil_T a b (F p * V * F p) x z := fun x z => by
    simp only [hTe]
    rw [(cpd_smul hγ _ (hF x z)).2, hV, hTe']
  have hTs : ∀ x z, ContDiffAt ℝ 2 (fun q => conjPassiveDil_T a b (F q) x z) p := fun x z => by
    simp only [hTe]; exact contDiffAt_const.mul (hF x z)
  have hneg : ∀ j, -conjPassiveDil_T ib ia (N j) = conjPassiveDil_T ib ia (-N j) := fun j => by
    simp only [conjPassiveDil_T, Matrix.mul_neg, Matrix.neg_mul]
  have hc := cpd_const γ (0 : ℂ) p
  refine ⟨fun j v v' => ?_, fun v v' => ?_⟩
  · have e0 : Z p = fromBlocks 0 (conjPassiveDil_T a b (F p)) (conjPassiveDil_T a b (F p))ᴴ 0 :=
      rfl
    rw [e0, cpd_dil_mul, hneg, hab]
    rcases v with x | x <;> rcases v' with z | z
    · exact hc.1 j
    · exact hTn j x z
    · exact ((cpd_star γ (hTs z x)).1 j).trans (congrArg star (hTn j z x))
    · exact hc.1 j
  · have e0 : Z p = fromBlocks 0 (conjPassiveDil_T a b (F p)) (conjPassiveDil_T a b (F p))ᴴ 0 :=
      rfl
    rw [e0, cpd_dil_mul, hab]
    rcases v with x | x <;> rcases v' with z | z
    · exact hc.2
    · exact hTg x z
    · exact (cpd_star γ (hTs z x)).2.trans (congrArg star (hTg z x))
    · exact hc.2

omit [NeZero l] in
/-- The dilation is Hermitian. -/
theorem conjPassiveDil_herm (T : Matrix (Site l) (Site l) ℂ) : (dil T).IsHermitian := by
  simp [dil, Matrix.IsHermitian, fromBlocks_conjTranspose]

/-- The norm of the paired insertion and of the dilation is that of the block. -/
theorem conjPassiveDil_opLe2 {X : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpLe X t)
    (h' : OpLe Xᴴ t) : OpLe2 (conjPassiveDil_ins X) t ∧ OpLe2 (dil X) t := by
  have key : ∀ A B : Matrix (Site l) (Site l) ℂ, OpLe A t → OpLe B t →
      OpLe2 (fromBlocks 0 A B 0) t := fun A B hA hB x => by
    have h1 := hA (fun a => x (Sum.inr a))
    have h2 := hB (fun a => x (Sum.inl a))
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have e1 : ∀ a, (fromBlocks 0 A B 0 *ᵥ x) (Sum.inl a) = (A *ᵥ fun a => x (Sum.inr a)) a :=
      fun a => by simp [mulVec, dotProduct, Fintype.sum_sum_type]
    have e2 : ∀ a, (fromBlocks 0 A B 0 *ᵥ x) (Sum.inr a) = (B *ᵥ fun a => x (Sum.inl a)) a :=
      fun a => by simp [mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [e1, e2]; linarith
  exact ⟨key _ _ h' h, key _ _ h h'⟩

/-- The paired noise of §14.6: at the frozen data `d_i` and the current data `d_t`, with
`β_t = β_ie^{−(t−i)}` and `‖(I − 𝒬)⁻¹‖_{L²(c)} ≤ C₀`, the insertions
`−[(β_ty_t/(ω_iβ_iy_i))ξ(j)]` satisfy the noise hypotheses of (8.12) with the frozen masses
`w_x = ω_i²Kc_x(i)` and `C_q = C₀²`. -/
theorem conjPassiveDil_noise (C₀ : ℝ) (hC₀ : 1 ≤ C₀) (di dt : RespData l) (i t : ℝ) (hit : i ≤ t)
    (hβ : 0 < di.β) (hβt : dt.β = di.β * Real.exp (-(t - i))) (hm : dt.m = di.m)
    (hm0 : 0 < di.m) (hyi : ∀ x, 0 < di.y x) (hyt : ∀ x, 0 < dt.y x) (hinv : InvBound dt C₀)
    {wi : ℝ} (hwi : 0 < wi) :
    PairNoise (fun x => wi ^ 2 * (di.m * di.mass x)) (C₀ ^ 2) fun j =>
      conjPassiveDil_ins (-(diagonal fun x =>
        ((dt.β * dt.y x / (wi * (di.β * di.y x)) : ℝ) : ℂ) * dt.ξ j x)) := by
  obtain ⟨h1, h2⟩ := warm_noiseCov C₀ hC₀ di dt i t hit hβ hβt hm hm0 hyi hyt hinv
  have hentry : ∀ j x, conjPassiveDil_ins (-(diagonal fun x =>
        ((dt.β * dt.y x / (wi * (di.β * di.y x)) : ℝ) : ℂ) * dt.ξ j x)) (Sum.inr x) (Sum.inl x) =
      ((-(wi⁻¹) : ℝ) : ℂ) * (((dt.β * dt.y x / (di.β * di.y x) : ℝ) : ℂ) * dt.ξ j x) :=
    fun j x => by
      simp only [conjPassiveDil_ins, fromBlocks_apply₂₁, Matrix.neg_apply, diagonal_apply_eq]
      push_cast
      have h3 : (wi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwi.ne'
      have h4 : (di.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      have h5 : (di.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hyi x).ne'
      field_simp
  have hscale : ∀ θ : Site l → ℝ, wi⁻¹ ^ 2 * (C₀ ^ 2 * ∑ x, θ x ^ 2 / (di.m * di.mass x)) =
      C₀ ^ 2 * ∑ x, θ x ^ 2 / (wi ^ 2 * (di.m * di.mass x)) := fun θ => by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  refine ⟨fun j => ?_, fun j v v' hne => ?_, fun θ => ?_, fun θ => ?_⟩
  · simp [conjPassiveDil_ins, Matrix.IsHermitian, fromBlocks_conjTranspose]
  · rcases v with x | x <;> rcases v' with z | z
    · exact absurd rfl hne
    · refine ⟨?_, by simp⟩
      by_contra h
      have h' : x ≠ z := h
      refine hne ?_
      have h2 : z ≠ x := Ne.symm h'
      simp [conjPassiveDil_ins, conjTranspose_apply, diagonal_apply_ne _ h2,
        -diagonal_conjTranspose]
    · refine ⟨?_, by simp⟩
      by_contra h
      have h' : x ≠ z := h
      exact hne (by simp [conjPassiveDil_ins, h'])
    · exact absurd rfl hne
  · rw [← hscale θ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h1 θ) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_pow, Finset.mul_sum, ← neg_sq, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg (fun z : ℂ => -(θ x * z.re)) (hentry j x)).trans ?_
    rw [Complex.re_ofReal_mul]; ring
  · rw [← hscale θ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h2 θ) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_pow, Finset.mul_sum, ← neg_sq, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (congrArg (fun z : ℂ => -(θ x * z.im)) (hentry j x)).trans ?_
    rw [Complex.im_ofReal_mul]; ring

end Dil

/-! ### The insertion of the frozen field -/

section Insertion

variable {l : ℕ} [NeZero l]

/-- At a positive solution `𝒮` is reversible for the masses. -/
private theorem cpd_S_rev (d : RespData l) (hd : RootState d) (hdet : IsUnit (1 - d.Qd).det)
    (a b : Site l) : (d.mass a : ℂ) * d.S a b = (d.mass b : ℂ) * d.S b a := by
  have hm := hd.2.1
  obtain ⟨hβ, -, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hGs : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]; exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  set M : Matrix (Site l) (Site l) ℂ := diagonal fun x => (d.mass x : ℂ) with hM
  have hQ : M * d.Qd = d.Qdᵀ * M := by
    ext x z
    rw [hM, diagonal_mul, mul_diagonal, transpose_apply]
    simp only [RespData.Qd, of_apply, RespData.mass, hGs x z]
    have h1 := Complex.ofReal_ne_zero.2 (hy x).ne'
    have h2 := Complex.ofReal_ne_zero.2 (hy z).ne'
    push_cast; field_simp
  have h1 : M * (1 - d.Qd) = (1 - d.Qd)ᵀ * M := by
    rw [Matrix.mul_sub, transpose_sub, Matrix.sub_mul, hQ]; simp
  have h2 : M * d.S = d.Sᵀ * M := by
    have h3 : d.Sᵀ * (1 - d.Qd)ᵀ = 1 := by
      rw [← transpose_mul, RespData.S, mul_nonsing_inv _ hdet, transpose_one]
    have h4 : (1 - d.Qd) * d.S = 1 := mul_nonsing_inv _ hdet
    calc M * d.S = d.Sᵀ * (1 - d.Qd)ᵀ * M * d.S := by rw [h3, Matrix.one_mul]
      _ = d.Sᵀ * (M * (1 - d.Qd)) * d.S := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = d.Sᵀ * M := by simp only [Matrix.mul_assoc, h4, Matrix.mul_one]
  have h5 := congrFun (congrFun h2 a) b
  rw [hM, diagonal_mul, mul_diagonal, transpose_apply] at h5
  rw [h5]; ring

/-- `∑_j ξ_x(j)ξ_z(j) = (δ_xz/c_x + ℋ_xz)/𝔪` at a positive solution. -/
theorem conjPassiveDil_xi (d : RespData l) (hd : RootState d) (hdet : IsUnit (1 - d.Qd).det)
    (hmass : ∀ x, 0 < d.mass x) (x z : Site l) :
    ∑ j, d.ξ j x * d.ξ j z =
      ((if x = z then ((d.mass x : ℝ) : ℂ)⁻¹ else 0) + d.Hk x z) / (d.m : ℂ) := by
  have hm := hd.2.1
  have hmc : ∀ j : Site l, (d.mass j : ℂ) ≠ 0 := fun j => Complex.ofReal_ne_zero.2 (hmass j).ne'
  have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hξ : ∀ j x, d.ξ j x = d.S x j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := fun j x => by
    simp only [RespData.ξ, mulVec, dotProduct, RespData.Zdir, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz2 : ∀ j : Site l, ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) ^ 2 =
      1 / ((d.m : ℂ) * (d.mass j : ℂ)) := fun j => by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (mul_pos hm (hmass j)).le]
    push_cast; rfl
  have h1 : ∑ j, d.ξ j x * d.ξ j z = (d.S * d.S) x z / ((d.m : ℂ) * (d.mass z : ℂ)) := by
    rw [Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : d.S z j = (d.mass j : ℂ) * d.S j z / (d.mass z : ℂ) := by
      rw [eq_div_iff (hmc z), mul_comm, cpd_S_rev d hd hdet z j]
    have hj := hmc j
    have hb := hmc z
    rw [hξ, hξ, mul_mul_mul_comm, ← sq, hz2, e]; field_simp
  have hz := hmc z
  rw [h1, RespData.Hk, Matrix.sub_apply]
  by_cases h : x = z
  · subst h
    rw [one_apply_eq, ite_eq_left rfl]
    field_simp
    ring
  · rw [one_apply_ne h, ite_eq_right h]
    field_simp
    ring

/-- The insertion of the frozen field: the drift matrix of `conjPassiveDil_frozen` has the
diagonal `βy(v + (G̃_xx − ν_x)/y_x)` and the kernel `β²y_xy_zG̃_xzℋ_xz/𝔪`. -/
theorem conjPassiveDil_drift (d : RespData l) (hd : RootState d) (hdet : IsUnit (1 - d.Qd).det)
    (Gt : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ((diagonal fun x => (d.β : ℂ) * ((d.y x : ℂ) * d.v x - d.ν x)) +
      ∑ j, (diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) * Gt *
        diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) x z =
    (if x = z then (d.β : ℂ) * (d.y x : ℂ) * (d.v x + (Gt x x - d.ν x) / (d.y x : ℂ)) else 0) +
      (d.β : ℂ) ^ 2 * (d.y x : ℂ) * (d.y z : ℂ) * Gt x z * d.Hk x z / (d.m : ℂ) := by
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  have h1 : (∑ j, (diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) * Gt *
        diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) x z =
      (d.β : ℂ) ^ 2 * (d.y x : ℂ) * (d.y z : ℂ) * Gt x z * ∑ j, d.ξ j x * d.ξ j z := by
    rw [Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, diagonal_mul]; ring
  have hyx := Complex.ofReal_ne_zero.2 (hy x).ne'
  have hm' := Complex.ofReal_ne_zero.2 hm.ne'
  have hb' := Complex.ofReal_ne_zero.2 hβ.ne'
  rw [Matrix.add_apply, h1, conjPassiveDil_xi d hd hdet hmass]
  by_cases h : x = z
  · subst h
    simp only [diagonal_apply_eq, ite_true, RespData.mass, RespData.h]
    push_cast
    field_simp
    ring
  · simp only [diagonal_apply_ne _ h, ite_eq_right h]; ring

/-- `ℋ` is symmetric at a positive solution. -/
private theorem cpd_Hk_symm (d : RespData l) (hd : RootState d) (hdet : IsUnit (1 - d.Qd).det)
    (hmass : ∀ x, 0 < d.mass x) (x z : Site l) : d.Hk x z = d.Hk z x := by
  have h1 := conjPassiveDil_xi d hd hdet hmass x z
  have h2 := conjPassiveDil_xi d hd hdet hmass z x
  have h3 : ∑ j, d.ξ j x * d.ξ j z = ∑ j, d.ξ j z * d.ξ j x :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, h2] at h3
  have hm0 : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.2.1.ne'
  have h4 := (div_left_inj₀ hm0).1 h3
  by_cases h : x = z
  · subst h; rfl
  · simpa [h, Ne.symm h] using h4

/-- The norm of the insertion of the conjugated frozen field, by the Schur test: the diagonal is
at most `V + D` and the kernel `C̃_xzℋ_xz/𝔪` at most `AK_mH/√𝔪`, all divided by `ω_i`
(§14.6, `‖J‖ = O(ω_i^{−1/2} + √ε)`). -/
theorem conjPassiveDil_insLe (d : RespData l) (hd : RootState d) (hdet : IsUnit (1 - d.Qd).det)
    (Gt : Matrix (Site l) (Site l) ℂ) {W ri : Site l → ℝ} (hW : ∀ x, 0 < W x)
    (hri : ∀ x, 0 < ri x) {wi V D A Km Hh κ : ℝ} (hwi : 0 < wi) (hA : 0 ≤ A) (hKm : 0 ≤ Km)
    (hHh : 0 ≤ Hh) (hκ : ∀ x, Real.sqrt (d.β * d.y x) / ri x ≤ κ) (hV : ∀ x, ‖d.v x‖ ≤ V)
    (hD : ∀ x, ‖(Gt x x - d.ν x) / (d.y x : ℂ)‖ ≤ D)
    (hmass : ∀ x z, d.mass x ≤ Km ^ 2 * d.mass z)
    (hHk : ∀ x, ∑ z, d.mass z * ‖d.Hk x z‖ ^ 2 ≤ Hh ^ 2)
    (hrow : ∀ x, ∑ z, ‖conjPassiveDil_T (fun x => W x * Real.sqrt (d.β * d.y x))
      (fun x => Real.sqrt (d.β * d.y x) / W x) Gt x z‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass x))
    (hcol : ∀ z, ∑ x, ‖conjPassiveDil_T (fun x => W x * Real.sqrt (d.β * d.y x))
      (fun x => Real.sqrt (d.β * d.y x) / W x) Gt x z‖ ^ 2 ≤ A ^ 2 * (d.m * d.mass z)) :
    let X := conjPassiveDil_T (fun x => (ri x / W x)⁻¹) (fun x => (wi * (W x * ri x))⁻¹)
      ((diagonal fun x => (d.β : ℂ) * ((d.y x : ℂ) * d.v x - d.ν x)) +
      ∑ j, (diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) * Gt *
        diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x)
    OpLe X (κ ^ 2 / wi * (V + D + A * Km * Hh / Real.sqrt d.m)) ∧
      OpLe Xᴴ (κ ^ 2 / wi * (V + D + A * Km * Hh / Real.sqrt d.m)) := by
  intro X
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hc : ∀ a, 0 < d.mass a := fun a => mul_pos (div_pos hβ hm) (pow_pos (hy a) 2)
  set r : Site l → ℝ := fun x => Real.sqrt (d.β * d.y x) with hr
  have hr0 : ∀ x, 0 < r x := fun x => Real.sqrt_pos.2 (mul_pos hβ (hy x))
  have hr2 : ∀ x, r x ^ 2 = d.β * d.y x := fun x => Real.sq_sqrt (mul_pos hβ (hy x)).le
  have hκ0 : 0 ≤ κ := (div_pos (hr0 0) (hri 0)).le.trans (hκ 0)
  set T := conjPassiveDil_T (fun x => W x * r x) (fun x => r x / W x) Gt with hT
  have hTe : ∀ x z, T x z = ((W x * r x : ℝ) : ℂ) * ((r z / W z : ℝ) : ℂ) * Gt x z := fun x z => by
    simp only [hT, conjPassiveDil_T, mul_diagonal, diagonal_mul]; ring
  set P : ℝ := V + D + A * Km * Hh / Real.sqrt d.m with hP
  have hsm := Real.sqrt_pos.2 hm
  -- the entries of the insertion
  have hXe : ∀ x z, X x z = (((r x / ri x) * (r z / ri z) / wi : ℝ) : ℂ) *
      ((if x = z then d.v x + (Gt x x - d.ν x) / (d.y x : ℂ) else 0) +
        T x z * d.Hk x z / (d.m : ℂ)) := fun x z => by
    have h0 : X x z = (((ri x / W x)⁻¹ : ℝ) : ℂ) * (((wi * (W z * ri z))⁻¹ : ℝ) : ℂ) *
        ((if x = z then (d.β : ℂ) * (d.y x : ℂ) * (d.v x + (Gt x x - d.ν x) / (d.y x : ℂ)) else 0) +
          (d.β : ℂ) ^ 2 * (d.y x : ℂ) * (d.y z : ℂ) * Gt x z * d.Hk x z / (d.m : ℂ)) := by
      rw [← conjPassiveDil_drift d hd hdet Gt x z]
      simp only [X, conjPassiveDil_T, mul_diagonal, diagonal_mul]; ring
    have e1 : ∀ x, (d.β : ℂ) * (d.y x : ℂ) = (r x : ℂ) ^ 2 := fun x => by
      rw [← Complex.ofReal_pow, hr2]; push_cast; ring
    have e2 : (d.β : ℂ) ^ 2 * (d.y x : ℂ) * (d.y z : ℂ) = (r x : ℂ) ^ 2 * (r z : ℂ) ^ 2 := by
      rw [← e1, ← e1]; ring
    have n1 := Complex.ofReal_ne_zero.2 (hW x).ne'
    have n2 := Complex.ofReal_ne_zero.2 (hW z).ne'
    have n3 := Complex.ofReal_ne_zero.2 (hri x).ne'
    have n4 := Complex.ofReal_ne_zero.2 (hri z).ne'
    have n5 := Complex.ofReal_ne_zero.2 hwi.ne'
    have n6 := Complex.ofReal_ne_zero.2 hm.ne'
    rw [h0, e1, e2, hTe]
    by_cases h : x = z
    · subst h
      simp only [ite_true]
      generalize d.v x + (Gt x x - d.ν x) / (d.y x : ℂ) = q
      push_cast; field_simp
    · simp only [h, ite_false]
      push_cast
      field_simp
      ring
  have hXn : ∀ x z, ‖X x z‖ ≤ κ ^ 2 / wi * ((if x = z then V + D else 0) +
      ‖T x z‖ * ‖d.Hk x z‖ / d.m) := fun x z => by
    rw [hXe, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (mul_pos
      (div_pos (hr0 x) (hri x)) (div_pos (hr0 z) (hri z))) hwi)]
    have h1 : r x / ri x * (r z / ri z) ≤ κ ^ 2 := by
      rw [sq]; exact mul_le_mul (hκ x) (hκ z) (div_pos (hr0 z) (hri z)).le hκ0
    refine mul_le_mul (div_le_div_of_nonneg_right h1 hwi.le) ?_ (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · split_ifs with h
      · exact (norm_add_le _ _).trans (add_le_add (hV x) (hD x))
      · simp
    · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  -- the kernel part
  have hker : ∀ (f : Site l → ℝ) (x : Site l),
      ∑ z, f z ^ 2 ≤ A ^ 2 * (d.m * d.mass x) →
      ∑ z, f z * ‖d.Hk x z‖ / d.m ≤ A * Km * Hh / Real.sqrt d.m := fun f x hf => by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => f z / Real.sqrt (d.mass z))
      (fun z => Real.sqrt (d.mass z) * ‖d.Hk x z‖)
    have h2 : ∑ z, (f z / Real.sqrt (d.mass z)) ^ 2 ≤ (A * Km) ^ 2 * d.m := by
      have h3 : ∀ z, (f z / Real.sqrt (d.mass z)) ^ 2 ≤ Km ^ 2 / d.mass x * f z ^ 2 := fun z => by
        rw [div_pow, Real.sq_sqrt (hc z).le, div_mul_eq_mul_div, div_le_div_iff₀ (hc z) (hc x)]
        nlinarith [mul_le_mul_of_nonneg_left (hmass x z) (sq_nonneg (f z))]
      calc _ ≤ ∑ z, Km ^ 2 / d.mass x * f z ^ 2 := Finset.sum_le_sum fun z _ => h3 z
        _ = Km ^ 2 / d.mass x * ∑ z, f z ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ Km ^ 2 / d.mass x * (A ^ 2 * (d.m * d.mass x)) :=
          mul_le_mul_of_nonneg_left hf (div_nonneg (sq_nonneg _) (hc x).le)
        _ = _ := by have := (hc x).ne'; field_simp
    have h4 : ∑ z, (Real.sqrt (d.mass z) * ‖d.Hk x z‖) ^ 2 ≤ Hh ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) (hHk x)
      rw [mul_pow, Real.sq_sqrt (hc z).le]
    have h5 : ∑ z, f z / Real.sqrt (d.mass z) * (Real.sqrt (d.mass z) * ‖d.Hk x z‖) =
        ∑ z, f z * ‖d.Hk x z‖ := Finset.sum_congr rfl fun z _ => by
      have := (Real.sqrt_pos.2 (hc z)).ne'
      field_simp
    rw [h5] at h1
    have h6 : ∑ z, f z * ‖d.Hk x z‖ ≤ A * Km * Real.sqrt d.m * Hh := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      refine h1.trans ((mul_le_mul h2 h4 (by positivity) (by positivity)).trans (le_of_eq ?_))
      linear_combination (-(A ^ 2 * Km ^ 2 * Hh ^ 2)) * Real.sq_sqrt hm.le
    rw [← Finset.sum_div, div_le_div_iff₀ hm hsm]
    calc _ ≤ A * Km * Real.sqrt d.m * Hh * Real.sqrt d.m :=
          mul_le_mul_of_nonneg_right h6 hsm.le
      _ = A * Km * Hh * (Real.sqrt d.m * Real.sqrt d.m) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hm.le]
  have hrowX : ∀ x, ∑ z, ‖X x z‖ ≤ κ ^ 2 / wi * P := fun x => by
    refine (Finset.sum_le_sum fun z _ => hXn x z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (by simp) ?_) (by positivity)
    exact hker (fun z => ‖T x z‖) x (hrow x)
  have hcolX : ∀ z, ∑ x, ‖X x z‖ ≤ κ ^ 2 / wi * P := fun z => by
    refine (Finset.sum_le_sum fun x _ => hXn x z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (by simp) ?_) (by positivity)
    have h := hker (fun x => ‖T x z‖) z (hcol z)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
    rw [cpd_Hk_symm d hd hdet hc x z]
  exact ⟨conjPassiveCol_schur hrowX hcolX, conjPassiveCol_schur
    (fun a => by simpa [conjTranspose_apply] using hcolX a)
    fun b => by simpa [conjTranspose_apply] using hrowX b⟩

end Insertion

/-! ### Transfer from the moving to the frozen absorption -/

section Field

open scoped Matrix.Norms.L2Operator

variable {l : ℕ} [NeZero l]

/-- The conjugation weight `W = e^{rφ}` as a real vector. -/
def conjPassiveDil_W (φ : Site l → ℝ) (r : ℝ) : Site l → ℝ := fun x => Real.exp (r * φ x)

/-- The frozen matrix `WR_sG̃R_sW⁻¹` of §14.6 in the legs of the state, `W = e^{rφ}`. -/
def conjPassiveDil_C (d : RespData l) (φ : Site l → ℝ) (r v : ℝ) (y0 : Site l → ℝ) :
    Matrix (Site l) (Site l) ℂ :=
  conjPassiveDil_T (fun x => conjPassiveDil_W φ r x * Real.sqrt (d.β * d.y x))
    (fun x => Real.sqrt (d.β * d.y x) / conjPassiveDil_W φ r x) (conjPassiveDil_G d v y0)

omit [NeZero l] in
private theorem cpd_Wz (φ : Site l → ℝ) (r : ℝ) :
    Wz φ (r : ℂ) = diagonal fun x => ((conjPassiveDil_W φ r x : ℝ) : ℂ) := by
  unfold Wz conjPassiveDil_W
  congr 1
  funext x
  push_cast; rfl

omit [NeZero l] in
private theorem cpd_Wz_neg (φ : Site l → ℝ) (r : ℝ) :
    Wz φ (-(r : ℂ)) = diagonal fun x => (((conjPassiveDil_W φ r x)⁻¹ : ℝ) : ℂ) := by
  unfold Wz conjPassiveDil_W
  congr 1
  funext x
  rw [← Real.exp_neg]
  push_cast; ring_nf

/-- The two resolvent identities between the frozen and the moving absorption (§14.6): with
`E = [i(v/β)(y₀ − y)/y]` and `ω = 1 + v/β`, `C̃ = C_ω + C_ωEC̃ = C_ω + C̃EC_ω` after conjugation. -/
theorem conjPassiveDil_resolvent (d : RespData l) (hd : RootState d) (φ : Site l → ℝ) (r : ℝ)
    {v : ℝ} (hv : 0 ≤ v) {y0 : Site l → ℝ} (hy0 : ∀ x, 0 < y0 x) :
    let T := conjPassiveCol_T (realL d) φ r (passiveWidth d.β v)
    let Tt := conjPassiveDil_C d φ r v y0
    let Ed : Matrix (Site l) (Site l) ℂ :=
      diagonal fun x => Complex.I * ((v / d.β * (y0 x / d.y x - 1) : ℝ) : ℂ)
    Tt = T + T * Ed * Tt ∧ Tt = T + Tt * Ed * T := by
  intro T Tt Ed
  obtain ⟨hL, hinv⟩ := conjPassiveCol_lap d hd
  obtain ⟨hGu, hKu, -⟩ := conjPassiveDil_unit d hd hv hy0
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  obtain ⟨hC1, hC2, -⟩ := conjPassiveCol_Cinv d hβ hν hG
  set ω := passiveWidth d.β v with hω
  have hω0 : 0 < ω := by rw [hω, passiveWidth]; positivity
  set R : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)
    with hR
  set Ri : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) with hRi
  have hs : ∀ x, 0 < Real.sqrt (d.β * d.y x) := fun x => Real.sqrt_pos.2 (mul_pos hβ (hy x))
  have hRR : R * Ri = 1 := by
    rw [hR, hRi, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs x).ne', Complex.ofReal_one]
  have hCR : d.C = R * d.G * R := by
    ext x z
    rw [hR, mul_diagonal, diagonal_mul]
    simp only [RespData.C, of_apply]
    rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    have h1 : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    push_cast
    linear_combination (-(Real.sqrt (d.y x) : ℂ) * d.G x z * (Real.sqrt (d.y z) : ℂ)) * h1
  have hCi : d.C⁻¹ = Ri * d.G⁻¹ * Ri := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hCR]
    calc R * d.G * R * (Ri * d.G⁻¹ * Ri) = R * (d.G * (R * Ri) * d.G⁻¹) * Ri := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRR, Matrix.mul_one, mul_nonsing_inv _ hGu, Matrix.mul_one, hRR]
  set K : Matrix (Site l) (Site l) ℂ :=
    d.G⁻¹ - (Complex.I * (v : ℂ)) • diagonal fun x => ((y0 x : ℝ) : ℂ) with hK
  set M : Matrix (Site l) (Site l) ℂ := R * conjPassiveDil_G d v y0 * R with hM
  set P : Matrix (Site l) (Site l) ℂ := (realL d).map (fun r => (r : ℂ)) -
    (Complex.I * (ω : ℝ)) • (1 : Matrix (Site l) (Site l) ℂ) with hP
  have hKP : Ri * K * Ri = P - Ed := by
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, ← hCi, hinv, hP]
    ext x z
    simp only [hRi, Ed, Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul,
      smul_eq_mul]
    by_cases h : x = z
    · subst h
      simp only [diagonal_apply_eq, one_apply_eq]
      have h1 : (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) =
          ((d.β * d.y x : ℝ) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (mul_pos hβ (hy x)).le,
          Complex.ofReal_inv]
      have h2 : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      have h3 : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
      have h4 : (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) * (Complex.I * (v : ℂ) * (y0 x : ℂ)) *
          (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) =
          Complex.I * (v : ℂ) * (y0 x : ℂ) / ((d.β : ℂ) * (d.y x : ℂ)) := by
        rw [mul_right_comm, h1]
        push_cast; field_simp
      rw [h4, hω, passiveWidth]
      push_cast
      field_simp
      ring
    · simp [h]
  have hMK : M * (Ri * K * Ri) = 1 := by
    rw [hM]
    calc R * conjPassiveDil_G d v y0 * R * (Ri * K * Ri) =
          R * (conjPassiveDil_G d v y0 * (R * Ri) * K) * Ri := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hRR, Matrix.mul_one, conjPassiveDil_G, nonsing_inv_mul _ hKu, Matrix.mul_one, hRR]
  have hKM : (Ri * K * Ri) * M = 1 := mul_eq_one_comm.1 hMK
  have hPC : P * Cw (realL d) ω = 1 := conjPassiveCol_res_mul hL hω0.ne'
  have hCP : Cw (realL d) ω * P = 1 := conjPassiveCol_mul_res hL hω0.ne'
  rw [hKP] at hMK hKM
  have e1 : M = Cw (realL d) ω + M * Ed * Cw (realL d) ω := by
    have h1 : M * (P - Ed) * Cw (realL d) ω = Cw (realL d) ω := by rw [hMK, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M P, hPC, Matrix.mul_one] at h1
    exact sub_eq_iff_eq_add.1 h1
  have e2 : M = Cw (realL d) ω + Cw (realL d) ω * Ed * M := by
    have h1 : Cw (realL d) ω * ((P - Ed) * M) = Cw (realL d) ω := by rw [hKM, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hCP, Matrix.one_mul,
      ← Matrix.mul_assoc] at h1
    exact sub_eq_iff_eq_add.1 h1
  have hTt : Tt = Wz φ (r : ℂ) * M * Wz φ (-(r : ℂ)) := by
    rw [cpd_Wz, cpd_Wz_neg]
    ext x z
    simp only [Tt, conjPassiveDil_C, conjPassiveDil_T, hM, hR, mul_diagonal, diagonal_mul]
    push_cast; ring
  have hEd : Wz φ (r : ℂ) * Ed * Wz φ (-(r : ℂ)) = Ed := by
    rw [cpd_Wz, cpd_Wz_neg]
    simp only [Ed, diagonal_mul_diagonal]
    congr 1
    funext x
    have : ((conjPassiveDil_W φ r x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    push_cast; field_simp
  constructor
  · calc Tt = Wz φ (r : ℂ) * M * Wz φ (-(r : ℂ)) := hTt
      _ = Wz φ (r : ℂ) * (Cw (realL d) ω + Cw (realL d) ω * Ed * M) * Wz φ (-(r : ℂ)) := by
          rw [← e2]
      _ = _ := by
          rw [Matrix.mul_add, Matrix.add_mul, conjPassiveCol_conj_mul, conjPassiveCol_conj_mul,
            hEd, ← hTt]
          rfl
  · calc Tt = Wz φ (r : ℂ) * M * Wz φ (-(r : ℂ)) := hTt
      _ = Wz φ (r : ℂ) * (Cw (realL d) ω + M * Ed * Cw (realL d) ω) * Wz φ (-(r : ℂ)) := by
          rw [← e1]
      _ = _ := by
          rw [Matrix.mul_add, Matrix.add_mul, conjPassiveCol_conj_mul, conjPassiveCol_conj_mul,
            hEd, ← hTt]
          rfl

private theorem cpd_mulVec (M : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ u) a‖ ^ 2) ≤ ‖M‖ * Real.sqrt (∑ a, ‖u a‖ ^ 2) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 u)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h; exact h

private theorem cpd_sqrt_add (u w : Site l → ℂ) : Real.sqrt (∑ a, ‖(u + w) a‖ ^ 2) ≤
    Real.sqrt (∑ a, ‖u a‖ ^ 2) + Real.sqrt (∑ a, ‖w a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq] at h
  exact h

private theorem cpd_diag_norm {f : Site l → ℂ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ x, ‖f x‖ ≤ t) :
    ‖(diagonal f : Matrix (Site l) (Site l) ℂ)‖ ≤ t := by
  rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg ht).2 h

/-- The Neumann transfer of §14.6 from `T_ω = WC_ωW⁻¹` to the frozen matrix `T̃ = WC̃W⁻¹` when
`|y₀/y − 1| ≤ δ` and `L₂δ ≤ 1/8`: the operator, column, `2 → 4,c` and fourth column bounds pass with
the factor `8/7`. -/
theorem conjPassiveDil_transfer (d : RespData l) (hd : RootState d) (φ : Site l → ℝ) (r : ℝ)
    {v : ℝ} (hv : 0 ≤ v) {y0 : Site l → ℝ} (hy0 : ∀ x, 0 < y0 x) {δ L₂ : ℝ} (hδ : 0 ≤ δ)
    (hL₂ : 1 ≤ L₂) (hδL : L₂ * δ ≤ 1 / 8) (hy : ∀ x, |y0 x / d.y x - 1| ≤ δ)
    (hcap : OpLe (passiveWidth d.β v •
      conjPassiveCol_T (realL d) φ r (passiveWidth d.β v)) L₂) :
    let ω := passiveWidth d.β v
    let T := conjPassiveCol_T (realL d) φ r ω
    let Tt := conjPassiveDil_C d φ r v y0
    1 ≤ ω ∧ ‖T‖ ≤ L₂ / ω ∧ ‖Tt‖ ≤ 8 / 7 * (L₂ / ω) ∧
    (∀ x, Real.sqrt (∑ z, ‖Tt z x‖ ^ 2) ≤ 8 / 7 * Real.sqrt (∑ z, ‖T z x‖ ^ 2)) ∧
    ∀ X : ℝ, 0 ≤ X → (∀ u : Site l → ℂ, wNorm 4 d.mass (T *ᵥ u) ≤
        X / Real.sqrt ω * Real.sqrt (∑ x, ‖u x‖ ^ 2)) →
      (∀ u : Site l → ℂ, wNorm 4 d.mass (Tt *ᵥ u) ≤
        8 / 7 * (X / Real.sqrt ω) * Real.sqrt (∑ x, ‖u x‖ ^ 2)) ∧
      ∀ x, ∀ k : ℝ, 0 ≤ k → Real.sqrt (∑ z, ‖T z x‖ ^ 2) ≤ Real.sqrt k →
        wNorm 4 d.mass (fun z => T z x) ≤ X * Real.sqrt (ω * k) →
        wNorm 4 d.mass (fun z => Tt z x) ≤ 8 / 7 * (X * Real.sqrt (ω * k)) := by
  intro ω T Tt
  obtain ⟨h1, h2⟩ := conjPassiveDil_resolvent d hd φ r hv hy0
  set Ed : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => Complex.I * ((v / d.β * (y0 x / d.y x - 1) : ℝ) : ℂ) with hEd
  change Tt = T + T * Ed * Tt at h1
  change Tt = T + Tt * Ed * T at h2
  have hβ := hd.1
  have hmass := (field_markov d hd).2.2.2.2.1
  have hvβ : 0 ≤ v / d.β := div_nonneg hv hβ.le
  have hω : ω = 1 + v / d.β := rfl
  have hω1 : 1 ≤ ω := by rw [hω]; linarith
  have hω0 : 0 < ω := by linarith
  have hsω : 0 < Real.sqrt ω := Real.sqrt_pos.2 hω0
  have hL0 : 0 ≤ L₂ := by linarith
  have hδ8 : δ ≤ 1 / 8 := by nlinarith
  have hE : ‖Ed‖ ≤ ω * δ := by
    refine cpd_diag_norm (by positivity) fun x => ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hvβ]
    exact mul_le_mul (by linarith) (hy x) (abs_nonneg _) hω0.le
  have hT : ‖T‖ ≤ L₂ / ω := by
    have h3 := conjPassiveCol_norm_of_opLe hL0 hcap
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hω0] at h3
    rw [le_div_iff₀ hω0]; linarith
  have hTE : ‖T * Ed‖ ≤ 1 / 8 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hT hE (norm_nonneg _) (by positivity)).trans ?_)
    have : L₂ / ω * (ω * δ) = L₂ * δ := by field_simp
    rw [this]; exact hδL
  have hTt : ‖Tt‖ ≤ 8 / 7 * (L₂ / ω) := by
    have h3 : ‖Tt‖ ≤ ‖T‖ + ‖T * Ed‖ * ‖Tt‖ := by
      conv_lhs => rw [h1]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    nlinarith [norm_nonneg Tt]
  have hETt : ‖Ed * Tt‖ ≤ 1 / 7 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hE hTt (norm_nonneg _) (by positivity)).trans ?_)
    have : ω * δ * (8 / 7 * (L₂ / ω)) = 8 / 7 * (L₂ * δ) := by field_simp
    rw [this]; linarith
  have hcolv : ∀ (M : Matrix (Site l) (Site l) ℂ) x, (fun z => M z x) = M *ᵥ Pi.single x 1 :=
    fun M x => by rw [mulVec_single_one]; rfl
  have hcol : ∀ x, Real.sqrt (∑ z, ‖Tt z x‖ ^ 2) ≤ 8 / 7 * Real.sqrt (∑ z, ‖T z x‖ ^ 2) :=
    fun x => by
      have h3 : (fun z => Tt z x) = (fun z => T z x) + (T * Ed) *ᵥ fun z => Tt z x := by
        have h4 := congrArg (fun M => M *ᵥ Pi.single x (1 : ℂ)) h1
        simp only [add_mulVec] at h4
        rw [← mulVec_mulVec] at h4; simpa only [hcolv] using h4
      have h5 : Real.sqrt (∑ z, ‖Tt z x‖ ^ 2) ≤ Real.sqrt (∑ z, ‖T z x‖ ^ 2) +
          Real.sqrt (∑ a, ‖((T * Ed) *ᵥ fun z => Tt z x) a‖ ^ 2) := by
        refine le_trans (le_of_eq ?_) (cpd_sqrt_add (fun z => T z x) _)
        rw [← h3]
      have h6 := cpd_mulVec (T * Ed) (fun z => Tt z x)
      have h7 := mul_le_mul_of_nonneg_right hTE (Real.sqrt_nonneg (∑ z, ‖Tt z x‖ ^ 2))
      linarith
  refine ⟨hω1, hT, hTt, hcol, fun X hX h24 => ⟨fun u => ?_, fun x k hk hk2 h4 => ?_⟩⟩
  · have h3 : Tt *ᵥ u = T *ᵥ (u + (Ed * Tt) *ᵥ u) := by
      conv_lhs => rw [h1]
      rw [add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
    rw [h3]
    have h5 := (cpd_sqrt_add u ((Ed * Tt) *ᵥ u)).trans (add_le_add le_rfl
      ((cpd_mulVec (Ed * Tt) u).trans (mul_le_mul_of_nonneg_right hETt (Real.sqrt_nonneg _))))
    have h6 : 0 ≤ X / Real.sqrt ω := by positivity
    calc _ ≤ X / Real.sqrt ω * (Real.sqrt (∑ a, ‖u a‖ ^ 2) + 1 / 7 * Real.sqrt (∑ a, ‖u a‖ ^ 2)) :=
          (h24 _).trans (mul_le_mul_of_nonneg_left h5 h6)
      _ = _ := by ring
  · have h3 : (fun z => Tt z x) = (fun z => T z x) + T *ᵥ (Ed *ᵥ fun z => Tt z x) := by
      have h4 := congrArg (fun M => M *ᵥ Pi.single x (1 : ℂ)) h1
      simp only [add_mulVec] at h4
      rw [← mulVec_mulVec, ← mulVec_mulVec] at h4; simpa only [hcolv] using h4
    rw [h3]
    have h5 : Real.sqrt (∑ a, ‖(Ed *ᵥ fun z => Tt z x) a‖ ^ 2) ≤ ω * (1 / 7) * Real.sqrt k := by
      refine (cpd_mulVec _ _).trans ?_
      have h6 : Real.sqrt (∑ z, ‖Tt z x‖ ^ 2) ≤ 8 / 7 * Real.sqrt k := (hcol x).trans (by linarith)
      refine (mul_le_mul hE h6 (Real.sqrt_nonneg _) (by positivity)).trans ?_
      have : 0 ≤ ω * Real.sqrt k := by positivity
      nlinarith
    have h7 : wNorm 4 d.mass (T *ᵥ (Ed *ᵥ fun z => Tt z x)) ≤ 1 / 7 * (X * Real.sqrt (ω * k)) := by
      refine (h24 _).trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_))
      rw [Real.sqrt_mul hω0.le]
      have : ω = Real.sqrt ω * Real.sqrt ω := (Real.mul_self_sqrt hω0.le).symm
      field_simp
      rw [Real.sq_sqrt hω0.le]
    refine (Return.transferSquares_w4_add d.mass hmass _ _).trans ?_
    linarith

/-! ### The frozen legs and the paired columns -/

/-- The field `ω_iWR_iG̃R_iW⁻¹`, `W = e^{rφ}`, `R_i = diag √(β_iy_i)`, `ω_i = 1 + v/β_i` (§14.6). -/
def conjPassiveDil_Z (di d : RespData l) (φ : Site l → ℝ) (r v : ℝ) : Matrix (Site l) (Site l) ℂ :=
  conjPassiveDil_T
    (fun x => passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))
    (fun x => Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x) (conjPassiveDil_G d v di.y)

/-- The frozen masses `w_x = ω_i²Kc_x(i)` of §14.6. -/
def conjPassiveDil_w (di : RespData l) (v : ℝ) : Site l → ℝ :=
  fun x => passiveWidth di.β v ^ 2 * (di.m * di.mass x)

/-- The state `d` lies in the window of length two of the frozen state `d_i`: `β = β_ie^{−h}`,
`0 ≤ h ≤ 2`, equal `𝔪`, and `|y_i/y − 1| ≤ δ ≤ 1/8`. -/
def ConjPassiveDil_Win (di d : RespData l) (h δ : ℝ) : Prop :=
  0 < di.β ∧ 0 < di.m ∧ (∀ x, 0 < di.y x) ∧ d.β = di.β * Real.exp (-h) ∧ d.m = di.m ∧
    0 ≤ h ∧ h ≤ 2 ∧ 0 ≤ δ ∧ δ ≤ 1 / 8 ∧ ∀ x, |di.y x / d.y x - 1| ≤ δ

private theorem cpd_exp_two {h : ℝ} (h2 : h ≤ 2) : Real.exp h ≤ 7.4 := by
  have h1 : Real.exp h ≤ Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos 1
  nlinarith

/-- The ratio `q = √(β_iy_i)/√(βy)` of the legs: `7/8 ≤ q² ≤ 9`, `q²c ≤ (8/7)c_i`,
`c ≤ (8/7)²c_i`, and `ω_i ≤ ω ≤ 7.4ω_i`; the field in the legs of the state. -/
private theorem cpd_legs {di d : RespData l} (hd : RootState d) {h δ : ℝ}
    (hw : ConjPassiveDil_Win di d h δ) {v : ℝ} (hv : 0 ≤ v) (φ : Site l → ℝ) :
    ∃ q : Site l → ℝ, (∀ x, 0 < q x) ∧ (∀ x, 7 / 8 ≤ q x ^ 2 ∧ q x ^ 2 ≤ 9) ∧
      (∀ x, 0 < di.mass x) ∧ (∀ x, 0 < d.mass x) ∧
      (∀ x, q x ^ 2 * d.mass x ≤ 8 / 7 * di.mass x) ∧ (∀ x, d.mass x ≤ 64 / 49 * di.mass x) ∧
      1 ≤ passiveWidth di.β v ∧ passiveWidth di.β v ≤ passiveWidth d.β v ∧
      passiveWidth d.β v ≤ 7.4 * passiveWidth di.β v ∧
      (∀ x, q x ^ 2 * passiveWidth di.β v ≤ 9 * passiveWidth d.β v) ∧
      (∀ x, passiveWidth d.β v ≤ 8 / 7 * (q x ^ 2 * passiveWidth di.β v)) ∧
      ∀ r x z, conjPassiveDil_Z di d φ r v x z =
        ((passiveWidth di.β v * (q x * q z) : ℝ) : ℂ) * conjPassiveDil_C d φ r v di.y x z := by
  obtain ⟨hβi, hmi, hyi, hβ, hm, hh0, hh2, hδ0, hδ8, hyy⟩ := hw
  have hy : ∀ x, 0 < d.y x := fun x => by obtain ⟨-, -, H, E, -, hν, -⟩ := hd; exact hν.2.2 x
  have hβ0 := hd.1
  have hm0 := hd.2.1
  have hri : ∀ x, 0 < Real.sqrt (di.β * di.y x) := fun x =>
    Real.sqrt_pos.2 (mul_pos hβi (hyi x))
  have hr : ∀ x, 0 < Real.sqrt (d.β * d.y x) := fun x => Real.sqrt_pos.2 (mul_pos hβ0 (hy x))
  have he1 : 1 ≤ Real.exp h := Real.one_le_exp hh0
  have he2 := cpd_exp_two hh2
  have hβe : di.β = d.β * Real.exp h := by
    rw [hβ, mul_assoc, ← Real.exp_add]; simp
  have hrat : ∀ x, 7 / 8 ≤ di.y x / d.y x ∧ di.y x / d.y x ≤ 9 / 8 := fun x => by
    have := abs_le.1 (hyy x); constructor <;> linarith [this.1, this.2]
  have hq2 : ∀ x, (Real.sqrt (di.β * di.y x) / Real.sqrt (d.β * d.y x)) ^ 2 =
      Real.exp h * (di.y x / d.y x) := fun x => by
    rw [div_pow, Real.sq_sqrt (mul_pos hβi (hyi x)).le, Real.sq_sqrt (mul_pos hβ0 (hy x)).le, hβe]
    have := (hy x).ne'
    field_simp
  have hci : ∀ x, di.mass x = Real.exp h * (di.y x / d.y x) ^ 2 * d.mass x := fun x => by
    have := (hy x).ne'
    simp only [RespData.mass, RespData.h, hβe, hm]; field_simp
  have hc : ∀ x, 0 < d.mass x := (field_markov d hd).2.2.2.2.1
  have hvi : 0 ≤ v / di.β := div_nonneg hv hβi.le
  have hvd : v / d.β = Real.exp h * (v / di.β) := by
    rw [hβe]; field_simp
  have hwi : passiveWidth di.β v = 1 + v / di.β := rfl
  have hwd : passiveWidth d.β v = 1 + Real.exp h * (v / di.β) := by rw [passiveWidth, hvd]
  refine ⟨fun x => Real.sqrt (di.β * di.y x) / Real.sqrt (d.β * d.y x),
    fun x => div_pos (hri x) (hr x), fun x => ?_, fun x => ?_, hc, fun x => ?_, fun x => ?_,
    ?_, ?_, ?_, fun x => ?_, fun x => ?_, fun r x z => ?_⟩
  · rw [hq2]; obtain ⟨h1, h2⟩ := hrat x
    constructor <;> nlinarith
  · rw [hci]; obtain ⟨h1, h2⟩ := hrat x
    have := hc x
    positivity
  · rw [hq2, hci]; obtain ⟨h1, h2⟩ := hrat x
    have h3 : 0 ≤ Real.exp h * (di.y x / d.y x) * d.mass x := by
      have := hc x; have : 0 < di.y x / d.y x := by linarith
      positivity
    nlinarith
  · rw [hci]; obtain ⟨h1, h2⟩ := hrat x
    have h3 : 49 / 64 ≤ Real.exp h * (di.y x / d.y x) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h3 (hc x).le
    linarith
  · rw [hwi]; linarith
  · rw [hwi, hwd]; nlinarith
  · rw [hwi, hwd]; nlinarith
  · beta_reduce
    rw [hq2, hwi, hwd]; obtain ⟨h1, h2⟩ := hrat x
    have h4 : Real.exp h * (di.y x / d.y x) * (v / di.β) ≤ Real.exp h * (9 / 8) * (v / di.β) := by
      gcongr
    have h5 : 0 ≤ Real.exp h * (v / di.β) := by positivity
    have h6 : Real.exp h * (di.y x / d.y x) ≤ 9 := by nlinarith
    nlinarith
  · beta_reduce
    rw [hq2, hwi, hwd]; obtain ⟨h1, h2⟩ := hrat x
    have h4 : Real.exp h * (7 / 8) * (1 + v / di.β) ≤
        Real.exp h * (di.y x / d.y x) * (1 + v / di.β) := by gcongr
    nlinarith
  · simp only [conjPassiveDil_Z, conjPassiveDil_C, conjPassiveDil_T, mul_diagonal, diagonal_mul]
    have h1 : (Real.sqrt (d.β * d.y x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr x).ne'
    have h2 : (Real.sqrt (d.β * d.y z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr z).ne'
    push_cast; field_simp

/-- `T̃(−r)(z, x) = T̃(r)(x, z)` for the frozen matrix. -/
private theorem cpd_C_symm {d : RespData l} (hd : RootState d) {v : ℝ} (hv : 0 ≤ v)
    {y0 : Site l → ℝ} (hy0 : ∀ x, 0 < y0 x) (φ : Site l → ℝ) (r : ℝ) (x z : Site l) :
    conjPassiveDil_C d φ (-r) v y0 z x = conjPassiveDil_C d φ r v y0 x z := by
  have h1 : conjPassiveDil_G d v y0 z x = conjPassiveDil_G d v y0 x z :=
    congrFun (congrFun (conjPassiveDil_unit d hd hv hy0).2.2 x) z
  have hW : ∀ x, conjPassiveDil_W φ (-r) x = (conjPassiveDil_W φ r x)⁻¹ := fun x => by
    unfold conjPassiveDil_W; rw [← Real.exp_neg]; ring_nf
  simp only [conjPassiveDil_C, conjPassiveDil_T, mul_diagonal, diagonal_mul, h1, hW]
  push_cast
  rw [div_inv_eq_mul, div_eq_mul_inv]; ring

/-- The transpose of the conjugated frozen field is the field at the opposite sign. -/
theorem conjPassiveDil_symm {di d : RespData l} (hd : RootState d) {h δ : ℝ}
    (hw : ConjPassiveDil_Win di d h δ) (φ : Site l → ℝ) (r : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (conjPassiveDil_Z di d φ r v)ᵀ = conjPassiveDil_Z di d φ (-r) v := by
  obtain ⟨q, -, -, -, -, -, -, -, -, -, -, -, hZ⟩ := cpd_legs hd hw hv φ
  ext x z
  rw [transpose_apply, hZ, hZ, ← cpd_C_symm hd hv hw.2.2.1 φ r z x, mul_comm (q z)]

/-- `‖w‖_{4,c}⁴ = ∑|w|⁴/c`. -/
private theorem cpd_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]; norm_num

/-- `𝔫(u) ≤ t` from the fourth powers. -/
private theorem cpd_nPair {w : Site l → ℝ} (hw : ∀ a, 0 < w a) {u : Site l ⊕ Site l → ℂ} {t : ℝ}
    (ht : 0 ≤ t) (h : (∑ x, ‖u (Sum.inl x)‖ ^ 4 / w x) + ∑ x, ‖u (Sum.inr x)‖ ^ 4 / w x ≤ t ^ 4) :
    nPair w u ≤ t := by
  unfold nPair
  rw [Fintype.sum_sum_type]
  simp only [pairOf, Sum.elim_inl, Sum.elim_inr, id]
  calc _ ≤ (t ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (add_nonneg
        (Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hw a).le)
        (Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hw a).le)) h (by norm_num)
    _ = t := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast ht (by norm_num)]

/-- The provisional bounds of §14.6 at a state, for one sign: the Hilbert cap `L₂`, the column
factor `κ` of (14.16) [wa:tworates] and both bounds of (14.17) [wa:pass4] with the saving `σ`. -/
def ConjPassiveDil_Caps (d : RespData l) (φ : Site l → ℝ) (r v L₂ κ σ : ℝ) : Prop :=
  let ω := passiveWidth d.β v
  let T := conjPassiveCol_T (realL d) φ r ω
  OpLe (ω • T) L₂ ∧ (∀ x, ∑ z, ‖T z x‖ ^ 2 ≤ κ ^ 2 * (d.m * d.mass x)) ∧
    (∀ u : Site l → ℂ, wNorm 4 d.mass (T *ᵥ u) ≤
      d.m ^ (1 / 4 : ℝ) * σ / Real.sqrt ω * Real.sqrt (∑ x, ‖u x‖ ^ 2)) ∧
    ∀ x, wNorm 4 d.mass (fun z => T z x) ≤
      d.m ^ (1 / 4 : ℝ) * σ * Real.sqrt (ω * d.m * d.mass x)

/-- The bounds of one off-diagonal block of the dilation in the frozen masses. -/
private theorem cpd_block {di d : RespData l} (hd : RootState d) {h δ : ℝ}
    (hw : ConjPassiveDil_Win di d h δ) {v : ℝ} (hv : 0 ≤ v) (φ : Site l → ℝ) {r L₂ κ σ : ℝ}
    (hL₂ : 1 ≤ L₂) (hδL : L₂ * δ ≤ 1 / 8) (hκ : 0 ≤ κ) (hκ4 : κ ≤ 1 / 4) (hσ : 0 ≤ σ)
    (hc : ConjPassiveDil_Caps d φ r v L₂ κ σ) :
    let Tz := conjPassiveDil_Z di d φ r v
    let w := conjPassiveDil_w di v
    (∀ z, ∑ x, ‖Tz x z‖ ^ 2 ≤ w z) ∧
    (∀ z, ∑ x, ‖Tz x z‖ ^ 4 / w x ≤ (16 * σ * Real.sqrt (w z)) ^ 4) ∧
    ∀ u : Site l → ℂ, ∑ x, ‖(Tz *ᵥ u) x‖ ^ 4 / w x ≤ (16 * σ) ^ 4 * (∑ x, ‖u x‖ ^ 2) ^ 2 := by
  intro Tz w
  obtain ⟨q, hq, hq2, hci, hcd, hqc, hcc, hw1, hw2, hw3, -, -, hZ⟩ := cpd_legs hd hw hv φ
  have hw' := hw
  obtain ⟨hβi, hmi, hyi, -, hm, -, -, hδ0, -, hyy⟩ := hw'
  obtain ⟨hcap, hcol, h24, h4⟩ := hc
  have hm0 := hd.2.1
  obtain ⟨hω1, -, -, tcol, tfour⟩ := conjPassiveDil_transfer d hd φ r hv hyi hδ0 hL₂ hδL hyy hcap
  set ω := passiveWidth d.β v with hω
  set ωi := passiveWidth di.β v with hωi
  set T := conjPassiveCol_T (realL d) φ r ω with hT
  set Tt := conjPassiveDil_C d φ r v di.y with hTt
  have hωi0 : 0 < ωi := by linarith
  have hω0 : 0 < ω := by linarith
  have hw0 : ∀ x, 0 < w x := fun x => by
    have := hci x
    simp only [w, conjPassiveDil_w]; positivity
  have hX0 : 0 ≤ d.m ^ (1 / 4 : ℝ) * σ := by positivity
  have hXm : (d.m ^ (1 / 4 : ℝ)) ^ 4 = d.m := by
    rw [← Real.rpow_mul_natCast hm0.le]; norm_num
  obtain ⟨t24, tc4⟩ := tfour _ hX0 h24
  have hTz : ∀ x z, ‖Tz x z‖ = ωi * (q x * q z) * ‖Tt x z‖ := fun x z => by
    have h1 := hq x
    have h2 := hq z
    rw [show Tz x z = _ from hZ r x z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hcolT : ∀ x, Real.sqrt (∑ z, ‖T z x‖ ^ 2) ≤ κ * Real.sqrt (d.m * d.mass x) := fun x => by
    refine (Real.sqrt_le_sqrt (hcol x)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
  have hq4 : ∀ x, q x ^ 4 ≤ 81 := fun x => by nlinarith [(hq2 x).1, (hq2 x).2]
  -- the sum of fourth powers in the frozen masses
  have hfour : ∀ f : Site l → ℂ, ∑ x, (ωi * q x * ‖f x‖) ^ 4 / w x ≤
      106 * ωi ^ 2 / d.m * wNorm 4 d.mass f ^ 4 := fun f => by
    rw [cpd_w4 (fun a => (hcd a).le), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := hcd x
    have h2 := hci x
    have h3 : 1 / di.mass x ≤ 64 / 49 * (1 / d.mass x) := by
      rw [mul_one_div, div_le_div_iff₀ h2 h1]; linarith [hcc x]
    have h5 : q x ^ 4 * (1 / di.mass x) ≤ 106 * (1 / d.mass x) := by
      have h6 := mul_le_mul (hq4 x) h3 (by positivity) (by norm_num)
      have h7 : 0 ≤ 1 / d.mass x := by positivity
      linarith
    have h8 : 0 ≤ ωi ^ 2 / d.m * ‖f x‖ ^ 4 := by positivity
    calc _ = q x ^ 4 * (1 / di.mass x) * (ωi ^ 2 / d.m * ‖f x‖ ^ 4) := by
          simp only [w, conjPassiveDil_w, ← hωi, hm]; field_simp
      _ ≤ 106 * (1 / d.mass x) * (ωi ^ 2 / d.m * ‖f x‖ ^ 4) := mul_le_mul_of_nonneg_right h5 h8
      _ = _ := by ring
  refine ⟨fun z => ?_, fun z => ?_, fun u => ?_⟩
  · have h1 : ∑ x, ‖Tz x z‖ ^ 2 ≤ ∑ x, 9 * ωi ^ 2 * q z ^ 2 * ‖Tt x z‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hTz]
      have h2 : 0 ≤ ωi ^ 2 * q z ^ 2 * ‖Tt x z‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (hq2 x).2 h2]
    have h2 : ∑ x, ‖Tt x z‖ ^ 2 ≤ (8 / 7 * (κ * Real.sqrt (d.m * d.mass z))) ^ 2 :=
      (Real.sqrt_le_left (by positivity)).1 ((tcol z).trans (by linarith [hcolT z]))
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hm0 (hcd z)).le] at h2
    have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith
    have h3 : ∑ x, ‖Tt x z‖ ^ 2 ≤ 4 / 49 * (d.m * d.mass z) := by
      have := mul_le_mul_of_nonneg_right hκ2 (mul_pos hm0 (hcd z)).le
      linarith
    rw [← Finset.mul_sum] at h1
    have hz := hcd z
    have h4 : 9 * ωi ^ 2 * q z ^ 2 * ∑ x, ‖Tt x z‖ ^ 2 ≤
        9 * ωi ^ 2 * q z ^ 2 * (4 / 49 * (d.m * d.mass z)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : ωi ^ 2 * d.m * (q z ^ 2 * d.mass z) ≤ ωi ^ 2 * d.m * (8 / 7 * di.mass z) :=
      mul_le_mul_of_nonneg_left (hqc z) (by positivity)
    have h6 : 0 ≤ ωi ^ 2 * d.m * di.mass z := by have := hci z; positivity
    calc _ ≤ _ := h1.trans h4
      _ = 36 / 49 * (ωi ^ 2 * d.m * (q z ^ 2 * d.mass z)) := by ring
      _ ≤ ωi ^ 2 * d.m * di.mass z := by linarith
      _ = w z := by simp only [w, conjPassiveDil_w, ← hωi, hm]; ring
  · have hz := hcd z
    have hzi := hci z
    have h1 : ∑ x, ‖Tz x z‖ ^ 4 / w x =
        q z ^ 4 * ∑ x, (ωi * q x * ‖Tt x z‖) ^ 4 / w x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hTz]; ring
    have h2 := tc4 z (d.m * d.mass z) (by positivity)
      ((hcolT z).trans (by nlinarith [Real.sqrt_nonneg (d.m * d.mass z)]))
      (by rw [← mul_assoc]; exact h4 z)
    have h3 : wNorm 4 d.mass (fun x => Tt x z) ^ 4 ≤
        (8 / 7 * (d.m ^ (1 / 4 : ℝ) * σ * Real.sqrt (ω * (d.m * d.mass z)))) ^ 4 :=
      pow_le_pow_left₀ (Return.transferSquares_w4_nonneg _ hcd _) h2 4
    have hs : Real.sqrt (ω * (d.m * d.mass z)) ^ 4 = (ω * (d.m * d.mass z)) ^ 2 := by
      rw [show Real.sqrt (ω * (d.m * d.mass z)) ^ 4 = (Real.sqrt (ω * (d.m * d.mass z)) ^ 2) ^ 2 by
        ring, Real.sq_sqrt (by positivity)]
    have hs' : Real.sqrt (w z) ^ 4 = w z ^ 2 := by
      rw [show Real.sqrt (w z) ^ 4 = (Real.sqrt (w z) ^ 2) ^ 2 by ring, Real.sq_sqrt (hw0 z).le]
    have h5 : (8 / 7 * (d.m ^ (1 / 4 : ℝ) * σ * Real.sqrt (ω * (d.m * d.mass z)))) ^ 4 ≤
        2 * d.m * σ ^ 4 * (ω * (d.m * d.mass z)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hXm, hs]
      have : 0 ≤ d.m * σ ^ 4 * (ω * (d.m * d.mass z)) ^ 2 := by positivity
      nlinarith
    have h6 := (hfour fun x => Tt x z).trans
      (mul_le_mul_of_nonneg_left (h3.trans h5) (by positivity))
    have h7 : (ω * (q z ^ 2 * d.mass z)) ^ 2 ≤ (7.4 * ωi * (8 / 7 * di.mass z)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul hw3 (hqc z) (by positivity) (by positivity)) 2
    rw [h1]
    calc _ ≤ q z ^ 4 * (106 * ωi ^ 2 / d.m * (2 * d.m * σ ^ 4 * (ω * (d.m * d.mass z)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 212 * ωi ^ 2 * σ ^ 4 * d.m ^ 2 * (ω * (q z ^ 2 * d.mass z)) ^ 2 := by
          field_simp; ring
      _ ≤ 212 * ωi ^ 2 * σ ^ 4 * d.m ^ 2 * (7.4 * ωi * (8 / 7 * di.mass z)) ^ 2 :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 212 * (7.4 * (8 / 7)) ^ 2 * (σ ^ 4 * w z ^ 2) := by
          simp only [w, conjPassiveDil_w, ← hωi, hm]; ring
      _ ≤ 16 ^ 4 * (σ ^ 4 * w z ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, hs']; ring
  · set f : Site l → ℂ := fun z => ((q z : ℝ) : ℂ) * u z with hf
    have h1 : ∀ x, ‖(Tz *ᵥ u) x‖ = ωi * q x * ‖(Tt *ᵥ f) x‖ := fun x => by
      have e : (Tz *ᵥ u) x = ((ωi * q x : ℝ) : ℂ) * (Tt *ᵥ f) x := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [show Tz x z = _ from hZ r x z, hf]
        push_cast; ring
      have := hq x
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [h1]
    have h2 : ∑ x, ‖f x‖ ^ 2 ≤ 9 * ∑ x, ‖u x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hf]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hq x), mul_pow]
      exact mul_le_mul_of_nonneg_right (hq2 x).2 (sq_nonneg _)
    set S := ∑ x, ‖u x‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF0 : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := pow_le_pow_left₀ (Return.transferSquares_w4_nonneg _ hcd _) (t24 f) 4
    have hs : Real.sqrt (∑ x, ‖f x‖ ^ 2) ^ 4 = (∑ x, ‖f x‖ ^ 2) ^ 2 := by
      rw [show Real.sqrt (∑ x, ‖f x‖ ^ 2) ^ 4 = (Real.sqrt (∑ x, ‖f x‖ ^ 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hF0]
    have hsω : Real.sqrt ω ^ 4 = ω ^ 2 := by
      rw [show Real.sqrt ω ^ 4 = (Real.sqrt ω ^ 2) ^ 2 by ring, Real.sq_sqrt hω0.le]
    have h4' : (8 / 7 * (d.m ^ (1 / 4 : ℝ) * σ / Real.sqrt ω) * Real.sqrt (∑ x, ‖f x‖ ^ 2)) ^ 4 ≤
        2 * (d.m * σ ^ 4 / ω ^ 2) * (9 * S) ^ 2 := by
      have e : (8 / 7 * (d.m ^ (1 / 4 : ℝ) * σ / Real.sqrt ω) * Real.sqrt (∑ x, ‖f x‖ ^ 2)) ^ 4 =
          (8 / 7) ^ 4 * (d.m * σ ^ 4 / ω ^ 2) * (∑ x, ‖f x‖ ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow _ (Real.sqrt ω), mul_pow (d.m ^ (1 / 4 : ℝ)), hXm, hs, hsω]
      rw [e]
      have h5 : (∑ x, ‖f x‖ ^ 2) ^ 2 ≤ (9 * S) ^ 2 := pow_le_pow_left₀ hF0 h2 2
      have h6 : 0 ≤ d.m * σ ^ 4 / ω ^ 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) h6) h5 (sq_nonneg _)
        (by positivity)
    have h5 : (ωi / ω) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hω0).2 hw2)
    calc _ ≤ _ := (hfour (Tt *ᵥ f)).trans
          (mul_le_mul_of_nonneg_left (h3.trans h4') (by positivity))
      _ = 106 * 2 * 81 * (σ ^ 4 * S ^ 2) * (ωi / ω) ^ 2 := by field_simp; ring
      _ ≤ 106 * 2 * 81 * (σ ^ 4 * S ^ 2) * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 16 ^ 4 * (σ ^ 4 * S ^ 2) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

/-- The column and operator hypotheses of (14.14) [wa:trace] for the dilation of the frozen field
at a state of the window, with `K₁ = 1` and `C_* = 16`, from the provisional bounds in both signs
with column factor `κ ≤ 1/4`. -/
theorem conjPassiveDil_cols {di d : RespData l} (hd : RootState d) {h δ : ℝ}
    (hw : ConjPassiveDil_Win di d h δ) {v : ℝ} (hv : 0 ≤ v) (φ : Site l → ℝ) {r L₂ κ σ : ℝ}
    (hL₂ : 1 ≤ L₂) (hδL : L₂ * δ ≤ 1 / 8) (hκ : 0 ≤ κ) (hκ4 : κ ≤ 1 / 4) (hσ : 0 ≤ σ)
    (hc : ∀ s : ℝ, s = 1 ∨ s = -1 → ConjPassiveDil_Caps d φ (s * r) v L₂ κ σ) :
    PairCols 1 16 σ (conjPassiveDil_w di v) (dil (conjPassiveDil_Z di d φ r v)) := by
  have hp := cpd_block hd hw hv φ hL₂ hδL hκ hκ4 hσ (hc 1 (Or.inl rfl))
  have hn := cpd_block hd hw hv φ hL₂ hδL hκ hκ4 hσ (hc (-1) (Or.inr rfl))
  rw [one_mul] at hp
  rw [neg_one_mul, ← conjPassiveDil_symm hd hw φ r hv] at hn
  obtain ⟨p1, p2, p3⟩ := hp
  obtain ⟨n1, n2, n3⟩ := hn
  set Tz := conjPassiveDil_Z di d φ r v with hTz
  set w := conjPassiveDil_w di v with hwd
  have hw0 : ∀ x, 0 < w x := fun x => by
    obtain ⟨-, -, -, hci, -, -, -, hw1, -⟩ := cpd_legs hd hw hv φ
    have h1 := hci x
    have h2 := hw.2.1
    have h3 : 0 < passiveWidth di.β v := by linarith
    simp only [hwd, conjPassiveDil_w]; positivity
  have hH : ∀ x z, ‖Tzᴴ x z‖ = ‖Tzᵀ x z‖ := fun x z => by
    rw [conjTranspose_apply, transpose_apply, norm_star]
  have hz : ∀ x, ‖(0 : ℂ)‖ ^ 4 / w x = 0 := fun x => by simp
  refine ⟨fun v' => ?_, fun v' => ?_, fun u => ?_⟩
  · rcases v' with z | z
    · simpa [dil, Fintype.sum_sum_type, pairOf] using n1 z
    · simpa [dil, Fintype.sum_sum_type, pairOf] using p1 z
  · refine cpd_nPair hw0 (by positivity) ?_
    rcases v' with z | z
    · simp only [dil, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, hz, hH,
        Finset.sum_const_zero, zero_add]
      exact n2 z
    · simp only [dil, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, hz,
        Finset.sum_const_zero, add_zero]
      exact p2 z
  · refine cpd_nPair hw0 (by positivity) ?_
    set u1 : Site l → ℂ := fun x => u (Sum.inl x) with hu1
    set u2 : Site l → ℂ := fun x => u (Sum.inr x) with hu2
    have e1 : ∀ x, (dil Tz *ᵥ u) (Sum.inl x) = (Tz *ᵥ u2) x := fun x => by
      simp [dil, mulVec, dotProduct, Fintype.sum_sum_type, hu2]
    have e2 : ∀ x, ‖(dil Tz *ᵥ u) (Sum.inr x)‖ = ‖(Tzᵀ *ᵥ star u1) x‖ := fun x => by
      rw [← norm_star]
      simp [dil, mulVec, dotProduct, Fintype.sum_sum_type, hu1, star_sum, conjTranspose_apply]
    simp only [e1, e2]
    have h1 := p3 u2
    have h2 := n3 (star u1)
    have e3 : ∑ x, ‖(star u1) x‖ ^ 2 = ∑ x, ‖u1 x‖ ^ 2 := by simp
    rw [e3] at h2
    have hS1 : 0 ≤ ∑ x, ‖u1 x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2 : 0 ≤ ∑ x, ‖u2 x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Fintype.sum_sum_type]
    change _ ≤ (16 * σ * Real.sqrt ((∑ x, ‖u1 x‖ ^ 2) + ∑ x, ‖u2 x‖ ^ 2)) ^ 4
    rw [mul_pow, show ∀ t : ℝ, Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 from fun t => by ring,
      Real.sq_sqrt (add_nonneg hS1 hS2)]
    have h3 : 0 ≤ (16 * σ) ^ 4 := by positivity
    have h4 : (∑ x, ‖u2 x‖ ^ 2) ^ 2 + (∑ x, ‖u1 x‖ ^ 2) ^ 2 ≤
        ((∑ x, ‖u1 x‖ ^ 2) + ∑ x, ‖u2 x‖ ^ 2) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 h3]

/-! ### The size of the insertion and the change of legs -/

/-- `ω∑_z|C_ω(z, x)|² = Im C_ω(x, x)`. -/
private theorem cpd_ward {L : Matrix (Site l) (Site l) ℝ} (hL : L.IsSymm) {w : ℝ} (hw : w ≠ 0)
    (x : Site l) : w * ∑ z, ‖Cw L w z x‖ ^ 2 = (Cw L w x x).im := by
  set A : Matrix (Site l) (Site l) ℂ :=
    L.map (fun r => (r : ℂ)) - (Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) with hA
  set C := Cw L w with hC
  have h1 : A * C = 1 := conjPassiveCol_res_mul hL hw
  have h2 : Cᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h3 : Aᴴ - A = (2 * Complex.I * w) • (1 : Matrix (Site l) (Site l) ℂ) := by
    ext a b
    have hs : L b a = L a b := congrFun (congrFun hL a) b
    by_cases h : a = b
    · subst h
      simp [hA, conjTranspose_apply]
      ring
    · simp [hA, conjTranspose_apply, h, hs]
  have h4 : C - Cᴴ = (2 * Complex.I * w) • (Cᴴ * C) := by
    have h5 : Cᴴ * (Aᴴ - A) * C = C - Cᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← h5, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h5 := congrFun (congrFun h4 x) x
  have h6 : (Cᴴ * C) x x = ((∑ z, ‖C z x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
  rw [Matrix.sub_apply, Matrix.smul_apply, h6, conjTranspose_apply] at h5
  set S : ℝ := ∑ z, ‖C z x‖ ^ 2 with hS
  have h8 : (2 * Complex.I * w) • (S : ℂ) = 2 * Complex.I * ((w * S : ℝ) : ℂ) := by
    push_cast; rw [smul_eq_mul]; ring
  have h9 : C x x - star (C x x) = 2 * Complex.I * ((C x x).im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [h8, h9] at h5; exact (Complex.ofReal_injective (mul_left_cancel₀ (by simp) h5)).symm

/-- `p_{ω,x} = Im C_ω(x, x)/(Kc_x)` for the passive matrix. -/
private theorem cpd_unw_pos (d : RespData l) (hd : RootState d) {w : ℝ}
    (x : Site l) : (passiveN d.C w x x).re = (Cw (realL d) w x x).im := by
  rw [passiveN, (conjPassiveCol_passive d hd).1, Matrix.smul_apply, Matrix.sub_apply,
    conjTranspose_apply]
  set z := Cw (realL d) w x x
  have : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [this, smul_eq_mul, inv_mul_cancel_left₀ (by simp), Complex.ofReal_re]

/-- The unweighted columns of the passive matrix, `‖C_ωe_x‖² ≤ C_passKc_x/ω`. -/
private theorem cpd_unw (d : RespData l) (hd : RootState d) {Cp : ℝ} (hCp : PassiveDiagLine d Cp)
    {w : ℝ} (hw : 1 ≤ w) (x : Site l) :
    ∑ z, ‖Cw (realL d) w z x‖ ^ 2 ≤ Cp * (d.m * d.mass x) / w := by
  have hw0 : 0 < w := by linarith
  have h1 := cpd_ward (conjPassiveCol_lap d hd).1 hw0.ne' x
  have h2 := hCp w hw x
  have hKc := (conjPassiveCol_im_diag d hd x).2.1
  rw [cpd_unw_pos d hd x, div_le_iff₀ hKc] at h2
  rw [le_div_iff₀ hw0]; linarith

/-- The insertion of the conjugated frozen field is `O(ω_i^{−1/2} + (1 + log 𝔟)√ε)`, `ε = J₀/𝔪`
(§14.6): the constant depends on the inverse cap, the size exponent and `C_pass` only, and not on
the provisional cap `L₂`. -/
theorem conjPassiveDil_insertion (C₀ a Cp : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (di d : RespData l) (𝔟 h δ v : ℝ) (φ : Site l → ℝ)
      (r L₂ κ σ : ℝ), RootState d → 1 < 𝔟 → InvBound d C₀ → PolySize d 𝔟 a →
      (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) → PassiveDiagLine d Cp → ConjPassiveDil_Win di d h δ →
      0 ≤ v → 1 ≤ L₂ → L₂ * δ ≤ 1 / 8 → 0 ≤ κ → κ ≤ 1 / 4 →
      (∀ s : ℝ, s = 1 ∨ s = -1 → ConjPassiveDil_Caps d φ (s * r) v L₂ κ σ) →
      let ib : Site l → ℝ := fun x =>
        (Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x)⁻¹
      let ia : Site l → ℝ := fun x =>
        (passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))⁻¹
      let X := conjPassiveDil_T ib ia
        ((diagonal fun x => (d.β : ℂ) * ((d.y x : ℂ) * d.v x - d.ν x)) +
          ∑ j, (diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) *
            conjPassiveDil_G d v di.y * diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x)
      let t := C * (1 / Real.sqrt (passiveWidth di.β v) +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m))
      OpLe X t ∧ OpLe Xᴴ t := by
  obtain ⟨CI, hCI, hI⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨CK, hCK, hK⟩ := warm_wideFixed (2 * (1 + Cp)) (by linarith)
  refine ⟨4 * (CI + 3 * CK + 4 * Real.sqrt CI), by positivity, ?_⟩
  intro l _ di d 𝔟 h δ v φ r L₂ κ σ hd h𝔟 hinv hsize hy hpass hw hv hL₂ hδL hκ hκ4 hc ib ia X t
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd'
  have hw' := hw
  obtain ⟨hβi, hmi, hyi, hββ, hmm, hh0, hh2, hδ0, hδ8, hyy⟩ := hw'
  have hHr : ∀ x z, (H x z).im = 0 := hH.2
  obtain ⟨-, -, -, -, hHk, hvb, -⟩ := hI l H E 𝔟 d hH.1 hHr hβ hm h𝔟 hν hG hinv hsize
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hmass := (field_markov d hd).2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hw1, -, hw3, -⟩ := cpd_legs hd hw hv φ
  set ω := passiveWidth d.β v with hω
  set ωi := passiveWidth di.β v with hωi
  have hωi0 : 0 < ωi := by linarith
  have hvβ : 0 ≤ v / d.β := div_nonneg hv hβ.le
  have hω1 : 1 ≤ ω := by rw [hω, passiveWidth]; linarith
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hlog : 0 < Real.log 𝔟 := Real.log_pos h𝔟
  have hε0 : 0 ≤ Real.sqrt (d.J 0 / d.m) := Real.sqrt_nonneg _
  have hrat : ∀ x, 7 / 8 ≤ di.y x / d.y x ∧ di.y x / d.y x ≤ 9 / 8 := fun x => by
    have := abs_le.1 (hyy x); constructor <;> linarith [this.1, this.2]
  -- the columns of the conjugated frozen matrix
  have hcols : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x,
      ∑ z, ‖conjPassiveDil_C d φ (s * r) v di.y z x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) := by
    intro s hs x
    obtain ⟨hcap, hcol, -⟩ := hc s hs
    obtain ⟨-, -, -, tcol, -⟩ := conjPassiveDil_transfer d hd φ (s * r) hv hyi hδ0 hL₂ hδL hyy hcap
    have hk0 : 0 ≤ d.m * d.mass x := (mul_pos hm (hmass x)).le
    have h1 : Real.sqrt (∑ z, ‖conjPassiveCol_T (realL d) φ (s * r) ω z x‖ ^ 2) ≤
        κ * Real.sqrt (d.m * d.mass x) := by
      refine (Real.sqrt_le_sqrt (hcol x)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
    have h2 : Real.sqrt (∑ z, ‖conjPassiveDil_C d φ (s * r) v di.y z x‖ ^ 2) ≤
        Real.sqrt (d.m * d.mass x) := by
      refine (tcol x).trans ?_
      nlinarith [Real.sqrt_nonneg (d.m * d.mass x)]
    have h3 := (Real.sqrt_le_sqrt_iff hk0).1 h2
    linarith
  have hrow : ∀ x z, ‖conjPassiveDil_C d φ r v di.y x z‖ =
      ‖conjPassiveDil_C d φ (-1 * r) v di.y z x‖ := fun x z => by
    rw [neg_one_mul, cpd_C_symm hd hv hyi]
  -- the bare diagonal drift
  have hD : ∀ x, ‖(conjPassiveDil_G d v di.y x x - d.ν x) / (d.y x : ℂ)‖ ≤
      CK * (v / d.β) / Real.sqrt ω := by
    refine hK l H E v d di.y hH.1 hHr hβ hm hv hν hG (fun x => ⟨hyi x, ?_, ?_⟩)
      (conjPassiveDil_unit d hd hv hyi).2.1 fun x => ?_
    · linarith [(hrat x).2]
    · have h1 := (hrat x).1
      rw [div_le_iff₀ (hyi x)]
      rw [le_div_iff₀ (hy0 x)] at h1; nlinarith [hyi x]
    · have h0 : OpLe (ω • conjPassiveCol_T (realL d) φ 0 ω) 1 :=
        conjPassiveCol_contract (conjPassiveCol_lap d hd).1 φ (by linarith)
      obtain ⟨-, -, -, tcol, -⟩ := conjPassiveDil_transfer d hd φ 0 hv hyi hδ0 le_rfl
        (by linarith) hyy h0
      have h1 : Real.sqrt (∑ z, ‖conjPassiveDil_C d φ 0 v di.y z x‖ ^ 2) ≤
        8 / 7 * Real.sqrt (∑ z, ‖conjPassiveCol_T (realL d) φ 0 ω z x‖ ^ 2) := tcol x
      have e1 : ∀ z, ‖conjPassiveCol_T (realL d) φ 0 ω z x‖ = ‖Cw (realL d) ω z x‖ := fun z => by
        have := conjPassiveCol_conj_norm φ 0 (Cw (realL d) ω) z x
        rw [conjPassiveCol_T, this]; simp
      have e2 : ∀ z, ‖conjPassiveDil_C d φ 0 v di.y z x‖ =
          ‖(d.β : ℂ) * (Real.sqrt (d.y z) : ℂ) * conjPassiveDil_G d v di.y z x *
            (Real.sqrt (d.y x) : ℂ)‖ := fun z => by
        congr 1
        simp only [conjPassiveDil_C, conjPassiveDil_T, mul_diagonal, diagonal_mul,
          conjPassiveDil_W, zero_mul, Real.exp_zero, one_mul, div_one]
        rw [Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
        have h1 : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
        push_cast
        linear_combination ((Real.sqrt (d.y z) : ℂ) * conjPassiveDil_G d v di.y z x *
          (Real.sqrt (d.y x) : ℂ)) * h1
      simp only [e1, e2] at h1
      have h2 := cpd_unw d hd hpass hω1 x
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
      refine h3.trans ?_
      have h4 : 0 ≤ d.m * d.mass x / ω :=
        div_nonneg (mul_pos hm (hmass x)).le (by linarith)
      have h5 : Cp * (d.m * d.mass x) / ω = Cp * (d.m * d.mass x / ω) := by ring
      rw [h5] at h2
      have h6 : (8 / 7 : ℝ) ^ 2 * Cp ≤ (2 * (1 + Cp)) ^ 2 := by nlinarith
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h6 h4
  have hκ2 : ∀ x, Real.sqrt (d.β * d.y x) / Real.sqrt (di.β * di.y x) ≤ 2 := fun x => by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (mul_pos hβi (hyi x)))]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, Real.sq_sqrt (mul_pos hβi (hyi x)).le]
    have h1 := (hrat x).1
    rw [le_div_iff₀ (hy0 x)] at h1
    have h2 : d.β ≤ di.β := by
      rw [hββ]; exact mul_le_of_le_one_right hβi.le (Real.exp_le_one_iff.2 (by linarith))
    have h3 := hyi x
    nlinarith [mul_le_mul h2 (show d.y x ≤ 8 / 7 * di.y x by linarith) (hy0 x).le hβi.le]
  have key := conjPassiveDil_insLe d hd hinv.1 (conjPassiveDil_G d v di.y)
    (W := conjPassiveDil_W φ r) (ri := fun x => Real.sqrt (di.β * di.y x))
    (fun x => Real.exp_pos _) (fun x => Real.sqrt_pos.2 (mul_pos hβi (hyi x))) (wi := ωi)
    (V := CI * (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m)) (D := CK * (v / d.β) / Real.sqrt ω)
    (A := 1) (Km := 4) (Hh := Real.sqrt (CI * d.J 0)) (κ := 2) hωi0 zero_le_one (by norm_num)
    (Real.sqrt_nonneg _) hκ2 hvb hD
    (fun x z => by
      simp only [RespData.mass]
      have hh : 0 < d.h := div_pos hβ hm
      have h1 : d.y x ^ 2 ≤ 16 * d.y z ^ 2 := by nlinarith [(hy x).1, (hy x).2, (hy z).1, (hy z).2]
      nlinarith [mul_le_mul_of_nonneg_left h1 hh.le])
    (fun x => by rw [Real.sq_sqrt (mul_nonneg hCI.le hJ0)]; exact hHk x)
    (fun x => by
      have h1 := hcols (-1) (Or.inr rfl) x
      simp only [← hrow] at h1
      exact h1)
    (fun z => by
      have h1 := hcols 1 (Or.inl rfl) z
      rw [one_mul] at h1
      exact h1)
  have hle : (2 : ℝ) ^ 2 / ωi * (CI * (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) +
      CK * (v / d.β) / Real.sqrt ω + 1 * 4 * Real.sqrt (CI * d.J 0) / Real.sqrt d.m) ≤ t := by
    set e := Real.sqrt (d.J 0 / d.m) with he
    set s := Real.sqrt ωi with hs
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hw1
    have hs2 : s * s = ωi := Real.mul_self_sqrt hωi0.le
    have h1 : Real.sqrt (CI * d.J 0) / Real.sqrt d.m = Real.sqrt CI * e := by
      rw [← Real.sqrt_div (mul_nonneg hCI.le hJ0), he, ← Real.sqrt_mul hCI.le, mul_div_assoc]
    have h2 : CK * (v / d.β) / Real.sqrt ω ≤ 3 * CK * s := by
      have h3 : 0 < Real.sqrt ω := Real.sqrt_pos.2 (by linarith)
      have h4 : Real.sqrt ω ≤ 3 * s := by
        refine (Real.sqrt_le_left (by positivity)).2 ?_
        rw [mul_pow, sq s, hs2]; linarith
      rw [div_le_iff₀ h3]
      have h5 : v / d.β ≤ Real.sqrt ω * Real.sqrt ω := by
        rw [Real.mul_self_sqrt (by linarith), hω, passiveWidth]; linarith
      calc CK * (v / d.β) ≤ CK * (Real.sqrt ω * Real.sqrt ω) :=
            mul_le_mul_of_nonneg_left h5 hCK.le
        _ ≤ CK * (3 * s * Real.sqrt ω) := by gcongr
        _ = _ := by ring
    have h3 : 1 * 4 * Real.sqrt (CI * d.J 0) / Real.sqrt d.m = 4 * (Real.sqrt CI * e) := by
      rw [← h1]; ring
    rw [h3]
    set Lg := 1 + Real.log 𝔟 with hLg
    have hLg1 : 1 ≤ Lg := by linarith
    have hsC := Real.sqrt_nonneg CI
    have h4 : CI * Lg * e + CK * (v / d.β) / Real.sqrt ω + 4 * (Real.sqrt CI * e) ≤
        (CI + 4 * Real.sqrt CI) * (Lg * e) + 3 * CK * s := by
      have h5 : Real.sqrt CI * e ≤ Real.sqrt CI * (Lg * e) := by
        refine mul_le_mul_of_nonneg_left ?_ hsC
        nlinarith
      nlinarith
    have h5 : 1 / ωi ≤ 1 := (div_le_one hωi0).2 hw1
    have h6 : s / ωi = 1 / s := by rw [← hs2]; field_simp
    have h7 : 0 ≤ Lg * e := by positivity
    have h8 : 0 ≤ 1 / s := by positivity
    calc _ ≤ (2 : ℝ) ^ 2 / ωi * ((CI + 4 * Real.sqrt CI) * (Lg * e) + 3 * CK * s) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * (CI + 4 * Real.sqrt CI) * (Lg * e) * (1 / ωi) + 12 * CK * (s / ωi) := by ring
      _ ≤ 4 * (CI + 4 * Real.sqrt CI) * (Lg * e) * 1 + 12 * CK * (1 / s) := by
          rw [h6]; gcongr
      _ ≤ 4 * (CI + 3 * CK + 4 * Real.sqrt CI) * (1 / s + Lg * e) := by
          nlinarith [mul_nonneg hCI.le h8, mul_nonneg hsC h8, mul_nonneg hCK.le h7]
  exact ⟨conjPassiveCol_opLe_mono key.1 (by positivity) hle,
    conjPassiveCol_opLe_mono key.2 (by positivity) hle⟩

/-! ### The gate of the trace estimate -/

/-- The dilation and its block have the same norm bound. -/
theorem conjPassiveDil_dilLe {T : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpLe2 (dil T) t ↔ OpLe T t := by
  refine ⟨fun h u => ?_, fun h => (conjPassiveDil_opLe2 h ?_).2⟩
  · have h1 := h (Sum.elim 0 u)
    simpa [dil, mulVec, dotProduct, Fintype.sum_sum_type] using h1
  · refine conjPassiveCol_opLe_of_norm ?_
    rw [Matrix.l2_opNorm_conjTranspose]; exact conjPassiveCol_norm_of_opLe ht h

/-- At the frozen state the field is `ω_iT_{ω_i}`. -/
theorem conjPassiveDil_start (di : RespData l) (hd : RootState di) (φ : Site l → ℝ) (r : ℝ)
    {v : ℝ} (hv : 0 ≤ v) : conjPassiveDil_Z di di φ r v =
      passiveWidth di.β v • conjPassiveCol_T (realL di) φ r (passiveWidth di.β v) := by
  have hy : ∀ x, 0 < di.y x := fun x => by obtain ⟨-, -, H, E, -, hν, -⟩ := hd; exact hν.2.2 x
  have h1 := (conjPassiveDil_resolvent di hd φ r hv hy).1
  have hE : (diagonal fun x => Complex.I * ((v / di.β * (di.y x / di.y x - 1) : ℝ) : ℂ) :
      Matrix (Site l) (Site l) ℂ) = 0 := by
    ext x z
    by_cases h : x = z
    · subst h; simp [(hy x).ne']
    · simp [h]
  rw [hE, Matrix.mul_zero, Matrix.zero_mul, add_zero] at h1
  rw [← h1]
  ext x z
  simp only [conjPassiveDil_Z, conjPassiveDil_C, conjPassiveDil_T, mul_diagonal, diagonal_mul,
    Matrix.smul_apply, Complex.real_smul]
  push_cast; ring

/-- Conversion back to the actual legs (§14.6): a bound `R_*` of the field gives
`‖ωT_ω‖ ≤ (4/3)R_*` when `R_*δ ≤ 1/8`. -/
theorem conjPassiveDil_back {di d : RespData l} (hd : RootState d) {h δ : ℝ}
    (hw : ConjPassiveDil_Win di d h δ) {v : ℝ} (hv : 0 ≤ v) (φ : Site l → ℝ) (r : ℝ) {Rs : ℝ}
    (hR : 0 ≤ Rs) (hRδ : Rs * δ ≤ 1 / 8) (hZ : OpLe (conjPassiveDil_Z di d φ r v) Rs) :
    OpLe (passiveWidth d.β v • conjPassiveCol_T (realL d) φ r (passiveWidth d.β v))
      (4 / 3 * Rs) := by
  obtain ⟨q, hq, hq2, -, -, -, -, hw1, hw2, -, -, hw3, hZe⟩ := cpd_legs hd hw hv φ
  have h2 := (conjPassiveDil_resolvent d hd φ r hv hw.2.2.1).2
  set ω := passiveWidth d.β v with hω
  set ωi := passiveWidth di.β v with hωi
  set T := conjPassiveCol_T (realL d) φ r ω with hT
  set Tt := conjPassiveDil_C d φ r v di.y with hTt
  set Ed : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => Complex.I * ((v / d.β * (di.y x / d.y x - 1) : ℝ) : ℂ) with hEd
  change Tt = T + Tt * Ed * T at h2
  have hωi0 : 0 < ωi := by linarith
  have hω0 : 0 < ω := by linarith
  have hvβ : 0 ≤ v / d.β := div_nonneg hv hd.1.le
  have hδ := hw.2.2.2.2.2.2.2.1
  have hyy := hw.2.2.2.2.2.2.2.2.2
  have hE : ‖Ed‖ ≤ ω * δ := by
    refine cpd_diag_norm (by positivity) fun x => ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hvβ]
    exact mul_le_mul (by rw [hω, passiveWidth]; linarith) (hyy x) (abs_nonneg _) hω0.le
  -- the frozen matrix from the field
  set c := Real.sqrt (8 / 7 * (ωi / ω)) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c * c = 8 / 7 * (ωi / ω) := Real.mul_self_sqrt (by positivity)
  set Qi : Matrix (Site l) (Site l) ℂ := diagonal fun x => (((q x)⁻¹ : ℝ) : ℂ) with hQi
  have hQn : ‖Qi‖ ≤ c := by
    refine cpd_diag_norm hc0 fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hq x))]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 := hw3 x
    have h4 := hq x
    rw [inv_pow, inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hω0]; linarith
  have hTe : Tt = (((ωi : ℝ) : ℂ))⁻¹ • (Qi * conjPassiveDil_Z di d φ r v * Qi) := by
    ext x z
    rw [Matrix.smul_apply, hQi, mul_diagonal, diagonal_mul, hZe]
    have h3 := Complex.ofReal_ne_zero.2 (hq x).ne'
    have h4 := Complex.ofReal_ne_zero.2 (hq z).ne'
    have h5 := Complex.ofReal_ne_zero.2 hωi0.ne'
    push_cast
    rw [smul_eq_mul]
    field_simp
    rfl
  have hTn : ‖Tt‖ ≤ 8 / 7 * (Rs / ω) := by
    have h3 := conjPassiveCol_norm_of_opLe hR hZ
    rw [hTe, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hωi0]
    have h4 : ‖Qi * conjPassiveDil_Z di d φ r v * Qi‖ ≤ c * Rs * c :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hQn h3 (norm_nonneg _) hc0)) hQn (norm_nonneg _) (by positivity))
    calc _ ≤ ωi⁻¹ * (c * Rs * c) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ωi⁻¹ * Rs * (c * c) := by ring
      _ = _ := by rw [hc2]; field_simp
  have hTE : ‖Tt * Ed‖ ≤ 1 / 7 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hTn hE (norm_nonneg _) (by positivity)).trans ?_)
    have : 8 / 7 * (Rs / ω) * (ω * δ) = 8 / 7 * (Rs * δ) := by field_simp
    rw [this]; linarith
  have hTf : ‖T‖ ≤ 4 / 3 * (Rs / ω) := by
    have h3 : T = Tt - Tt * Ed * T := eq_sub_iff_add_eq.2 h2.symm
    have h4 : ‖T‖ ≤ ‖Tt‖ + ‖Tt * Ed‖ * ‖T‖ := by
      conv_lhs => rw [h3]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
    nlinarith [norm_nonneg T]
  refine conjPassiveCol_opLe_of_norm ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hω0]
  calc ω * ‖T‖ ≤ ω * (4 / 3 * (Rs / ω)) := mul_le_mul_of_nonneg_left hTf hω0.le
    _ = _ := by field_simp

/-- The insertions `B(j)` of the paired field of §14.6 in the noise direction `j`. -/
def conjPassiveDil_B (di d : RespData l) (v : ℝ) (j : Site l) :
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
  conjPassiveDil_ins (-(diagonal fun x =>
    ((d.β * d.y x / (passiveWidth di.β v * (di.β * di.y x)) : ℝ) : ℂ) * d.ξ j x))

/-- The drift insertion `J'` of the paired field of §14.6. -/
def conjPassiveDil_J (di d : RespData l) (φ : Site l → ℝ) (r v : ℝ) :
    Matrix (Site l ⊕ Site l) (Site l ⊕ Site l) ℂ :=
  conjPassiveDil_ins (conjPassiveDil_T
    (fun x => (Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x)⁻¹)
    (fun x => (passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))⁻¹)
    ((diagonal fun x => (d.β : ℂ) * ((d.y x : ℂ) * d.v x - d.ν x)) +
      ∑ j, (diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) *
        conjPassiveDil_G d v di.y * diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x))

/-- The gate of (14.14) [wa:trace] for the passive widths (§14.6). At a state of a base branch in
the window of the frozen state `d_i`, under the provisional bounds in both signs, the dilation
`Z'` of `ω_iWR_iG̃R_iW⁻¹` is Hermitian, `n_jZ' = Z'B(j)Z'`, `𝓛Z' = Z'J'Z'`, and the noise, column
and insertion hypotheses hold with `w_x = ω_i²Kc_x(i)`, `K₁ = 1`, `C_* = 16`, `C_q = C₀²` and
`‖J'‖ ≤ C(ω_i^{−1/2} + (1 + log 𝔟)√ε)`; `C` does not depend on the provisional cap `L₂`. -/
theorem conjPassiveDil_gate (C₀ a Cp : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
      BranchState' H0 E γ Y a C₀ 𝔟 ν U p → RootState (baseBranch H0 E γ Y ν p) →
      (∀ x, 1 / 2 ≤ (baseBranch H0 E γ Y ν p).y x ∧ (baseBranch H0 E γ Y ν p).y x ≤ 2) →
      PassiveDiagLine (baseBranch H0 E γ Y ν p) Cp →
      ∀ (di : RespData l) (h δ v : ℝ) (φ : Site l → ℝ) (r L₂ κ σ : ℝ),
      ConjPassiveDil_Win di (baseBranch H0 E γ Y ν p) h δ → 0 ≤ v → 1 ≤ L₂ → L₂ * δ ≤ 1 / 8 →
      0 ≤ κ → κ ≤ 1 / 4 → 0 ≤ σ →
      (∀ s : ℝ, s = 1 ∨ s = -1 →
        ConjPassiveDil_Caps (baseBranch H0 E γ Y ν p) φ (s * r) v L₂ κ σ) →
      let d := baseBranch H0 E γ Y ν p
      let Zf := fun q => dil (conjPassiveDil_Z di (baseBranch H0 E γ Y ν q) φ r v)
      let B := conjPassiveDil_B di d v
      let J' := conjPassiveDil_J di d φ r v
      (∀ x z, ContDiffAt ℝ 2 (fun q => conjPassiveDil_Z di (baseBranch H0 E γ Y ν q) φ r v x z) p) ∧
      (Zf p).IsHermitian ∧
      (∀ j u u', noiseCoef γ (fun q => Zf q u u') p j = (Zf p * B j * Zf p) u u') ∧
      (∀ u u', gen γ (fun q => Zf q u u') p = (Zf p * J' * Zf p) u u') ∧
      PairNoise (conjPassiveDil_w di v) (C₀ ^ 2) B ∧
      PairCols 1 16 σ (conjPassiveDil_w di v) (Zf p) ∧
      OpLe2 J' (C * (1 / Real.sqrt (passiveWidth di.β v) +
        (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m))) := by
  obtain ⟨C, hC, hI⟩ := conjPassiveDil_insertion C₀ a Cp hC₀ ha hCp
  refine ⟨C, hC, ?_⟩
  intro l _ H0 E γ Y 𝔟 ν U p hst hd hy hpass di h δ v φ r L₂ κ σ hw hv hL₂ hδL hκ hκ4 hσ hc d Zf B
    J'
  have hst' := hst
  obtain ⟨-, hγ, -, h𝔟, -, -, hinv, hsize⟩ := hst'
  have hw' := hw
  obtain ⟨hβi, hmi, hyi, hββ, hmm, hh0, -⟩ := hw'
  have hy0 : ∀ x, 0 < d.y x := fun x => by linarith [(hy x).1]
  have hωi0 : 0 < passiveWidth di.β v := by
    have : 0 ≤ v / di.β := div_nonneg hv hβi.le
    rw [passiveWidth]; linarith
  have hW : ∀ x, 0 < conjPassiveDil_W φ r x := fun x => Real.exp_pos _
  have hri : ∀ x, 0 < Real.sqrt (di.β * di.y x) := fun x =>
    Real.sqrt_pos.2 (mul_pos hβi (hyi x))
  obtain ⟨f1, f2, f3⟩ := conjPassiveDil_frozen hst hd hv hyi
  obtain ⟨g1, g2⟩ := conjPassiveDil_dil hγ
    (F := fun q => conjPassiveDil_G (baseBranch H0 E γ Y ν q) v di.y)
    (a := fun x => passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))
    (b := fun x => Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x)
    (fun x => mul_pos hωi0 (mul_pos (hW x) (hri x))) (fun x => div_pos (hri x) (hW x)) f1 f2 f3
  have hB : ∀ j, conjPassiveDil_ins (-conjPassiveDil_T
      (fun x => (Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x)⁻¹)
      (fun x => (passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))⁻¹)
      (diagonal fun x => (d.β : ℂ) * (d.y x : ℂ) * d.ξ j x)) = B j := fun j => by
    simp only [B, conjPassiveDil_B]
    congr 2
    ext x z
    simp only [conjPassiveDil_T, mul_diagonal]
    by_cases hxz : x = z
    · subst hxz
      simp only [diagonal_apply_eq]
      have h1 : ((Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x)⁻¹ *
          (passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))⁻¹ : ℝ) =
          (passiveWidth di.β v * (di.β * di.y x))⁻¹ := by
        have h2 := (hW x).ne'
        have h3 := (hri x).ne'
        have h4 := Real.mul_self_sqrt (mul_pos hβi (hyi x)).le
        rw [← mul_inv]
        congr 1
        calc _ = passiveWidth di.β v * (Real.sqrt (di.β * di.y x) *
              Real.sqrt (di.β * di.y x)) := by field_simp
          _ = _ := by rw [h4]
      calc _ = (((Real.sqrt (di.β * di.y x) / conjPassiveDil_W φ r x)⁻¹ *
          (passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)))⁻¹ : ℝ) :
            ℂ) * ((d.β : ℂ) * (d.y x : ℂ) * d.ξ j x) := by push_cast; ring
        _ = _ := by rw [h1]; push_cast; ring
    · simp [hxz]
  refine ⟨fun x z => ?_, conjPassiveDil_herm _, fun j u u' => ?_, fun u u' => g2 u u', ?_,
    conjPassiveDil_cols hd hw hv φ hL₂ hδL hκ hκ4 hσ hc, ?_⟩
  · have e : (fun q => conjPassiveDil_Z di (baseBranch H0 E γ Y ν q) φ r v x z) = fun q =>
        (((passiveWidth di.β v * (conjPassiveDil_W φ r x * Real.sqrt (di.β * di.y x)) : ℝ) : ℂ) *
          ((Real.sqrt (di.β * di.y z) / conjPassiveDil_W φ r z : ℝ) : ℂ)) *
          conjPassiveDil_G (baseBranch H0 E γ Y ν q) v di.y x z := by
      funext q
      simp only [conjPassiveDil_Z, conjPassiveDil_T, mul_diagonal, diagonal_mul]; ring
    rw [e]; exact contDiffAt_const.mul (f1 x z)
  · rw [← hB]; exact g1 j u u'
  · exact conjPassiveDil_noise C₀ hC₀ di d 0 h hh0 hβi (by rw [sub_zero]; exact hββ) hmm hmi hyi
      hy0 hinv hωi0
  · obtain ⟨i1, i2⟩ := hI l di d 𝔟 h δ v φ r L₂ κ σ hd h𝔟 hinv hsize hy hpass hw hv hL₂ hδL hκ
      hκ4 hc
    exact (conjPassiveDil_opLe2 i1 i2).1

/-- The insertion of `conjPassiveDil_gate` meets the operator hypothesis of (14.14) [wa:trace]
(§14.6): with the size bound `M = 2𝔟^A` of the states and `ε ≤ 𝔟^{−d/12}`, `d = dExp`, the bound
`C(ω_i^{−1/2} + (1 + log M)√ε)` is at most any `η > 0` for `ω_i ≥ L₃` and `𝔟 ≥ 𝔟₀`. -/
theorem conjPassiveDil_budget (C A η : ℝ) (hC : 0 < C) (hη : 0 < η) :
    ∃ L₃ 𝔟₀ : ℝ, 1 ≤ L₃ ∧ 1 < 𝔟₀ ∧ ∀ ω ε 𝔟 : ℝ, L₃ ≤ ω → 𝔟₀ ≤ 𝔟 → ε ≤ 𝔟 ^ (-(dExp / 12)) →
      C * (1 / Real.sqrt ω + (1 + Real.log (2 * 𝔟 ^ A)) * Real.sqrt ε) ≤ η := by
  have hd : 0 < dExp / 24 := by norm_num [dExp]
  have h1 : Filter.Tendsto (fun x : ℝ => (1 + Real.log 2) * x ^ (-(dExp / 24)) +
      |A| * (Real.log x / x ^ (dExp / 24))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop hd).const_mul (1 + Real.log 2)).add
      ((isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.const_mul |A|)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds
    (by positivity : 0 < η / (2 * C))))
  refine ⟨max 1 ((2 * C / η) ^ 2), max 2 b, le_max_left _ _, by simp, fun ω ε 𝔟 hω h𝔟 hε => ?_⟩
  have h2 : 2 ≤ 𝔟 := (le_max_left _ _).trans h𝔟
  have h0 : 0 < 𝔟 := by linarith
  have hω1 : 2 * C / η ≤ Real.sqrt ω := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hω)
  have h3 : 1 / Real.sqrt ω ≤ η / (2 * C) := by
    refine (one_div_le_one_div_of_le (by positivity) hω1).trans (le_of_eq ?_); field_simp
  have h4 : Real.sqrt ε ≤ 𝔟 ^ (-(dExp / 24)) := by
    refine (Real.sqrt_le_left (Real.rpow_nonneg h0.le _)).2 (hε.trans (le_of_eq ?_))
    rw [← Real.rpow_mul_natCast h0.le]; congr 1; push_cast; ring
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h6 : 0 ≤ Real.log 𝔟 := Real.log_nonneg (by linarith)
  have h7 : 1 + Real.log (2 * 𝔟 ^ A) ≤ 1 + Real.log 2 + |A| * Real.log 𝔟 := by
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos h0 _).ne', Real.log_rpow h0]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) h6]
  have h8 : (1 + Real.log (2 * 𝔟 ^ A)) * Real.sqrt ε ≤ η / (2 * C) := by
    refine ((mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left
      h4 (by positivity))).trans (le_trans (le_of_eq ?_) (hb 𝔟 ((le_max_right _ _).trans h𝔟)).le)
    rw [div_eq_mul_inv (Real.log 𝔟), ← Real.rpow_neg h0.le]; ring
  calc _ ≤ C * (η / (2 * C) + η / (2 * C)) := mul_le_mul_of_nonneg_left (add_le_add h3 h8) hC.le
    _ = η := by field_simp; ring

end Field

/-! ### Derivative caps of the frozen field -/

section CapsGen

open Filter Topology

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

private theorem cpd_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]; exact hf.2.2 q hq j hj

private theorem cpd_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T c : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) :
    branchStep_cap U (fun q => L (f q)) (c * T) := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨mul_nonneg hc hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  exact mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) hc

/-- Leibniz' rule for a bilinear map of norm at most one, with `2^n` for the binomial sum. -/
private theorem cpd_bilin {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (B : F' →L[ℝ] G' →L[ℝ] H') (hB : ‖B‖ ≤ 1) {U : Set E'} (hU : IsOpen U) {f : E' → F'}
    {g : E' → G'} {n : ℕ} {P Q : ℝ} (hP : 0 ≤ P) (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U)
    {q : E'} (hq : q ∈ U) (hfb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f q‖ ≤ P)
    (hgb : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g q‖ ≤ Q) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) q‖ ≤ 2 ^ n * (P * Q) := by
  rw [← iteratedFDerivWithin_of_isOpen n hU hq]
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf hg hU.uniqueDiffOn hq le_rfl
    hB).trans ?_
  have h1 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U q‖ *
      ‖iteratedFDerivWithin ℝ (n - i) g U q‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (P * Q) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [iteratedFDerivWithin_of_isOpen i hU hq, iteratedFDerivWithin_of_isOpen (n - i) hU hq,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hfb i (by have := Finset.mem_range.1 hi; omega))
      (hgb _ (Nat.sub_le _ _)) (norm_nonneg _) hP) (Nat.cast_nonneg _)
  refine h1.trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  congr 1
  exact_mod_cast Nat.sum_range_choose n

/-- Caps of an inverse: if `gf = fg = 1` on an open set, `f` has cap `T ≥ 1` and `‖g‖ ≤ T`, then
`g` is `C³` with derivatives of order at most three bounded by `256T^{15}`. -/
theorem conjPassiveDil_capInv {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {U : Set E'} (hU : IsOpen U) {f g : E' → 𝔸} {T : ℝ} (hT : 1 ≤ T)
    (hf : ContDiffOn ℝ 3 f U) (hfb : ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ T)
    (h1 : ∀ q ∈ U, f q * g q = 1) (h2 : ∀ q ∈ U, g q * f q = 1) (hg : ∀ q ∈ U, ‖g q‖ ≤ T) :
    branchStep_cap U g (256 * T ^ 15) := by
  have hT0 : 0 < T := by linarith
  set u : ∀ q ∈ U, 𝔸ˣ := fun q hq => ⟨f q, g q, h1 q hq, h2 q hq⟩ with hu
  have hgi : ∀ q ∈ U, g q = Ring.inverse (f q) := fun q hq =>
    (Ring.inverse_unit (u q hq)).symm
  have hgc : ContDiffOn ℝ 3 g U := by
    refine ContDiffOn.congr (fun q hq => ?_) hgi
    exact ((contDiffAt_ringInverse ℝ (u q hq)).comp q
      (hf.contDiffAt (hU.mem_nhds hq))).contDiffWithinAt
  set ML := ContinuousLinearMap.mulLeftRight ℝ 𝔸 with hML
  have hMLn := ContinuousLinearMap.opNorm_mulLeftRight_le ℝ 𝔸
  set CL := ContinuousLinearMap.compL ℝ E' 𝔸 𝔸 with hCL
  have hCLn := ContinuousLinearMap.norm_compL_le ℝ E' 𝔸 𝔸
  have hD : ∀ q ∈ U, fderiv ℝ g q = -(CL (ML (g q) (g q)) (fderiv ℝ f q)) := fun q hq => by
    have h3 := (hasFDerivAt_ringInverse (𝕜 := ℝ) (u q hq)).comp q
      ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
    have h4 : g =ᶠ[𝓝 q] fun q' => Ring.inverse (f q') :=
      Filter.eventually_of_mem (hU.mem_nhds hq) hgi
    rw [h4.fderiv_eq]
    refine h3.fderiv.trans ?_
    ext v
    simp [hML, hCL, hu]
  have hfd : ∀ n : ℕ, n ≤ 2 → ContDiffOn ℝ n (fderiv ℝ f) U := fun n hn =>
    hf.fderiv_of_isOpen hU (by exact_mod_cast (by omega : n + 1 ≤ 3))
  have hgn : ∀ n : ℕ, n ≤ 3 → ContDiffOn ℝ n g U := fun n hn => hgc.of_le (by exact_mod_cast hn)
  have hstep : ∀ n : ℕ, n ≤ 2 → ∀ P : ℝ, 0 ≤ P →
      (∀ q ∈ U, ∀ j ≤ n, ‖iteratedFDeriv ℝ j g q‖ ≤ P) → ∀ q ∈ U,
      ‖iteratedFDeriv ℝ (n + 1) g q‖ ≤ 2 ^ n * (2 ^ n * (P * P) * T) := by
    intro n hn P hP hb q hq
    rw [← norm_iteratedFDeriv_fderiv]
    have h4 : fderiv ℝ g =ᶠ[𝓝 q] fun q' => -(CL (ML (g q') (g q')) (fderiv ℝ f q')) :=
      Filter.eventually_of_mem (hU.mem_nhds hq) hD
    rw [(h4.iteratedFDeriv ℝ n).eq_of_nhds,
      show (fun q' => -(CL (ML (g q') (g q')) (fderiv ℝ f q'))) =
        -(fun q' => CL (ML (g q') (g q')) (fderiv ℝ f q')) from rfl, iteratedFDeriv_neg_apply,
      norm_neg]
    refine cpd_bilin (f := fun q' => ML (g q') (g q')) (g := fderiv ℝ f)
      (P := 2 ^ n * (P * P)) (Q := T) CL hCLn hU (by positivity) ?_ (hfd n hn) hq
      (fun j hj => ?_) fun j hj => ?_
    · exact (ML.contDiff.comp_contDiffOn (hgn n (by omega))).clm_apply (hgn n (by omega))
    · have hj3 : j ≤ 3 := by omega
      refine (cpd_bilin (f := g) (g := g) (P := P) (Q := P) ML hMLn hU hP (hgn j hj3) (hgn j hj3) hq
        (fun i hi => hb q hq i (hi.trans hj)) fun i hi => hb q hq i (hi.trans hj)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    · rw [norm_iteratedFDeriv_fderiv]; exact hfb q hq _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have b0 : ∀ q ∈ U, ∀ j ≤ (0 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ T := fun q hq j hj => by
    rw [Nat.le_zero.1 hj, norm_iteratedFDeriv_zero]; exact hg q hq
  have hp : ∀ m n : ℕ, m ≤ n → T ^ m ≤ T ^ n := fun m n h => pow_le_pow_right₀ hT h
  have b1 : ∀ q ∈ U, ∀ j ≤ (1 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ T ^ 3 := fun q hq j hj => by
    rcases Nat.lt_or_ge j 1 with h | h
    · exact (b0 q hq j (by omega)).trans (by simpa using hp 1 3 (by norm_num))
    · obtain rfl : j = 1 := by omega
      exact (hstep 0 (by omega) T hT0.le b0 q hq).trans (le_of_eq (by ring))
  have b2 : ∀ q ∈ U, ∀ j ≤ (2 : ℕ), ‖iteratedFDeriv ℝ j g q‖ ≤ 4 * T ^ 7 := fun q hq j hj => by
    rcases Nat.lt_or_ge j 2 with h | h
    · have := hp 3 7 (by norm_num)
      have h7 : 0 < T ^ 7 := by positivity
      exact (b1 q hq j (by omega)).trans (by linarith)
    · obtain rfl : j = 2 := by omega
      exact (hstep 1 (by omega) _ (by positivity) b1 q hq).trans (le_of_eq (by ring))
  refine ⟨by positivity, hgc, fun q hq j hj => ?_⟩
  rcases Nat.lt_or_ge j 3 with h | h
  · have := hp 7 15 (by norm_num)
    have h7 : 0 < T ^ 15 := by positivity
    exact (b2 q hq j (by omega)).trans (by linarith)
  · obtain rfl : j = 3 := by omega
    exact (hstep 2 le_rfl _ (by positivity) b2 q hq).trans (le_of_eq (by ring))

/-- The time and space slices of a capped function of the state `(Z, s)`: derivative caps in `Z`,
second-order regularity in `s`, and the Lipschitz bound of the second derivatives in `s`. -/
private theorem cpd_slices {ι : Type*} [Fintype ι] {F : (ι → ℝ) × ℝ → F'}
    {B : Set ((ι → ℝ) × ℝ)} (hB : IsOpen B) (hBc : Convex ℝ B) {K : ℝ}
    (hF : branchStep_cap B F K) :
    (∀ Z s, (Z, s) ∈ B → ContDiffAt ℝ 3 (fun Z' => F (Z', s)) Z ∧
      ∀ j ≤ (3 : ℕ), ‖iteratedFDeriv ℝ j (fun Z' => F (Z', s)) Z‖ ≤ K) ∧
    (∀ Z s s', s ≤ s' → (Z, s) ∈ B → (Z, s') ∈ B →
      ‖F (Z, s') - F (Z, s) - (s' - s) • deriv (fun t => F (Z, t)) s‖ ≤ K * (s' - s) ^ 2) ∧
    ∀ Z s s', s ≤ s' → (Z, s) ∈ B → (Z, s') ∈ B → ∀ v : ι → ℝ, ‖v‖ ≤ 1 →
      ‖iteratedFDeriv ℝ 2 (fun Z' => F (Z', s')) Z (fun _ => v) -
        iteratedFDeriv ℝ 2 (fun Z' => F (Z', s)) Z (fun _ => v)‖ ≤ K * (s' - s) := by
  obtain ⟨hK, hFc, hFb⟩ := hF
  set L : (ι → ℝ) →L[ℝ] (ι → ℝ) × ℝ := ContinuousLinearMap.inl ℝ (ι → ℝ) ℝ with hL
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp [hL, Prod.norm_def]
  have hcomp : ∀ Z s, (Z, s) ∈ B → ∀ i ≤ (3 : ℕ), iteratedFDeriv ℝ i (fun Z' => F (Z', s)) Z =
      (iteratedFDeriv ℝ i F (Z, s)).compContinuousLinearMap fun _ => L := by
    intro Z s hZ i hi
    set c : (ι → ℝ) × ℝ := (0, s)
    have hW' : IsOpen ((· + c) ⁻¹' B) := hB.preimage (continuous_id.add continuous_const)
    have hX' : ContDiffOn ℝ 3 (fun z => F (z + c)) ((· + c) ⁻¹' B) :=
      hFc.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
    have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' B)) := hW'.preimage L.continuous
    have hm : L Z + c = (Z, s) := by simp [hL, c]
    have hx' : Z ∈ L ⁻¹' ((· + c) ⁻¹' B) := by
      change L Z + c ∈ B; rw [hm]; exact hZ
    have hx'' : L Z ∈ (· + c) ⁻¹' B := hx'
    have e : (fun Z' => F (Z', s)) = (fun z => F (z + c)) ∘ L := by
      funext Z'; simp [hL, c]
    rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
      L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx''
        (by exact_mod_cast hi), iteratedFDerivWithin_of_isOpen i hW' hx'',
      iteratedFDeriv_comp_add_right, hm]
  have hseg : ∀ Z s s', (Z, s) ∈ B → (Z, s') ∈ B → ∀ t ∈ Set.Icc s s', (Z, t) ∈ B := by
    intro Z s s' h h' t ht
    refine hBc.segment_subset h h' ?_
    rw [← Prod.image_mk_segment_right, segment_eq_Icc (ht.1.trans ht.2)]; exact ⟨t, ht, rfl⟩
  have hca : ∀ q ∈ B, ContDiffAt ℝ 3 F q := fun q hq => hFc.contDiffAt (hB.mem_nhds hq)
  have hline : ∀ Z t, HasDerivAt (fun t : ℝ => ((Z, t) : (ι → ℝ) × ℝ)) (0, 1) t := fun Z t =>
    (hasDerivAt_const t Z).prodMk (hasDerivAt_id t)
  have hn1 : ‖((0, 1) : (ι → ℝ) × ℝ)‖ ≤ 1 := by simp [Prod.norm_def]
  refine ⟨fun Z s hZ => ⟨?_, fun j hj => ?_⟩, fun Z s s' hs h h' => ?_,
    fun Z s s' hs h h' v hv => ?_⟩
  · exact (hca _ hZ).comp Z (contDiffAt_id.prodMk contDiffAt_const)
  · rw [hcomp Z s hZ j hj]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLn)).trans
      (hFb _ hZ j hj)
  · set g : ℝ → F' := fun t => F (Z, t) with hg
    have hg1 : ∀ t ∈ Set.Icc s s', HasDerivAt g (fderiv ℝ F (Z, t) (0, 1)) t := fun t ht =>
      ((hca _ (hseg Z s s' h h' t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (hline Z t)
    have hg2 : ∀ t ∈ Set.Icc s s', ‖fderiv ℝ F (Z, t) (0, 1) - fderiv ℝ F (Z, s) (0, 1)‖ ≤
        K * (s' - s) := fun t ht => by
      have h3 : ∀ r ∈ Set.Icc s s', HasDerivWithinAt (fun t => fderiv ℝ F (Z, t) (0, 1))
          (fderiv ℝ (fderiv ℝ F) (Z, r) (0, 1) (0, 1)) (Set.Icc s s') r := fun r hr => by
        have h4 : DifferentiableAt ℝ (fderiv ℝ F) (Z, r) :=
          ((hca _ (hseg Z s s' h h' r hr)).fderiv_right (m := 2) (by norm_num)).differentiableAt
            (by norm_num)
        have h5 := h4.hasFDerivAt.comp_hasDerivAt r (hline Z r)
        exact ((ContinuousLinearMap.apply ℝ F' ((0, 1) : (ι → ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt
          r h5).hasDerivWithinAt
      have h6 := (convex_Icc s s').norm_image_sub_le_of_norm_hasDerivWithin_le h3 (C := K)
        (fun r hr => by
          refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
          have h7 : ‖fderiv ℝ (fderiv ℝ F) (Z, r)‖ ≤ K := by
            rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
            exact hFb _ (hseg Z s s' h h' r hr) 2 (by norm_num)
          calc _ ≤ K * 1 * 1 := by gcongr
            _ = K := by ring) (Set.left_mem_Icc.2 hs) ht
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have h8 := (convex_Icc s s').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => g t - (t - s) • fderiv ℝ F (Z, s) (0, 1))
      (f' := fun t => fderiv ℝ F (Z, t) (0, 1) - (1 : ℝ) • fderiv ℝ F (Z, s) (0, 1))
      (fun t ht => ((hg1 t ht).sub (((hasDerivAt_id t).sub_const s).smul_const _)).hasDerivWithinAt)
      (C := K * (s' - s)) (fun t ht => by rw [one_smul]; exact hg2 t ht) (Set.left_mem_Icc.2 hs)
      (Set.right_mem_Icc.2 hs)
    rw [(hg1 s (Set.left_mem_Icc.2 hs)).deriv]
    rw [sub_self, zero_smul, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h8
    calc _ = ‖g s' - (s' - s) • fderiv ℝ F (Z, s) (0, 1) - g s‖ := by congr 1; simp only [hg]; abel
      _ ≤ _ := h8.trans (le_of_eq (by ring))
  · rw [hcomp Z s h 2 (by norm_num), hcomp Z s' h' 2 (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h3 : ∀ q ∈ B, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) q := fun q hq =>
      (hca q hq).differentiableAt_iteratedFDeriv (by norm_num)
    have h4 := hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) h3 (C := K)
      (fun q hq => by rw [norm_fderiv_iteratedFDeriv]; exact hFb q hq 3 le_rfl) h h'
    have h5 : ‖((Z, s') : (ι → ℝ) × ℝ) - (Z, s)‖ = s' - s := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hs)]
      exact max_eq_right (sub_nonneg.2 hs)
    rw [h5] at h4
    rw [← sub_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h6 : ∏ _i : Fin 2, ‖L v‖ ≤ 1 := by
      rw [Finset.prod_const]
      refine pow_le_one₀ (norm_nonneg _) ((L.le_opNorm v).trans ?_)
      exact (mul_le_of_le_one_left (norm_nonneg _) hLn).trans hv
    calc _ ≤ K * (s' - s) * 1 := mul_le_mul h4 h6 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg hK (sub_nonneg.2 hs))
      _ = _ := mul_one _

/-- The regularity clauses of (14.14) [wa:trace] for one complex function of the state from a cap
of its derivatives of order at most three on a convex open set. -/
theorem conjPassiveDil_slices {l : ℕ} [NeZero l] {F : (Site l → ℝ) × ℝ → ℂ}
    {B : Set ((Site l → ℝ) × ℝ)} (hB : IsOpen B) (hBc : Convex ℝ B) {K : ℝ}
    (hF : branchStep_cap B F K) :
    (∀ Z s r, (∀ Z' ∈ Metric.closedBall Z r, (Z', s) ∈ B) →
      Grid.DerivCap (fun Z' => (F (Z', s)).re) Z r K ∧
      Grid.DerivCap (fun Z' => (F (Z', s)).im) Z r K) ∧
    ∀ Z s s', s ≤ s' → (Z, s) ∈ B → (Z, s') ∈ B →
      ‖F (Z, s') - F (Z, s) - ((s' - s : ℝ) : ℂ) * deriv (fun t => F (Z, t)) s‖ ≤
        K * (s' - s) ^ 2 ∧
      |laplacianAt (fun Z' => (F (Z', s')).re) Z - laplacianAt (fun Z' => (F (Z', s)).re) Z| ≤
        Fintype.card (Site l) * K * (s' - s) ∧
      |laplacianAt (fun Z' => (F (Z', s')).im) Z - laplacianAt (fun Z' => (F (Z', s)).im) Z| ≤
        Fintype.card (Site l) * K * (s' - s) := by
  have hre : branchStep_cap B (fun q => (F q).re) K := by
    have := cpd_cap_clm hB hF Complex.reCLM zero_le_one
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        rw [one_mul]; exact Complex.abs_re_le_norm z)
    rwa [one_mul] at this
  have him : branchStep_cap B (fun q => (F q).im) K := by
    have := cpd_cap_clm hB hF Complex.imCLM zero_le_one
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        rw [one_mul]; exact Complex.abs_im_le_norm z)
    rwa [one_mul] at this
  have hlap : ∀ f : (Site l → ℝ) × ℝ → ℝ, branchStep_cap B f K → ∀ Z s s', s ≤ s' →
      (Z, s) ∈ B → (Z, s') ∈ B →
      |laplacianAt (fun Z' => f (Z', s')) Z - laplacianAt (fun Z' => f (Z', s)) Z| ≤
        Fintype.card (Site l) * K * (s' - s) := fun f hf Z s s' hs h h' => by
    rw [laplacianAt, laplacianAt, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (K * (s' - s)) fun y _ =>
      (cpd_slices hB hBc hf).2.2 Z s s' hs h h' _ (by simp [Pi.norm_single])).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, mul_assoc]
  refine ⟨fun Z s r h => ⟨fun Z' hZ' => ?_, fun Z' hZ' => ?_⟩, fun Z s s' hs h h' =>
    ⟨?_, hlap _ hre Z s s' hs h h', hlap _ him Z s s' hs h h'⟩⟩
  · have := (cpd_slices hB hBc hre).1 Z' s (h Z' hZ')
    exact ⟨this.1, fun i hi => this.2 i (Finset.mem_Icc.1 hi).2⟩
  · have := (cpd_slices hB hBc him).1 Z' s (h Z' hZ')
    exact ⟨this.1, fun i hi => this.2 i (Finset.mem_Icc.1 hi).2⟩
  · have := (cpd_slices hB hBc hF).2.1 Z s s' hs h h'
    rwa [Complex.real_smul] at this

end CapsGen

section CapsField

open Filter Topology
open scoped Matrix.Norms.L2Operator

variable {l : ℕ} [NeZero l]

/-- The diagonal embedding as a real linear map of norm at most one. -/
def conjPassiveDil_DL (l : ℕ) [NeZero l] : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => diagonal w
      map_add' := fun a b => (diagonal_add a b).symm
      map_smul' := fun c a => by simp [diagonal_smul] } 1
    fun w => by
      rw [one_mul]; exact (Matrix.l2_opNorm_diagonal w).le

/-- The squared columns of a matrix bounded on `ℓ²`. -/
private theorem cpd_col {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : OpLe M t) (z : Site l) :
    ∑ a, ‖M a z‖ ^ 2 ≤ t ^ 2 := by
  have h1 := h (Pi.single z 1)
  have e1 : ∑ a, ‖(Pi.single z 1 : Site l → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single z (fun a _ ha => by simp [ha]) (by simp)]; simp
  rw [e1, mul_one] at h1; exact le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => by simp)) h1

private theorem cpd_entry_le (M : Matrix (Site l) (Site l) ℂ) (x z : Site l) : ‖M x z‖ ≤ ‖M‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ((Finset.single_le_sum
    (f := fun a => ‖M a z‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans
    (cpd_col (conjPassiveCol_opLe_of_norm le_rfl) z))

/-- An entry as a real linear map of norm at most one. -/
def conjPassiveDil_entry (x z : Site l) : Matrix (Site l) (Site l) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => M x z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun M => by rw [one_mul]; exact cpd_entry_le M x z

private theorem cpd_conj_mul {W : Site l → ℝ} (hW : ∀ x, W x ≠ 0)
    (A B : Matrix (Site l) (Site l) ℂ) :
    conjPassiveDil_T W (fun x => (W x)⁻¹) A * conjPassiveDil_T W (fun x => (W x)⁻¹) B =
      conjPassiveDil_T W (fun x => (W x)⁻¹) (A * B) := by
  have h : (diagonal fun x => (((W x)⁻¹ : ℝ) : ℂ)) * (diagonal fun x => ((W x : ℝ) : ℂ)) =
      (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext x
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hW x), Complex.ofReal_one]
  simp only [conjPassiveDil_T]
  calc _ = (diagonal fun x => ((W x : ℝ) : ℂ)) * A * ((diagonal fun x => (((W x)⁻¹ : ℝ) : ℂ)) *
        (diagonal fun x => ((W x : ℝ) : ℂ))) * B * (diagonal fun x => (((W x)⁻¹ : ℝ) : ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private theorem cpd_conj_one {W : Site l → ℝ} (hW : ∀ x, W x ≠ 0) :
    conjPassiveDil_T W (fun x => (W x)⁻¹) 1 = (1 : Matrix (Site l) (Site l) ℂ) := by
  rw [conjPassiveDil_T, Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hW x), Complex.ofReal_one]

/-- Derivative caps of the dilation of `ω_iWR_iG̃R_iW⁻¹` near a state of a capped base branch
(§14.6). The bound does not involve the weights `W`: the change of the pencil is diagonal and
commutes with `W`, and the Hilbert cap at one point extends to the ball by the Neumann series. -/
theorem conjPassiveDil_caps {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y V T : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U B : Set ((Site l → ℝ) × ℝ)}
    (hU : BaseExpand_Prim H0 E γ ν U V T) (hB : IsOpen B) (hBc : Convex ℝ B) (hBU : B ⊆ U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ B) {di : RespData l} (hyi : ∀ x, 0 < di.y x) {v : ℝ}
    (hv : 0 ≤ v) (φ : Site l → ℝ) (r : ℝ) {δ L₂ Lb Q T₁ R : ℝ} (hδ : 0 ≤ δ) (hL₂ : 1 ≤ L₂)
    (hδL : L₂ * δ ≤ 1 / 8) (hyy : ∀ x, |di.y x / (baseBranch H0 E γ Y ν p).y x - 1| ≤ δ)
    (hcap : OpLe (passiveWidth (baseBranch H0 E γ Y ν p).β v •
      conjPassiveCol_T (realL (baseBranch H0 E γ Y ν p)) φ r
        (passiveWidth (baseBranch H0 E γ Y ν p).β v)) L₂)
    (hLb : ∀ x, 1 ≤ Lb * ((baseBranch H0 E γ Y ν p).β * (baseBranch H0 E γ Y ν p).y x))
    (hQ : ∀ x z, 0 ≤ passiveWidth di.β v * (Real.sqrt (di.β * di.y x) *
        Real.sqrt (di.β * di.y z)) ∧
      passiveWidth di.β v * (Real.sqrt (di.β * di.y x) * Real.sqrt (di.β * di.y z)) ≤ Q)
    (hT₁ : 1 ≤ T₁) (hTY : Y * (1 + 8 * T ^ 2) ≤ T₁) (hTL : 4 * Lb * L₂ ≤ T₁)
    (hR : ∀ q ∈ B, ‖q - p‖ ≤ R) (hRT : R * T₁ ^ 2 ≤ 1) (u u' : Site l ⊕ Site l) :
    branchStep_cap B (fun q => dil (conjPassiveDil_Z di (baseBranch H0 E γ Y ν q) φ r v) u u')
      (256 * Q * T₁ ^ 15) := by
  have hroot : ∀ q ∈ B, RootState (baseBranch H0 E γ Y ν q) ∧ _ := fun q hq =>
    conjPassiveDil_root hH hγ hY (hU.root q (hBU hq))
  set W := conjPassiveDil_W φ r with hW
  have hW0 : ∀ x, W x ≠ 0 := fun x => (Real.exp_pos _).ne'
  set cj := conjPassiveDil_T W (fun x => (W x)⁻¹) with hcj
  set d := baseBranch H0 E γ Y ν p with hd
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    (baseBranch H0 E γ Y ν q).G⁻¹ - (Complex.I * (v : ℂ)) • diagonal fun x =>
      ((di.y x : ℝ) : ℂ) with hK
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun q x =>
    (Y : ℂ) * ((q.1 x : ℝ) : ℂ) + (-(Y : ℂ)) * (((remVar γ q.2 : ℝ) : ℂ) * ν q x) with hw
  set A0 := cj ((Y : ℂ) • (H0 - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) -
      (Complex.I * (v : ℂ)) • diagonal fun x => ((di.y x : ℝ) : ℂ)) with hA0
  set f : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    A0 + conjPassiveDil_DL l (w q) with hf
  set g : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun q =>
    cj (conjPassiveDil_G (baseBranch H0 E γ Y ν q) v di.y) with hg
  have hfK : ∀ q ∈ B, f q = cj (K q) := fun q hq => by
    have hw1 : ∀ x, (W x : ℂ) * ((W x)⁻¹ : ℝ) = 1 := fun x => by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hW0 x), Complex.ofReal_one]
    simp only [hf, hK, (hroot q hq).2, hA0, hcj, conjPassiveDil_T]
    change _ + diagonal (w q) = _
    ext x z
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul]
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, respHam', Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        diagonal_apply_eq, smul_eq_mul, one_apply_eq, hw]
      linear_combination (-(Y : ℂ) * ((q.1 x : ℝ) : ℂ) +
        (Y : ℂ) * (((remVar γ q.2 : ℝ) : ℂ) * ν q x)) * hw1 x
    · simp [fieldPencil, respHam', h]
  have hu : ∀ q ∈ B, IsUnit (K q).det := fun q hq =>
    (conjPassiveDil_unit _ (hroot q hq).1 hv hyi).2.1
  have h1 : ∀ q ∈ B, f q * g q = 1 := fun q hq => by
    rw [hfK q hq, hg, hcj]
    change _ * conjPassiveDil_T _ _ (K q)⁻¹ = 1
    rw [cpd_conj_mul hW0, mul_nonsing_inv _ (hu q hq), cpd_conj_one hW0]
  have h2 : ∀ q ∈ B, g q * f q = 1 := fun q hq => by
    rw [hfK q hq, hg, hcj]
    change conjPassiveDil_T _ _ (K q)⁻¹ * _ = 1
    rw [cpd_conj_mul hW0, nonsing_inv_mul _ (hu q hq), cpd_conj_one hW0]
  -- the derivatives of the pencil
  have hT0 : 0 ≤ T := by linarith [hU.one_le_T]
  have hwx : ∀ x, ContDiffOn ℝ 3 (fun q => w q x) B ∧ ∀ q ∈ B, ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j (fun q => w q x) q‖ ≤ T₁ := by
    intro x
    set LZ : (Site l → ℝ) × ℝ →L[ℝ] ℂ := (Y : ℂ) • (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.fst ℝ (Site l → ℝ) ℝ))) with hLZ
    have hLn : ‖LZ‖ ≤ Y := ContinuousLinearMap.opNorm_le_bound _ hY.le fun q => by
      have h3 : ‖q.1 x‖ ≤ ‖q‖ := (norm_le_pi_norm q.1 x).trans (norm_fst_le q)
      have e : LZ q = (Y : ℂ) * ((q.1 x : ℝ) : ℂ) := by simp [hLZ]
      rw [e, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left h3 hY.le
    have hb : branchStep_cap U (fun q : (Site l → ℝ) × ℝ => ((remVar γ q.2 : ℝ) : ℂ)) T := by
      have := cpd_cap_clm hU.isOpen hU.cap_beta Complex.ofRealCLM zero_le_one
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
      rwa [one_mul] at this
    have hbn := be_cap_mul hU.isOpen hb (hU.cap_nu x)
    have hbn' := cpd_cap_clm hU.isOpen hbn (ContinuousLinearMap.mul ℝ ℂ (-(Y : ℂ))) hY.le
      (ContinuousLinearMap.opNorm_le_bound _ hY.le fun z => by
        rw [ContinuousLinearMap.mul_apply', norm_mul, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hY])
    have e : (fun q => w q x) = (fun q => LZ q) + fun q =>
        ContinuousLinearMap.mul ℝ ℂ (-(Y : ℂ)) (((remVar γ q.2 : ℝ) : ℂ) * ν q x) := by
      funext q; simp [hw, hLZ]
    refine ⟨?_, fun q hq j hj => ?_⟩
    · rw [e]; exact LZ.contDiff.contDiffOn.add (hbn'.2.1.mono hBU)
    · have hj' := Finset.mem_Icc.1 hj
      have hj3 : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj'.2
      rw [e, iteratedFDeriv_add_apply LZ.contDiff.contDiffAt
        ((hbn'.2.1.contDiffAt (hU.isOpen.mem_nhds (hBU hq))).of_le hj3)]
      have h3 : ‖iteratedFDeriv ℝ j (fun q => LZ q) q‖ ≤ Y := by
        rcases Nat.lt_or_ge j 2 with h | h
        · obtain rfl : j = 1 := by omega
          rw [norm_iteratedFDeriv_one, LZ.fderiv]; exact hLn
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [← norm_iteratedFDeriv_fderiv]
          have : fderiv ℝ (fun q => LZ q) = fun _ => LZ := by funext q; exact LZ.fderiv
          rw [this, iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]; simpa using hY.le
      refine (norm_add_le _ _).trans ((add_le_add h3 (hbn'.2.2 q (hBU hq) j hj'.2)).trans ?_)
      linarith
  have hwc : ContDiffOn ℝ 3 w B := contDiffOn_pi.2 fun x => (hwx x).1
  have hwb : ∀ q ∈ B, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j w q‖ ≤ T₁ := by
    intro q hq j hj
    have hj3 : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    refine ContinuousMultilinearMap.opNorm_le_bound (by linarith) fun m => ?_
    have h0 : 0 ≤ T₁ * ∏ i, ‖m i‖ :=
      mul_nonneg (by linarith) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg h0).2 fun x => ?_
    have h3 := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Site l => ℂ) x).iteratedFDeriv_comp_left
      (hwc.contDiffAt (hB.mem_nhds hq)) hj3
    have h4 : iteratedFDeriv ℝ j w q m x = iteratedFDeriv ℝ j (fun q => w q x) q m :=
      (congrArg (fun M => M m) h3).symm
    rw [h4]
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hwx x).2 q hq j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hDn : ‖conjPassiveDil_DL l‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hfe : f = (fun _ => A0) + (conjPassiveDil_DL l ∘ w) := rfl
  have hfc : ContDiffOn ℝ 3 f B :=
    contDiffOn_const.add ((conjPassiveDil_DL l).contDiff.comp_contDiffOn hwc)
  have hfb : ∀ q ∈ B, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j f q‖ ≤ T₁ := by
    intro q hq j hj
    have hj3 : ((j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    have hca := hwc.contDiffAt (hB.mem_nhds hq)
    rw [hfe, iteratedFDeriv_add_apply contDiffAt_const
      (((conjPassiveDil_DL l).contDiff.contDiffAt.comp q hca).of_le hj3),
      iteratedFDeriv_const_of_ne (by have := (Finset.mem_Icc.1 hj).1; omega), Pi.zero_apply,
      zero_add]
    refine ((conjPassiveDil_DL l).norm_iteratedFDeriv_comp_left hca hj3).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hDn).trans (hwb q hq j hj)
  -- the Hilbert bound on the ball
  have hy0 : ∀ x, 0 < d.y x := fun x => by
    obtain ⟨-, -, H, E, -, hν, -⟩ := (hroot p hp).1; exact hν.2.2 x
  have hβ0 : 0 < d.β := (hroot p hp).1.1
  have hLb0 : 0 < Lb := by
    have x : Site l := default
    have h3 := hLb x
    have h4 : 0 < d.β * d.y x := mul_pos hβ0 (hy0 x)
    by_contra h5
    nlinarith [not_lt.1 h5]
  have hgp : ‖g p‖ ≤ 2 * Lb * L₂ := by
    obtain ⟨hω1, -, htr, -⟩ := conjPassiveDil_transfer d (hroot p hp).1 φ r hv hyi hδ hL₂ hδL hyy
      hcap
    set ω := passiveWidth d.β v
    have hω0 : 0 < ω := by linarith
    set Ri : Matrix (Site l) (Site l) ℂ := diagonal fun x =>
      (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) with hRi
    have hRn : ‖Ri‖ ≤ Real.sqrt Lb := by
      refine cpd_diag_norm (Real.sqrt_nonneg _) fun x => ?_
      have h4 : 0 < d.β * d.y x := mul_pos hβ0 (hy0 x)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_eq_one_div, div_le_iff₀ h4]; exact hLb x
    have hge : g p = Ri * conjPassiveDil_C d φ r v di.y * Ri := by
      ext x z
      simp only [hg, hcj, hRi, conjPassiveDil_C, conjPassiveDil_T, mul_diagonal, diagonal_mul,
        ← hW]
      have h4 := fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ0 (hy0 x))).ne'
      have h5 := h4 x
      have h6 := h4 z
      have h7 := fun x => Complex.ofReal_ne_zero.2 (hW0 x)
      have h8 := h7 z
      push_cast
      rw [hd] at h5 h6 ⊢; field_simp
    have h3 : 8 / 7 * (L₂ / ω) ≤ 2 * L₂ := by
      have : L₂ / ω ≤ L₂ := div_le_self (by linarith) hω1
      linarith
    rw [hge]
    calc _ ≤ Real.sqrt Lb * (2 * L₂) * Real.sqrt Lb := (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul hRn (htr.trans h3) (norm_nonneg _)
            (Real.sqrt_nonneg _))) hRn (norm_nonneg _) (by positivity))
      _ = 2 * (Real.sqrt Lb * Real.sqrt Lb) * L₂ := by ring
      _ = _ := by rw [Real.mul_self_sqrt hLb0.le]
  have hgb : ∀ q ∈ B, ‖g q‖ ≤ T₁ := by
    intro q hq
    have h3 : ‖f q - f p‖ ≤ T₁ * R := by
      refine (hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := T₁) (fun q hq =>
        (hfc.contDiffAt (hB.mem_nhds hq)).differentiableAt (by norm_num)) (fun q hq => ?_) hp
        hq).trans (mul_le_mul_of_nonneg_left (hR q hq) (by linarith))
      rw [← norm_iteratedFDeriv_one]; exact hfb q hq 1 (by simp)
    have h4 : g q = g p - g p * (f q - f p) * g q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, h2 p hp, Matrix.mul_assoc, h1 q hq, Matrix.mul_one,
        Matrix.one_mul]
      abel
    have h5 : ‖g p * (f q - f p)‖ ≤ 1 / 2 := by
      refine (norm_mul_le _ _).trans ?_
      have h6 : ‖g p‖ ≤ T₁ / 2 := hgp.trans (by linarith)
      calc _ ≤ T₁ / 2 * (T₁ * R) := mul_le_mul h6 h3 (norm_nonneg _) (by linarith)
        _ = R * T₁ ^ 2 / 2 := by ring
        _ ≤ _ := by linarith
    have h6 : ‖g q‖ ≤ ‖g p‖ + 1 / 2 * ‖g q‖ := by
      conv_lhs => rw [h4]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))))
    linarith
  have hgc := conjPassiveDil_capInv hB hT₁ hfc hfb h1 h2 hgb
  -- the entries
  have hent : ∀ x z, branchStep_cap B
      (fun q => conjPassiveDil_Z di (baseBranch H0 E γ Y ν q) φ r v x z) (256 * Q * T₁ ^ 15) := by
    intro x z
    obtain ⟨hQ0, hQ1⟩ := hQ x z
    set c := passiveWidth di.β v * (Real.sqrt (di.β * di.y x) * Real.sqrt (di.β * di.y z)) with hc
    have h3 := cpd_cap_clm hB hgc (c • conjPassiveDil_entry x z) hQ0 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hQ0]
      exact mul_le_of_le_one_right hQ0 (LinearMap.mkContinuous_norm_le _ zero_le_one _))
    refine be_cap_mono (cpd_cap_congr hB h3 fun q _ => ?_) ?_
    · change c • g q x z = _
      simp only [hg, hcj, conjPassiveDil_Z, conjPassiveDil_T, mul_diagonal, diagonal_mul,
        Complex.real_smul, hc, ← hW]
      push_cast; ring
    · have h4 : 0 ≤ T₁ ^ 15 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hQ1 h4]
  have h0 : 0 ≤ 256 * Q * T₁ ^ 15 := (hent default default).1
  have hz : branchStep_cap B (fun _ : (Site l → ℝ) × ℝ => (0 : ℂ)) (256 * Q * T₁ ^ 15) :=
    be_cap_const (by rw [norm_zero]; exact h0)
  rcases u with x | x <;> rcases u' with z | z
  · exact hz
  · exact hent x z
  · have h3 := cpd_cap_clm hB (hent z x) (Complex.conjCLE : ℂ →L[ℝ] ℂ) zero_le_one
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp)
    rw [one_mul] at h3; exact h3
  · exact hz

end CapsField

end Anderson2D.Stage
