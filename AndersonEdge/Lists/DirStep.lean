module

public import AndersonEdge.Lists.ListSphere
public import AndersonEdge.Stage.Process
public import Anderson2D.WarmEnd.Rates
public import Anderson2D.WarmEnd.Step

/-!
# The rates of one real direction and one grid step (§20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Return Anderson2D.RLists Anderson2D.Warm

noncomputable section

namespace AndersonEdge

open Anderson2D.Stage hiding baseData

section GridStep

open Anderson2D.Lists Anderson2D.Regrade

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### Values, noise and generator of functions of the state -/

section Jet

open Filter Topology

variable {γ : ℝ} {p : (Site l → ℝ) × ℝ} {F G : (Site l → ℝ) × ℝ → ℂ} {f f' g g' : ℂ}
  {n n' : Site l → ℂ}

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem dirStep_sZ (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- A `C²` function of the state is differentiable in `s` at fixed `Z`. -/
private theorem dirStep_sS (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (fun s => F (p.1, s)) p.2 :=
  (hF.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)

/-- A `C²` function has its own value, noise and generator. -/
private theorem dirStep_jet_self (γ : ℝ) (hF : ContDiffAt ℝ 2 F p) :
    step_Jet γ F p (F p) (noiseCoef γ F p) (gen γ F p) := ⟨hF, rfl, fun _ => rfl, rfl⟩

/-- The value, noise and generator may be rewritten. -/
private theorem dirStep_jet_eq (h : step_Jet γ F p f n g) (hf : f = f') (hn : ∀ j, n j = n' j)
    (hg : g = g') : step_Jet γ F p f' n' g' :=
  ⟨h.1, h.2.1.trans hf, fun j => (h.2.2.1 j).trans (hn j), h.2.2.2.trans hg⟩

/-- The noise and generator are determined by the function. -/
private theorem dirStep_jet_unique (h : step_Jet γ F p f n g) (h' : step_Jet γ F p f' n' g') :
    (∀ j, n j = n' j) ∧ g = g' :=
  ⟨fun j => (h.2.2.1 j).symm.trans (h'.2.2.1 j), h.2.2.2.symm.trans h'.2.2.2⟩

/-- A constant. -/
private theorem dirStep_jet_const (γ : ℝ) (c : ℂ) (p : (Site l → ℝ) × ℝ) :
    step_Jet γ (fun _ => c) p c (fun _ => 0) 0 :=
  ⟨contDiffAt_const, rfl, fun j => by simp [noiseCoef],
    by simp [gen, iteratedFDeriv_const_of_ne two_ne_zero]⟩

/-- Only the germ at `p` matters. -/
private theorem dirStep_jet_congr (h : F =ᶠ[𝓝 p] G) (hF : step_Jet γ F p f n g) :
    step_Jet γ G p f n g :=
  ⟨hF.1.congr_of_eventuallyEq h.symm, h.symm.eq_of_nhds.trans hF.2.1,
    fun j => (loc_nz_congr γ h.symm j).trans (hF.2.2.1 j),
    (loc_gen_congr γ h.symm).trans hF.2.2.2⟩

/-- A sum of two functions. -/
private theorem dirStep_jet_add (hF : step_Jet γ F p f n g) (hG : step_Jet γ G p f' n' g') :
    step_Jet γ (fun q => F q + G q) p (f + f') (fun j => n j + n' j) (g + g') := by
  refine ⟨hF.1.add hG.1, by simp only [hF.2.1, hG.2.1], fun j => ?_, ?_⟩
  · change noiseCoef γ (fun q => F q + G q) p j = n j + n' j
    rw [← hF.2.2.1 j, ← hG.2.2.1 j]
    simp only [noiseCoef]
    rw [fderiv_fun_add ((dirStep_sZ hF.1).differentiableAt (by norm_num))
      ((dirStep_sZ hG.1).differentiableAt (by norm_num))]
    simp [mul_add]
  · rw [← hF.2.2.2, ← hG.2.2.2]
    simp only [gen]
    rw [deriv_fun_add (dirStep_sS hF.1) (dirStep_sS hG.1),
      show (fun Z => F (Z, p.2) + G (Z, p.2)) = (fun Z => F (Z, p.2)) + (fun Z => G (Z, p.2))
        from rfl, iteratedFDeriv_add_apply (dirStep_sZ hF.1) (dirStep_sZ hG.1)]
    simp only [add_apply, Finset.sum_add_distrib]
    ring

/-- A finite sum. -/
private theorem dirStep_jet_sum {ι : Type*} (s : Finset ι) {F : ι → (Site l → ℝ) × ℝ → ℂ}
    {f : ι → ℂ} {n : ι → Site l → ℂ} {g : ι → ℂ}
    (h : ∀ i ∈ s, step_Jet γ (F i) p (f i) (n i) (g i)) :
    step_Jet γ (fun q => ∑ i ∈ s, F i q) p (∑ i ∈ s, f i) (fun j => ∑ i ∈ s, n i j)
      (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dirStep_jet_const γ 0 p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact dirStep_jet_add (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- The product rule. -/
private theorem dirStep_jet_mul (hγ : 0 < γ) (hF : step_Jet γ F p f n g)
    (hG : step_Jet γ G p f' n' g') :
    step_Jet γ (fun q => F q * G q) p (f * f') (fun j => n j * f' + f * n' j)
      (g * f' + f * g' + ∑ j, n j * n' j) := by
  have h := gen_prod_rule hγ hF.1 hG.1
  refine ⟨hF.1.mul hG.1, by simp only [hF.2.1, hG.2.1], fun j => ?_, ?_⟩
  · rw [h.1 j, hF.2.1, hG.2.1, hF.2.2.1, hG.2.2.1]
  · rw [h.2, hF.2.1, hG.2.1, hF.2.2.2, hG.2.2.2]
    simp only [hF.2.2.1, hG.2.2.1]

/-- A constant multiple. -/
private theorem dirStep_jet_cmul (hγ : 0 < γ) (c : ℂ) (hF : step_Jet γ F p f n g) :
    step_Jet γ (fun q => c * F q) p (c * f) (fun j => c * n j) (c * g) :=
  dirStep_jet_eq (dirStep_jet_mul hγ (dirStep_jet_const γ c p) hF) rfl (fun j => by ring) (by simp)

/-- A real-linear function of `F`. -/
private theorem dirStep_jet_clm (L : ℂ →L[ℝ] ℂ) (hF : step_Jet γ F p f n g) :
    step_Jet γ (fun q => L (F q)) p (L f) (fun j => L (n j)) (L g) := by
  refine ⟨L.contDiff.contDiffAt.comp p hF.1, by simp only [hF.2.1], fun j => ?_, ?_⟩
  · change noiseCoef γ (fun q => L (F q)) p j = L (n j)
    rw [← hF.2.2.1 j]
    simp only [noiseCoef]
    have h := L.fderiv_comp_left ((dirStep_sZ hF.1).differentiableAt (by norm_num))
    simp only [Function.comp_def] at h
    rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]
  · rw [← hF.2.2.2]
    simp only [gen]
    have h1' : deriv (fun s => L (F (p.1, s))) p.2 = L (deriv (fun s => F (p.1, s)) p.2) :=
      (L.hasFDerivAt.comp_hasDerivAt p.2 (dirStep_sS hF.1).hasDerivAt).deriv
    have h2 := L.iteratedFDeriv_comp_left (dirStep_sZ hF.1) (i := 2) le_rfl
    simp only [Function.comp_def] at h2
    rw [h1', h2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [map_add, ← Complex.real_smul, ← Complex.real_smul, L.map_smul, map_sum]

/-- A bilinear form `Lᵀ X R` with fixed vectors, from the jets of the entries of `X`. -/
private theorem dirStep_jet_bil (hγ : 0 < γ) {X : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {M Gm : Matrix (Site l) (Site l) ℂ} {N : Site l → Matrix (Site l) (Site l) ℂ}
    (hX : ∀ x z, step_Jet γ (fun q => X q x z) p (M x z) (fun j => N j x z) (Gm x z))
    (L R : Site l → ℂ) :
    step_Jet γ (fun q => L ⬝ᵥ (X q *ᵥ R)) p (L ⬝ᵥ (M *ᵥ R)) (fun j => L ⬝ᵥ (N j *ᵥ R))
      (L ⬝ᵥ (Gm *ᵥ R)) := by
  have h := dirStep_jet_sum (γ := γ) (p := p) Finset.univ fun x _ =>
    dirStep_jet_cmul hγ (L x) (dirStep_jet_sum Finset.univ fun z _ =>
      dirStep_jet_mul hγ (hX x z) (dirStep_jet_const γ (R z) p))
  have e : (fun q => L ⬝ᵥ (X q *ᵥ R)) = fun q => ∑ x, L x * ∑ z, X q x z * R z := rfl
  rw [e]
  refine dirStep_jet_eq h ?_ (fun j => ?_) ?_
  · simp [dotProduct, mulVec]
  · simp [dotProduct, mulVec]
  · simp [dotProduct, mulVec]

end Jet
/-! ### The response of the resolvent -/

section Resp

open Filter Topology

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y a C₀ 𝔟 : ℝ}
  {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}

/-- `β` along a base branch: no noise and generator `−β`. -/
private theorem dirStep_jet_beta (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    step_Jet γ (fun q => (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ)) p
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β : ℝ) : ℂ) (fun _ => 0)
      (-(((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β : ℝ) : ℂ)) := by
  have ⟨_, hγ, hY, _, hν, hp, _, _⟩ := hst
  exact ⟨(loc_smooth (H0 := H0) hγ hY hν hp).2.2.2, rfl,
    fun j => (loc_resp hst j j j).2.2.1, (loc_resp hst 0 0 0).2.2.2.1⟩

/-- `C = RGR` with `R = diag √(βy)`. -/
private theorem dirStep_C_eq (d : RespData l) (hβ : 0 < d.β) :
    d.C = step_R d * d.G * step_R d := by
  ext x z
  have hs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = ((d.β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
  rw [step_R, mul_diagonal, diagonal_mul, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
  simp only [RespData.C, of_apply]
  push_cast
  rw [← hs]
  ring

/-- The noise `−GR[ξ(j)]RG` and the drift `GR𝒱RG` of the resolvent along a base branch. -/
private theorem dirStep_jet_G (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    step_Jet γ (fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G x z)
        p ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G x z)
      (fun j => (-((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G *
          step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) *
        diagonal ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).ξ j) *
        (step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) * (Anderson2D.Stage.baseBranch H0 E γ Y ν
            p).G))) x z)
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G * step_R (Anderson2D.Stage.baseBranch H0 E γ Y
          ν p) *
        (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Vc *
        (step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) * (Anderson2D.Stage.baseBranch H0 E γ Y ν
            p).G)) x z) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _, _⟩ := hst
  have S := loc_smooth (H0 := H0) hγ hY hν hp
  have hyq : ∀ q ∈ U, ∀ x, 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x := fun q hq =>
    (loc_wardU hRS hγ hY hν hq).2.2
  have hβq : ∀ q : (Site l → ℝ) × ℝ, 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β := fun q => by
    change 0 < Y ^ 2 * (γ * Real.exp (-q.2))
    positivity
  have hUp : ∀ᶠ q in 𝓝 p, q ∈ U := hν.1.mem_nhds hp
  have jB := dirStep_jet_beta hst
  have jy : ∀ x, step_Jet γ (fun q => (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x : ℝ) : ℂ)) p
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x : ℝ) : ℂ)
      (fun j => (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u j x).im : ℝ) : ℂ))
      (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).v x).im : ℝ) : ℂ) :=
    fun x => ⟨S.2.2.1 x, rfl, fun j => (loc_resp hst j x x).1, (loc_resp hst x x x).2.1⟩
  have jC : step_Jet γ (fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).C x z) p
      ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z)
      (fun j => (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Nxi j x z +
        ((((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u j x).im +
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u j z).im) / 2 : ℝ) *
              (Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z)
      (-(Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z +
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).C * (Anderson2D.Stage.baseBranch H0 E γ Y ν
              p).Vc *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).C) x z +
          ((((Anderson2D.Stage.baseBranch H0 E γ Y ν p).v x).im +
              ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).v z).im) / 2 -
            (∑ i, (((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i x).im -
              ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i z).im) ^ 2) / 8 : ℝ) *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).C x z +
          (∑ i, (((((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i x).im +
            ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).u i z).im : ℝ) : ℂ) *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Nxi i x z)) / 2) :=
    ⟨S.1 x z, rfl, fun j => (loc_resp hst j x z).2.2.2.2.1, (loc_resp hst 0 x z).2.2.2.2.2⟩
  set d := Anderson2D.Stage.baseBranch H0 E γ Y ν p with hd
  have hβ : 0 < d.β := hβq p
  have hy : ∀ x, 0 < d.y x := hyq p hp
  have hβc : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  obtain ⟨bi, hbi⟩ : ∃ b : ℂ, b = ((d.β⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  -- `β⁻¹`
  have jBi : step_Jet γ (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) p bi
      (fun _ => 0) bi := by
    have hs : ContDiffAt ℝ 2
        (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) p := by
      simp only [Complex.ofReal_inv]
      exact jB.1.inv hβc
    have h1 := dirStep_jet_mul hγ jB (dirStep_jet_self γ hs)
    have e : (fun q => (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ) *
        ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) = fun _ => 1 :=
            funext fun q => by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hβq q).ne', Complex.ofReal_one]
    rw [e] at h1
    have h2 := dirStep_jet_unique h1 (dirStep_jet_const γ 1 p)
    refine dirStep_jet_eq (dirStep_jet_self γ hs) hbi.symm (fun j => ?_) ?_
    · have h3 := h2.1 j
      simp only [zero_mul, zero_add] at h3
      exact (mul_eq_zero.1 h3).resolve_left hβc
    · have h3 := h2.2
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at h3
      rw [← hd, ← hbi] at h3
      have h4 : (d.β : ℂ) * (gen γ
          (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ)) p - bi) = 0 := by
        linear_combination h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hβc)
  -- `y^{-1/2}`
  have jσ : ∀ x, ∀ s : ℂ, s = (((Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) →
      step_Jet γ (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ)
          : ℂ)) p s
        (fun j => -s * ((d.u j x).im : ℂ) / 2)
        (s * (3 / 8 * (∑ j, ((d.u j x).im : ℂ) ^ 2) - ((d.v x).im : ℂ) / 2)) := by
    intro x s hs
    have hyr : ContDiffAt ℝ 2 (fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p (S.2.2.1 x)
    have hsm : ContDiffAt ℝ 2
        (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((hyr.sqrt (hy x).ne').inv (Real.sqrt_pos.2 (hy x)).ne')
    have j0 := dirStep_jet_self γ hsm
    have h1 := dirStep_jet_mul hγ (dirStep_jet_mul hγ j0 j0) (jy x)
    have e : (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ) *
        (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x : ℝ) : ℂ)) =ᶠ[𝓝 p] fun _ => 1 :=
      hUp.mono fun q hq => by
        have h0 := hyq q hq x
        beta_reduce
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h0.le,
          inv_mul_cancel₀ h0.ne', Complex.ofReal_one]
    have h2 := dirStep_jet_unique (dirStep_jet_congr e h1) (dirStep_jet_const γ 1 p)
    have hv : (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x))⁻¹ : ℝ) : ℂ) = s :=
        hs.symm
    have hsc : s ≠ 0 := by
      rw [hs]
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (hy x)).ne')
    have hyc : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    rw [hv] at h2
    have hn : ∀ j, noiseCoef γ
        (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p j =
        -s * ((d.u j x).im : ℂ) / 2 := fun j => by
      have h3 := h2.1 j
      push_cast at h3
      have h4 : s * ((d.y x : ℝ) : ℂ) * (2 * noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j +
          s * ((d.u j x).im : ℂ)) = 0 := by
        push_cast
        linear_combination h3
      have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hsc hyc)
      linear_combination h5 / 2
    refine dirStep_jet_eq j0 hv hn ?_
    have h3 := h2.2
    have e1 : ∑ j, noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j *
        noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j =
        s ^ 2 / 4 * ∑ j, ((d.u j x).im : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hn]; ring
    have e2 : ∑ j, (noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ))
              p j * s +
          s * noiseCoef γ
          (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p j)
              *
        ((d.y x * (d.u j x).im : ℝ) : ℂ) =
        -(s ^ 2 * ((d.y x : ℝ) : ℂ)) * ∑ j, ((d.u j x).im : ℂ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hn]
        push_cast
        ring
    rw [e1, e2] at h3
    have h4 : 2 * (s * ((d.y x : ℝ) : ℂ)) * (gen γ
        (fun q => (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ)) p -
        s * (3 / 8 * (∑ j, ((d.u j x).im : ℂ) ^ 2) - ((d.v x).im : ℂ) / 2)) = 0 := by
      rw [Complex.ofReal_mul (d.y x) ((d.v x).im)] at h3
      linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left
      (mul_ne_zero two_ne_zero (mul_ne_zero hsc hyc)))
  obtain ⟨sx, hsx⟩ : ∃ s : ℂ, s = (((Real.sqrt (d.y x))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨sz, hsz⟩ : ∃ s : ℂ, s = (((Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have h := dirStep_jet_mul hγ (dirStep_jet_mul hγ (dirStep_jet_mul hγ jBi (jσ x sx hsx))
    (jσ z sz hsz)) jC
  have e : (fun q => ((((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y z))⁻¹ : ℝ) : ℂ) *
      (Anderson2D.Stage.baseBranch H0 E γ Y ν q).C x z) =ᶠ[𝓝 p]
          fun q => (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G x z :=
    hUp.mono fun q hq => by
      have hb : (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (hβq q).ne'
      have h1 : ((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hyq q hq x)).ne'
      have h2 : ((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).y z) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hyq q hq z)).ne'
      simp only [RespData.C, of_apply, Complex.ofReal_inv]
      field_simp
  -- the matrix form
  have key : ∀ M : Matrix (Site l) (Site l) ℂ, bi * sx * sz * (d.C * M * d.C) x z =
      (d.G * step_R d * M * (step_R d * d.G)) x z := fun M => by
    have h1 : d.C * M * d.C =
        step_R d * (d.G * step_R d * M * (step_R d * d.G)) * step_R d := by
      rw [dirStep_C_eq d hβ]
      simp only [Matrix.mul_assoc]
    have h2 : ∀ A : Matrix (Site l) (Site l) ℂ, (step_R d * A * step_R d) x z =
        ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) * A x z *
          ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ) := fun A => by
      rw [step_R, mul_diagonal, diagonal_mul]
    have h3 : bi * sx * sz * (((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) *
        ((Real.sqrt (d.β * d.y z) : ℝ) : ℂ)) = 1 := by
      have hb : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
      have h4 : ((Real.sqrt (d.y x) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
      have h5 : ((Real.sqrt (d.y z) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy z)).ne'
      rw [hbi, hsx, hsz, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
      push_cast
      field_simp
      linear_combination hb
    rw [h1, h2]
    linear_combination ((d.G * step_R d * M * (step_R d * d.G)) x z) * h3
  refine dirStep_jet_eq (dirStep_jet_congr e h) (by rw [hbi, hsx, hsz]; exact e.eq_of_nhds)
    (fun j => ?_) ?_
  · have h1 : ∀ (N C0 ax az : ℂ), ((0 * sx + bi * (-sx * ax / 2)) * sz +
        bi * sx * (-sz * az / 2)) * C0 + bi * sx * sz * (N + (ax + az) / 2 * C0) =
        bi * sx * sz * N := fun N C0 ax az => by ring
    have h2 := h1 (d.Nxi j x z) (d.C x z) ((d.u j x).im : ℂ) ((d.u j z).im : ℂ)
    push_cast
    rw [h2, RespData.Nxi, Matrix.neg_apply, Matrix.neg_apply, mul_neg, key]
  · rw [← key d.Vc]
    have s0 : ∑ j : Site l, (0 : ℂ) * (-sx * ((d.u j x).im : ℂ) / 2) = 0 := by simp
    have s1 : ∑ j, (0 * sx + bi * (-sx * ((d.u j x).im : ℂ) / 2)) *
        (-sz * ((d.u j z).im : ℂ) / 2) =
        bi * sx * sz / 4 * ∑ j, ((d.u j x).im : ℂ) * ((d.u j z).im : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ j, ((0 * sx + bi * (-sx * ((d.u j x).im : ℂ) / 2)) * sz +
          bi * sx * (-sz * ((d.u j z).im : ℂ) / 2)) *
        (d.Nxi j x z + (((d.u j x).im : ℂ) + ((d.u j z).im : ℂ)) / 2 * d.C x z) =
        -(bi * sx * sz / 2) * ((∑ j, ((d.u j x).im : ℂ) * d.Nxi j x z) +
            ∑ j, ((d.u j z).im : ℂ) * d.Nxi j x z) -
          bi * sx * sz * d.C x z / 4 * ((∑ j, ((d.u j x).im : ℂ) ^ 2) +
            2 * (∑ j, ((d.u j x).im : ℂ) * ((d.u j z).im : ℂ)) +
            ∑ j, ((d.u j z).im : ℂ) ^ 2) := by
      rw [Finset.mul_sum (a := (2 : ℂ)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s3 : ∑ i, (((d.u i x).im : ℂ) - ((d.u i z).im : ℂ)) ^ 2 =
        (∑ j, ((d.u j x).im : ℂ) ^ 2) - 2 * (∑ j, ((d.u j x).im : ℂ) * ((d.u j z).im : ℂ)) +
          ∑ j, ((d.u j z).im : ℂ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have s4 : ∑ i, (((d.u i x).im : ℂ) + ((d.u i z).im : ℂ)) * d.Nxi i x z =
        (∑ j, ((d.u j x).im : ℂ) * d.Nxi j x z) + ∑ j, ((d.u j z).im : ℂ) * d.Nxi j x z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    push_cast
    rw [s0, s1, s2, s3, s4]
    ring

/-- `G` and `R` are symmetric along a base branch. -/
private theorem dirStep_G_symm (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) :
    (Anderson2D.Stage.baseBranch H0 E γ Y ν p).Gᵀ = (Anderson2D.Stage.baseBranch H0 E γ Y ν p).G ∧
      (step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p))ᵀ =
          step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _, _⟩ := hst
  have hW := loc_wardU hRS hγ hY hν hp
  have hβ : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β := by
    change 0 < Y ^ 2 * (γ * Real.exp (-p.2))
    positivity
  set d := Anderson2D.Stage.baseBranch H0 E γ Y ν p with hd
  have hy : ∀ x, 0 < d.y x := hW.2.2
  refine ⟨?_, by rw [step_R, diagonal_transpose]⟩
  ext x z
  have hr0 : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne'
  have h1 := hW.1 x z
  rw [dirStep_C_eq d hβ, step_R, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul] at h1
  rw [transpose_apply]
  apply mul_left_cancel₀ (mul_ne_zero (hr0 x) (hr0 z))
  linear_combination h1

/-- `ξᵀ(GRMRG)ξ = zᵀMz` with `z = RGξ` for symmetric `G`, `R`. -/
private theorem dirStep_sandwich {G R M : Matrix (Site l) (Site l) ℂ} (hG : Gᵀ = G) (hR : Rᵀ = R)
    (v : Site l → ℂ) :
    v ⬝ᵥ ((G * R * M * (R * G)) *ᵥ v) = ((R * G) *ᵥ v) ⬝ᵥ (M *ᵥ ((R * G) *ᵥ v)) := by
  have h : G * R = (R * G)ᵀ := by rw [transpose_mul, hG, hR]
  rw [show G * R * M * (R * G) = G * R * (M * (R * G)) by simp only [Matrix.mul_assoc],
    ← mulVec_mulVec, dotProduct_mulVec, h, vecMul_transpose, ← mulVec_mulVec v M (R * G)]

/-- `A_v = Im(ξᵀGξ)` along a base branch: noise `−Im(zᵀ[ξ(j)]z)` and drift the rate `rateA`. -/
private theorem dirStep_jet_A (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (v : Site l → ℂ) :
    step_Jet γ
      (fun q => (((v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v)).im : ℝ) : ℂ)) p
      (((v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).G *ᵥ v)).im : ℝ) : ℂ)
      (fun j => ((-(dirZ (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v ⬝ᵥ
        (diagonal ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).ξ j) *ᵥ
          dirZ (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v)).im : ℝ) : ℂ))
      ((rateA (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v : ℝ) : ℂ) := by
  have hγ := hst.2.1
  have hs := dirStep_G_symm hst
  have h := dirStep_jet_clm (Complex.ofRealCLM.comp Complex.imCLM)
    (dirStep_jet_bil hγ (fun x z => dirStep_jet_G hst x z) v v)
  have hR : Rmat (Anderson2D.Stage.baseBranch H0 E γ Y ν p) =
      step_R (Anderson2D.Stage.baseBranch H0 E γ Y ν p) := rfl
  refine dirStep_jet_eq h rfl (fun j => ?_) ?_
  · change (((v ⬝ᵥ ((-_) *ᵥ v)).im : ℝ) : ℂ) = _
    rw [neg_mulVec, dotProduct_neg, Complex.neg_im, dirStep_sandwich hs.1 hs.2, dirZ, hR]
  · change (((v ⬝ᵥ (_ *ᵥ v)).im : ℝ) : ℂ) = _
    rw [dirStep_sandwich hs.1 hs.2, rateA, dirZ, hR]

/-- `F_v = ∑_x |w_x|⁴β/(β_p c_x)` with `w = R_pGξ`, `R` frozen at `p`: noise the derivative
`dirDF` along the noise of `z`, drift the rate `rateF`. -/
private theorem dirStep_jet_F (hst : BranchState' H0 E γ Y a C₀ 𝔟 ν U p) (v : Site l → ℂ) :
    step_Jet γ
      (fun q => ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / (Anderson2D.Stage.baseBranch
          H0 E γ Y ν p).β *
        (‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) : ℝ) : ℂ) *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x‖ ^ 2) ^ 2 *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).mass x)⁻¹ : ℝ) : ℂ)) p
      ((Fq (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v : ℝ) : ℂ)
      (fun j => ((dirDF (Anderson2D.Stage.baseBranch H0 E γ Y ν p)
          (dirZ (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v)
        (dirN (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v j) : ℝ) : ℂ))
      ((rateF (Anderson2D.Stage.baseBranch H0 E γ Y ν p) v : ℝ) : ℂ) := by
  have ⟨hRS, hγ, hY, _, hν, hp, _, _⟩ := hst
  have jB := dirStep_jet_beta hst
  have jG := fun x z => dirStep_jet_G hst x z
  have hβ : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β := by
    change 0 < Y ^ 2 * (γ * Real.exp (-p.2))
    positivity
  set d := Anderson2D.Stage.baseBranch H0 E γ Y ν p with hd
  have hβc : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hR : Rmat d = step_R d := rfl
  set r : Site l → ℂ := fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) with hr
  set z : Site l → ℂ := dirZ d v with hz
  -- the rows `w_x`
  have h1 : ∀ (x : Site l) (M : Matrix (Site l) (Site l) ℂ),
      r x * ((d.G * step_R d * M * (step_R d * d.G)) *ᵥ v) x = ((d.C * M) *ᵥ z) x := fun x M => by
    have h2 : step_R d * (d.G * step_R d * M * (step_R d * d.G)) =
        d.C * M * (step_R d * d.G) := by
      rw [dirStep_C_eq d hβ]
      simp only [Matrix.mul_assoc]
    rw [hz, dirZ, hR, mulVec_mulVec, ← h2, ← mulVec_mulVec v (step_R d), step_R,
      mulVec_diagonal]
  have jw : ∀ x, step_Jet γ (fun q => r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x)
      p (z x)
      (fun j => dirN d v j x) (((d.C * d.Vc) *ᵥ z) x) := fun x => by
    have h2 := dirStep_jet_cmul hγ (r x) (dirStep_jet_bil hγ jG (Pi.single x 1) v)
    simp only [single_one_dotProduct] at h2
    refine dirStep_jet_eq h2 ?_ (fun j => ?_) (h1 x d.Vc)
    · rw [hz, dirZ, hR, ← mulVec_mulVec, step_R, mulVec_diagonal]
    · rw [neg_mulVec, Pi.neg_apply, mul_neg, h1]
      rfl
  -- `|w_x|²`
  have hre : ∀ s t : ℂ, s * starRingEnd ℂ t + t * starRingEnd ℂ s =
      ((2 * (star t * s).re : ℝ) : ℂ) := fun s t => by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
      ring
  set σ : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap with hσ
  have hσa : ∀ c, σ c = starRingEnd ℂ c := fun c => rfl
  set na : Site l → Site l → ℝ := fun x j => 2 * (star (z x) * dirN d v j x).re with hna
  set ga : Site l → ℝ := fun x => 2 * (star (z x) * ((d.C * d.Vc) *ᵥ z) x).re +
    ∑ j, ‖dirN d v j x‖ ^ 2 with hga
  have ja : ∀ x, step_Jet γ (fun q => r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
        σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x)) p ((‖z x‖ ^ 2 : ℝ) : ℂ)
      (fun j => ((na x j : ℝ) : ℂ)) ((ga x : ℝ) : ℂ) := fun x => by
    refine dirStep_jet_eq (dirStep_jet_mul hγ (jw x) (dirStep_jet_clm σ (jw x))) ?_ (fun j => ?_) ?_
    · rw [hσa, Complex.mul_conj', ← Complex.ofReal_pow]
    · rw [hσa, hσa, hre]
    · have h3 : ∑ j, dirN d v j x * σ (dirN d v j x) =
          ((∑ j, ‖dirN d v j x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hσa, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h3, hσa, hσa, hre, hga, ← Complex.ofReal_add]
  have jaa : ∀ x, step_Jet γ (fun q => r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
        σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x) *
        (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
        σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x))) p (((‖z x‖ ^ 2) ^ 2 : ℝ)
            : ℂ)
      (fun j => ((2 * ‖z x‖ ^ 2 * na x j : ℝ) : ℂ))
      ((2 * ‖z x‖ ^ 2 * ga x + ∑ j, na x j ^ 2 : ℝ) : ℂ) := fun x => by
    refine dirStep_jet_eq (dirStep_jet_mul hγ (ja x) (ja x)) (by push_cast; ring)
      (fun j => by push_cast; ring) ?_
    have h3 : ∑ j, ((na x j : ℝ) : ℂ) * ((na x j : ℝ) : ℂ) = ((∑ j, na x j ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [h3]
    push_cast
    ring
  -- the factor `β`
  have jB1 : step_Jet γ (fun q => (d.β : ℂ)⁻¹ * (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ)
      : ℂ)) p 1
      (fun _ => 0) (-1) :=
    dirStep_jet_eq (dirStep_jet_cmul hγ _ jB) (inv_mul_cancel₀ hβc) (fun _ => mul_zero _)
      (by rw [mul_neg, inv_mul_cancel₀ hβc])
  have jsum := dirStep_jet_sum (γ := γ) (p := p) Finset.univ fun x _ =>
    dirStep_jet_cmul hγ (((d.mass x)⁻¹ : ℝ) : ℂ) (dirStep_jet_mul hγ jB1 (jaa x))
  have efun : (fun q => ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / d.β *
        (‖r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x‖ ^ 2) ^ 2 * (d.mass x)⁻¹ : ℝ)
            : ℂ)) =
      fun q => ∑ x, (((d.mass x)⁻¹ : ℝ) : ℂ) *
        ((d.β : ℂ)⁻¹ * (((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β : ℝ) : ℂ) *
        (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
          σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x) *
          (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x *
          σ (r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x)))) := funext fun q => by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hσa, Complex.mul_conj', ← Complex.ofReal_pow]
    push_cast
    ring
  change step_Jet γ (fun q => ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / d.β *
    (‖r x * ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ v) x‖ ^ 2) ^ 2 * (d.mass x)⁻¹ : ℝ)
        : ℂ)) p _ _ _
  rw [efun]
  refine dirStep_jet_eq jsum ?_ (fun j => ?_) ?_
  · have e : Fq d v = ∑ x, ‖z x‖ ^ 4 / d.mass x := rfl
    rw [e, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  · rw [dirDF, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hna]
    push_cast
    ring
  · have e : rateF d v = ∑ x, (-(‖z x‖ ^ 2) ^ 2 + 2 * ‖z x‖ ^ 2 * ga x + ∑ j, na x j ^ 2) /
        d.mass x := by
      have e1 : Fq d v = ∑ x, ‖z x‖ ^ 4 / d.mass x := rfl
      rw [rateF, dirDF, e1, ← hz, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hga, hna]
      ring
    rw [e, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 : ∑ j : Site l, (0 : ℂ) * ((2 * ‖z x‖ ^ 2 * na x j : ℝ) : ℂ) = 0 := by simp
    rw [h3]
    push_cast
    ring

end Resp
/-! ### Derivative caps -/

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem dirStep_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A continuous linear map of norm at most `1` keeps the cap. -/
private theorem dirStep_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ∀ v, ‖L v‖ ≤ ‖v‖) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  have hL1 : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hL v
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  have h := mul_le_mul hL1 (hfb q hq j hj) (norm_nonneg _) zero_le_one
  rwa [one_mul] at h

/-- The cap of a sum. -/
private theorem dirStep_cap_add {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T₁ T₂ : ℝ}
    (hf : branchStep_cap U f T₁) (hg : branchStep_cap U g T₂) :
    branchStep_cap U (fun q => f q + g q) (T₁ + T₂) := by
  refine ⟨add_nonneg hf.1 hg.1, hf.2.1.add hg.2.1, fun q hq j hj => ?_⟩
  have h1 : ContDiffAt ℝ j f q :=
    (hf.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  have h2 : ContDiffAt ℝ j g q :=
    (hg.2.1.contDiffAt (hU.mem_nhds hq)).of_le (by exact_mod_cast hj)
  rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply h1 h2]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2 q hq j hj) (hg.2.2 q hq j hj))

/-- The cap of a finite sum. -/
private theorem dirStep_cap_sum {ι : Type*} {U : Set E'} (hU : IsOpen U) (s : Finset ι)
    {f : ι → E' → F'} {T : ℝ} (hf : ∀ i ∈ s, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i ∈ s, f i q) (s.card * T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using be_cap_const (U := U) (c := (0 : F')) (T := 0) (by simp)
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h3 := dirStep_cap_add hU h1 h2
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine be_cap_mono h3 (le_of_eq ?_)
    push_cast
    ring

/-- The cap of a finite sum with bounded coefficients. -/
private theorem dirStep_cap_lin {ι : Type*} [Fintype ι] {U : Set E'} (hU : IsOpen U) {a : ι → ℝ}
    {V T N : ℝ} (ha : ∀ i, |a i| ≤ V) (hN : (Fintype.card ι : ℝ) ≤ N) {f : ι → E' → ℝ}
    (hV : 0 ≤ V) (hT : 0 ≤ T) (hf : ∀ i, branchStep_cap U (f i) T) :
    branchStep_cap U (fun q => ∑ i, a i * f i q) (N * (8 * V * T)) := by
  have h := dirStep_cap_sum hU Finset.univ (f := fun i q => a i * f i q) (T := 8 * V * T)
    fun i _ => be_cap_mul hU (be_cap_const (by rw [Real.norm_eq_abs]; exact ha i)) (hf i)
  refine be_cap_mono h (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rwa [Finset.card_univ]

end Caps

section DirCaps

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T Y : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The caps of the real and imaginary parts of the resolvent. -/
private theorem dirStep_cap_reim (h : BaseExpand_Prim H0 E γ ν U V T) (a b : Site l) :
    branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).re) T ∧
      branchStep_cap U (fun q => (baseBranch_G H0 E γ ν q a b).im) T :=
  ⟨dirStep_cap_clm h.isOpen (h.cap_G a b) Complex.reCLM fun z => by
      rw [Complex.reCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm z,
    dirStep_cap_clm h.isOpen (h.cap_G a b) Complex.imCLM fun z => by
      rw [Complex.imCLM_apply, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm z⟩

/-- The entries of `G(q)v` for a real vector, in terms of the unscaled resolvent. -/
private theorem dirStep_Gv (q : (Site l → ℝ) × ℝ) (v : Site l → ℝ) (x : Site l) :
    ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x =
      ((Y⁻¹ : ℝ) : ℂ) * ∑ z, ((v z : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z := by
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change ((Y⁻¹ : ℝ) : ℂ) * baseBranch_G H0 E γ ν q x z * ((v z : ℝ) : ℂ) = _
  ring

/-- `Im(ξᵀGξ)` along a base branch is `C³` with derivatives of order `0` to `3` at most `8T⁴`. -/
private theorem dirStep_cap_A (h : BaseExpand_Prim H0 E γ ν U V T)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) (v : Site l → ℝ)
    (hv : ∀ x z, |v x * v z * Y⁻¹| ≤ V) :
    branchStep_cap U
      (fun q => (realVec v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v)).im) (8 *
          T ^ 4) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have h1 := dirStep_cap_sum h.isOpen (Finset.univ : Finset (Site l)) fun x _ =>
    dirStep_cap_lin h.isOpen (a := fun z => v x * v z * Y⁻¹) (hv x) hN hV0 hT0
      fun z => (dirStep_cap_reim h x z).2
  refine dirStep_cap_congr h.isOpen (be_cap_mono h1 ?_) fun q _ => ?_
  · rw [Finset.card_univ]
    have h2 : (Fintype.card (Site l) : ℝ) * (V * (8 * V * T)) ≤ V * (V * (8 * V * T)) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h3 : V ^ 3 * T ≤ T ^ 3 * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV0 hVT 3) hT0
    nlinarith
  · rw [dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dirStep_Gv, realVec, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
      Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.im_ofReal_mul]
    ring

/-- `F_v` along a base branch is `C³` with derivatives of order `0` to `3` at most `2²⁹T¹⁵`. -/
private theorem dirStep_cap_F (h : BaseExpand_Prim H0 E γ ν U V T) (hγ : 0 < γ) (hY : 0 < Y)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) (v : Site l → ℝ) (hv : ∀ x, |v x| ≤ V)
    (hm : |1 / (γ * Y ^ 3)| ≤ V) (p : (Site l → ℝ) × ℝ)
    (hy : ∀ x, 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) :
    branchStep_cap U
      (fun q => ∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / (Anderson2D.Stage.baseBranch H0
          E γ Y ν p).β *
        (‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) : ℝ) : ℂ) *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x‖ ^ 2) ^ 2 *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).mass x)⁻¹) (2 ^ 29 * T ^ 15) := by
  have hV1 := h.one_le
  have hT1 := h.one_le_T
  have hV0 : 0 ≤ V := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hVT : V ≤ T := le_trans (le_self_pow₀ hV1 two_ne_zero) h.sq_le
  have hl : ∀ x, branchStep_cap U (fun q => ∑ z, v z * (baseBranch_G H0 E γ ν q x z).re)
      (8 * T ^ 3) ∧ branchStep_cap U (fun q => ∑ z, v z * (baseBranch_G H0 E γ ν q x z).im)
      (8 * T ^ 3) := fun x => by
    have e : V * (8 * V * T) ≤ 8 * T ^ 3 := by
      have : V * V ≤ T * T := mul_le_mul hVT hVT hV0 hT0
      nlinarith
    exact ⟨be_cap_mono (dirStep_cap_lin h.isOpen hv hN hV0 hT0
        fun z => (dirStep_cap_reim h x z).1) e,
      be_cap_mono (dirStep_cap_lin h.isOpen hv hN hV0 hT0
        fun z => (dirStep_cap_reim h x z).2) e⟩
  obtain ⟨S, hS⟩ : ∃ S : Site l → (Site l → ℝ) × ℝ → ℝ, S = fun x q =>
      (∑ z, v z * (baseBranch_G H0 E γ ν q x z).re) *
        (∑ z, v z * (baseBranch_G H0 E γ ν q x z).re) +
      (∑ z, v z * (baseBranch_G H0 E γ ν q x z).im) *
        (∑ z, v z * (baseBranch_G H0 E γ ν q x z).im) := ⟨_, rfl⟩
  have h1 : ∀ x, branchStep_cap U (S x) (2 ^ 10 * T ^ 6) := fun x => by
    have h2 := dirStep_cap_add h.isOpen (be_cap_mul h.isOpen (hl x).1 (hl x).1)
      (be_cap_mul h.isOpen (hl x).2 (hl x).2)
    rw [hS]
    refine be_cap_mono h2 (le_of_eq ?_)
    ring
  have h4 := dirStep_cap_sum h.isOpen (Finset.univ : Finset (Site l)) fun x _ =>
    be_cap_mul h.isOpen (be_cap_const (U := U) (c := 1 / (γ * Y ^ 3)) (T := V)
        (by rw [Real.norm_eq_abs]; exact hm))
      (be_cap_mul h.isOpen h.cap_beta (be_cap_mul h.isOpen (h1 x) (h1 x)))
  refine dirStep_cap_congr h.isOpen (be_cap_mono h4 ?_) fun q _ => ?_
  · rw [Finset.card_univ]
    have h2 : (Fintype.card (Site l) : ℝ) * V ≤ T * T :=
      mul_le_mul (hN.trans hVT) hVT hV0 hT0
    have h3 : (Fintype.card (Site l) : ℝ) * V * T ^ 13 ≤ T * T * T ^ 13 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    calc _ = 2 ^ 29 * ((Fintype.card (Site l) : ℝ) * V * T ^ 13) := by ring
      _ ≤ 2 ^ 29 * (T * T * T ^ 13) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 ^ 29 * T ^ 15 := by ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h5 : ‖((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x‖ ^ 2 =
        (Y⁻¹) ^ 2 * S x q := by
      rw [dirStep_Gv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, hS]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hrv : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    have hβ : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β := mul_pos (pow_pos hY 2) hrv
    have h6 : ‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν p).β *
          (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x) : ℝ) : ℂ) *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v) x‖ ^ 2 =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β * (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y
            x * ((Y⁻¹) ^ 2 * S x q) := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (mul_pos hβ (hy x)).le, h5]
    have h7 : (Anderson2D.Stage.baseBranch H0 E γ Y ν p).mass x =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν p).β /
        (1 / (γ * Y)) * (Anderson2D.Stage.baseBranch H0 E γ Y ν p).y x ^ 2 := rfl
    have h8 : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β = Y ^ 2 * remVar γ q.2 := rfl
    rw [h6, h7, h8]
    have h9 := hy x
    field_simp

end DirCaps
/-! ### One truncated Gaussian step of a real function of the state -/

section OneStep

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem dirStep_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem dirStep_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := dirStep_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- The step variance is positive and at most the step length when `β_s ≤ 1`. -/
private theorem dirStep_vle {γ s s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ s ≤ 1) (hs : s < s') :
    0 < remVar γ s - remVar γ s' ∧ remVar γ s - remVar γ s' ≤ s' - s := by
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h3 : 0 < 1 - Real.exp (-(s' - s)) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -(s' - s) < 0)
    linarith
  rw [h2]
  exact ⟨mul_pos hb0 h3, by nlinarith⟩

section Affine

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
private theorem dirStep_iFD_affine (L : F →L[ℝ] G) (c : G) {X : G → H} {W : Set G}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

end Affine

/-- Slices of a real function of the state at fixed time: smoothness and derivatives. -/
private theorem dirStep_slice {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (s : ℝ) :
    ContDiffOn ℝ 3 (fun Z => f (Z, s)) {Z | (Z, s) ∈ U} ∧
    ∀ Z, (Z, s) ∈ U → ∀ i : ℕ, i ≤ 3 →
      iteratedFDeriv ℝ i (fun Z => f (Z, s)) Z =
        (iteratedFDeriv ℝ i f (Z, s)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) := by
  refine ⟨hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun Z hZ => hZ,
    fun Z hZ i hi => ?_⟩
  have e : ∀ Z' : Site l → ℝ, ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z' + (0, s) = (Z', s) :=
    fun Z' => by simp
  have h := dirStep_iFD_affine (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ) (0, s) hU hf (x := Z)
    (by rw [e]; exact hZ) (i := i) (by exact_mod_cast hi)
  simp only [e] at h
  exact h

/-- The mass of the complement of the freeze set: `P(∃ y, |g_y| > x) ≤ N/x²`. -/
private theorem dirStep_tail {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 < x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤ Fintype.card ι / x ^ 2 := by
  have hprob : IsProbabilityMeasure (stdGauss ι) := by unfold stdGauss; infer_instance
  have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
    simpa using h
  have hval : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at hv
    simpa using hv.symm
  have hm : ∀ z : ι, MeasurePreserving (fun w : ι → ℝ => w z) (stdGauss ι) (gaussianReal 0 1) :=
    fun z => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) z
  have hi : ∀ z : ι, Integrable (fun w : ι → ℝ => w z ^ 2) (stdGauss ι) := fun z =>
    ((hm z).integrable_comp hsq.aestronglyMeasurable).2 hsq
  have hI : ∀ z : ι, ∫ w, w z ^ 2 ∂stdGauss ι = 1 := fun z => by
    have h1 := integral_map (μ := stdGauss ι) (hm z).measurable.aemeasurable
      ((hm z).map_eq ▸ hsq.aestronglyMeasurable)
    rw [(hm z).map_eq, hval] at h1
    exact h1.symm
  have hA : MeasurableSet (gaussFreezeSet (ι := ι) x) := by
    have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const
  calc (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ =
        ∫ w, (gaussFreezeSet (ι := ι) x)ᶜ.indicator (fun _ => (1 : ℝ)) w ∂stdGauss ι := by
        rw [integral_indicator hA.compl]
        simp
    _ ≤ ∫ w, (∑ z, w z ^ 2) / x ^ 2 ∂stdGauss ι := by
        refine integral_mono ((integrable_const _).indicator hA.compl)
          ((integrable_finsetSum _ fun z _ => hi z).div_const _) fun w => ?_
        by_cases hw : w ∈ (gaussFreezeSet (ι := ι) x)ᶜ
        · rw [Set.indicator_of_mem hw]
          simp only [gaussFreezeSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hw
          obtain ⟨y, hy⟩ := hw
          change (1 : ℝ) ≤ (∑ z, w z ^ 2) / x ^ 2
          rw [one_le_div (by positivity)]
          have h1 : x ^ 2 ≤ w y ^ 2 := by
            rw [← sq_abs (w y)]
            exact pow_le_pow_left₀ hx.le hy.le 2
          exact h1.trans (Finset.single_le_sum (f := fun z => w z ^ 2) (fun z _ => sq_nonneg _)
            (Finset.mem_univ y))
        · rw [Set.indicator_of_notMem hw]
          positivity
    _ = Fintype.card ι / x ^ 2 := by
        rw [integral_div, integral_finsetSum _ fun z _ => hi z]
        simp [hI]

/-- The one-step Taylor error at truncation `v^{−1/12}`: at most `17281 d²v·t²`, `t = v^{1/12}`. -/
private theorem dirStep_err {d t : ℝ} (hd : 1 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1) :
    taylorErr d (t ^ 12) t⁻¹ ≤ 17281 * d ^ 2 * (t ^ 12 * t ^ 2) := by
  have hx1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have hs : Real.sqrt (t ^ 12) = t ^ 6 := by
    rw [show t ^ 12 = (t ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hv : (t ^ 12) ^ (3 / 2 : ℝ) = t ^ 18 := by
    rw [← Real.rpow_natCast t 12, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t 18]
    norm_num
  have hd32 : d ^ (3 / 2 : ℝ) ≤ d ^ 2 := by
    rw [← Real.rpow_natCast d 2]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hd0 : 0 ≤ d ^ (3 / 2 : ℝ) := by positivity
  have hexp : Real.exp (-t⁻¹ ^ 2 / 2) ≤ 3840 * t ^ 10 := by
    have h1 := Real.pow_div_factorial_le_exp (t⁻¹ ^ 2 / 2) (by positivity) 5
    have h2 : (t⁻¹ ^ 2 / 2) ^ 5 / (Nat.factorial 5 : ℝ) = (3840 * t ^ 10)⁻¹ := by
      have : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [this]
      field_simp
      norm_num
    rw [h2] at h1
    rw [show -t⁻¹ ^ 2 / 2 = -(t⁻¹ ^ 2 / 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) h1).trans (by rw [inv_inv])
  have h18 : t ^ 18 ≤ t ^ 14 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h16 : t ^ 16 ≤ t ^ 14 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h12 : t ^ 12 ≤ t ^ 7 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  unfold taylorErr gaussTail
  rw [hs, hv]
  have e1 : d ^ (3 / 2 : ℝ) * t ^ 18 / 2 ≤ d ^ 2 * t ^ 14 / 2 := by
    have := mul_le_mul hd32 h18 (by positivity) (by positivity)
    linarith
  have e2 : t ^ 6 / t⁻¹ + t ^ 12 / 2 ≤ 3 / 2 * t ^ 7 := by
    rw [div_inv_eq_mul, show t ^ 6 * t = t ^ 7 by ring]
    linarith
  have e3 : d * (t⁻¹ + 1 + d) ≤ 3 * d ^ 2 * t⁻¹ := by
    have h0 : (0 : ℝ) ≤ d := by linarith
    have h1 : t⁻¹ + 1 + d ≤ 3 * (d * t⁻¹) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 hx1)]
    calc d * (t⁻¹ + 1 + d) ≤ d * (3 * (d * t⁻¹)) := mul_le_mul_of_nonneg_left h1 h0
      _ = 3 * d ^ 2 * t⁻¹ := by ring
  have e4 : (t ^ 6 / t⁻¹ + t ^ 12 / 2) * (d * (t⁻¹ + 1 + d) * Real.exp (-t⁻¹ ^ 2 / 2)) ≤
      (3 / 2 * t ^ 7) * ((3 * d ^ 2 * t⁻¹) * (3840 * t ^ 10)) :=
    mul_le_mul e2 (mul_le_mul e3 hexp (Real.exp_pos _).le (by positivity)) (by positivity)
      (by positivity)
  have e5 : (3 / 2 * t ^ 7) * ((3 * d ^ 2 * t⁻¹) * (3840 * t ^ 10)) = 17280 * d ^ 2 * t ^ 16 := by
    field_simp
    ring
  have e6 : 17280 * d ^ 2 * t ^ 16 ≤ 17280 * d ^ 2 * t ^ 14 :=
    mul_le_mul_of_nonneg_left h16 (by positivity)
  have e7 : 0 ≤ d ^ 2 * t ^ 14 := by positivity
  rw [show t ^ 12 * t ^ 2 = t ^ 14 by ring]
  linarith

/-- The Laplacians of the slices at two times differ by at most `N K δ`. -/
private theorem dirStep_lap {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K δ : ℝ} (hK0 : 0 ≤ K) (hfd : ContDiffOn ℝ 3 f U)
    (hfb : ∀ q ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f q‖ ≤ K) {Z : Site l → ℝ} {s s' : ℝ}
    (hpU : (Z, s) ∈ U) (hqU : (Z, s') ∈ U)
    (hdiff : ‖((Z, s') : (Site l → ℝ) × ℝ) - (Z, s)‖ ≤ δ) :
    |laplacianAt (fun Z => f (Z, s')) Z - laplacianAt (fun Z => f (Z, s)) Z| ≤
      Fintype.card (Site l) * (K * δ) := by
  have hinl : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  have hD2 : ‖iteratedFDeriv ℝ 2 f (Z, s') - iteratedFDeriv ℝ 2 f (Z, s)‖ ≤ K * δ := by
    have hd : ∀ r ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) r := fun r hr =>
      (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt_iteratedFDeriv (by norm_cast)
    refine (hUc.norm_image_sub_le_of_norm_fderiv_le hd (C := K) (fun r hr => ?_) hpU hqU).trans
      (mul_le_mul_of_nonneg_left hdiff hK0)
    rw [norm_fderiv_iteratedFDeriv]
    exact hfb r hr 3 le_rfl
  have h1 : ∀ z : Site l → ℝ, ‖z‖ ≤ 1 →
      |iteratedFDeriv ℝ 2 (fun Z => f (Z, s')) Z (fun _ => z) -
        iteratedFDeriv ℝ 2 (fun Z => f (Z, s)) Z (fun _ => z)| ≤ K * δ := fun z hz => by
    rw [(dirStep_slice hU hfd s').2 Z hqU 2 (by norm_num),
      (dirStep_slice hU hfd s).2 Z hpU 2 (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [← _root_.sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ?_)).trans hD2
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hinl hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [laplacianAt, laplacianAt, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (K * δ) fun y _ => h1 _ ?_).trans (le_of_eq ?_)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [Pi.single, Function.update]
    split_ifs with h
    · subst h
      simp
    · simp
  · rw [nsmul_eq_mul, Finset.card_univ]

set_option maxHeartbeats 400000 in
-- one long estimate with many real-number inequalities
/-- One grid step of a real function `f` of the state with derivatives of order `0` to `3` at most
`K` on a convex open set, the draw truncated at `v^{−1/12}`: the mean change is the step length
`δ` times the generator, up to `2·10⁴N²Kδ^{7/6}`. -/
private theorem dirStep_mean {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hf : branchStep_cap U f K)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) {γ s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ p.2 ≤ 1)
    (hs : p.2 < s') (hs1 : s' - p.2 ≤ 1)
    (hball : ∀ Z, ‖Z - p.1‖ ≤ Real.sqrt (remVar γ p.2 - remVar γ s') *
      (remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ) → (Z, s') ∈ U)
    {g₀ : ℝ} (hg : gen γ (fun q => ((f q : ℝ) : ℂ)) p = ((g₀ : ℝ) : ℂ)) :
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) w
          ∂stdGauss (Site l) - (s' - p.2) * g₀| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * K * ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) := by
  obtain ⟨hK0, hfd, hfb⟩ := hf
  have hprob : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  set δ := s' - p.2 with hδ
  have hδ0 : 0 < δ := sub_pos.2 hs
  set N : ℝ := (Fintype.card (Site l) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hβ0 : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  set v := remVar γ p.2 - remVar γ s' with hv
  have hvar : |v - remVar γ p.2 * δ| ≤ remVar γ p.2 * δ ^ 2 / 2 := dirStep_var γ hs.le hγ.le
  obtain ⟨hv0, hvδ⟩ : 0 < v ∧ v ≤ δ := dirStep_vle hγ hβ1 hs
  -- the scale `t = v^{1/12}`
  set t := v ^ (1 / 12 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hv0.le (hvδ.trans hs1) (by norm_num)
  have htv : t ^ 12 = v := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
    norm_num
  have hxt : v ^ (-(1 / 12) : ℝ) = t⁻¹ := by rw [ht, Real.rpow_neg hv0.le]
  have ht2 : t ^ 2 ≤ δ ^ (1 / 6 : ℝ) := by
    have : t ^ 2 = v ^ (1 / 6 : ℝ) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow hv0.le hvδ (by norm_num)
  rw [hxt] at hball ⊢
  set x := t⁻¹ with hx
  have hx1 : 1 ≤ x := (one_le_inv₀ ht0).2 ht1
  have hx0 : 0 < x := by linarith
  set e6 := δ ^ (1 / 6 : ℝ) with he6
  have he60 : 0 < e6 := Real.rpow_pos_of_pos hδ0 _
  set A : Set (Site l → ℝ) := gaussFreezeSet x with hA
  -- membership
  have hqU : (p.1, s') ∈ U := hball p.1 (by rw [sub_self, norm_zero]; positivity)
  have hpU : (p.1, p.2) ∈ U := hp
  have hsegU : ∀ r ∈ segment ℝ (p.1, p.2) (p.1, s'), r ∈ U := hUc.segment_subset hpU hqU
  -- the two slices
  obtain ⟨hF1, hF2⟩ := dirStep_slice hU hfd s'
  have hinl : ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.norm_inl_le_one ℝ (Site l → ℝ) ℝ
  set F : (Site l → ℝ) → ℝ := fun Z => f (Z, s') with hFdef
  have hU'o : IsOpen {Z : Site l → ℝ | (Z, s') ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hballF : Metric.closedBall p.1 (Real.sqrt v * x) ⊆ {Z : Site l → ℝ | (Z, s') ∈ U} :=
    fun Z hZ => hball Z (by rwa [Metric.mem_closedBall, dist_eq_norm] at hZ)
  have hT := gaussStep_taylor hU'o hF1 p.1 hv0.le hx1 hballF (K := K) fun Z hZ j hj => by
    have hj3 := (Finset.mem_Icc.1 hj).2
    rw [hF2 Z (hballF hZ) j hj3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hinl)).trans ?_
    exact hfb _ (hballF hZ) j hj3
  -- the time step at a fixed potential
  have hlapC : ∑ y : Site l, iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
      (fun _ => Pi.single y 1) = ((laplacianAt (fun Z => f (Z, p.2)) p.1 : ℝ) : ℂ) := by
    rw [laplacianAt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ContDiffAt ℝ 2 (fun Z => f (Z, p.2)) p.1 :=
      ((hfd.contDiffAt (hU.mem_nhds hp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le
        (by norm_num)
    have h2 := Complex.ofRealCLM.iteratedFDeriv_comp_left h1 (i := 2) le_rfl
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h2
    rw [h2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      Complex.ofRealCLM_apply]
    congr!
  have hcapC : ∀ r ∈ U, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun q => ((f q : ℝ) : ℂ)) r‖ ≤ K :=
    fun r hr j hj => by
    have h2 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) (x := r) (n := 3)
      (hfd.contDiffAt (hU.mem_nhds hr)) (i := j) (by exact_mod_cast hj)
    simp only [Function.comp_def, Complex.ofRealLI_apply] at h2
    rw [h2]
    exact hfb r hr j hj
  have hB := branch_step_taylor (X := fun q => ((f q : ℝ) : ℂ)) (W := U) (p := p) (q := (p.1, s'))
    (γ := γ) (K := K) (v := v) hU hUc (Complex.ofRealCLM.contDiff.comp_contDiffOn hfd) hp hqU
    (fun r hr => ⟨hcapC r hr 2 (by norm_num), hcapC r hr 3 le_rfl⟩) hγ.le hδ0.le hs1 hvar
  have hB' : |f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1| ≤
      3 * N * K * (δ * e6) := by
    have h1 : (((f (p.1, s') - f p - δ * g₀ +
        v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1 : ℝ)) : ℂ) =
        ((f (p.1, s') : ℝ) : ℂ) - ((f p : ℝ) : ℂ) - ((δ : ℝ) : ℂ) *
          gen γ (fun q => ((f q : ℝ) : ℂ)) p -
          fderiv ℝ (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 (p.1 - p.1) -
          (1 / 2 : ℂ) * (iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
            (fun _ => p.1 - p.1) - (v : ℂ) * ∑ y : Site l, iteratedFDeriv ℝ 2
              (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1 (fun _ => Pi.single y 1)) := by
      have h2 : iteratedFDeriv ℝ 2 (fun Z => ((f (Z, p.2) : ℝ) : ℂ)) p.1
            (fun _ => p.1 - p.1) = 0 := by
        rw [sub_self]
        exact ContinuousMultilinearMap.map_zero _
      rw [hg, hlapC, h2, sub_self, map_zero]
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
    refine hB.trans ?_
    have h3 : δ ^ (3 / 2 : ℝ) ≤ δ * e6 := by
      rw [he6]
      nth_rewrite 2 [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hs1 (by norm_num)
    have h4 : 2 + N * remVar γ p.2 ≤ 3 * N := by nlinarith
    have h5 : ‖(p.1, s').1 - p.1‖ ^ 3 + δ ^ (3 / 2 : ℝ) = δ ^ (3 / 2 : ℝ) := by
      simp
    calc _ = (2 + N * remVar γ p.2) * K * (‖(p.1, s').1 - p.1‖ ^ 3 + δ ^ (3 / 2 : ℝ)) := rfl
      _ = (2 + N * remVar γ p.2) * K * δ ^ (3 / 2 : ℝ) := by rw [h5]
      _ ≤ 3 * N * K * (δ * e6) := by gcongr
  have hdiff : ‖((p.1, s') : (Site l → ℝ) × ℝ) - (p.1, p.2)‖ ≤ δ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos hδ0]
    exact max_le hδ0.le le_rfl
  have hlap : |laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1| ≤ N * (K * δ) :=
    dirStep_lap hU hUc hK0 hfd hfb hpU hqU hdiff
  have hD0 : |f (p.1, s') - f p| ≤ K * δ := by
    have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K)
      (fun r hr => (hfd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num))
      (fun r hr => by
        rw [← norm_iteratedFDeriv_one]
        exact hfb r hr 1 (by norm_num)) hpU hqU
    rw [← Real.norm_eq_abs]
    exact h1.trans (mul_le_mul_of_nonneg_left hdiff hK0)
  -- the truncated integral
  classical
  have hBpi : A = Set.univ.pi fun _ => Set.Icc (-x) x := by
    ext w
    simp only [hA, gaussFreezeSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  have hAc : IsCompact A := hBpi ▸ isCompact_univ_pi fun _ => isCompact_Icc
  have hAm : MeasurableSet A := hAc.isClosed.measurableSet
  have hcont : ContinuousOn (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) A := by
    refine (hF1.continuousOn.comp (by fun_prop) fun w hw => hballF ?_).sub continuousOn_const
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg v)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0.le).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y) (Real.sqrt_nonneg v)
  have hint : Integrable (A.indicator fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1)
      (stdGauss (Site l)) :=
    (integrable_indicator_iff hAm).2 (ContinuousOn.integrableOn_compact hAc hcont)
  have hI1 : ∫ w, (if w ∈ A then F (p.1 + Real.sqrt v • w) else F p.1) ∂stdGauss (Site l) =
      ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) + F p.1 := by
    have e : (fun w => if w ∈ A then F (p.1 + Real.sqrt v • w) else F p.1) = fun w =>
        A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w + F p.1 := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw]
    rw [e, integral_add hint (integrable_const _), integral_const]
    simp
  have hI2 : ∫ w, A.indicator (fun w => f (p.1 + Real.sqrt v • w, s') - f p) w
        ∂stdGauss (Site l) =
      ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) + (1 - (stdGauss (Site l)).real Aᶜ) * (F p.1 - f p) := by
    have e : A.indicator (fun w => f (p.1 + Real.sqrt v • w, s') - f p) = fun w =>
        A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w +
          A.indicator (fun _ => F p.1 - f p) w := by
      funext w
      by_cases hw : w ∈ A <;> simp [hw, hFdef]
    rw [e, integral_add hint ((integrable_const _).indicator hAm)]
    congr 1
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub hAm]
    ring
  rw [hI1, add_sub_cancel_right] at hT
  rw [hI2]
  set J := ∫ w, A.indicator (fun w : Site l → ℝ => F (p.1 + Real.sqrt v • w) - F p.1) w
        ∂stdGauss (Site l) with hJ
  have hP0 : 0 ≤ (stdGauss (Site l)).real Aᶜ := measureReal_nonneg
  have hP : (stdGauss (Site l)).real Aᶜ ≤ N * e6 := by
    refine (dirStep_tail hx0).trans ?_
    rw [hx, inv_pow, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left ht2 (by linarith)
  have hT' : |J - v / 2 * laplacianAt F p.1| ≤ K * (17281 * N ^ 2 * (δ * e6)) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have h1 := dirStep_err hN1 ht0 ht1
    rw [htv] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul hvδ ht2 (by positivity) hδ0.le
  have hL' : |v / 2 * (laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1)| ≤
      N ^ 2 * K * (δ * e6) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < v / 2)]
    have h1 : v / 2 ≤ e6 := by
      have h2 : δ ≤ e6 := by
        rw [he6]
        nth_rewrite 1 [← Real.rpow_one δ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ0 hs1 (by norm_num)
      linarith
    calc _ ≤ e6 * (N * (K * δ)) := mul_le_mul h1 hlap (abs_nonneg _) he60.le
      _ = N * (K * (δ * e6)) := by ring
      _ ≤ N ^ 2 * (K * (δ * e6)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
      _ = _ := by ring
  have hP' : |(stdGauss (Site l)).real Aᶜ * (F p.1 - f p)| ≤ N ^ 2 * K * (δ * e6) := by
    rw [abs_mul, abs_of_nonneg hP0]
    calc _ ≤ (N * e6) * (K * δ) := mul_le_mul hP hD0 (abs_nonneg _) (by positivity)
      _ = N * (K * (δ * e6)) := by ring
      _ ≤ N ^ 2 * (K * (δ * e6)) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
      _ = _ := by ring
  have hB'' : |f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1| ≤
      3 * (N ^ 2 * K * (δ * e6)) := by
    refine hB'.trans ?_
    have : N * (K * (δ * e6)) ≤ N ^ 2 * (K * (δ * e6)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hN1 two_ne_zero) (by positivity)
    nlinarith
  have key : J + (1 - (stdGauss (Site l)).real Aᶜ) * (F p.1 - f p) - δ * g₀ =
      (J - v / 2 * laplacianAt F p.1) +
        v / 2 * (laplacianAt F p.1 - laplacianAt (fun Z => f (Z, p.2)) p.1) +
        (f (p.1, s') - f p - δ * g₀ + v / 2 * laplacianAt (fun Z => f (Z, p.2)) p.1) -
        (stdGauss (Site l)).real Aᶜ * (F p.1 - f p) := by
    simp only [hFdef]
    ring
  rw [key]
  have hpos : 0 ≤ N ^ 2 * K * (δ * e6) := by positivity
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hT' hL')) hB'')) hP').trans ?_
  nlinarith

end OneStep

/-- The mean of the increment of `f` and of its square over one truncated Gaussian step, from the
value, noise `n` and generator `g` of `f` at `p`. -/
private theorem dirStep_pair {f : (Site l → ℝ) × ℝ → ℝ} {U : Set ((Site l → ℝ) × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) {K : ℝ} (hK1 : 1 ≤ K) (hf : branchStep_cap U f K)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) {γ s' : ℝ} (hγ : 0 < γ) (hβ1 : remVar γ p.2 ≤ 1)
    (hs : p.2 < s') (hs1 : s' - p.2 ≤ 1)
    (hball : ∀ Z, ‖Z - p.1‖ ≤ Real.sqrt (remVar γ p.2 - remVar γ s') *
      (remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ) → (Z, s') ∈ U)
    {n : Site l → ℝ} {g : ℝ}
    (hj : step_Jet γ (fun q => ((f q : ℝ) : ℂ)) p ((f p : ℝ) : ℂ) (fun j => ((n j : ℝ) : ℂ))
      (g : ℂ)) :
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) w
          ∂stdGauss (Site l) - (s' - p.2) * g| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
        ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) ∧
    |∫ w, (gaussFreezeSet ((remVar γ p.2 - remVar γ s') ^ (-(1 / 12) : ℝ))).indicator
        (fun w => (f (p.1 + Real.sqrt (remVar γ p.2 - remVar γ s') • w, s') - f p) ^ 2) w
          ∂stdGauss (Site l) - (s' - p.2) * ∑ j, n j ^ 2| ≤
      20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
        ((s' - p.2) * (s' - p.2) ^ (1 / 6 : ℝ)) := by
  have hKK : K ≤ 32 * K ^ 2 := by nlinarith
  refine ⟨dirStep_mean hU hUc (be_cap_mono hf hKK) hp hγ hβ1 hs hs1 hball hj.2.2.2, ?_⟩
  have hfp : ‖-(f p)‖ ≤ K := by
    have := hf.2.2 p hp 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    rwa [norm_neg]
  have hc := dirStep_cap_add hU hf (be_cap_const (U := U) hfp)
  have h2 : branchStep_cap U (fun q => (f q + -(f p)) * (f q + -(f p))) (32 * K ^ 2) :=
    be_cap_mono (be_cap_mul hU hc hc) (le_of_eq (by ring))
  have j1 := dirStep_jet_add hj (dirStep_jet_const γ (-((f p : ℝ) : ℂ)) p)
  have j2 := dirStep_jet_mul hγ j1 j1
  have e : (fun q => (((f q + -(f p)) * (f q + -(f p)) : ℝ) : ℂ)) =
      fun q => (((f q : ℝ) : ℂ) + -((f p : ℝ) : ℂ)) * (((f q : ℝ) : ℂ) + -((f p : ℝ) : ℂ)) := by
    funext q
    push_cast
    ring
  have hg : gen γ (fun q => (((f q + -(f p)) * (f q + -(f p)) : ℝ) : ℂ)) p =
      ((∑ j, n j ^ 2 : ℝ) : ℂ) := by
    rw [e, j2.2.2.2, Complex.ofReal_sum]
    simp only [add_neg_cancel, mul_zero, zero_mul, zero_add, add_zero]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have h3 := dirStep_mean hU hUc h2 hp hγ hβ1 hs hs1 hball hg
  refine le_trans (le_of_eq ?_) h3
  congr 4
  funext w
  congr 1
  funext w
  ring
/-! ### The step at a node -/

section Node

/-- `b|ν_x|² ≤ 1` at a positive root for `H₀ + diag Z`, from the Ward identity. -/
private theorem dirStep_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {Z : Site l → ℝ}
    {E β : ℝ} {ν : Site l → ℂ} (hβ : 0 < β)
    (hr : IsPositiveRoot (respHam' H0 Z) E β ν) (a : Site l) : β * ‖ν a‖ ^ 2 ≤ 1 := by
  set P := fieldPencil (respHam' H0 Z) E β ν with hPdef
  have hP : P = respHam' H0 Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x) := by
    ext i k
    simp only [hPdef, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hPG : (respHam' H0 Z - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x)) * P⁻¹ = 1 := by
    rw [← hP]
    exact Matrix.mul_nonsing_inv P hr.1
  have hw := Anderson2D.Ward.weighted_row (hH.1.add
    (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))) hPG a
  have hterm : ∀ z ∈ (Finset.univ : Finset (Site l)), 0 ≤
      ((E : ℂ) + (β : ℂ) * ν z).im * ‖P⁻¹ a z‖ ^ 2 := fun z _ => by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg hβ.le (hr.2.2 z).le) (sq_nonneg _)
  have h1 := Finset.single_le_sum hterm (Finset.mem_univ a)
  rw [← hw, ← hr.2.1 a] at h1
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero] at h1
  have hi := hr.2.2 a
  by_contra h
  push Not at h
  nlinarith

/-- `Im(ξᵀu) = ∑_x Im d_x |u_x|²` for `(H − diag d)u = ξ`, `H` Hermitian and `ξ` real. -/
private theorem dirStep_dot_im {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (d u : Site l → ℂ) (v : Site l → ℝ) (h : (H - diagonal d) *ᵥ u = realVec v) :
    (realVec v ⬝ᵥ u).im = ∑ x, (d x).im * ‖u x‖ ^ 2 := by
  have h1 : star u ⬝ᵥ realVec v = star u ⬝ᵥ (H *ᵥ u) - star u ⬝ᵥ (diagonal d *ᵥ u) := by
    rw [← h, sub_mulVec, dotProduct_sub]
  have h2 : (star u ⬝ᵥ (H *ᵥ u)).im = 0 := hH.im_star_dotProduct_mulVec_self u
  have h3 : star u ⬝ᵥ (diagonal d *ᵥ u) = ∑ x, d x * ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have h4 : (star u ⬝ᵥ realVec v).im = -(realVec v ⬝ᵥ u).im := by
    rw [dotProduct, dotProduct, Complex.im_sum, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [realVec, Complex.mul_im]
    ring
  have h5 := congrArg Complex.im h1
  rw [h4, Complex.sub_im, h2, h3, Complex.im_sum] at h5
  simp only [Complex.im_mul_ofReal] at h5
  linarith

/-- The Ward identity `‖RGξ‖² = Im(ξᵀGξ)` for real `ξ` at a positive root along a branch. -/
private theorem dirStep_ward_A {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y : ℝ}
    (hY : 0 < Y) (hγ : 0 < γ) {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {q : (Site l → ℝ) × ℝ}
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) (ν q)) (v : Site l → ℝ) :
    Rq (Anderson2D.Stage.baseBranch H0 E γ Y ν q) (realVec v) =
      (realVec v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v)).im := by
  have hrv : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  set P := fieldPencil (respHam' H0 q.1) E (remVar γ q.2) (ν q) with hPdef
  set u := P⁻¹ *ᵥ realVec v with hu
  have hP : P = respHam' H0 q.1 -
      diagonal (fun x => (E : ℂ) + ((remVar γ q.2 : ℝ) : ℂ) * ν q x) := by
    ext i k
    simp only [hPdef, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hPu : (respHam' H0 q.1 - diagonal (fun x => (E : ℂ) +
      ((remVar γ q.2 : ℝ) : ℂ) * ν q x)) *ᵥ u = realVec v := by
    rw [← hP, hu, mulVec_mulVec, Matrix.mul_nonsing_inv P hr.1, one_mulVec]
  have h1 := dirStep_dot_im (hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (q.1 x)))) _ u v hPu
  have hG : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hGv : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v = ((Y⁻¹ : ℝ) : ℂ) • u := by
    rw [hG, smul_mulVec]
  have h2 : (realVec v ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ realVec v)).im =
      Y⁻¹ * (realVec v ⬝ᵥ u).im := by
    rw [hGv, dotProduct_smul, smul_eq_mul, Complex.im_ofReal_mul]
  rw [h2, h1, Finset.mul_sum, Rq, l2sq]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β = Y ^ 2 * remVar γ q.2 := rfl
  have e2 : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x = (ν q x).im / Y := by
    change (ν q x / (Y : ℂ)).im = _
    rw [Complex.div_ofReal_im]
  have e3 : ((E : ℂ) + ((remVar γ q.2 : ℝ) : ℂ) * ν q x).im = remVar γ q.2 * (ν q x).im := by
    simp
  have h0 : 0 ≤ (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β * (Anderson2D.Stage.baseBranch H0 E γ Y
      ν q).y x := by
    rw [e1, e2]
    have := hr.2.2 x
    positivity
  rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hGv, Pi.smul_apply, smul_eq_mul, norm_mul,
    norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h0, e1, e2, e3]
  field_simp

/-- The polynomial size bounds hold with some exponent: finitely many positive numbers. -/
private theorem dirStep_poly {d : RespData l} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x) :
    ∃ a, PolySize d 2 a := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have key : ∀ {t a : ℝ}, 0 < t → |Real.logb 2 t| ≤ a → (2 : ℝ) ^ (-a) ≤ t ∧ t ≤ 2 ^ a :=
    fun ht h => ⟨(Real.le_logb_iff_rpow_le h2 ht).1 (abs_le.1 h).1,
      (Real.logb_le_iff_le_rpow h2 ht).1 (abs_le.1 h).2⟩
  have hN : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hs : 0 ≤ ∑ x, |Real.logb 2 (d.mass x)| := Finset.sum_nonneg fun x _ => abs_nonneg _
  refine ⟨|Real.logb 2 (Fintype.card (Site l))| + |Real.logb 2 d.m| +
    ∑ x, |Real.logb 2 (d.mass x)|, (key hN ?_).2, fun x => key (hc x) ?_, key hm ?_⟩
  · linarith [abs_nonneg (Real.logb 2 d.m)]
  · have := Finset.single_le_sum (f := fun x => |Real.logb 2 (d.mass x)|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ x)
    linarith [abs_nonneg (Real.logb 2 d.m), abs_nonneg (Real.logb 2 (Fintype.card (Site l)))]
  · linarith [abs_nonneg (Real.logb 2 (Fintype.card (Site l)))]

omit [NeZero l] in
/-- `Q = βG∘G` is unchanged when `G` is divided by `Y` and `β` is multiplied by `Y²`. -/
private theorem dirStep_analyticQ_smul {Y : ℝ} (hY : Y ≠ 0) (M : Matrix (Site l) (Site l) ℂ)
    (b : ℝ) : analyticQ (((Y⁻¹ : ℝ) : ℂ) • M) (Y ^ 2 * b) = analyticQ M b := by
  ext x z
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- One node under a cap `V`: a base matrix `H₀` with a positive root, the inverse bound `2`, the
field cap `V`, a real direction `v₀` and a step of length `δ` whose truncated draw stays in the
step ball. The root continues over the freeze set, the increments of `A_v`, `F_v` are at most
`2²⁹T¹⁵` times the length of the step, and the means of the increments and of their squares are `δ`
times the rates up to `2·10⁴·2⁶³·V²T³⁰δ^{7/6}`, `T = (C_d + 16)V^{A+2}`. -/
private theorem dirStep_node : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V ρ : ℝ) (Z : Site l → ℝ)
      (s s' : ℝ) (ν₀ : Site l → ℂ) (v₀ : Site l → ℝ),
    RealSym H0 → 0 < γ → 0 < Y → (l : ℝ) ^ 2 ≤ V → (remVar γ s)⁻¹ ≤ V →
    remVar γ s ≤ 1 → IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν₀ →
    InvBound (Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀) 2 → (∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V) →
    0 < ρ → ρ ≤ 1 / (1000 * 2) * V ^ (-18 : ℝ) → s < s' → s' - s ≤ 1 →
    Real.sqrt (remVar γ s - remVar γ s') * (remVar γ s - remVar γ s') ^ (-(1 / 12) : ℝ) +
      (s' - s) < 1 / (1000 * 2) * V ^ (-18 : ℝ) * ρ →
    (∀ x, |v₀ x| ≤ V) → (∀ x z, |v₀ x * v₀ z * Y⁻¹| ≤ V) → |1 / (γ * Y ^ 3)| ≤ V →
    let ξ := realVec v₀
    let d := Anderson2D.Stage.baseData H0 E γ Y (Z, s) ν₀
    let v := remVar γ s - remVar γ s'
    let ν' : (Site l → ℝ) → Option (Site l → ℂ) := fun w =>
      baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν₀
    let X : (Site l → ℝ) → RespData l := fun w =>
      Anderson2D.Stage.baseData H0 E γ Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0)
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f =>
      ∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator f w ∂stdGauss (Site l)
    let err := 20000 * V ^ 2 * (2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30) *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ))
    let inc := 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 *
      (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s))
    (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)), (ν' w).isSome ∧
      |Rq (X w) ξ - Rq d ξ| ≤ inc ∧ |Fq (X w) ξ - Fq d ξ| ≤ inc) ∧
    |I (fun w => Rq (X w) ξ - Rq d ξ) - (s' - s) * rateA d ξ| ≤ err ∧
    |I (fun w => (Rq (X w) ξ - Rq d ξ) ^ 2) - (s' - s) * brA d ξ| ≤ err ∧
    |I (fun w => Fq (X w) ξ - Fq d ξ) - (s' - s) * rateF d ξ| ≤ err ∧
    |I (fun w => (Fq (X w) ξ - Fq d ξ) ^ 2) - (s' - s) * brF d ξ| ≤ err := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch 2 one_le_two
  refine ⟨Cd, A, hCd, hA, ?_⟩
  intro l _ H0 E γ Y V ρ Z s s' ν₀ v₀ hH hγ hY hlV hβV hβ1 hroot hinv hcap hρ hρle hs hs1
    hball hv hvv hm ξ d v ν' X I err inc
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hlV
  have hV0 : 0 < V := by linarith
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    refine le_trans (le_of_eq ?_) hlV
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hb0 : 0 < remVar γ s := mul_pos hγ (Real.exp_pos _)
  -- the unscaled data have the same analytic matrix
  have hinv' : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)) 2 := by
    have hh : 0 < d.h := div_pos (mul_pos (pow_pos hY 2) hb0) (by
      change 0 < 1 / (γ * Y)
      positivity)
    have hy : ∀ x, 0 < d.y x := fun x => by
      change 0 < (ν₀ x / (Y : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos (hroot.2.2 x) hY
    have h1 := (invBound_iff_opNormLe d 2 hh hy).1 hinv
    refine (invBound_iff_opNormLe _ 2 ?_ hroot.2.2).2 ?_
    · exact div_pos hb0 (one_div_pos.2 hγ)
    · have hG : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).G =
          (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ := rfl
      have hβ' : (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)).β = remVar γ s := rfl
      have hdG : d.G = ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ := rfl
      have hdβ : d.β = Y ^ 2 * remVar γ s := rfl
      have e := dirStep_analyticQ_smul hY.ne'
        (fieldPencil (respHam' H0 Z) E (remVar γ s) ν₀)⁻¹ (remVar γ s)
      rw [hG, hβ', ← e, ← hdG, ← hdβ]
      exact h1
  have hcap' : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) (Z, s)) V := hcap
  -- the branch
  obtain ⟨hbranch, hpU, hν0, hstepU, -, hderU⟩ :=
    hbr l H0 E γ V ρ (Z, s) ν₀ hH hγ hlV hβV hroot hinv' hcap' hρ hρle
  set U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - Z‖ + |q.2 - s| <
    1 / (1000 * 2) * V ^ (-18 : ℝ) * ρ} with hU
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0 with hν
  have hr1 : 1 / (1000 * 2) * V ^ (-18 : ℝ) ≤ V⁻¹ / 1000 := by
    have h1 : (1 : ℝ) / (1000 * 2) ≤ 1 / 1000 := by norm_num
    have h2 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    calc _ ≤ 1 / 1000 * V⁻¹ := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = V⁻¹ / 1000 := by ring
  have hVi : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hVi0 : 0 < V⁻¹ := inv_pos.2 hV0
  have hρV : ρ ≤ V⁻¹ := by linarith
  have hds : ∀ q ∈ U, |q.2 - s| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - Z‖ + |q.2 - s| < 1 / (1000 * 2) * V ^ (-18 : ℝ) * ρ := hq
    have h2 : 1 / (1000 * 2) * V ^ (-18 : ℝ) * ρ ≤ V⁻¹ / 1000 * 1 :=
      mul_le_mul hr1 (hρV.trans hVi) hρ.le (by positivity)
    linarith [norm_nonneg (q.1 - Z)]
  obtain ⟨hPr, -⟩ := be_prim (p := (Z, s)) (ν := ν) (U := U) hH hγ hlV hβV hroot hcap' hρV
    hCd hA hbranch hds
    (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  have hUc : Convex ℝ U := (be_W (Z, s) (1 / (1000 * 2) * V ^ (-18 : ℝ) * ρ)).2.1
  have hd : Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s) = d := by
    change Anderson2D.Stage.baseData H0 E γ Y (Z, s) (ν (Z, s)) = _
    rw [hν0]
  -- the state
  have hdm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hyd : ∀ x, 0 < d.y x := fun x => by
    change 0 < (ν₀ x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    have h1 := hyd x
    have h2 : 0 < d.β := mul_pos (pow_pos hY 2) hb0
    change 0 < d.β / d.m * d.y x ^ 2
    positivity
  obtain ⟨a, ha⟩ := dirStep_poly hdm hmass
  have hst : BranchState' H0 E γ Y a 2 2 ν U (Z, s) :=
    ⟨hH, hγ, hY, by norm_num, hbranch, hpU, by rw [hd]; exact hinv, by rw [hd]; exact ha⟩
  have hballU : ∀ Z', ‖Z' - Z‖ ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) → (Z', s') ∈ U :=
    fun Z' hZ' => by
    change ‖Z' - Z‖ + |s' - s| < _
    rw [abs_of_pos (sub_pos.2 hs)]
    exact (add_le_add_left hZ' _).trans_lt hball
  have hfrz : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      (Z + Real.sqrt v • w, s') ∈ U := fun w hw => by
    refine hballU _ ?_
    have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := by
      obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
      exact (abs_nonneg _).trans (hw a0)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => by
      rw [Real.norm_eq_abs]; exact hw y) (Real.sqrt_nonneg v)
  have hN2 : (Fintype.card (Site l) : ℝ) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2
  have hVT : V ≤ (Cd + 16) * V ^ (A + 2) := le_trans (le_self_pow₀ hV1 two_ne_zero) hPr.sq_le
  have hT1 : 1 ≤ (Cd + 16) * V ^ (A + 2) := hV1.trans hVT
  have hδ0 : 0 < s' - s := sub_pos.2 hs
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hT1)
  have hKA : 8 * ((Cd + 16) * V ^ (A + 2)) ^ 4 ≤ K := by
    rw [hK]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hT1 (by norm_num)) (by positivity)
      (by positivity)
  have herr : 20000 * (Fintype.card (Site l) : ℝ) ^ 2 * (32 * K ^ 2) *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) ≤ err := by
    have e : (32 : ℝ) * K ^ 2 = 2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30 := by
      rw [hK]
      ring
    have h1 : 0 ≤ (2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30 : ℝ) := by positivity
    have h2 : 0 ≤ (s' - s) * (s' - s) ^ (1 / 6 : ℝ) := by positivity
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1) h2
  -- `A_v` and `F_v` as real functions of the state
  set fA : (Site l → ℝ) × ℝ → ℝ := fun q =>
    (ξ ⬝ᵥ ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ)).im with hfA
  set fF : (Site l → ℝ) × ℝ → ℝ := fun q =>
    ∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z,
        s)).β *
      (‖((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).β *
          (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).y x) : ℝ) : ℂ) *
        ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ) x‖ ^ 2) ^ 2 *
      ((Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).mass x)⁻¹ with hfF
  have hcA : branchStep_cap U fA K :=
    be_cap_mono (dirStep_cap_A hPr hN v₀ hvv) hKA
  have hcF : branchStep_cap U fF K := by
    rw [hK]
    exact dirStep_cap_F hPr hγ hY hN v₀ hv hm (Z, s) (by rw [hd]; exact hyd)
  have hRq : ∀ q ∈ U, Rq (Anderson2D.Stage.baseBranch H0 E γ Y ν q) ξ = fA q := fun q hq =>
    dirStep_ward_A hH hY hγ (hPr.root q hq) v₀
  have hFq : ∀ q ∈ U, Fq (Anderson2D.Stage.baseBranch H0 E γ Y ν q) ξ = fF q := fun q hq => by
    have hb : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).β := by
      rw [hd]
      exact mul_pos (pow_pos hY 2) hb0
    have hbq : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β :=
      mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
    refine Finset.sum_congr rfl fun x _ => ?_
    have hyq : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x := by
      change 0 < (ν q x / (Y : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos ((hPr.root q hq).2.2 x) hY
    have hyp : 0 < (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).y x := by rw [hd]; exact hyd x
    have hmq : (Anderson2D.Stage.baseBranch H0 E γ Y ν q).mass x =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β /
        (1 / (γ * Y)) * (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x ^ 2 := rfl
    have hmp : (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).mass x =
        (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).β /
        (1 / (γ * Y)) * (Anderson2D.Stage.baseBranch H0 E γ Y ν (Z, s)).y x ^ 2 := rfl
    have h4 : ∀ c : ℝ, 0 ≤ c → ∀ u : ℂ,
        ‖((Real.sqrt c : ℝ) : ℂ) * u‖ ^ 4 = c ^ 2 * ‖u‖ ^ 4 := fun c hc u => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg c), show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc]
    have h5 : ((Rmat (Anderson2D.Stage.baseBranch H0 E γ Y ν q) *
        (Anderson2D.Stage.baseBranch H0 E γ Y ν q).G) *ᵥ ξ) x =
        ((Real.sqrt ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).β *
            (Anderson2D.Stage.baseBranch H0 E γ Y ν q).y x) : ℝ) : ℂ) *
          ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ) x := by
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal]
    rw [h5, h4 _ (mul_pos hbq hyq).le, ← pow_mul, show 2 * 2 = 4 from rfl,
      h4 _ (mul_pos hb hyp).le, hmq, hmp]
    field_simp
  have hFd : Fq d ξ = fF (Z, s) := by rw [← hd]; exact hFq _ hpU
  have hRd : Rq d ξ = fA (Z, s) := by rw [← hd]; exact hRq _ hpU
  -- the two steps
  have jA := dirStep_jet_A hst ξ
  have jF := dirStep_jet_F hst ξ
  rw [hd] at jA jF
  have jA' : step_Jet γ (fun q => ((fA q : ℝ) : ℂ)) (Z, s) ((fA (Z, s) : ℝ) : ℂ)
      (fun j => ((-(dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ)).im : ℝ) : ℂ))
      ((rateA d ξ : ℝ) : ℂ) := by
    have e : ((fA (Z, s) : ℝ) : ℂ) = (((ξ ⬝ᵥ (d.G *ᵥ ξ)).im : ℝ) : ℂ) := by
      rw [← hd]
    rw [e]
    exact jA
  have jF' : step_Jet γ (fun q => ((fF q : ℝ) : ℂ)) (Z, s) ((fF (Z, s) : ℝ) : ℂ)
      (fun j => ((dirDF d (dirZ d ξ) (dirN d ξ j) : ℝ) : ℂ)) ((rateF d ξ : ℝ) : ℂ) := by
    rw [← hFd]
    have e : (fun q => ((fF q : ℝ) : ℂ)) = fun q =>
        ((∑ x, (Anderson2D.Stage.baseBranch H0 E γ Y ν q).β / d.β *
          (‖((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) *
            ((Anderson2D.Stage.baseBranch H0 E γ Y ν q).G *ᵥ ξ) x‖ ^ 2) ^ 2 * (d.mass x)⁻¹ : ℝ) : ℂ)
                := by
      funext q
      simp only [hfF, hd]
    rw [e]
    exact jF
  have PA := dirStep_pair hbranch.1 hUc hK1 hcA hpU (s' := s') hγ hβ1 hs hs1 hballU jA'
  have PF := dirStep_pair hbranch.1 hUc hK1 hcF hpU (s' := s') hγ hβ1 hs hs1 hballU jF'
  have hbrA : ∑ j, (-(dirZ d ξ ⬝ᵥ (diagonal (d.ξ j) *ᵥ dirZ d ξ)).im) ^ 2 = brA d ξ :=
    Finset.sum_congr rfl fun j _ => neg_sq _
  rw [hbrA] at PA
  -- the integrands on the freeze set
  have hI : ∀ (φ ψ : (Site l → ℝ) → ℝ),
      (∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)), φ w = ψ w) →
      I φ = I ψ := fun φ ψ h => by
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
      by_cases hw : w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ))
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, h w hw]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw])
  have hXR : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      Rq (X w) ξ - Rq d ξ = fA (Z + Real.sqrt v • w, s') - fA (Z, s) := fun w hw => by
    have e : X w = Anderson2D.Stage.baseBranch H0 E γ Y ν (Z + Real.sqrt v • w, s') := rfl
    rw [hRd, ← hRq _ (hfrz w hw), e]
  have hXF : ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      Fq (X w) ξ - Fq d ξ = fF (Z + Real.sqrt v • w, s') - fF (Z, s) := fun w hw => by
    have e : X w = Anderson2D.Stage.baseBranch H0 E γ Y ν (Z + Real.sqrt v • w, s') := rfl
    rw [hFd, ← hFq _ (hfrz w hw), e]
  have hinc : ∀ f : (Site l → ℝ) × ℝ → ℝ, branchStep_cap U f K →
      ∀ w ∈ gaussFreezeSet (ι := Site l) (v ^ (-(1 / 12) : ℝ)),
      |f (Z + Real.sqrt v • w, s') - f (Z, s)| ≤
        K * (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) := fun f hf w hw => by
    have hx0 : 0 ≤ v ^ (-(1 / 12) : ℝ) := by
      obtain ⟨a0⟩ : Nonempty (Site l) := inferInstance
      exact (abs_nonneg _).trans (hw a0)
    have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := f) (C := K)
      (fun r hr => (hf.2.1.contDiffAt (hPr.isOpen.mem_nhds hr)).differentiableAt (by norm_num))
      (fun r hr => by
        rw [← norm_iteratedFDeriv_one]
        exact hf.2.2 r hr 1 (by norm_num)) hpU (hfrz w hw)
    rw [← Real.norm_eq_abs]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hK1))
    rw [Prod.mk_sub_mk, Prod.norm_mk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg v), Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs)]
    have hw' : ‖w‖ ≤ v ^ (-(1 / 12) : ℝ) := (pi_norm_le_iff_of_nonneg hx0).2 fun y => by
      rw [Real.norm_eq_abs]
      exact hw y
    have h2 := mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg v)
    have h3 : 0 ≤ Real.sqrt v * v ^ (-(1 / 12) : ℝ) := mul_nonneg (Real.sqrt_nonneg v) hx0
    exact max_le (by linarith) (by linarith)
  refine ⟨fun w hw => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change (baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν₀).isSome = true
    rw [(hstepU _ (hfrz w hw)).1]
    rfl
  · rw [hXR w hw]
    simp only [inc, ← hK]
    exact hinc fA hcA w hw
  · rw [hXF w hw]
    simp only [inc, ← hK]
    exact hinc fF hcF w hw
  · rw [hI _ _ hXR]
    exact PA.1.trans herr
  · rw [hI _ (fun w => (fA (Z + Real.sqrt v • w, s') - fA (Z, s)) ^ 2)
      fun w hw => by rw [hXR w hw]]
    exact PA.2.trans herr
  · rw [hI _ _ hXF]
    exact PF.1.trans herr
  · rw [hI _ (fun w => (fF (Z + Real.sqrt v • w, s') - fF (Z, s)) ^ 2)
      fun w hw => by rw [hXF w hw]]
    exact PF.2.trans herr

end Node

/-! ### One grid step -/

/-- `‖Q‖ ≤ 1/2` gives `1 − Q` invertible with `‖(1 − Q)⁻¹‖ ≤ 2`. -/
private theorem dirStep_neumann {Q : Matrix (Site l) (Site l) ℂ} (h : OpNormLe Q (1 / 2)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ 2 := by
  have hdet : IsUnit (1 - Q).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have e : Q *ᵥ y = y := by
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hy
      exact hy.symm
    have h1 := h y
    rw [e] at h1
    have h2 : ∑ a, ‖y a‖ ^ 2 ≤ 0 := by linarith
    refine hy0 (funext fun a => ?_)
    have h3 := (Finset.single_le_sum (f := fun a => ‖y a‖ ^ 2) (fun a _ => sq_nonneg _)
      (Finset.mem_univ a)).trans h2
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  refine ⟨hdet, fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - Q)⁻¹ *ᵥ x := ⟨_, rfl⟩
  have e : y = x + Q *ᵥ y := by
    have h1 : (1 - Q) *ᵥ y = x := by
      rw [hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
    rw [sub_mulVec, one_mulVec] at h1
    rw [← h1]
    abel
  have h1 := h y
  have h2 : ∑ a, ‖y a‖ ^ 2 ≤ 2 * (∑ a, ‖x a‖ ^ 2) + 2 * ∑ a, ‖(Q *ᵥ y) a‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h3 : y a = x a + (Q *ᵥ y) a := congrFun e a
    rw [h3]
    exact loc_sq_add _ _
  rw [← hy]
  linarith
end GridStep

/-- One grid step of `A_v` and `F_v` at the variance `γ` of the edge (§20.2 [sub:closure-4]), the
draw cut at `v^{−1/12}`: means and second moments of the increments are the step length times the
rates up to `V^{−1}` times the step length, `V = l²`. -/
theorem dirStep_moments (Cst P B₀ aρ : ℝ) (hC : 1 ≤ Cst) (hP : 0 < P) (hB₀ : 31 ≤ B₀)
    (haρ : 19 ≤ aρ) : ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * u →
    ∀ (l : ℕ) [NeZero l], u ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Y : ℝ), RealSym H0 → |E| ≤ 4 → 1 / Cst ≤ Y →
    Y ≤ Cst * Real.log u → ∀ (Z : Site l → ℝ) (s s' : ℝ) (ν : Site l → ℂ), 0 ≤ s → s < s' →
    s' ≤ 60 * Real.log u → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν →
    ∀ v₀ : Site l → ℝ, ∑ x, v₀ x ^ 2 ≤ u →
    let ξ := realVec v₀
    let d := baseData H0 E u γ Y (Z, s) ν
    let v := remVar γ s - remVar γ s'
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let ν' : (Site l → ℝ) → Option (Site l → ℂ) := fun w =>
      baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν
    let X : (Site l → ℝ) → RespData l := fun w =>
      baseData H0 E u γ Y (Z + Real.sqrt v • w, s') ((ν' w).getD 0)
    let I : ((Site l → ℝ) → ℝ) → ℝ := fun f =>
      ∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator f w ∂stdGauss (Site l)
    let e := (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ))
    EdgeEndState d Cst P u 𝔟 →
    (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)), (ν' w).isSome ∧
      |Rq (X w) ξ - Rq d ξ| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
      |Fq (X w) ξ - Fq d ξ| ≤ ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
    |I (fun w => Rq (X w) ξ - Rq d ξ) - (s' - s) * rateA d ξ| ≤ e ∧
    |I (fun w => (Rq (X w) ξ - Rq d ξ) ^ 2) - (s' - s) * brA d ξ| ≤ e ∧
    |I (fun w => Fq (X w) ξ - Fq d ξ) - (s' - s) * rateF d ξ| ≤ e ∧
    |I (fun w => (Fq (X w) ξ - Fq d ξ) ^ 2) - (s' - s) * brF d ξ| ≤ e := by
  obtain ⟨Cd, A, hCd, hA, hnode⟩ := dirStep_node
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 20000 * 2 ^ 63 * (Cd + 16) ^ 30 := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = 2 ^ 30 * (Cd + 16) ^ 15 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hD'0 : 0 ≤ D' := by rw [hD']; positivity
  obtain ⟨Ag, hAg⟩ : ∃ Ag : ℝ, Ag = 6 * (4 + (A + 2) * 30) + 3 * (20 + aρ) := ⟨_, rfl⟩
  refine ⟨Ag, 4004 + Cst + D + D', ?_⟩
  intro u γ 𝔟 hu hγ hγu _ _ l _ hlu _ H0 E Y hH _ hY _ Z s s' ν hs0 hs hs' hδ hroot v₀ hv₀
    ξ d v ρ ν' X I e hst
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hV] at hδ hlu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hCu : Cst ≤ u := by linarith
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu1).trans hγu
  have hV64 : u ^ 64 ≤ V := by
    have h1 : γ * V ≤ V / u := by
      rw [le_div_iff₀ hu0, mul_right_comm]
      exact mul_le_of_le_one_left (hV ▸ sq_nonneg _) hγu
    have h2 := (le_div_iff₀ hu0).1 (hlu.trans h1)
    rwa [← pow_succ] at h2
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hV64
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  have hVC : (4002 : ℝ) ≤ V := by linarith
  have hVD : D ≤ V := by linarith
  have hVD' : D' ≤ V := by linarith
  have hC0 : 0 < Cst := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hYi : Y⁻¹ ≤ Cst := by
    rw [inv_le_comm₀ hY0 hC0, ← one_div]
    exact hY
  have hYiu : Y⁻¹ ≤ u := hYi.trans hCu
  have hYi0 : 0 ≤ Y⁻¹ := (inv_pos.2 hY0).le
  have hγ' : 0 < 1 / u := by positivity
  -- the shift of the time to the variance `1 / u`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.log (1 / (u * γ)) := ⟨_, rfl⟩
  have hshift : ∀ t, remVar γ t = remVar (1 / u) (t + σ) := fun t => by
    rw [hσ]
    exact (remVar_shift hu0 hγ hγu t).2
  have hd : d = Anderson2D.Stage.baseData H0 E (1 / u) Y (Z, s + σ) ν := by
    rw [hσ]
    exact baseData_shift hu0 hγ H0 E Y Z s ν
  have hν' : ∀ w, ν' w = baseStep H0 E (1 / u) ρ (Z + Real.sqrt v • w, s' + σ) ν := fun w => by
    rw [hσ]
    exact (baseStep_shift hu0 hγ H0 E Y ρ (fun _ => 0) ν (Z + Real.sqrt v • w) s').1
  have hX : ∀ w, X w =
      Anderson2D.Stage.baseData H0 E (1 / u) Y (Z + Real.sqrt v • w, s' + σ) ((ν' w).getD 0) :=
    fun w => by
      rw [hσ]
      exact baseData_shift hu0 hγ H0 E Y (Z + Real.sqrt v • w) s' ((ν' w).getD 0)
  have hv : v = remVar (1 / u) (s + σ) - remVar (1 / u) (s' + σ) := by
    rw [← hshift, ← hshift]
  have hds : s' + σ - (s + σ) = s' - s := by ring
  have hb0 : 0 < remVar (1 / u) (s + σ) := mul_pos hγ' (Real.exp_pos _)
  have hroot' : IsPositiveRoot (respHam' H0 Z) E (remVar (1 / u) (s + σ)) ν := by
    rw [← hshift]
    exact hroot
  have hbγ : remVar (1 / u) (s + σ) ≤ γ := by
    rw [← hshift]
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (by linarith))
  have hb1 : remVar (1 / u) (s + σ) ≤ 1 := hbγ.trans hγ1
  have hbi : (remVar (1 / u) (s + σ))⁻¹ ≤ u ^ 60 / γ := by
    have h1 : (remVar (1 / u) (s + σ))⁻¹ = Real.exp s / γ := by
      rw [← hshift, remVar, mul_inv, Real.exp_neg, inv_inv, div_eq_inv_mul]
    have h2 : Real.exp s ≤ u ^ 60 := by
      calc Real.exp s ≤ Real.exp ((60 : ℕ) * Real.log u) := Real.exp_le_exp.2 (by
            push_cast
            linarith)
        _ = u ^ 60 := by rw [Real.exp_natCast_mul, Real.exp_log hu0]
    rw [h1]
    exact div_le_div_of_nonneg_right h2 hγ.le
  have hb61 : u ^ 61 ≤ u ^ 60 / γ := by
    rw [le_div_iff₀ hγ, pow_succ, mul_assoc, mul_comm u γ]
    exact mul_le_of_le_one_right (by positivity) hγu
  have h2V : 2 * (u ^ 60 / γ) ≤ V := by
    have h1 : u ^ 3 * (u ^ 60 / γ) ≤ V := by
      rw [mul_div_assoc', div_le_iff₀ hγ, ← pow_add, mul_comm V]
      exact hlu
    have h2 : (2 : ℝ) ≤ u ^ 3 := by
      have := le_self_pow₀ hu1 (by norm_num : 3 ≠ 0)
      linarith
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
  obtain ⟨hsr, hy, hQ, -⟩ := hst
  have hydν : ∀ x, d.y x = (ν x).im / Y := fun x => by
    rw [hd]
    exact Complex.div_ofReal_im _ _
  have hcap : ∀ x, ‖ν x‖ + 1 / (ν x).im ≤ V := fun x => by
    have h1 := dirStep_ward hH hb0 hroot' x
    have h2 : ‖ν x‖ ^ 2 ≤ (remVar (1 / u) (s + σ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hb0]
      linarith
    have h3 : (1 : ℝ) ≤ u ^ 60 / γ := (one_le_pow₀ hu1).trans hb61
    have h4 : ‖ν x‖ ≤ u ^ 60 / γ := by
      refine le_of_sq_le_sq ((h2.trans hbi).trans ?_) (by linarith)
      exact le_self_pow₀ h3 two_ne_zero
    have h5 : Y / 2 ≤ (ν x).im := by
      have h6 := (hy x).1
      rw [hydν, le_div_iff₀ hY0] at h6
      linarith
    have h7 : 1 / (ν x).im ≤ 2 * u := by
      refine (one_div_le_one_div_of_le (by positivity) h5).trans ?_
      rw [one_div_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hYiu zero_le_two
    have h8 : 2 * u ≤ u ^ 60 / γ := by
      have h9 : u * u ≤ u ^ 61 := by
        rw [← pow_two]
        exact pow_le_pow_right₀ hu1 (by norm_num)
      have h10 : 2 * u ≤ u * u := mul_le_mul_of_nonneg_right (by linarith) hu0.le
      linarith
    linarith
  have hinv : InvBound d 2 := by
    refine (invBound_iff_opNormLe d 2 ?_ fun x => by linarith [(hy x).1]).2 (dirStep_neumann hQ)
    exact div_pos hsr.2.1 hsr.1
  rw [hd] at hinv
  -- the direction
  have hv2 : ∀ x, v₀ x ^ 2 ≤ u := fun x =>
    (Finset.single_le_sum (f := fun z => v₀ z ^ 2) (fun z _ => sq_nonneg _)
      (Finset.mem_univ x)).trans hv₀
  have hvV : ∀ x, |v₀ x| ≤ V := fun x => by
    refine le_trans ?_ huV
    refine abs_le_of_sq_le_sq ((hv2 x).trans ?_) (by linarith)
    exact le_self_pow₀ hu1 two_ne_zero
  have hu4 : u ^ 4 ≤ V := (pow_le_pow_right₀ hu1 (by norm_num)).trans hV64
  have hvv : ∀ x z, |v₀ x * v₀ z * Y⁻¹| ≤ V := fun x z => by
    have h1 : |v₀ x * v₀ z| ≤ u := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (v₀ x + v₀ z), hv2 x, hv2 z]
      · nlinarith [sq_nonneg (v₀ x - v₀ z), hv2 x, hv2 z]
    rw [abs_mul, abs_of_nonneg hYi0]
    refine (mul_le_mul h1 hYiu hYi0 hu0.le).trans (le_trans ?_ hu4)
    rw [← sq]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have hmV : |1 / (1 / u * Y ^ 3)| ≤ V := by
    have h1 : 1 / (1 / u * Y ^ 3) = u * Y⁻¹ ^ 3 := by
      rw [inv_pow]
      field_simp
    rw [h1, abs_of_nonneg (mul_nonneg hu0.le (pow_nonneg hYi0 3))]
    refine le_trans ?_ hu4
    rw [show u ^ 4 = u * u ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hYi0 hYiu 3) hu0.le
  -- powers of `V`
  have hVi : V ^ (-1 : ℝ) ≤ 1 / 4002 := by
    rw [Real.rpow_neg_one, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hVC
  have hV19 : V ^ (-19 : ℝ) = V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := by
    rw [← Real.rpow_add hV0]
    norm_num
  have hV18 : 0 < V ^ (-18 : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hρV : ρ = V ^ (-aρ) := by rw [hV]
  have hρ0 : 0 < V ^ (-aρ) := Real.rpow_pos_of_pos hV0 _
  have hρ : V ^ (-aρ) ≤ 1 / (1000 * 2) * V ^ (-18 : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith : -aρ ≤ -19)).trans ?_
    rw [hV19]
    exact mul_le_mul_of_nonneg_right (hVi.trans (by norm_num)) hV18.le
  have hAg0 : 0 ≤ Ag := by linarith only [hAg, hA, haρ]
  have hAg5 : 19 + aρ ≤ Ag * (5 / 12) := by linarith only [hAg, hA, haρ]
  have hδ0 : 0 < s' - s := sub_pos.2 hs
  have hδV : s' - s ≤ V ^ (-(19 + aρ)) :=
    hδ.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hδ1 : s' - s ≤ 1 := hδV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hsσ : s + σ < s' + σ := by linarith
  obtain ⟨hv0, hvδ⟩ := dirStep_vle hγ' hb1 hsσ
  rw [← hv] at hv0 hvδ
  rw [hds] at hvδ
  have hrad : Real.sqrt v * v ^ (-(1 / 12) : ℝ) = v ^ (5 / 12 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv0]
    norm_num
  have hball : Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s) <
      1 / (1000 * 2) * V ^ (-18 : ℝ) * V ^ (-aρ) := by
    have h1 : Real.sqrt v * v ^ (-(1 / 12) : ℝ) ≤ V ^ (-(19 + aρ)) := by
      rw [hrad]
      calc _ ≤ (s' - s) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hv0.le hvδ (by norm_num)
        _ ≤ (V ^ (-Ag)) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
        _ = V ^ (-(Ag * (5 / 12))) := by
            rw [← Real.rpow_mul hV0.le]
            congr 1
            ring
        _ ≤ V ^ (-(19 + aρ)) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : V ^ (-(19 + aρ)) = V ^ (-1 : ℝ) * (V ^ (-18 : ℝ) * V ^ (-aρ)) := by
      rw [← Real.rpow_add hV0, ← Real.rpow_add hV0]
      congr 1
      ring
    have h3 : 0 < V ^ (-18 : ℝ) * V ^ (-aρ) := by positivity
    have h4 : 2 * V ^ (-1 : ℝ) < 1 / (1000 * 2) := by
      refine (mul_le_mul_of_nonneg_left hVi zero_le_two).trans_lt ?_
      norm_num
    have h5 := mul_lt_mul_of_pos_right h4 h3
    rw [h2] at h1 hδV
    linarith
  obtain ⟨n1, n2, n3, n4, n5⟩ := hnode l H0 E (1 / u) Y V (V ^ (-aρ)) Z (s + σ) (s' + σ) ν v₀ hH
    hγ' hY0 hV.ge (hbi.trans (le_trans (by linarith [hb61, pow_pos hu0 61]) h2V)) hb1 hroot' hinv
    hcap hρ0 hρ hsσ (hds ▸ hδ1) (by rw [← hv, hds]; exact hball) hvV hvv hmV
  simp only [← hρV, ← hv, hds] at n1 n2 n3 n4 n5
  simp only [← hν', ← hX, ← hd] at n1 n2 n3 n4 n5
  -- the errors
  have herr : 20000 * V ^ 2 * (2 ^ 63 * ((Cd + 16) * V ^ (A + 2)) ^ 30) *
      ((s' - s) * (s' - s) ^ (1 / 6 : ℝ)) ≤ (s' - s) * V ^ (-(1 : ℝ)) := by
    have h1 : (s' - s) ^ (1 / 6 : ℝ) ≤ V ^ (-(4 + (A + 2) * 30)) := by
      calc _ ≤ (V ^ (-Ag)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
        _ = V ^ (-Ag * (1 / 6)) := (Real.rpow_mul hV0.le _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by rw [hAg]; linarith)
    have h2 : (V ^ (A + 2)) ^ 30 = V ^ ((A + 2) * 30) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
      norm_num
    have h3 : V ^ 2 * V ^ ((A + 2) * 30) * V ^ (-(4 + (A + 2) * 30)) = V ^ (-1 : ℝ) * V⁻¹ := by
      rw [← Real.rpow_natCast V 2, ← Real.rpow_neg_one V, ← Real.rpow_add hV0,
        ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    have h4 : D * V⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hV0]
      exact hVD
    have h5 : 0 < V ^ (-1 : ℝ) := Real.rpow_pos_of_pos hV0 _
    calc _ = (s' - s) * (D * (V ^ 2 * V ^ ((A + 2) * 30)) * (s' - s) ^ (1 / 6 : ℝ)) := by
          rw [mul_pow, h2, hD]
          ring
      _ ≤ (s' - s) * (D * (V ^ 2 * V ^ ((A + 2) * 30)) * V ^ (-(4 + (A + 2) * 30))) := by
          gcongr
      _ = (s' - s) * ((D * V⁻¹) * V ^ (-1 : ℝ)) := by
          rw [mul_assoc D, h3]
          ring
      _ ≤ (s' - s) * (1 * V ^ (-1 : ℝ)) := by gcongr
      _ = _ := by rw [one_mul]
  have hincV : 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 *
      (Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s)) ≤ V ^ (-(1 : ℝ)) := by
    have h1 : (s' - s) ^ (5 / 12 : ℝ) ≤ V ^ (-(2 + (A + 2) * 15)) := by
      calc _ ≤ (V ^ (-Ag)) ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hδ0.le hδ (by norm_num)
        _ = V ^ (-Ag * (5 / 12)) := (Real.rpow_mul hV0.le _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by rw [hAg]; linarith)
    have h2 : Real.sqrt v * v ^ (-(1 / 12) : ℝ) + (s' - s) ≤ 2 * (s' - s) ^ (5 / 12 : ℝ) := by
      have h3 : s' - s ≤ (s' - s) ^ (5 / 12 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one (s' - s)]
        exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
      rw [hrad, two_mul]
      exact add_le_add (Real.rpow_le_rpow hv0.le hvδ (by norm_num)) h3
    have h4 : (V ^ (A + 2)) ^ 15 = V ^ ((A + 2) * 15) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
      norm_num
    have h5 : V ^ ((A + 2) * 15) * V ^ (-(2 + (A + 2) * 15)) = V⁻¹ * V ^ (-1 : ℝ) := by
      rw [← Real.rpow_neg_one V, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      congr 1
      ring
    have h6 : D' * V⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hV0]
      exact hVD'
    have h7 : 0 < V ^ (-1 : ℝ) := Real.rpow_pos_of_pos hV0 _
    have h8 : 0 ≤ 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 := by positivity
    calc _ ≤ 2 ^ 29 * ((Cd + 16) * V ^ (A + 2)) ^ 15 * (2 * V ^ (-(2 + (A + 2) * 15))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 zero_le_two)) h8
      _ = D' * (V ^ ((A + 2) * 15) * V ^ (-(2 + (A + 2) * 15))) := by
          rw [mul_pow, h4, hD']
          ring
      _ = (D' * V⁻¹) * V ^ (-1 : ℝ) := by
          rw [h5, mul_assoc]
      _ ≤ 1 * V ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right h6 h7.le
      _ = _ := one_mul _
  have hIe : e = (s' - s) * V ^ (-(1 : ℝ)) := by rw [hV]
  rw [← hV, hIe]
  refine ⟨fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := n1 w hw
    exact ⟨m1, m2.trans hincV, m3.trans hincV⟩
  · exact n2.trans herr
  · exact n3.trans herr
  · exact n4.trans herr
  · exact n5.trans herr

/-- The two damped recursions of §20.2 [sub:closure-4] along the nodes of a stage: while `A ≤ 3/2`
and `F ≤ B` the increments are martingale increments plus means, and the bounds at one node exclude
contact at the next. -/
theorem dirStep_recursion {r : ℕ} {A F MA MF mA mF δ t : ℕ → ℝ} {p x f B C₂ κ T : ℝ}
    (hM0 : MA 0 = 0 ∧ MF 0 = 0) (hM : ∀ i ≤ r, |MA i| ≤ x ∧ |MF i| ≤ x) (hA0 : A 0 = p)
    (hp : p ≤ 1) (hF0 : F 0 ≤ f) (hFn : ∀ i ≤ r, 0 ≤ F i) (ht0 : t 0 = 0)
    (ht : ∀ i, t (i + 1) = t i + δ i) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1) (htT : ∀ i ≤ r, t i ≤ T)
    (hκ0 : 0 ≤ κ) (hκ : T * κ ≤ x) (hx : x ≤ 1 / 4) (hC₂ : 0 ≤ C₂) (hfB : f ≤ B / 2)
    (hB : 4 * C₂ + 10 ≤ B)
    (hstep : ∀ i < r, A i ≤ 3 / 2 → F i ≤ B →
      (A (i + 1) = A i + (MA (i + 1) - MA i) + mA i ∧ |mA i| ≤ δ i * κ) ∧
      F (i + 1) = F i + (MF (i + 1) - MF i) + mF i ∧ mF i ≤ δ i * (-(F i / 2) + C₂ + 1)) :
    ∀ i ≤ r, |A i - p| ≤ 2 * x ∧ F i ≤ Real.exp (-(t i / 2)) * f + (2 * C₂ + 5) := by
  have hf : 0 ≤ f := (hFn 0 (Nat.zero_le _)).trans hF0
  have hx0 : 0 ≤ x := (abs_nonneg _).trans (hM 0 (Nat.zero_le _)).1
  have hti : ∀ i, 0 ≤ t i := by
    intro i
    induction i with
    | zero => exact ht0.ge
    | succ i ih => rw [ht]; linarith [(hδ i).1]
  have key : ∀ i ≤ r, |A i - p - MA i| ≤ t i * κ ∧
      F i - MF i ≤ Real.exp (-(t i / 2)) * f + (2 * C₂ + 4) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hA0, hM0.1, hM0.2, ht0]
      constructor
      · simp
      · simp only [zero_div, neg_zero, Real.exp_zero, one_mul, sub_zero]
        linarith
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hMi := abs_le.1 (hM i (by omega)).1
      have hNi := abs_le.1 (hM i (by omega)).2
      have h1' := abs_le.1 h1
      have h3 : t i * κ ≤ x := (mul_le_mul_of_nonneg_right (htT i (by omega)) hκ0).trans hκ
      have he : Real.exp (-(t i / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hti i])
      have he' : Real.exp (-(t i / 2)) * f ≤ f := mul_le_of_le_one_left hf he
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := hstep i (by omega) (by linarith) (by linarith)
      constructor
      · rw [h4, ht]
        have e : A i + (MA (i + 1) - MA i) + mA i - p - MA (i + 1) = (A i - p - MA i) + mA i := by
          ring
        rw [e, add_mul]
        exact (abs_add_le _ _).trans (add_le_add h1 h5)
      · obtain ⟨hd0, hd1⟩ := hδ i
        have h8 : F (i + 1) - MF (i + 1) ≤
            (1 - δ i / 2) * (F i - MF i) + δ i * (C₂ + 2) := by
          rw [h6]
          have h9 : δ i * (-MF i) ≤ δ i * 1 := mul_le_mul_of_nonneg_left (by linarith) hd0
          linarith
        have h10 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - δ i / 2 by linarith)
        have h11 : (1 - δ i / 2) * (Real.exp (-(t i / 2)) * f) ≤
            Real.exp (-(t (i + 1) / 2)) * f := by
          rw [ht, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hf
          have h12 : Real.exp (-((t i + δ i) / 2)) =
              Real.exp (-(δ i / 2)) * Real.exp (-(t i / 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [h12]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (-(δ i / 2))]
        linarith
  intro i hi
  obtain ⟨h1, h2⟩ := key i hi
  have h3 : t i * κ ≤ x := (mul_le_mul_of_nonneg_right (htT i hi) hκ0).trans hκ
  have h1' := abs_le.1 h1
  have hMi := abs_le.1 (hM i hi).1
  have hNi := abs_le.1 (hM i hi).2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩


end AndersonEdge
