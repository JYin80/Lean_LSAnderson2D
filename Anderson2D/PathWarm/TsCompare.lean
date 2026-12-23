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
public import Anderson2D.PathWarm.TsCompareSteps
public import Anderson2D.Stage.StepTestBound

/-!
# The comparison (19.4) on the first proposal

The bounds (19.4) [ts:flow] of Proposition 15 [ts:clean] at every node of the first proposal, and
the stop of §19.2 not reached, outside a small probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Forms and the reference `U_s` -/

/-- A complex operator bound at a real vector, in the real part of the form. -/
private theorem tcm_re_form {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (f : Site l → ℝ) :
    |f ⬝ᵥ (M.map Complex.re *ᵥ f)| ≤ t * (f ⬝ᵥ f) :=
  (stb_re_form M f).trans (mul_le_mul_of_nonneg_right ((tsEvent_opNorm_le_iff M ht).2 h)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-- The form of a real multiple. -/
private theorem tcm_form_smul (t : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((t • A) *ᵥ f) = t * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `U_s = U_0 + c₀⁻¹(e^s − 1)Π₀` of (13.1) [cl:reference], in the form. -/
private theorem tcm_refU_form (L₀ : Matrix (Site l) (Site l) ℝ) (c₀ s : ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ (refU L₀ c₀ s *ᵥ f) =
      f ⬝ᵥ (refU L₀ c₀ 0 *ᵥ f) + c₀⁻¹ * (Real.exp s - 1) * (f ⬝ᵥ (offConst *ᵥ f)) := by
  simp only [refU, add_mulVec, dotProduct_add, tcm_form_smul, Real.exp_zero, sub_self, mul_zero,
    zero_mul, add_zero]

/-- A symmetric matrix that kills constants has the same form at `f` and at `Π₀f`. -/
private theorem tcm_reduce {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hAP : A * constProj = 0) (f : Site l → ℝ) :
    f ⬝ᵥ (A *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (A *ᵥ (offConst *ᵥ f)) := by
  have hPA := stb_PX hA hAP
  have e : offConstᵀ * A * offConst = A := by
    rw [stb_proj.2.2.2.2.2, offConst, Matrix.sub_mul, Matrix.one_mul, hPA, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, hAP, sub_zero]
  rw [← stb_dot_conj, e]

/-- The form order between symmetric matrices that kill constants is decided on the range of
`Π₀`. -/
private theorem tcm_loewner_off {A B : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hAP : A * constProj = 0) (hBP : B * constProj = 0)
    (h : ∀ f : Site l → ℝ, offConst *ᵥ f = f → f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f)) :
    LoewnerLe A B := fun f => by
  rw [tcm_reduce hA hAP, tcm_reduce hB hBP]
  exact h _ (by rw [mulVec_mulVec, stb_proj.2.2.2.2.1])

/-- A real multiple of a symmetric matrix that kills constants has the same two properties. -/
private theorem tcm_smul_facts {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (hAP : A * constProj = 0) (t : ℝ) : (t • A)ᵀ = t • A ∧ (t • A) * constProj = 0 :=
  ⟨by rw [transpose_smul, hA], by rw [Matrix.smul_mul, hAP, smul_zero]⟩

/-- `c₀ = γ²Y³` for the reference state of (13.1) [cl:reference]. -/
private theorem tcm_c0 (E γ : ℝ) (m : ℂ) (hγ : 0 < γ) (hY : 0 < m.im) :
    (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
      (clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m = γ ^ 2 * m.im ^ 3 := by
  simp only [clData, remVar, neg_zero, Real.exp_zero, mul_one]
  field_simp

/-- `Π₀ ≼ U_s` on the range of `Π₀` for `s ≥ 0` once `4c₀ ≤ 1`: comparing `U_{s+1}` with `U_s`
gives `U_s ≽ (4c₀)⁻¹e^sΠ₀`. -/
private theorem tcm_refU_low {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) (hY : 0 < m.im)
    (hc4 : 4 * ((1 / 𝔪) ^ 2 * m.im ^ 3) ≤ 1) {s : ℝ} (hs : 0 ≤ s) {f : Site l → ℝ}
    (hf : offConst *ᵥ f = f) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    f ⬝ᵥ f ≤ f ⬝ᵥ (refU d0.Lap (d0.β / d0.m) s *ᵥ f) := by
  intro d0
  have h := (refU_comparable 𝔪 h𝔪 l E m cg Cg hcg hm hgap hs (by linarith : s ≤ s + 1) le_rfl).2 f
  have hc0 : d0.β / d0.m = (1 / 𝔪) ^ 2 * m.im ^ 3 := tcm_c0 E (1 / 𝔪) m (by positivity) hY
  have hcp : 0 < (1 / 𝔪) ^ 2 * m.im ^ 3 := by positivity
  rw [← hc0] at hc4 hcp
  set c₀ := d0.β / d0.m
  change f ⬝ᵥ (refU d0.Lap c₀ (s + 1) *ᵥ f) ≤ _ at h
  rw [tcm_form_smul] at h
  have h1 := tcm_refU_form d0.Lap c₀ (s + 1) f
  have h2 := tcm_refU_form d0.Lap c₀ s f
  rw [hf] at h1 h2
  have hF : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have he : 0 < Real.exp 1 - 1 := by have := Real.add_one_le_exp 1; linarith
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  set u := f ⬝ᵥ (refU d0.Lap c₀ s *ᵥ f)
  have h3 : (Real.exp 1 - 1) * (c₀⁻¹ * Real.exp s * (f ⬝ᵥ f)) ≤ (Real.exp 1 - 1) * (4 * u) := by
    have e : (Real.exp 1 - 1) * (c₀⁻¹ * Real.exp s * (f ⬝ᵥ f)) =
        f ⬝ᵥ (refU d0.Lap c₀ (s + 1) *ᵥ f) - u := by
      rw [h1, h2, Real.exp_add]
      ring
    rw [e]
    have : (1 + 4 * (Real.exp 1 - 1)) * f ⬝ᵥ (refU d0.Lap c₀ s *ᵥ f) =
      u + (Real.exp 1 - 1) * (4 * u) := by ring
    linarith
  have h4 := le_of_mul_le_mul_left h3 he
  have h5 : 4 ≤ c₀⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hcp]
    linarith
  have h6 : 4 * (f ⬝ᵥ f) ≤ c₀⁻¹ * Real.exp s * (f ⬝ᵥ f) := by
    refine mul_le_mul_of_nonneg_right ?_ hF
    nlinarith
  linarith

/-- A nonzero vector in the range of `Π₀` when `l² ≥ 2`. -/
private theorem tcm_off_vec (hV : 2 ≤ (l : ℝ) ^ 2) :
    ∃ f : Site l → ℝ, offConst *ᵥ f = f ∧ 0 < f ⬝ᵥ f := by
  rw [← tsEvent_card] at hV
  obtain ⟨a⟩ : Nonempty (Site l) := inferInstance
  refine ⟨offConst *ᵥ Pi.single a 1, by rw [mulVec_mulVec, stb_proj.2.2.2.2.1], ?_⟩
  have hfa : (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a = 1 - (Fintype.card (Site l) : ℝ)⁻¹ := by
    simp [offConst, constProj, mulVec_single]
  have hne : (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a ≠ 0 := by
    rw [hfa]
    have : (Fintype.card (Site l) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  calc 0 < (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a *
        (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) a := mul_self_pos.2 hne
    _ ≤ _ := Finset.single_le_sum (f := fun i => (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) i *
        (offConst *ᵥ (Pi.single a 1 : Site l → ℝ)) i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ a)

/-- Inversion of the comparison of `𝒦 = 𝓛⁻¹` with `U_s` ((13.1) [cl:reference]): if
`|f·𝒦f − f·Uf| ≤ η f·Uf` on the range of `Π₀` with `η ≤ 1/4` and `U ≽ Π₀` there, then
`(1 − 2η)U⁻¹ ≼ 𝓛 ≼ (1 + 2η)U⁻¹`. -/
private theorem tcm_invert (hV : 2 ≤ (l : ℝ) ^ 2) {U Lp : Matrix (Site l) (Site l) ℝ}
    (hUT : Uᵀ = U) (hU0 : LoewnerLe 0 U) (hUP : U * constProj = 0)
    (hUdet : IsUnit (U + constProj).det) (hLT : Lpᵀ = Lp) (hLP : Lp * constProj = 0)
    (hUf : ∀ f : Site l → ℝ, offConst *ᵥ f = f → f ⬝ᵥ f ≤ f ⬝ᵥ (U *ᵥ f))
    (hRL0 : LoewnerLe 0 (offConstInv U)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hcmp : ∀ f : Site l → ℝ, offConst *ᵥ f = f →
      |f ⬝ᵥ (offConstInv Lp *ᵥ f) - f ⬝ᵥ (U *ᵥ f)| ≤ η * (f ⬝ᵥ (U *ᵥ f))) :
    LoewnerLe ((1 - 2 * η) • offConstInv U) Lp ∧ LoewnerLe Lp ((1 + 2 * η) • offConstInv U) := by
  have hPf : ∀ f : Site l → ℝ, offConst *ᵥ f = f → constProj *ᵥ f = 0 := fun f hf => by
    have : constProj = (1 : Matrix (Site l) (Site l) ℝ) - offConst := by rw [offConst]; abel
    rw [this, sub_mulVec, one_mulVec, hf, sub_self]
  have hdet : IsUnit (Lp + constProj).det := by
    by_contra hd
    have hK : offConstInv Lp = -constProj := by
      rw [offConstInv, nonsing_inv_apply_not_isUnit _ hd, zero_sub]
    obtain ⟨f, hf, hff⟩ := tcm_off_vec hV
    have h := hcmp f hf
    rw [hK, neg_mulVec, hPf f hf, neg_zero, dotProduct_zero, zero_sub, abs_neg] at h
    have hu0 : 0 < f ⬝ᵥ (U *ᵥ f) := hff.trans_le (hUf f hf)
    rw [abs_of_pos hu0] at h
    have := mul_le_mul_of_nonneg_right hη hu0.le
    linarith
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hdet
  obtain ⟨-, -, hKK, hKdet⟩ := stb_offInv hLT hLP hdet one_ne_zero
  set K := offConstInv Lp with hKdef
  obtain ⟨hAT, hAP⟩ := tcm_smul_facts hUT hUP (1 - η)
  obtain ⟨hBT, hBP⟩ := tcm_smul_facts hUT hUP (1 + η)
  have hlow : LoewnerLe ((1 - η) • U) K := tcm_loewner_off hAT hKT hAP hKP fun f hf => by
    rw [tcm_form_smul]
    linarith [(abs_le.1 (hcmp f hf)).1]
  have hup : LoewnerLe K ((1 + η) • U) := tcm_loewner_off hKT hBT hKP hBP fun f hf => by
    rw [tcm_form_smul]
    linarith [(abs_le.1 (hcmp f hf)).2]
  have hA0 : LoewnerLe 0 ((1 - η) • U) := fun f => by
    rw [tcm_form_smul, zero_mulVec, dotProduct_zero]
    have h := hU0 f
    rw [zero_mulVec, dotProduct_zero] at h
    exact mul_nonneg (by linarith) h
  obtain ⟨hsm1, hsm1d, -⟩ := stb_offInv hUT hUP hUdet (t := 1 - η) (by linarith)
  obtain ⟨hsm2, -⟩ := stb_offInv hUT hUP hUdet (t := 1 + η) (by linarith)
  have a1 := loewner_offConstInv_anti hAT hKT hA0 hAP hKP hsm1d hlow
  have a2 := loewner_offConstInv_anti hKT hBT (fun f => (hA0 f).trans (hlow f)) hKP hBP hKdet hup
  rw [hKK, hsm1] at a1
  rw [hKK, hsm2] at a2
  refine ⟨fun f => (stb_smul_mono hRL0 ?_ f).trans (a2 f),
    fun f => (a1 f).trans (stb_smul_mono hRL0 ?_ f)⟩
  · rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    linarith [mul_nonneg hη0 hη0]
  · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith [mul_nonneg hη0 (by linarith : (0 : ℝ) ≤ 1 - 2 * η)]

/-- For `U ≽ Π₀` on the range of `Π₀` and `W² = U⁻¹`, `W` symmetric, the entries of `W` are at
most `1`. -/
private theorem tcm_W_entry {U W : Matrix (Site l) (Site l) ℝ}
    (hUT : Uᵀ = U) (hUP : U * constProj = 0)
    (hUf : ∀ f : Site l → ℝ, offConst *ᵥ f = f → f ⬝ᵥ f ≤ f ⬝ᵥ (U *ᵥ f)) (hWT : Wᵀ = W)
    (hWW : W * W = offConstInv U) (a b : Site l) : |W a b| ≤ 1 := by
  obtain ⟨hPP, hPT, hOP, hPO, hOO, hOT⟩ := stb_proj (l := l)
  have hoff : offConstInv (offConst : Matrix (Site l) (Site l) ℝ) = offConst := by
    have := stb_offInv_off (l := l) one_ne_zero
    simpa using this
  have hod : IsUnit ((offConst : Matrix (Site l) (Site l) ℝ) + constProj).det := by
    rw [offConst, sub_add_cancel, det_one]
    exact isUnit_one
  have hle : LoewnerLe offConst U := tcm_loewner_off hOT hUT hOP hUP fun f hf => by
    rw [hf]
    exact hUf f hf
  have h0 : LoewnerLe 0 (offConst : Matrix (Site l) (Site l) ℝ) := fun f => by
    rw [zero_mulVec, dotProduct_zero]
    exact (stb_off_form f).1
  have h1 := loewner_offConstInv_anti hOT hUT h0 hOP hUP hod hle (Pi.single b 1)
  rw [hoff, ← hWW] at h1
  have h2 := h1.trans (stb_off_form (Pi.single b (1 : ℝ))).2
  have h3 := stb_dot_conj W 1 (Pi.single b 1)
  rw [hWT, Matrix.mul_one, one_mulVec] at h3
  rw [h3] at h2
  have e1 : (Pi.single b (1 : ℝ) : Site l → ℝ) ⬝ᵥ Pi.single b 1 = 1 := by simp
  have e2 : (W *ᵥ (Pi.single b (1 : ℝ) : Site l → ℝ)) a = W a b := by simp [mulVec_single]
  rw [e1] at h2
  have h4 := Finset.single_le_sum (f := fun i => (W *ᵥ (Pi.single b 1 : Site l → ℝ)) i *
    (W *ᵥ (Pi.single b 1 : Site l → ℝ)) i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ a)
  simp only [e2] at h4
  have h5 : W a b * W a b ≤ 1 := h4.trans h2
  rw [abs_le_one_iff_mul_self_le_one]
  exact h5

/-! ### Conjugation of an observable by a fixed real matrix -/

/-- The entries of `WMW`. -/
private theorem tcm_sand_apply (W : Matrix (Site l) (Site l) ℝ) (M : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : (W.map Complex.ofReal * M * W.map Complex.ofReal) a b =
      ∑ d, ((W d b : ℝ) : ℂ) * ∑ c, ((W a c : ℝ) : ℂ) * M c d := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_apply, mul_comm]
  simp only [Matrix.map_apply]

/-- Regularity and derivative caps of `WFW` for a real matrix `W` with entries at most `1`. -/
private theorem tcm_sand_caps {S : Set ((Site l → ℝ) × ℝ)} (hS : IsOpen S)
    {W : Matrix (Site l) (Site l) ℝ} (hW : ∀ a b, |W a b| ≤ 1)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {K : ℝ}
    (hF : ∀ a b, ContDiffOn ℝ 3 (fun q => F q a b) S ∧
      ∀ q ∈ S, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i (fun q' => F q' a b) q‖ ≤ K)
    (a b : Site l) :
    ContDiffOn ℝ 3 (fun q => (W.map Complex.ofReal * F q * W.map Complex.ofReal) a b) S ∧
      ∀ q ∈ S, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
        (fun q' => (W.map Complex.ofReal * F q' * W.map Complex.ofReal) a b) q‖ ≤
          (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * K) := by
  have hn : ∀ a b, ‖((W a b : ℝ) : ℂ)‖ ≤ 1 := fun a b => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hW a b
  have h1 := fun d => typicalImproveSteps_sumCaps hS (fun c => ((W a c : ℝ) : ℂ))
    (fun c q => F q c d) (fun c => (hF c d).1) (fun c => hn a c) (fun c => (hF c d).2)
  have h2 := typicalImproveSteps_sumCaps hS (fun d => ((W d b : ℝ) : ℂ))
    (fun d q => ∑ c, ((W a c : ℝ) : ℂ) * F q c d) (fun d => (h1 d).1) (fun d => hn d b)
    (fun d => (h1 d).2)
  simp only [tcm_sand_apply]
  exact h2

/-- The first-order coefficient of `WFW` at a point of differentiability of `F`. -/
private theorem tcm_sand_lin (W : Matrix (Site l) (Site l) ℝ)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ∀ a b, DifferentiableAt ℝ (fun Z => F (Z, p.2) a b) p.1) (y : Site l) :
    comparisonStep_lin (fun q => W.map Complex.ofReal * F q * W.map Complex.ofReal) p y =
      W.map Complex.ofReal * comparisonStep_lin F p y * W.map Complex.ofReal := by
  ext a b
  rw [tcm_sand_apply]
  simp only [comparisonStep_lin, of_apply, tcm_sand_apply]
  have h1 : ∀ d, HasFDerivAt (fun Z => ∑ c, ((W a c : ℝ) : ℂ) * F (Z, p.2) c d)
      (∑ c, ((W a c : ℝ) : ℂ) • fderiv ℝ (fun Z => F (Z, p.2) c d) p.1) p.1 := fun d =>
    HasFDerivAt.fun_sum fun c _ => (hF c d).hasFDerivAt.const_mul _
  have h2 : HasFDerivAt (fun Z => ∑ d, ((W d b : ℝ) : ℂ) * ∑ c, ((W a c : ℝ) : ℂ) * F (Z, p.2) c d)
      (∑ d, ((W d b : ℝ) : ℂ) • ∑ c, ((W a c : ℝ) : ℂ) • fderiv ℝ (fun Z => F (Z, p.2) c d) p.1)
      p.1 := HasFDerivAt.fun_sum fun d _ => (h1 d).const_mul _
  rw [h2.fderiv]
  simp

/-- The generator of a finite linear combination. -/
private theorem tcm_gen_sum (γ : ℝ) (k : Site l → ℂ) {f : Site l → (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hf : ∀ c, ContDiffAt ℝ 2 (f c) p) :
    ContDiffAt ℝ 2 (fun q => ∑ c, k c * f c q) p ∧
      gen γ (fun q => ∑ c, k c * f c q) p = ∑ c, k c * gen γ (f c) p := by
  have hs : ∀ c, HasDerivAt (fun s => f c (p.1, s)) (deriv (fun s => f c (p.1, s)) p.2) p.2 :=
    fun c => (((hf c).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)).hasDerivAt
  have hZ : ∀ c, ContDiffAt ℝ 2 (fun Z => f c (Z, p.2)) p.1 := fun c =>
    (hf c).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨ContDiffAt.sum fun c _ => contDiffAt_const.mul (hf c), ?_⟩
  have e1 : deriv (fun s => ∑ c, k c * f c (p.1, s)) p.2 =
      ∑ c, k c * deriv (fun s => f c (p.1, s)) p.2 :=
    (HasDerivAt.fun_sum fun c _ => (hs c).const_mul (k c)).deriv
  have e2 : ∀ v : Fin 2 → Site l → ℝ, iteratedFDeriv ℝ 2 (fun Z => ∑ c, k c * f c (Z, p.2)) p.1 v =
      ∑ c, k c * iteratedFDeriv ℝ 2 (fun Z => f c (Z, p.2)) p.1 v := fun v => by
    have h := iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (f := fun c Z => k c • f c (Z, p.2))
      (u := Finset.univ) (n := 2) (x := p.1) fun c _ => by exact_mod_cast (hZ c).const_smul (k c)
    simp only [smul_eq_mul] at h
    rw [h, sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h' := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := k c) (i := 2)
      (f := fun Z => f c (Z, p.2)) (x := p.1) (by exact_mod_cast hZ c)
    simp only [smul_eq_mul] at h'
    rw [h', smul_apply, smul_eq_mul]
  simp only [gen, e1, e2]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- The generator of `WFW`. -/
private theorem tcm_sand_gen (W : Matrix (Site l) (Site l) ℝ) (γ : ℝ)
    {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ∀ a b, ContDiffAt ℝ 2 (fun q => F q a b) p) :
    genM γ (fun q => W.map Complex.ofReal * F q * W.map Complex.ofReal) p =
      W.map Complex.ofReal * genM γ F p * W.map Complex.ofReal := by
  ext a b
  rw [tcm_sand_apply]
  simp only [genM, of_apply, tcm_sand_apply]
  have h1 := fun d => tcm_gen_sum γ (fun c => ((W a c : ℝ) : ℂ)) fun c => hF c d
  rw [(tcm_gen_sum γ (fun d => ((W d b : ℝ) : ℂ)) fun d => (h1 d).1).2]
  exact Finset.sum_congr rfl fun d _ => by rw [(h1 d).2]

/-! ### The normalized bracket as an operator bound -/

/-- A real form bound `0 ≼ M ≼ tΠ₀` with `MΠ = 0` is a complex operator bound. -/
private theorem tcm_op_of_form {M : Matrix (Site l) (Site l) ℝ} (hMT : Mᵀ = M)
    (hM0 : LoewnerLe 0 M) (hMP : M * constProj = 0) {t : ℝ} (ht : 0 ≤ t)
    (h : LoewnerLe M (t • offConst)) : OpNormLe (M.map Complex.ofReal) t := by
  obtain ⟨-, -, hOP, -, hOO, hOT⟩ := stb_proj (l := l)
  have hoff : offConstInv (offConst : Matrix (Site l) (Site l) ℝ) = offConst := by
    have := stb_offInv_off (l := l) one_ne_zero
    simpa using this
  have hod : IsUnit ((offConst : Matrix (Site l) (Site l) ℝ) + constProj).det := by
    rw [offConst, sub_add_cancel, det_one]
    exact isUnit_one
  have hs := loewner_sandwich ht hMT hOT hM0 hMP hOP hod h
  have hMO : M * offConst = M := by rw [offConst, Matrix.mul_sub, Matrix.mul_one, hMP, sub_zero]
  rw [hoff, hMO] at hs
  have hr : ∀ f : Site l → ℝ, (M *ᵥ f) ⬝ᵥ (M *ᵥ f) ≤ t ^ 2 * (f ⬝ᵥ f) := fun f => by
    have h1 := hs f
    have h2 := h f
    have h3 := stb_dot_conj M 1 f
    rw [hMT, Matrix.mul_one, one_mulVec] at h3
    rw [h3, tcm_form_smul] at h1
    rw [tcm_form_smul] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 ht
    have h5 := mul_le_mul_of_nonneg_left (stb_off_form f).2 (sq_nonneg t)
    calc _ ≤ _ := h1
      _ ≤ _ := h4
      _ = t ^ 2 * (f ⬝ᵥ (offConst *ᵥ f)) := by ring
      _ ≤ _ := h5
  intro w
  set a : Site l → ℝ := fun q => (w q).re with ha
  set b : Site l → ℝ := fun q => (w q).im with hb
  have e1 : ∑ p, ‖((M.map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      (M *ᵥ a) ⬝ᵥ (M *ᵥ a) + (M *ᵥ b) ⬝ᵥ (M *ᵥ b) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hre : (((M.map Complex.ofReal) *ᵥ w) p).re = (M *ᵥ a) p := by
      simp [ha, mulVec, dotProduct, Complex.re_sum]
    have him : (((M.map Complex.ofReal) *ᵥ w) p).im = (M *ᵥ b) p := by
      simp [hb, mulVec, dotProduct, Complex.im_sum]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have e2 : ∑ p, ‖w p‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [Complex.sq_norm, Complex.normSq_apply]
  rw [e1, e2, mul_add]
  exact add_le_add (hr a) (hr b)

/-- The two brackets of real symmetric coefficients that kill constants, from the form bound. -/
private theorem tcm_brackets {ι : Type*} [Fintype ι] {B : ι → Matrix (Site l) (Site l) ℝ}
    (hB : ∀ y, (B y)ᵀ = B y) (hBP : ∀ y, B y * constProj = 0) {v t : ℝ} (hv : 0 ≤ v)
    (ht : 0 ≤ t) (h : LoewnerLe (v • ∑ y, B y * B y) (t • offConst)) :
    OpNormLe ((v : ℂ) • ∑ y, ((B y).map Complex.ofReal)ᴴ * (B y).map Complex.ofReal) t ∧
      OpNormLe ((v : ℂ) • ∑ y, (B y).map Complex.ofReal * ((B y).map Complex.ofReal)ᴴ) t := by
  have e : (v • ∑ y, B y * B y).map Complex.ofReal =
      (v : ℂ) • ∑ y, (B y).map Complex.ofReal * (B y).map Complex.ofReal := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply]
  have h1 : OpNormLe ((v • ∑ y, B y * B y).map Complex.ofReal) t := by
    refine tcm_op_of_form ?_ (fun f => ?_) ?_ ht h
    · rw [transpose_smul, transpose_sum]
      simp only [transpose_mul, hB]
    · rw [zero_mulVec, dotProduct_zero, tcm_form_smul, sum_mulVec, dotProduct_sum]
      refine mul_nonneg hv (Finset.sum_nonneg fun y _ => ?_)
      have h3 := stb_dot_conj (B y) 1 f
      rw [hB, Matrix.mul_one, one_mulVec] at h3
      rw [h3]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    · rw [Matrix.smul_mul, Matrix.sum_mul]
      simp only [Matrix.mul_assoc, hBP, Matrix.mul_zero, Finset.sum_const_zero, smul_zero]
  rw [e] at h1
  simp only [stb_ofReal_conjT, hB]
  exact ⟨h1, h1⟩

/-! ### The inverse of the reference form along the run -/

/-- `G` of the data of §13 is symmetric at every state. -/
private theorem tcm_G_symm (E γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) (a b : Site l) :
    (clData E γ Y q ν).G b a = (clData E γ Y q ν).G a b := by
  simp only [clData, Matrix.smul_apply]
  congr 1
  by_cases h : IsUnit (fieldPencil (respHam q.1) E (remVar γ q.2) ν).det
  · exact root_resolvent_symm (gen_herm q.1) (gen_real q.1) h a b
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ h]

/-- `𝓛` of the data of §13 is symmetric at every state. -/
private theorem tcm_lapT (E γ Y : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E γ Y q ν).Lapᵀ = (clData E γ Y q ν).Lap := by
  have hC : ∀ a b, (clData E γ Y q ν).C b a = (clData E γ Y q ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, tcm_G_symm E γ Y q ν a b]
    ring
  rw [RespData.Lap, transpose_sub, diagonal_transpose]
  congr 1
  ext a b
  simp only [transpose_apply, of_apply, RespData.T0, hC]

/-- `offConstInv` preserves symmetry. -/
private theorem tcm_offInvT {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) :
    (offConstInv X)ᵀ = offConstInv X := by
  unfold offConstInv
  rw [transpose_sub, transpose_nonsing_inv, transpose_add, hX, stb_proj.2.1]

/-- The first-order coefficients of `𝒦 = 𝓛⁻¹` along the continuation step from `ν₀` are real and
symmetric. -/
private theorem tcm_K_lin (E γ Y ρ : ℝ) (ν₀ : Site l → ℂ) (p : (Site l → ℝ) × ℝ) (y : Site l) :
    let M := comparisonStep_lin (comparisonNode_fn E γ Y ρ
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) ν₀) p y
    (M.map Complex.re).map Complex.ofReal = M ∧ (M.map Complex.re)ᵀ = M.map Complex.re := by
  intro M
  set K : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ := fun q =>
    offConstInv (clData E γ Y q ((contStep E γ ρ q ν₀).getD 0)).Lap with hK
  have hKT : ∀ q a b, K q b a = K q a b := fun q a b =>
    congrFun (congrFun (tcm_offInvT (tcm_lapT E γ Y q ((contStep E γ ρ q ν₀).getD 0))) a) b
  have hM : ∀ a b, M a b = ((fderiv ℝ (fun Z => K (Z, p.2) a b) p.1 (Pi.single y 1) : ℝ) : ℂ) :=
    fun a b => stb_fderiv_ofReal (fun Z => K (Z, p.2) a b) p.1 (Pi.single y 1)
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.map_apply, hM, Complex.ofReal_re]
  · ext a b
    simp only [Matrix.map_apply, transpose_apply, hM, Complex.ofReal_re]
    rw [show (fun Z => K (Z, p.2) b a) = fun Z => K (Z, p.2) a b from funext fun Z => hKT _ a b]

/-- Measurability of the entries of `WFW` in the potential and the parameter. -/
private theorem tcm_sand_meas (W : Matrix (Site l) (Site l) ℝ)
    {F : (Site l → ℂ) → (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    (hF : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => F q.2 q.1) (s : ℝ)
    (a b : Site l) : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) =>
      (W.map Complex.ofReal * F r.2 (r.1, s) * W.map Complex.ofReal) a b := by
  have h1 : Measurable fun r : (Site l → ℝ) × (Site l → ℂ) => F r.2 (r.1, s) :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have h2 : ∀ e d, Measurable fun r : (Site l → ℝ) × (Site l → ℂ) => F r.2 (r.1, s) e d :=
    fun e d => h1.eval_matrix
  simp only [tcm_sand_apply]
  exact Finset.measurable_fun_sum _ fun d _ => measurable_const.mul
    (Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (h2 e d))

open scoped Matrix.Norms.L2Operator in
/-- Telescoping of a matrix sequence whose increments are drift, increment of a primitive and
remainder. -/
private theorem tcm_telescope {A D N : ℕ → Matrix (Site l) (Site l) ℂ} {R : ℕ → ℝ} {k : ℕ}
    (h : ∀ j < k, OpNormLe (A (j + 1) - A j - D j - (N (j + 1) - N j)) (R j))
    (hR : ∀ j, 0 ≤ R j) (hN0 : N 0 = 0) {a r : ℝ} (ha : 0 ≤ a) (hN : OpNormLe (N k) a)
    (hr : ∑ j ∈ Finset.range k, R j ≤ r) :
    OpNormLe (A k - A 0 - ∑ j ∈ Finset.range k, D j) (a + r) := by
  have hr0 : 0 ≤ r := (Finset.sum_nonneg fun j _ => hR j).trans hr
  rw [lateSmoothSteps_opNormLe_iff (add_nonneg ha hr0)]
  rw [lateSmoothSteps_opNormLe_iff ha] at hN
  have e : A k - A 0 - ∑ j ∈ Finset.range k, D j =
      N k + ∑ j ∈ Finset.range k, (A (j + 1) - A j - D j - (N (j + 1) - N j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_range_sub,
      hN0]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hN ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun j hj => ?_).trans hr)))
  exact (lateSmoothSteps_opNormLe_iff (hR j)).1 (h j (Finset.mem_range.1 hj))

/-- The normalized expansion (13.14) [cl:primitive] of `𝒦 = 𝓛⁻¹` along the stopped run, for one
symmetric `W` with `W² = 𝓛̄_r`: outside a small event, at every node `k` with `s_k ≤ r` whose
earlier nodes satisfy the conditions of §19.2, `W(𝒦_k − 𝒦_0 − ∑_{j<k} Δs_j 𝒢𝒦_j)W` is small. -/
private theorem tcm_K_event (c C CL aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hCL : 7 ≤ CL)
    (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ C₂ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₂ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪 E m c C → TsGapOrig L 𝔪 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ Real.log 𝔪 → ∀ DS : ℝ, 0 ≤ DS →
    g.MeshCond ((L : ℝ) ^ 2) (8 * (A₁ + 2) + 2 * DS + 40) →
    let γ := 1 / 𝔪
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d0 := clData (l := L) E γ m.im (0, 0) (fun _ => m)
    let XK : RespData L → Matrix (Site L) (Site L) ℂ :=
      fun d => (offConstInv d.Lap).map fun r => (r : ℂ)
    ∀ 𝔟 b₀ : ℝ, 0 ≤ b₀ →
    (∀ (ω : GridSpace (Site L) n Ωs) (j : ℕ), TsNode true E 𝔪 𝔟 c ρ m g ω j →
      (tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m ≤ b₀) →
    ∀ (r : ℝ) (W : Matrix (Site L) (Site L) ℝ), Wᵀ = W → W * W = refL d0.Lap (d0.β / d0.m) r →
    W * constProj = 0 → (∀ a b, |W a b| ≤ 1) → ∀ σ lam : ℝ, 0 < σ → 0 ≤ lam →
    C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀ + 𝔪 ^ (-(1 / 2 : ℝ))) * g.time (Fin.last n) ≤ σ ^ 2 →
    ∃ Bad : Set (GridSpace (Site L) n Ωs),
      (gridMeasure P).real Bad ≤ 300 * C₁ ^ 4 * ((L : ℝ) ^ 2) ^ (-(DS + 1)) +
        2 * (L : ℝ) ^ 2 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, gridTime g k ≤ r → (∀ j < k, TsNode true E 𝔪 𝔟 c ρ m g ω j) →
        OpNormLe (W.map Complex.ofReal * (XK (tsDk E 𝔪 ρ m g ω k) - XK (tsDk E 𝔪 ρ m g ω 0) -
          ∑ j ∈ Finset.range k, ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) •
            genM γ (comparisonNode_fn E γ m.im ρ XK ((rootPath E γ ρ m g ω j).getD 0))
              (gridX g γ j ω, gridTime g j)) * W.map Complex.ofReal)
          (lam + 2 * ((L : ℝ) ^ 2) ^ (-3 : ℝ)) := by
  obtain ⟨𝔪b, -, hbranch⟩ := tsNode_branch c C CL aρ hc hC hCL haρ
  obtain ⟨C₁, A₁, 𝔪c, hC₁, hA₁, hcaps⟩ := tsNode_caps c C CL aρ hc hC hCL haρ
  obtain ⟨_, _, C₂, 𝔪p, -, -, hC₂, hproc⟩ := tsStep_procCaps c C CL aρ hc hC hCL haρ
  refine ⟨C₁, A₁, C₂, max (6 * C₁) (max 𝔪b (max 𝔪c 𝔪p)), hC₁, hA₁, hC₂, ?_⟩
  intro 𝔪 h𝔪 L _ hev hl hlC E m hfr hO n Ωs _ P _ g hT DS hDS hmesh γ ρ d0 XK 𝔟 b₀ hb₀ hε r W hWT
    hWW hWP hW1 σ lam hσ hlam hσ2
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪6, h𝔪b, h𝔪c, h𝔪p⟩ := h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := by simp only [γ]; rw [div_le_one h𝔪0]; exact h𝔪1
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have hVm : 𝔪 ≤ V := by
    have h1 : 𝔪 ≤ 𝔪 ^ 7 := le_self_pow₀ h𝔪1 (by norm_num)
    have h2 : 𝔪 ≤ (L : ℝ) := h1.trans hl
    exact h2.trans (le_self_pow₀ (h𝔪1.trans h2) (by norm_num))
  have hV1 : 1 ≤ V := h𝔪1.trans hVm
  have hV0 : 0 < V := by linarith
  obtain ⟨hs0, hmesh0, hΔ0, hΔm, hΔs, hsmono, hsb⟩ := lateSteps_grid g
  have hsΛ : ∀ j, gridTime g j ≤ Real.log 𝔪 := fun j => (hsb j).2.trans hT
  have hXK : XK ∈ comparisonNode_obs (l := L) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  set F : (Site L → ℂ) → (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ :=
    fun ν₀ => comparisonNode_fn E γ m.im ρ XK ν₀ with hF
  set Φ : (Site L → ℂ) → (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ :=
    fun ν₀ q => W.map Complex.ofReal * F ν₀ q * W.map Complex.ofReal with hΦ
  set G : ℕ → Set (GridSpace (Site L) n Ωs) := fun j =>
    {ω | gridTime g j ≤ r ∧ TsNode true E 𝔪 𝔟 c ρ m g ω j} with hG
  have hGm : ∀ j, MeasurableSet[gridPast j] (G j) := fun j => by
    by_cases h : gridTime g j ≤ r
    · simpa only [hG, h, true_and] using tsEvent_tsNode_meas true E 𝔪 𝔟 c ρ m g j
    · have : G j = ∅ := by ext ω; simp [hG, h]
      rw [this]
      exact @MeasurableSet.empty _ (gridPast j)
  set A := A₁ + 2 with hA
  have hrad : 1 / C₁ * V ^ (-A) ≤ 1 / C₁ * V ^ (-A₁) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV1 ?_) (by positivity)
    linarith
  have hrad0 : 0 < 1 / C₁ * V ^ (-A) := by
    have : 0 < C₁ := by linarith
    positivity
  have hopen : ∀ (p : (Site L → ℝ) × ℝ) (x : ℝ),
      IsOpen {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < x} := fun p x =>
    isOpen_lt (by fun_prop) continuous_const
  -- regularity at the good nodes
  have hreg : ∀ j, ∀ ω ∈ G j, ∀ a b,
      ContDiffOn ℝ 3 (fun q => F ((rootPath E γ ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < 1 / C₁ * V ^ (-A)} ∧
      ∀ q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
          1 / C₁ * V ^ (-A)}, ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
          (fun q => F ((rootPath E γ ρ m g ω j).getD 0) q a b) q‖ ≤ C₁ * V ^ A₁ := by
    intro j ω hω a b
    obtain ⟨-, -, hmar, -, hor⟩ := hω
    have h := (hcaps 𝔪 h𝔪c 𝔪 L hev hl hlC E m hfr (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) (hsb j).1 (hsΛ j) hmar).2 XK hXK (Or.inr ⟨hO, hor rfl⟩) a b
    exact ⟨h.1.mono fun q hq => lt_of_lt_of_le hq hrad,
      fun q hq => h.2 q (lt_of_lt_of_le hq hrad)⟩
  have hpin : ∀ j (ω : GridSpace (Site L) n Ωs), (gridX g γ j ω, gridTime g j) ∈
      {q : (Site L → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
        1 / C₁ * V ^ (-A)} := fun j ω => by simpa using hrad0
  have hat : ∀ j, ∀ ω ∈ G j, ∀ a b, ContDiffAt ℝ 3
      (fun q => F ((rootPath E γ ρ m g ω j).getD 0) q a b) (gridX g γ j ω, gridTime g j) :=
    fun j ω hω a b => (hreg j ω hω a b).1.contDiffAt
      ((hopen (gridX g γ j ω, gridTime g j) _).mem_nhds (hpin j ω))
  have hlin : ∀ j, ∀ ω ∈ G j, ∀ y, comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
      (gridX g γ j ω, gridTime g j) y = (W * (comparisonStep_lin
        (F ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y).map Complex.re *
          W).map Complex.ofReal := fun j ω hω y => by
    have h := tcm_sand_lin W (F := F ((rootPath E γ ρ m g ω j).getD 0))
      (p := (gridX g γ j ω, gridTime g j)) (fun a b =>
        ((hat j ω hω a b).comp (gridX g γ j ω) (contDiffAt_id.prodMk
          contDiffAt_const)).differentiableAt (by norm_num)) y
    rw [stb_ofReal_mul, stb_ofReal_mul,
      (tcm_K_lin E γ m.im ρ ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ j ω, gridTime g j) y).1]
    exact h
  have hmeas : ∀ (s : ℝ) (a b : Site L),
      Measurable fun r : (Site L → ℝ) × (Site L → ℂ) => Φ r.2 (r.1, s) a b := fun s a b => by
    have h : Measurable fun q : ((Site L → ℝ) × ℝ) × (Site L → ℂ) => F q.2 q.1 :=
      tsEvent_fn_measurable (l := L) E γ m.im ρ hXK
    exact tcm_sand_meas W h s a b
  have hcapΦ : ∀ j, ∀ ω ∈ G j, ∀ a b,
      ContDiffOn ℝ 3 (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b)
        {q | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| < 1 / C₁ * V ^ (-A)} ∧
      ∀ q ∈ {q : (Site L → ℝ) × ℝ | ‖q.1 - gridX g γ j ω‖ + |q.2 - gridTime g j| <
          1 / C₁ * V ^ (-A)},
        ∀ i ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ i
          (fun q => Φ ((rootPath E γ ρ m g ω j).getD 0) q a b) q‖ ≤ C₁ * V ^ A :=
    fun j ω hω a b => by
      have h := tcm_sand_caps (hopen (gridX g γ j ω, gridTime g j) (1 / C₁ * V ^ (-A))) hW1
        (hreg j ω hω) a b
      refine ⟨h.1, fun q hq i hi => (h.2 q hq i hi).trans (le_of_eq ?_)⟩
      rw [hA, Real.rpow_add hV0, Real.rpow_two]
      ring
  set br : ℕ → ℝ := fun j => C₂ * (gridTime g (j + 1) - gridTime g j) *
    (b₀ ^ (2 / 3 : ℝ) + b₀ + 𝔪 ^ (-(1 / 2 : ℝ))) with hbr
  have hbr0 : ∀ j, 0 ≤ br j := fun j => mul_nonneg (mul_nonneg hC₂.le (hΔ0 j)) (by positivity)
  have hbrs : ∑ j ∈ Finset.range n, br j ≤ σ ^ 2 := by
    have h0 : 0 ≤ C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀ + 𝔪 ^ (-(1 / 2 : ℝ))) := by positivity
    simp only [hbr]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hΔs]
    exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (hsb n).2 h0).trans hσ2)
  have hY0 : 0 ≤ m.im := by
    have h1 := hfr.2.2.2.2.1.2.1
    exact (mul_nonneg hc.le (by linarith [Defs_one_le_heightFn 𝔪 E])).trans h1
  have hv0 : ∀ j, 0 ≤ g.stepVarN γ j := fun j => by
    unfold GridNodes.stepVarN
    split_ifs
    · unfold GridNodes.stepVar remVar
      have h1 := g.strictMono.monotone (Fin.castSucc_lt_succ (i := ⟨j, by assumption⟩)).le
      have h2 := Real.exp_le_exp.2 (neg_le_neg h1)
      nlinarith
    · exact le_rfl
  have hbrk : ∀ j, ∀ ω ∈ G j,
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, (comparisonStep_lin
          (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y)ᴴ *
        comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y) (br j) ∧
      OpNormLe ((g.stepVarN γ j : ℂ) • ∑ y, comparisonStep_lin
          (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y *
        (comparisonStep_lin (Φ ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) y)ᴴ) (br j) := fun j ω hω => by
    have hpr := ((hproc 𝔪 h𝔪p 𝔪 L hev hl hlC E m hfr n Ωs g hT ω j).2.2.2.2 hO).2 r hω.1 W hWT hWW
    have hgood : comparisonStep_good E 𝔪 c ρ m g ω j := ⟨hω.2.1, hω.2.2.2.2 rfl⟩
    have hBK : ∀ y, comparisonStep_linProc E 𝔪 c ρ m g XK j y ω = comparisonStep_lin
        (F ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y := fun y => by
      unfold comparisonStep_linProc
      exact ite_eq_left hgood
    have hpr' : LoewnerLe (g.stepVarN γ j • ∑ y, (W * (comparisonStep_lin
        (F ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y).map Complex.re *
          W) * (W * (comparisonStep_lin (F ((rootPath E γ ρ m g ω j).getD 0))
            (gridX g γ j ω, gridTime g j) y).map Complex.re * W))
        ((C₂ * (gridTime g (j + 1) - gridTime g j) * (((tsDk E 𝔪 ρ m g ω j).J 0 /
          (tsDk E 𝔪 ρ m g ω j).m) ^ (2 / 3 : ℝ) + (tsDk E 𝔪 ρ m g ω j).J 0 /
            (tsDk E 𝔪 ρ m g ω j).m + 𝔪 ^ (-(1 / 2 : ℝ)))) • offConst) := by
      simp only [← hBK]
      exact hpr
    simp only [hlin j ω hω]
    have hb2 : (tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m ≤ b₀ := hε ω j hω.2
    have hε0 : 0 ≤ (tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m :=
      tsEvent_eps_nonneg hγ.le hY0 _ _
    refine tcm_brackets (fun y => ?_) (fun y => ?_) (hv0 j) (hbr0 j) fun f => (hpr' f).trans ?_
    · rw [transpose_mul, transpose_mul, hWT, (tcm_K_lin E γ m.im ρ
        ((rootPath E γ ρ m g ω j).getD 0) (gridX g γ j ω, gridTime g j) y).2, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hWP, Matrix.mul_zero]
    · refine stb_smul_mono (fun f => ?_) (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (Real.rpow_le_rpow hε0 hb2 (by norm_num)) hb2) le_rfl) (mul_nonneg hC₂.le (hΔ0 j))) f
      rw [zero_mulVec, dotProduct_zero]
      exact (stb_off_form f).1
  have hT' : g.time (Fin.last n) ≤ V := hT.trans ((Real.log_le_self h𝔪0.le).trans hVm)
  obtain ⟨Bad, hBad, hoff⟩ := tsCompareSteps_observable P g E ρ m (Φ := Φ) (A := A) hγ hγ1 hC₁
    (by linarith) hDS (h𝔪6.trans hVm) hmesh hT' hσ hlam G hGm hmeas hcapΦ br hbr0 hbrs hbrk
  refine ⟨Bad, hBad, fun ω hω k hk hkr hnode => ?_⟩
  obtain ⟨-, N, R, hN0, hN, hR0, hRs, hinc⟩ := hoff ω hω
  have hGj : ∀ j < k, ω ∈ G j := fun j hj => ⟨(hsmono hj.le).trans hkr, hnode j hj⟩
  have hnext : ∀ j < k, F ((rootPath E γ ρ m g ω j).getD 0)
      (gridX g γ (j + 1) ω, gridTime g (j + 1)) = XK (tsDk E 𝔪 ρ m g ω (j + 1)) := fun j hj => by
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 (hnode j hj).1
    have hbind : rootPath E γ ρ m g ω (j + 1) =
        contStep E γ ρ (gridX g γ (j + 1) ω, gridTime g (j + 1)) ν := by
      simp only [rootPath, γ, hν, Option.bind_some]
    simp only [hF, comparisonNode_fn, tsDk]
    rw [show rootPath E (1 / 𝔪) ρ m g ω (j + 1) = _ from hbind, hν]
    rfl
  have hself : ∀ j < k, F ((rootPath E γ ρ m g ω j).getD 0)
      (gridX g γ j ω, gridTime g j) = XK (tsDk E 𝔪 ρ m g ω j) := fun j hj => by
    have h := (hbranch 𝔪 h𝔪b 𝔪 L hev hl hlC E m hfr (gridX g γ j ω, gridTime g j)
      ((rootPath E γ ρ m g ω j).getD 0) (hsb j).1 (hsΛ j) (hnode j hj).2.1).2.1
    simp only [hF, comparisonNode_fn, tsDk]
    exact congrArg (fun ν => XK (clData E γ m.im (gridX g γ j ω, gridTime g j) ν)) h
  have htel := tcm_telescope (k := k)
    (A := fun j => W.map Complex.ofReal * XK (tsDk E 𝔪 ρ m g ω j) * W.map Complex.ofReal)
    (D := fun j => ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) • (W.map Complex.ofReal *
      genM γ (F ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) *
        W.map Complex.ofReal)) (N := N) (R := R)
    (fun j hj => by
      have h := hinc j (hj.trans_le hk) (hGj j hj)
      rw [show genM γ (Φ ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) = _ from
        tcm_sand_gen W γ fun a b => (hat j ω (hGj j hj) a b).of_le (by norm_num)] at h
      simp only [hΦ, hnext j hj, hself j hj] at h
      exact h) hR0 hN0 (add_nonneg hlam (by positivity)) (hN k hk)
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ => hR0 j).trans hRs)
  convert htel using 1
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    rfl
  · ring

/-! ### The inverse rule along the run -/

/-- The real-part form `f·(Re M)f` is subtractive. -/
private theorem tcm_Φ_sub (A B : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((A - B).map Complex.re *ᵥ f) =
      f ⬝ᵥ (A.map Complex.re *ᵥ f) - f ⬝ᵥ (B.map Complex.re *ᵥ f) := by
  rw [show (A - B).map Complex.re = A.map Complex.re - B.map Complex.re by ext; simp,
    sub_mulVec, dotProduct_sub]

/-- The real-part form `f·(Re M)f` is real-homogeneous. -/
private theorem tcm_Φ_smul (r : ℝ) (A : Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ (((r : ℂ) • A).map Complex.re *ᵥ f) = r * f ⬝ᵥ (A.map Complex.re *ᵥ f) := by
  rw [show ((r : ℂ) • A).map Complex.re = r • A.map Complex.re by ext; simp, tcm_form_smul]

/-- The real-part form `f·(Re M)f` commutes with finite sums. -/
private theorem tcm_Φ_sum (k : ℕ) (A : ℕ → Matrix (Site l) (Site l) ℂ) (f : Site l → ℝ) :
    f ⬝ᵥ ((∑ i ∈ Finset.range k, A i).map Complex.re *ᵥ f) =
      ∑ i ∈ Finset.range k, f ⬝ᵥ ((A i).map Complex.re *ᵥ f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih,
      show ((∑ i ∈ Finset.range k, A i) + A k).map Complex.re =
        (∑ i ∈ Finset.range k, A i).map Complex.re + (A k).map Complex.re by ext; simp,
      add_mulVec, dotProduct_add]

omit [NeZero l] in
/-- The real part of a real matrix cast to `ℂ`. -/
private theorem tcm_re_ofReal (A : Matrix (Site l) (Site l) ℝ) :
    (A.map fun r => (r : ℂ)).map Complex.re = A := by
  ext; simp

/-- `xe^s ≤ e^{s+x} − e^s`. -/
private theorem tcm_exp_step {x s : ℝ} :
    x * Real.exp s ≤ Real.exp (s + x) - Real.exp s := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_add]
  nlinarith [Real.exp_pos s]

/-- `|e^{s+x} − e^s − xe^s| ≤ x²e^s` for `0 ≤ x ≤ 1`. -/
private theorem tcm_exp_step2 {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.exp (s + x) - Real.exp s - x * Real.exp s| ≤ x ^ 2 * Real.exp s := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have e : Real.exp (s + x) - Real.exp s - x * Real.exp s =
      Real.exp s * (Real.exp x - 1 - x) := by rw [Real.exp_add]; ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (x ^ 2)]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The Riemann sum of the drift `c₀⁻¹e^s` of the inverse rule (13.11) [cl:forms] up to the
relative errors of the masses and of the drift. -/
private theorem tcm_riemann {s φ a : ℕ → ℝ} {c₀ F u δ μ e : ℝ} {k : ℕ} (hc₀ : 0 < c₀) (hF : 0 ≤ F)
    (hδ : 0 ≤ δ) (hs0 : s 0 = 0) (hΔ0 : ∀ j, 0 ≤ s (j + 1) - s j)
    (hΔ1 : ∀ j, s (j + 1) - s j ≤ μ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1)
    (hu : c₀⁻¹ * (Real.exp (s k) - 1) * F ≤ u)
    (hφ : ∀ j < k, |φ j - a j| ≤ e * u)
    (ha : ∀ j < k, |a j - Real.exp (s j) / c₀ * F| ≤ 3 * δ * (Real.exp (s j) / c₀) * F) :
    |(∑ j ∈ Finset.range k, (s (j + 1) - s j) * φ j) - c₀⁻¹ * (Real.exp (s k) - 1) * F| ≤
      (3 * δ + μ + s k * e) * u := by
  have hci : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have hstep : ∀ j < k, |(s (j + 1) - s j) * φ j -
      c₀⁻¹ * (Real.exp (s (j + 1)) - Real.exp (s j)) * F| ≤
      (3 * δ + μ) * (c₀⁻¹ * (Real.exp (s (j + 1)) - Real.exp (s j)) * F) +
        (s (j + 1) - s j) * (e * u) := by
    intro j hj
    have hexp1 := tcm_exp_step (x := s (j + 1) - s j) (s := s j)
    have hexp2 := tcm_exp_step2 (s := s j) (hΔ0 j) ((hΔ1 j).trans hμ)
    rw [add_sub_cancel] at hexp1 hexp2
    have h1 := hφ j hj
    have h2 := ha j hj
    have hΔ := hΔ0 j
    have hΔμ := hΔ1 j
    set Δ := s (j + 1) - s j
    set Ej := Real.exp (s j) with hEj
    set Ej1 := Real.exp (s (j + 1))
    have hEj0 : 0 < Ej := Real.exp_pos _
    have hcF : 0 ≤ c₀⁻¹ * F := mul_nonneg hci.le hF
    have hA : |Δ * φ j - Δ * (Ej / c₀ * F)| ≤ Δ * (3 * δ * (Ej / c₀) * F + e * u) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hΔ]
      refine mul_le_mul_of_nonneg_left ?_ hΔ
      have := abs_sub_le (φ j) (a j) (Ej / c₀ * F)
      linarith
    have hB : |Δ * (Ej / c₀ * F) - c₀⁻¹ * (Ej1 - Ej) * F| ≤ μ * (c₀⁻¹ * (Ej1 - Ej) * F) := by
      have e1 : Δ * (Ej / c₀ * F) - c₀⁻¹ * (Ej1 - Ej) * F =
          -(c₀⁻¹ * F) * (Ej1 - Ej - Δ * Ej) := by rw [div_eq_mul_inv]; ring
      rw [e1, abs_mul, abs_neg, abs_of_nonneg hcF]
      have h3 : Δ ^ 2 * Ej ≤ μ * (Ej1 - Ej) := by
        calc Δ ^ 2 * Ej = Δ * (Δ * Ej) := by ring
          _ ≤ μ * (Δ * Ej) := mul_le_mul_of_nonneg_right hΔμ (mul_nonneg hΔ hEj0.le)
          _ ≤ μ * (Ej1 - Ej) := mul_le_mul_of_nonneg_left hexp1 hμ0
      calc c₀⁻¹ * F * |Ej1 - Ej - Δ * Ej| ≤ c₀⁻¹ * F * (μ * (Ej1 - Ej)) :=
            mul_le_mul_of_nonneg_left (hexp2.trans h3) hcF
        _ = _ := by ring
    have hC : Δ * (3 * δ * (Ej / c₀) * F) ≤ 3 * δ * (c₀⁻¹ * (Ej1 - Ej) * F) := by
      have := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        hδ) hcF)
      calc Δ * (3 * δ * (Ej / c₀) * F) = 3 * δ * (c₀⁻¹ * F) * (Δ * Ej) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ 3 * δ * (c₀⁻¹ * F) * (Ej1 - Ej) := this
        _ = _ := by ring
    have := abs_sub_le (Δ * φ j) (Δ * (Ej / c₀ * F)) (c₀⁻¹ * (Ej1 - Ej) * F)
    linarith
  have htel : c₀⁻¹ * (Real.exp (s k) - 1) * F =
      ∑ j ∈ Finset.range k, c₀⁻¹ * (Real.exp (s (j + 1)) - Real.exp (s j)) * F := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_sub (fun j => Real.exp (s j)), hs0,
      Real.exp_zero]
  rw [htel, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.1 hj)).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← htel, ← Finset.sum_mul, Finset.sum_range_sub, hs0,
    sub_zero]
  have := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 3 * δ + μ)
  linarith

/-- The `𝒦` part of (13.3) [cl:comparison] at one node by the inverse rule (13.11) [cl:forms]:
from the normalized expansion at one reference time `r ∈ [s_k, s_k + 1]`, the drift bounds and
`|y_j − 1| ≤ δ` at the earlier nodes, `|f·𝒦_kf − f·U_{s_k}f| ≤ η f·U_{s_k}f` on the range of
`Π₀`. -/
private theorem tcm_Kcmp {n : ℕ} {Ωs : Fin (n + 1) → Type} {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ}
    {cg Cg ρ : ℝ} (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg)
    (hY : 0 < m.im) (hρ : 0 ≤ ρ) (g : GridNodes n) (hmesh : g.mesh ≤ 1)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) {δ e t : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (he : 0 ≤ e)
    (ht : 0 ≤ t) (h0 : (rootPath E (1 / 𝔪) ρ m g ω 0).isSome)
    (hy : ∀ j < k, ∀ x, |(tsDk E 𝔪 ρ m g ω j).y x - 1| ≤ δ)
    (f : Site l → ℝ) (hf : offConst *ᵥ f = f) :
    let d0 := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let U := refU d0.Lap (d0.β / d0.m)
    let XK : RespData l → Matrix (Site l) (Site l) ℂ :=
      fun d => (offConstInv d.Lap).map fun r => (r : ℂ)
    let Ge : ℕ → Matrix (Site l) (Site l) ℂ := fun j =>
      genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im ρ XK ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0))
        (gridX g (1 / 𝔪) j ω, gridTime g j)
    let Γi : ℕ → Matrix (Site l) (Site l) ℝ := fun j =>
      offConst * diagonal (fun x => ((tsDk E 𝔪 ρ m g ω j).mass x)⁻¹) * offConst
    (∀ j < k, ∃ e' ≤ e, LoewnerLe (Γi j - e' • U (gridTime g j)) ((Ge j).map Complex.re) ∧
      LoewnerLe ((Ge j).map Complex.re) (Γi j + e' • U (gridTime g j))) →
    ∀ (r : ℝ) (S W : Matrix (Site l) (Site l) ℝ), gridTime g k ≤ r → r ≤ gridTime g k + 1 →
    Sᵀ = S → Wᵀ = W → S * S = U r → S * W = offConst →
    OpNormLe (W.map Complex.ofReal * (XK (tsDk E 𝔪 ρ m g ω k) - XK (tsDk E 𝔪 ρ m g ω 0) -
      ∑ j ∈ Finset.range k, ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) • Ge j) *
        W.map Complex.ofReal) t →
    |f ⬝ᵥ (offConstInv (tsDk E 𝔪 ρ m g ω k).Lap *ᵥ f) - f ⬝ᵥ (U (gridTime g k) *ᵥ f)| ≤
      (3 * δ + g.mesh + gridTime g k * e + (1 + 4 * (Real.exp 1 - 1)) * t) *
        (f ⬝ᵥ (U (gridTime g k) *ᵥ f)) := by
  intro d0 U XK Ge Γi hdr r S W hr1 hr2 hST hWT hSS hSW hop
  have hγ : 0 < 1 / 𝔪 := by positivity
  obtain ⟨hs0, hmesh0, hΔ0, hΔm, hΔs, hsmono, hsb⟩ := lateSteps_grid g
  have hc0 : 0 < d0.β / d0.m := by
    rw [tcm_c0 E (1 / 𝔪) m hγ hY]; positivity
  set c₀ := d0.β / d0.m with hc₀
  have hff : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hUform : ∀ s, f ⬝ᵥ (U s *ᵥ f) = f ⬝ᵥ (U 0 *ᵥ f) + c₀⁻¹ * (Real.exp s - 1) * (f ⬝ᵥ f) :=
    fun s => by
      have := tcm_refU_form d0.Lap c₀ s f
      rwa [hf] at this
  have hU0 : 0 ≤ f ⬝ᵥ (U 0 *ᵥ f) := by
    have h := (refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap 0 le_rfl).2.1 f
    rwa [zero_mulVec, dotProduct_zero] at h
  have hci : 0 < c₀⁻¹ := inv_pos.2 hc0
  have hUnn : ∀ j, 0 ≤ f ⬝ᵥ (U (gridTime g j) *ᵥ f) := fun j => by
    rw [hUform]
    have := Real.one_le_exp (hsb j).1
    have : 0 ≤ c₀⁻¹ * (Real.exp (gridTime g j) - 1) * (f ⬝ᵥ f) :=
      mul_nonneg (mul_nonneg hci.le (by linarith)) hff
    linarith
  set uk := f ⬝ᵥ (U (gridTime g k) *ᵥ f) with huk
  have hUle : ∀ j < k, f ⬝ᵥ (U (gridTime g j) *ᵥ f) ≤ uk := fun j hj => by
    rw [huk, hUform, hUform (gridTime g k)]
    have := Real.exp_le_exp.2 (hsmono hj.le)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith :
      Real.exp (gridTime g j) - 1 ≤ Real.exp (gridTime g k) - 1) hci.le) hff
    linarith
  -- the primitive
  have hWS : W * S = offConst := by
    have := congrArg Matrix.transpose hSW
    rwa [transpose_mul, hST, hWT, stb_proj.2.2.2.2.2] at this
  have hWSf : W *ᵥ (S *ᵥ f) = f := by rw [mulVec_mulVec, hWS, hf]
  have hprim : ∀ M : Matrix (Site l) (Site l) ℂ,
      OpNormLe (W.map Complex.ofReal * M * W.map Complex.ofReal) t →
      |f ⬝ᵥ (M.map Complex.re *ᵥ f)| ≤ (1 + 4 * (Real.exp 1 - 1)) * t * uk := fun M hM => by
    have h1 := tcm_re_form ht hM (S *ᵥ f)
    rw [(stb_re_mul W _).1, (stb_re_mul W M).2] at h1
    have h2 := stb_dot_conj W (M.map Complex.re) (S *ᵥ f)
    rw [hWT, hWSf] at h2
    have h3 := stb_dot_conj S 1 f
    rw [hST, Matrix.mul_one, one_mulVec, hSS] at h3
    rw [h2, ← h3] at h1
    have h4 := (refU_comparable 𝔪 h𝔪 l E m cg Cg hcg hm hgap (hsb k).1 hr1 hr2).2 f
    rw [tcm_form_smul] at h4
    calc _ ≤ t * _ := h1
      _ ≤ t * ((1 + 4 * (Real.exp 1 - 1)) * uk) := mul_le_mul_of_nonneg_left h4 ht
      _ = _ := by ring
  have hP := hprim _ hop
  rw [tcm_Φ_sub, tcm_Φ_sub, tcm_Φ_sum] at hP
  simp only [tcm_Φ_smul] at hP
  have hK0 : f ⬝ᵥ ((XK (tsDk E 𝔪 ρ m g ω 0)).map Complex.re *ᵥ f) = f ⬝ᵥ (U 0 *ᵥ f) := by
    have h1 := lateSteps_path0 E (1 / 𝔪) ρ hγ hρ m hm g ω h0
    obtain ⟨h2, h3⟩ := lateSteps_node0 g (1 / 𝔪) ω
    have h4 : tsDk E 𝔪 ρ m g ω 0 = d0 := by
      simp only [tsDk, d0]
      rw [h1, h2, h3]
    rw [h4]
    simp only [XK, tcm_re_ofReal, U, refU, Real.exp_zero, sub_self, mul_zero, zero_smul, add_zero]
  have hKk : f ⬝ᵥ ((XK (tsDk E 𝔪 ρ m g ω k)).map Complex.re *ᵥ f) =
      f ⬝ᵥ (offConstInv (tsDk E 𝔪 ρ m g ω k).Lap *ᵥ f) := by simp only [XK, tcm_re_ofReal]
  rw [hK0, hKk] at hP
  -- the drift
  have hR := tcm_riemann (s := gridTime g) (φ := fun j => f ⬝ᵥ ((Ge j).map Complex.re *ᵥ f))
    (a := fun j => f ⬝ᵥ (Γi j *ᵥ f)) (k := k) (u := uk) hc0 hff hδ0 hs0 hΔ0 hΔm hmesh0 hmesh
    (by rw [huk, hUform]; linarith)
    (fun j hj => by
      obtain ⟨e', he', h1, h2⟩ := hdr j hj
      have h1 := h1 f
      have h2 := h2 f
      rw [sub_mulVec, dotProduct_sub, tcm_form_smul] at h1
      rw [add_mulVec, dotProduct_add, tcm_form_smul] at h2
      have h3 : e' * (f ⬝ᵥ (U (gridTime g j) *ᵥ f)) ≤ e * uk :=
        (mul_le_mul_of_nonneg_right he' (hUnn j)).trans (mul_le_mul_of_nonneg_left (hUle j hj) he)
      change |f ⬝ᵥ ((Ge j).map Complex.re *ᵥ f) - f ⬝ᵥ (Γi j *ᵥ f)| ≤ e * uk
      exact abs_le.2 ⟨by linarith, by linarith⟩)
    (fun j hj => by
      have hmi := clData_massInv (E := E) hγ hY m (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) hδ (hy j hj)
      have h1 := hmi.1 f
      have h2 := hmi.2 f
      rw [tcm_form_smul, hf] at h1 h2
      change _ ≤ f ⬝ᵥ (Γi j *ᵥ f) at h1
      change f ⬝ᵥ (Γi j *ᵥ f) ≤ _ at h2
      change (1 - 3 * δ) * (Real.exp (gridTime g j) / c₀) * _ ≤ _ at h1
      change _ ≤ (1 + 3 * δ) * (Real.exp (gridTime g j) / c₀) * _ at h2
      change |f ⬝ᵥ (Γi j *ᵥ f) - Real.exp (gridTime g j) / c₀ * (f ⬝ᵥ f)| ≤
        3 * δ * (Real.exp (gridTime g j) / c₀) * (f ⬝ᵥ f)
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show f ⬝ᵥ (offConstInv (tsDk E 𝔪 ρ m g ω k).Lap *ᵥ f) - uk =
    (f ⬝ᵥ (offConstInv (tsDk E 𝔪 ρ m g ω k).Lap *ᵥ f) - f ⬝ᵥ (U 0 *ᵥ f) -
      ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
        f ⬝ᵥ ((Ge j).map Complex.re *ᵥ f)) +
    ((∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
        f ⬝ᵥ ((Ge j).map Complex.re *ᵥ f)) - c₀⁻¹ * (Real.exp (gridTime g k) - 1) * (f ⬝ᵥ f)) by
    rw [huk, hUform (gridTime g k)]; ring]
  refine (abs_add_le _ _).trans ((add_le_add hP hR).trans (le_of_eq (by ring)))

/-! ### The inverse of `1 − Q` at the reference -/

/-- The triangle inequality of the counting `ℓ²` norm. -/
private theorem tcm_l2_add (u w : Site l → ℂ) :
    Real.sqrt (∑ i, ‖u i + w i‖ ^ 2) ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) +
      Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)
  simpa [EuclideanSpace.norm_eq] using h

/-- Perturbation of `(1 − A)⁻¹` in the operator norm. -/
private theorem tcm_inv_perturb {A B : Matrix (Site l) (Site l) ℂ} {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hat : a * t < 1) (hA : IsUnit (1 - A).det) (hAi : OpNormLe (1 - A)⁻¹ a)
    (hBA : OpNormLe (B - A) t) :
    IsUnit (1 - B).det ∧ OpNormLe (1 - B)⁻¹ (a / (1 - a * t)) := by
  have h1 : 0 < 1 - a * t := by linarith
  have key : ∀ x : Site l → ℂ, (1 - a * t) * Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤
      a * Real.sqrt (∑ i, ‖((1 - B) *ᵥ x) i‖ ^ 2) := by
    intro x
    set u : Site l → ℂ := (1 - B) *ᵥ x with hu
    set w : Site l → ℂ := (B - A) *ᵥ x with hw
    have e1 : (1 - A) *ᵥ x = fun i => u i + w i := by
      rw [hu, hw, ← Pi.add_def, ← add_mulVec]; congr 1; abel
    have e2 : x = (1 - A)⁻¹ *ᵥ ((1 - A) *ᵥ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
    have s1 := stb_op_sqrt ha hAi ((1 - A) *ᵥ x)
    rw [← e2, e1] at s1
    have s3 : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ t * Real.sqrt (∑ i, ‖x i‖ ^ 2) := stb_op_sqrt ht hBA x
    have s4 := mul_le_mul_of_nonneg_left ((tcm_l2_add u w).trans (add_le_add le_rfl s3)) ha
    nlinarith
  have hunit : IsUnit (1 - B).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have k := key x
    rw [hx] at k
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at k
    have k2 : Real.sqrt (∑ i, ‖x i‖ ^ 2) = 0 :=
      le_antisymm (by nlinarith [Real.sqrt_nonneg (∑ i, ‖x i‖ ^ 2)]) (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at k2
    refine hx0 (funext fun i => ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 k2 i (Finset.mem_univ i)
    simpa using this
  refine ⟨hunit, fun y => ?_⟩
  have k := key ((1 - B)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec] at k
  have k2 : Real.sqrt (∑ i, ‖((1 - B)⁻¹ *ᵥ y) i‖ ^ 2) ≤
      a / (1 - a * t) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith
  have h0 : ∀ v : Site l → ℂ, 0 ≤ ∑ i, ‖v i‖ ^ 2 := fun v =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have k3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) k2 2
  rwa [mul_pow, Real.sq_sqrt (h0 _), Real.sq_sqrt (h0 _)] at k3

/-- The characters of the torus are multiplicative. -/
private theorem tcm_phase_add (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- The reference `Q̄_0` of (13.1) [cl:reference] has multipliers `q̂(ξ)` on the characters. -/
private theorem tcm_Q0_eigen (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m)
    (hY : 0 < m.im) (ξ : Site l) :
    let d0 := clData E γ m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    analyticQ d0.G d0.β *ᵥ phase l ξ = freeQhat l γ ((E : ℂ) + (γ : ℂ) * m) ξ • phase l ξ := by
  intro d0
  set z : ℂ := (E : ℂ) + (γ : ℂ) * m with hz
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E γ (fun _ => m))⁻¹ = freeKernel l z := by
    have h := (typicalImproveSteps_freePencil E γ hγ m hm).1
    rwa [show remVar γ 0 = γ by simp [remVar]] at h
  have hQ : analyticQ d0.G d0.β = of fun x y => (γ : ℂ) * freeKernel l z x y ^ 2 := by
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    ext x y
    simp only [d0, clData, analyticQ, of_apply, Matrix.smul_apply, smul_eq_mul, hinv, remVar,
      neg_zero, Real.exp_zero, mul_one]
    push_cast
    field_simp
  rw [hQ]
  funext a
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, freeQhat, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun y => ?_
  have hF : freeKernel l z a y = freeKernel l z 0 (y - a) := by
    simp only [freeKernel, of_apply, zero_sub, neg_sub]
  rw [Equiv.subRight_apply, hF, show phase l ξ y = phase l ξ (y - a) * phase l ξ a by
    rw [← tcm_phase_add, sub_add_cancel]]
  ring

/-- An invertible matrix with multipliers `μ` on the characters inverts to `μ⁻¹`. -/
private theorem tcm_eigen_inv {A : Matrix (Site l) (Site l) ℂ} (hdet : IsUnit A.det) {ξ : Site l}
    {μ : ℂ} (hA : A *ᵥ phase l ξ = μ • phase l ξ) (hμ : μ ≠ 0) :
    A⁻¹ *ᵥ phase l ξ = μ⁻¹ • phase l ξ := by
  have h : A *ᵥ (μ⁻¹ • phase l ξ) = phase l ξ := by
    rw [Matrix.mulVec_smul, hA, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, h]

/-- The reference `Q̄_s` of (13.1) [cl:reference] at the free root with `1 − Re q̂ ≥ c`:
`‖(1 − Q̄_s)⁻¹‖ ≤ 2/min(1, c)`. -/
private theorem tcm_refQ_inv {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E c cg Cg : ℝ} {m : ℂ} (hc : 0 < c)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hY : 0 < m.im)
    (hFG : FreeGapHyp l 𝔪 E m cg Cg)
    (hgap : ∀ ξ : Site l, c ≤ 1 - (freeQhat l (1 / 𝔪) ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) ξ).re)
    {s : ℝ} (hs : 0 ≤ s) :
    let d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    IsUnit (1 - refQ (analyticQ d0.G d0.β) s).det ∧
      OpNormLe (1 - refQ (analyticQ d0.G d0.β) s)⁻¹ (2 / min 1 c) := by
  intro d0
  have hγ : 0 < 1 / 𝔪 := by positivity
  set Q0 := analyticQ d0.G d0.β with hQ0
  set q : Site l → ℂ := fun ξ => freeQhat l (1 / 𝔪) ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) ξ with hq
  have hQe : ∀ ξ, Q0 *ᵥ phase l ξ = q ξ • phase l ξ := fun ξ => tcm_Q0_eigen E (1 / 𝔪) hγ m hm hY ξ
  obtain ⟨hQ1, -, hdet, -⟩ := refQ_multiplier 𝔪 h𝔪 l E m cg Cg hcg hm hFG s hs
  have hQ1 : OpNormLe Q0 1 := hQ1
  have hdet : IsUnit (1 - refQ Q0 s).det := hdet
  have hq1 : ∀ ξ, ‖q ξ‖ ≤ 1 := fun ξ => by
    have h := hQ1 (phase l ξ)
    have hn : ∀ x : Site l, ‖phase l ξ x‖ = 1 := fun x => by simp [phase, ZMod.stdAddChar_apply]
    rw [hQe] at h
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hn, mul_one, one_pow, Finset.sum_const,
      nsmul_eq_mul, one_mul] at h
    have hcard : (0 : ℝ) < (Finset.univ : Finset (Site l)).card := by
      exact_mod_cast Finset.card_pos.2 Finset.univ_nonempty
    have h2 : ‖q ξ‖ ^ 2 ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hcard
      linarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2
  refine ⟨hdet, ?_⟩
  set e : ℂ := ((Real.exp (-s) : ℝ) : ℂ) with he
  set t : ℂ := ((1 - Real.exp (-s) : ℝ) : ℂ) with ht
  have hsc := fun ξ => refQ_scalar (min 1 c) (lt_min one_pos hc) (min_le_left _ _) (q ξ)
    (hq1 ξ) ((min_le_right _ _).trans (hgap ξ)) s hs
  have hA : ∀ ξ, (1 - t • Q0) *ᵥ phase l ξ = (1 - t * q ξ) • phase l ξ := fun ξ => by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hQe, smul_smul, sub_smul, one_smul]
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hAd : IsUnit (1 - t • Q0).det := by
    refine (tcm_inv_perturb (A := 0) (B := t • Q0) (a := 1) (t := 1 - Real.exp (-s)) zero_le_one
      (by linarith) (by linarith [Real.exp_pos (-s)]) (by simp) (fun x => by simp) fun x => ?_).1
    have h := hQ1 x
    simp only [sub_zero, smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ht,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hR : ∀ ξ, refQ Q0 s *ᵥ phase l ξ = (e * q ξ / (1 - t * q ξ)) • phase l ξ := fun ξ => by
    rw [refQ, ← mulVec_mulVec, tcm_eigen_inv hAd (hA ξ) (hsc ξ).1, mulVec_smul, smul_mulVec, hQe,
      smul_smul, smul_smul]
    congr 1
    rw [he, div_eq_mul_inv]
    ring
  refine opNormLe_of_phase_eigen _ (fun ξ => (1 - e * q ξ / (1 - t * q ξ))⁻¹) _ (fun ξ => ?_)
    fun ξ => (hsc ξ).2.2.2
  refine tcm_eigen_inv hdet ?_ (hsc ξ).2.1
  rw [sub_mulVec, one_mulVec, hR, sub_smul, one_smul]

/-- At a positive root of (4.2), `𝓛` of the data of §13 kills constants (the Ward identity). -/
private theorem tcm_lapP {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) :
    (clData E γ Y q ν).Lap * constProj = 0 := by
  have hβ : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  obtain ⟨-, hrow⟩ := typicalImproveSteps_ward hβ hr
  have hy0 : ∀ a, 0 < (ν a).im := hr.2.2
  set d := clData E γ Y q ν with hd
  set G' := (fieldPencil (respHam q.1) E (remVar γ q.2) ν)⁻¹ with hG'
  set β := remVar γ q.2 with hβd
  have hy : ∀ a, d.y a = (ν a).im / Y := fun a => by
    simp only [RespData.y, hd, clData, Complex.div_ofReal_im]
  have hT : ∀ a c, d.T0 a c = γ * Y * β ^ 2 * (ν a).im * (‖G' a c‖ ^ 2 * (ν c).im) := fun a c => by
    have hg : d.G a c = ((Y⁻¹ : ℝ) : ℂ) * G' a c := rfl
    have hb : d.β = Y ^ 2 * β := rfl
    have hm : d.m = 1 / (γ * Y) := rfl
    have hYa : 0 ≤ (ν a).im / Y := (div_pos (hy0 a) hY).le
    have hYc : 0 ≤ (ν c).im / Y := (div_pos (hy0 c) hY).le
    simp only [RespData.T0, RespData.C, of_apply, hy, hg, hb, hm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hYa, Real.sq_sqrt hYc]
    field_simp
  have hrow' : ∀ a, ∑ c, d.T0 a c = d.mass a := fun a => by
    have hma : d.mass a = γ * Y * β * (ν a).im ^ 2 := by
      simp only [RespData.mass, RespData.h, hy, show d.β = Y ^ 2 * β from rfl,
        show d.m = 1 / (γ * Y) from rfl]
      field_simp
    simp only [hT]
    rw [← Finset.mul_sum, hma]
    have := hrow a
    calc _ = γ * Y * β * (ν a).im * (β * ∑ b, ‖G' a b‖ ^ 2 * (ν b).im) := by ring
      _ = _ := by rw [← this]; ring
  ext a b
  simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
    Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]

/-! ### Rates -/

omit [NeZero l] in
/-- The rate `b₀ = 2𝔟^{0.0032}e^{7T}Y/𝔪`, `T = 10⁻¹⁰ log 𝔟`, is at most `𝔪^{−0.995}` once
`8C(log 𝔪) ≤ 𝔪^{0.001}`. -/
private theorem tcm_b0 {𝔪 𝔟 Y C : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔟 : 0 < 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (hY0 : 0 < Y)
    (hY : Y ≤ 2 * C * Real.log 𝔪) (hC : 8 * C * Real.log 𝔪 ≤ 𝔪 ^ (0.001 : ℝ)) :
    2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (Y / 𝔪) ≤
      𝔪 ^ (-(0.995 : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have e1 : 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟)) =
      𝔟 ^ (0.0032 + 7 * dExp : ℝ) := by
    rw [Real.rpow_add h𝔟, Real.rpow_def_of_pos h𝔟 (7 * dExp)]
    congr 2
    ring
  have h1 : 𝔟 ^ (0.0032 + 7 * dExp : ℝ) ≤ 2 * 𝔪 ^ (0.0033 : ℝ) := by
    calc _ ≤ (2 * 𝔪) ^ (0.0032 + 7 * dExp : ℝ) :=
          Real.rpow_le_rpow h𝔟.le h𝔟2 (by norm_num [dExp])
      _ ≤ (2 * 𝔪) ^ (0.0033 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [dExp])
      _ = 2 ^ (0.0033 : ℝ) * 𝔪 ^ (0.0033 : ℝ) := Real.mul_rpow (by norm_num) h𝔪0.le
      _ ≤ 2 ^ (1 : ℝ) * 𝔪 ^ (0.0033 : ℝ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
      _ = _ := by rw [Real.rpow_one]
  rw [e1]
  have h2 : 2 * 𝔟 ^ (0.0032 + 7 * dExp : ℝ) * (Y / 𝔪) ≤
      2 * (2 * 𝔪 ^ (0.0033 : ℝ)) * (2 * C * Real.log 𝔪 / 𝔪) := by gcongr
  calc _ ≤ _ := h2
    _ = 8 * C * Real.log 𝔪 * (𝔪 ^ (0.0033 : ℝ) * 𝔪 ^ (-(1 : ℝ))) := by
        rw [Real.rpow_neg_one]; ring
    _ ≤ 𝔪 ^ (0.001 : ℝ) * (𝔪 ^ (0.0033 : ℝ) * 𝔪 ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = 𝔪 ^ (0.001 + (0.0033 + -1) : ℝ) := by rw [Real.rpow_add h𝔪0, Real.rpow_add h𝔪0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)

omit [NeZero l] in
/-- `K(log 𝔪)² ≤ 𝔪^{0.001}`, `𝔪 ≥ 2`, `log 𝔪 ≥ 1` and `𝔪^{−0.19} ≤ 1/8` for large `𝔪`. -/
private theorem tcm_large (K : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    K * Real.log 𝔪 ^ 2 ≤ 𝔪 ^ (0.001 : ℝ) ∧ 2 ≤ 𝔪 ∧ 1 ≤ Real.log 𝔪 ∧
      𝔪 ^ (-(0.19 : ℝ)) ≤ 1 / 8 := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (highRatioSteps_logPow K 2 0.001 1 (by norm_num) one_pos)
  obtain ⟨M', -, hM'⟩ := tsEvent_small (1 / 8) (by norm_num)
  refine ⟨max M (max M' (max 2 (Real.exp 1))), fun 𝔪 h𝔪 => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨h1, h2, h3, h4⟩ := h𝔪
  have h0 : 0 < 𝔪 := by linarith
  refine ⟨?_, h3, (Real.le_log_iff_exp_le h0).2 h4, hM' 𝔪 h2 0.19 le_rfl⟩
  have h := hM 𝔪 h1
  rw [Real.rpow_two, ← mul_div_assoc, div_le_one (Real.rpow_pos_of_pos h0 _)] at h
  exact h

omit [NeZero l] in
/-- The rates of the stopped run in powers of `𝔪`: with `b₀ ≤ 𝔪^{−0.995}` and
`K(log 𝔪)² ≤ 𝔪^{0.001}`, the bounds of (19.4) [ts:flow] close, and so does the relative error of
the inverse form. -/
private theorem tcm_rates {𝔪 b₀ K C₂ C₂' C₃ : ℝ} (h𝔪 : 2 ≤ 𝔪) (hΛ : 1 ≤ Real.log 𝔪)
    (hK : K * Real.log 𝔪 ^ 2 ≤ 𝔪 ^ (0.001 : ℝ)) (hb0 : 0 ≤ b₀) (hb : b₀ ≤ 𝔪 ^ (-(0.995 : ℝ)))
    (hC₂ : 0 < C₂) (hC₂' : 0 < C₂') (hC₃ : 0 < C₃) (hK1 : 3 * C₃ ≤ K)
    (hK2 : 2 * (3 * C₃ + C₂' * C₃ + 3 * C₂' + 28) ≤ K) :
    3 * (C₃ * Real.log 𝔪 ^ 2 * Real.sqrt b₀) ≤ 𝔪 ^ (-(0.45 : ℝ)) ∧
    C₃ * Real.log 𝔪 ^ 2 * b₀ ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (-(0.29 : ℝ)) ∧
    (∀ μ v : ℝ, μ ≤ 𝔪 ^ (-(1 : ℝ)) → v ≤ 𝔪 ^ (-(1 : ℝ)) →
      3 * (C₃ * Real.log 𝔪 ^ 2 * Real.sqrt b₀) + μ +
        Real.log 𝔪 * (C₂' * (C₃ * Real.log 𝔪 * Real.sqrt b₀ + (b₀ ^ (2 / 3 : ℝ) + b₀) +
          𝔪 ^ (-(1 / 2 : ℝ)))) + (1 + 4 * (Real.exp 1 - 1)) * (𝔪 ^ (-(0.21 : ℝ)) + 2 * v) ≤
      𝔪 ^ (-(0.19 : ℝ)) / 2) ∧
    C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀ + 𝔪 ^ (-(1 / 2 : ℝ))) * Real.log 𝔪 ≤
      3 * C₂ * Real.log 𝔪 * 𝔪 ^ (-(1 / 2 : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set Λ := Real.log 𝔪 with hΛd
  have hexp : ∀ x y : ℝ, x ≤ y → 𝔪 ^ x ≤ 𝔪 ^ y := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_le h𝔪1 hxy
  have hbp : ∀ a b : ℝ, 0 ≤ a → -(0.995 : ℝ) * a ≤ b → b₀ ^ a ≤ 𝔪 ^ b := fun a b ha hab => by
    calc b₀ ^ a ≤ (𝔪 ^ (-(0.995 : ℝ))) ^ a := Real.rpow_le_rpow hb0 hb ha
      _ = 𝔪 ^ (-(0.995 : ℝ) * a) := (Real.rpow_mul h𝔪0.le _ _).symm
      _ ≤ _ := hexp _ _ hab
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have hmul : ∀ A u a b : ℝ, 0 ≤ u → A ≤ K → u ≤ 𝔪 ^ a → 0.001 + a ≤ b → A * Λ ^ 2 * u ≤ 𝔪 ^ b :=
    fun A u a b hu hA hua hab => by
      have h1 : A * Λ ^ 2 ≤ 𝔪 ^ (0.001 : ℝ) := (mul_le_mul_of_nonneg_right hA hΛ2.le).trans hK
      calc _ ≤ 𝔪 ^ (0.001 : ℝ) * 𝔪 ^ a := mul_le_mul h1 hua hu (by positivity)
        _ = 𝔪 ^ (0.001 + a) := (Real.rpow_add h𝔪0 _ _).symm
        _ ≤ _ := hexp _ _ hab
  have hs : Real.sqrt b₀ ≤ 𝔪 ^ (-(0.4975 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]; exact hbp _ _ (by norm_num) (by norm_num)
  have hs0 := Real.sqrt_nonneg b₀
  refine ⟨?_, ?_, fun μ v hμ hv => ?_, ?_⟩
  · have := hmul (3 * C₃) _ _ (-(0.45 : ℝ)) hs0 hK1 hs (by norm_num)
    linarith
  · exact hmul C₃ _ (-(0.33 : ℝ)) _ (by positivity) (by linarith)
      (hbp _ _ (by norm_num) (by norm_num)) (by norm_num)
  · set p := 𝔪 ^ (-(0.21 : ℝ)) with hp
    have hp0 : 0 < p := by positivity
    have h1 : Real.sqrt b₀ ≤ p := hs.trans (hexp _ _ (by norm_num))
    have h2 : b₀ ^ (2 / 3 : ℝ) ≤ p := hbp _ _ (by norm_num) (by norm_num)
    have h3 : b₀ ≤ p := hb.trans (hexp _ _ (by norm_num))
    have h4 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ p := hexp _ _ (by norm_num)
    have h5 : 𝔪 ^ (-(1 : ℝ)) ≤ p := hexp _ _ (by norm_num)
    have hΛΛ : Λ ≤ Λ ^ 2 := by nlinarith
    have h1Λ : 1 ≤ Λ ^ 2 := by nlinarith
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have t1 : 3 * (C₃ * Λ ^ 2 * Real.sqrt b₀) ≤ 3 * C₃ * (Λ ^ 2 * p) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * C₃ * Λ ^ 2)
      linarith
    have t2 : p ≤ Λ ^ 2 * p := le_mul_of_one_le_left hp0.le h1Λ
    have t3 : Λ * (C₂' * (C₃ * Λ * Real.sqrt b₀ + (b₀ ^ (2 / 3 : ℝ) + b₀) +
        𝔪 ^ (-(1 / 2 : ℝ)))) ≤ (C₂' * C₃ + 3 * C₂') * (Λ ^ 2 * p) := by
      have a1 : C₂' * C₃ * Λ ^ 2 * Real.sqrt b₀ ≤ C₂' * C₃ * Λ ^ 2 * p :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have a2 : Λ * C₂' * (b₀ ^ (2 / 3 : ℝ) + b₀ + 𝔪 ^ (-(1 / 2 : ℝ))) ≤ Λ * C₂' * (3 * p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a3 : Λ * (C₂' * (3 * p)) ≤ Λ ^ 2 * (C₂' * (3 * p)) :=
        mul_le_mul_of_nonneg_right hΛΛ (by positivity)
      linarith
    have t4 : (1 + 4 * (Real.exp 1 - 1)) * (p + 2 * v) ≤ 27 * p := by
      have b1 : p + 2 * v ≤ 3 * p := by linarith
      calc _ ≤ (1 + 4 * (Real.exp 1 - 1)) * (3 * p) :=
            mul_le_mul_of_nonneg_left b1 (by linarith)
        _ ≤ 9 * (3 * p) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have t5 := hmul (2 * (3 * C₃ + C₂' * C₃ + 3 * C₂' + 28)) p _ (-(0.19 : ℝ)) hp0.le hK2
      le_rfl (by norm_num)
    linarith
  · have h2 : b₀ ^ (2 / 3 : ℝ) ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := hbp _ _ (by norm_num) (by norm_num)
    have h3 : b₀ ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := hb.trans (hexp _ _ (by norm_num))
    have := mul_le_mul_of_nonneg_left (by linarith :
      b₀ ^ (2 / 3 : ℝ) + b₀ + 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 3 * 𝔪 ^ (-(1 / 2 : ℝ)))
      (by positivity : 0 ≤ C₂ * Λ)
    linarith

omit [NeZero l] in
/-- The union bound over the reference times: `log 𝔪 + 1` events of the expansion and the event
of the run have total probability at most `𝔪^{−D}`. -/
private theorem tcm_union {𝔪 V K C₁ C₂ CL DS : ℝ} (h𝔪 : 2 ≤ 𝔪) (hΛ : 1 ≤ Real.log 𝔪)
    (hK : K * Real.log 𝔪 ^ 2 ≤ 𝔪 ^ (0.001 : ℝ)) (hC₂ : 0 < C₂) (hDS : 0 < DS)
    (hK1 : 6 * C₂ * (2 * CL + DS + 2) ≤ K) (hK2 : 2 * (300 * C₁ ^ 4 + 2) ≤ K)
    (hV1 : 𝔪 ≤ V) (hV2 : V ≤ 𝔪 ^ (2 * CL)) :
    (Real.log 𝔪 + 1) * (300 * C₁ ^ 4 * V ^ (-(DS + 1 + 1)) + 2 * V *
      Real.exp (-(𝔪 ^ (-(0.21 : ℝ))) ^ 2 /
        (2 * (3 * C₂ * Real.log 𝔪 * 𝔪 ^ (-(1 / 2 : ℝ)))))) + 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set Λ := Real.log 𝔪 with hΛd
  have hexp : ∀ x y : ℝ, x ≤ y → 𝔪 ^ x ≤ 𝔪 ^ y := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_le h𝔪1 hxy
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  have h1 : V ^ (-(DS + 1 + 1)) ≤ 𝔪 ^ (-(DS + 2)) := by
    rw [show -(DS + 1 + 1) = -(DS + 2) by ring]
    exact Real.rpow_le_rpow_of_nonpos h𝔪0 hV1 (by linarith)
  have h2 : Real.exp (-(𝔪 ^ (-(0.21 : ℝ))) ^ 2 / (2 * (3 * C₂ * Λ * 𝔪 ^ (-(1 / 2 : ℝ))))) ≤
      𝔪 ^ (-(2 * CL + DS + 2)) := by
    rw [show 𝔪 ^ (-(2 * CL + DS + 2)) = Real.exp (Λ * -(2 * CL + DS + 2)) from
      Real.rpow_def_of_pos h𝔪0 _]
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have e1 : (𝔪 ^ (-(0.21 : ℝ))) ^ 2 = 𝔪 ^ (0.08 : ℝ) * 𝔪 ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le, ← Real.rpow_add h𝔪0]
      norm_num
    rw [e1]
    have e2 : 6 * C₂ * (2 * CL + DS + 2) * Λ ^ 2 ≤ 𝔪 ^ (0.08 : ℝ) :=
      ((mul_le_mul_of_nonneg_right hK1 hΛ2.le).trans hK).trans (hexp _ _ (by norm_num))
    have := mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg h𝔪0.le (-(1 / 2 : ℝ)))
    linarith
  have h3 : V * Real.exp (-(𝔪 ^ (-(0.21 : ℝ))) ^ 2 /
      (2 * (3 * C₂ * Λ * 𝔪 ^ (-(1 / 2 : ℝ))))) ≤ 𝔪 ^ (-(DS + 2)) := by
    calc _ ≤ 𝔪 ^ (2 * CL) * 𝔪 ^ (-(2 * CL + DS + 2)) :=
          mul_le_mul hV2 h2 (Real.exp_pos _).le (by positivity)
      _ = 𝔪 ^ (-(DS + 2)) := by rw [← Real.rpow_add h𝔪0]; congr 1; ring
  set p := 𝔪 ^ (-(DS + 2)) with hp
  have hp0 : 0 < p := by positivity
  have hC4 : 0 ≤ 300 * C₁ ^ 4 := by positivity
  have h4 : 300 * C₁ ^ 4 * V ^ (-(DS + 1 + 1)) + 2 * V *
      Real.exp (-(𝔪 ^ (-(0.21 : ℝ))) ^ 2 / (2 * (3 * C₂ * Λ * 𝔪 ^ (-(1 / 2 : ℝ))))) ≤
      (300 * C₁ ^ 4 + 2) * p := by
    have := mul_le_mul_of_nonneg_left h1 hC4
    linarith
  have h5 : (Λ + 1) * ((300 * C₁ ^ 4 + 2) * p) ≤ 𝔪 ^ (-(DS + 1)) := by
    have a1 : Λ + 1 ≤ 2 * Λ ^ 2 := by nlinarith
    calc _ ≤ 2 * Λ ^ 2 * ((300 * C₁ ^ 4 + 2) * p) :=
          mul_le_mul_of_nonneg_right a1 (by positivity)
      _ = 2 * (300 * C₁ ^ 4 + 2) * Λ ^ 2 * p := by ring
      _ ≤ 𝔪 ^ (0.001 : ℝ) * p :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hK2 hΛ2.le).trans hK) hp0.le
      _ = 𝔪 ^ (0.001 + -(DS + 2)) := (Real.rpow_add h𝔪0 _ _).symm
      _ ≤ _ := hexp _ _ (by linarith)
  have h6 : 𝔪 ^ (-DS) = 𝔪 * 𝔪 ^ (-(DS + 1)) := by
    nth_rw 2 [← Real.rpow_one 𝔪]
    rw [← Real.rpow_add h𝔪0]; congr 1; ring
  have h7 : 0 < 𝔪 ^ (-(DS + 1)) := by positivity
  have h8 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ Λ + 1)
  rw [h6]
  nlinarith

omit [NeZero l] in
/-- `h(E) ≤ 1 + log 𝔪` for the height of §1 at size `𝔪`. -/
private theorem tcm_height {𝔪 E : ℝ} (h𝔪 : 1 ≤ 𝔪) : heightFn 𝔪 E ≤ 1 + Real.log 𝔪 := by
  unfold heightFn
  have h0 : 0 < 𝔪 := by linarith
  have h1 : 0 < |E| + 1 / 𝔪 := by positivity
  have h2 : 1 / (|E| + 1 / 𝔪) ≤ 𝔪 := by
    rw [div_le_iff₀ h1]
    have : 𝔪 * (|E| + 1 / 𝔪) = 𝔪 * |E| + 1 := by field_simp
    rw [this]
    linarith [mul_nonneg h0.le (abs_nonneg E)]
  have h3 := Real.log_le_log (by positivity) h2
  linarith [max_le (Real.log_nonneg h𝔪) h3]

omit [NeZero l] in
/-- `4c₀ ≤ 1` for `c₀ = γ²Y³`, `γ = 1/𝔪`, once `4Y ≤ 𝔪^{0.001}`. -/
private theorem tcm_c0_le {𝔪 Y : ℝ} (h𝔪 : 1 ≤ 𝔪) (hY0 : 0 < Y) (hY : 4 * Y ≤ 𝔪 ^ (0.001 : ℝ)) :
    4 * ((1 / 𝔪) ^ 2 * Y ^ 3) ≤ 1 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h1 : 𝔪 ^ (0.001 : ℝ) ≤ 𝔪 ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h𝔪 (by norm_num)
  set w := 𝔪 ^ (1 / 2 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow h𝔪 (by norm_num)
  have hw2 : w ^ 2 = 𝔪 := by
    rw [hw, ← Real.sqrt_eq_rpow, Real.sq_sqrt h𝔪0.le]
  have h2 : Y ≤ w := by linarith
  have h3 : 4 * Y ^ 3 ≤ 𝔪 ^ 2 := by
    calc 4 * Y ^ 3 = 4 * Y * Y ^ 2 := by ring
      _ ≤ w * w ^ 2 := mul_le_mul (by linarith) (pow_le_pow_left₀ hY0.le h2 2) (by positivity)
          (by positivity)
      _ ≤ w * w ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by norm_num))
          (by positivity)
      _ = 𝔪 ^ 2 := by rw [← hw2]; ring
  rw [one_div, inv_pow, ← mul_assoc, mul_comm 4, mul_assoc, ← div_eq_inv_mul,
    div_le_one (by positivity)]
  exact h3

/-! ### The comparison -/

/-- The bounds (19.4) [ts:flow] at the nodes of the run, off the events of the expansions: at a
node `k ≤ n` whose earlier nodes satisfy the conditions of §19.2, these conditions and (19.4)
hold. -/
private theorem tcm_core (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ (E : ℝ) (m : ℂ), TsNodeFrame L 𝔪 𝔪 E m c C → freeJ0 L 𝔪 E m ≤ 𝔟 ^ (0.0031 : ℝ) →
    TsGapOrig L 𝔪 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∃ Bad : Set (GridSpace (Site L) n Ωs), (gridMeasure P).real Bad ≤ 𝔪 ^ (-DS) ∧
      ∀ ω ∉ Bad, ∀ k ≤ n, (∀ j < k, TsNode true E 𝔪 𝔟 c ρ m g ω j) →
        TsNode true E 𝔪 𝔟 c ρ m g ω k ∧ ∀ Ca : ℝ, 4 / min 1 c ≤ Ca →
          TsFlowAt (tsDk E 𝔪 ρ m g ω k) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
            m (gridTime g k) 𝔪 𝔟 Ca (bSum g (tsDk E 𝔪 ρ m g ω) k) := by
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨C₃, Ag₁, 𝔪r, hC₃, hrun⟩ := tsCompareSteps_run c C hc hC CL (DS + 1) Ab aρ hCL
    (by linarith) hAb haρ
  obtain ⟨C₁, A₁, C₂, 𝔪e, hC₁, hA₁, hC₂, hev⟩ := tcm_K_event c C CL aρ hc hC hCL haρ
  obtain ⟨C₂', 𝔪d, hC₂', hdrift⟩ := tsNode_drift c C CL aρ hc hC hCL haρ
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * C + 3 * C₃ + 2 * (3 * C₃ + C₂' * C₃ + 3 * C₂' + 28) +
    6 * C₂ * (2 * CL + DS + 2) + 2 * (300 * C₁ ^ 4 + 2) := ⟨_, rfl⟩
  have hK1 : 0 < 2 * (3 * C₃ + C₂' * C₃ + 3 * C₂' + 28) := by positivity
  have hK2 : 0 < 6 * C₂ * (2 * CL + DS + 2) := mul_pos (by positivity) (by linarith)
  have hK3 : 0 < 2 * (300 * C₁ ^ 4 + 2) := by positivity
  obtain ⟨𝔪l, hlarge⟩ := tcm_large K
  refine ⟨max Ag₁ (max (8 * (A₁ + 2) + 2 * (DS + 1) + 40) 1), max 𝔪r (max 𝔪e (max 𝔪d 𝔪l)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L _ heven hl hlC E m hfr hJ hO n Ωs _ P _ g hT hmesh ρ
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪r, h𝔪e, h𝔪d, h𝔪l⟩ := h𝔪
  obtain ⟨hKx, h𝔪2, hΛ1, h19⟩ := hlarge 𝔪 h𝔪l
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  set Λ := Real.log 𝔪 with hΛ
  set V : ℝ := (L : ℝ) ^ 2 with hV
  have hVm : 𝔪 ≤ V := by
    have h1 : 𝔪 ≤ 𝔪 ^ 7 := le_self_pow₀ h𝔪1 (by norm_num)
    have h2 : 𝔪 ≤ (L : ℝ) := h1.trans hl
    exact h2.trans (le_self_pow₀ (h𝔪1.trans h2) (by norm_num))
  have hV1 : 1 ≤ V := h𝔪1.trans hVm
  have hV0 : 0 < V := by linarith
  have hV2 : V ≤ 𝔪 ^ (2 * CL) := by
    calc V ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
      _ = 𝔪 ^ (2 * CL) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]; congr 1; ring
  -- the free root
  have hroot := hfr.2.2.2.1
  have hR := hfr.2.2.2.2.1
  have hY0 : 0 < m.im := lt_of_lt_of_le (mul_pos hc (by linarith [Defs_one_le_heightFn 𝔪 E]))
    hR.2.1
  have hYC : m.im ≤ 2 * C * Λ := by
    refine hR.2.2.1.trans ?_
    calc C * heightFn 𝔪 E ≤ C * (2 * Λ) :=
          mul_le_mul_of_nonneg_left (by linarith [tcm_height (E := E) h𝔪1]) hC.le
      _ = _ := by ring
  have hΛΛ : Λ ≤ Λ ^ 2 := by nlinarith
  have h8C : 8 * C * Λ ≤ 𝔪 ^ (0.001 : ℝ) := by
    refine le_trans ?_ hKx
    calc 8 * C * Λ ≤ 8 * C * Λ ^ 2 := mul_le_mul_of_nonneg_left hΛΛ (by positivity)
      _ ≤ K * Λ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc4 := tcm_c0_le h𝔪1 hY0 (by linarith)
  obtain ⟨cg, Cg, hcg, hFG⟩ := tsEvent_freeGap hc h𝔪1 hY0 hO hfr.2.2.2.2.2
  set d0 := clData (l := L) E (1 / 𝔪) m.im (0, 0) (fun _ => m) with hd0
  set c₀ := d0.β / d0.m with hc₀
  -- the grid
  obtain ⟨hs0, hmesh0, hΔ0, hΔm, hΔs, hsmono, hsb⟩ := lateSteps_grid g
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h
    have := Real.rpow_le_one h𝔟.le (not_lt.1 h) (by linarith : 0 ≤ Ab)
    linarith
  have hTΛ : g.time (Fin.last n) ≤ Λ := by
    have h1 : Real.log 𝔟 ≤ Real.log 2 + Λ := by
      rw [hΛ, ← Real.log_mul (by norm_num) h𝔪0.ne']
      exact Real.log_le_log h𝔟 h𝔟2
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : 0 ≤ Real.log 𝔟 := Real.log_nonneg h𝔟1.le
    rw [hT]
    have : dExp * Real.log 𝔟 ≤ 1 / 2 * Real.log 𝔟 :=
      mul_le_mul_of_nonneg_right (by norm_num [dExp]) h3
    linarith
  have hsΛ : ∀ j, gridTime g j ≤ Λ := fun j => (hsb j).2.trans hTΛ
  have hmc : ∀ A, A ≤ max Ag₁ (max (8 * (A₁ + 2) + 2 * (DS + 1) + 40) 1) → g.MeshCond V A :=
    fun A hA => le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg hA))
  have hneg : ∀ a : ℝ, 1 ≤ a → V ^ (-a) ≤ 𝔪 ^ (-(1 : ℝ)) := fun a ha =>
    (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg ha)).trans
      (Real.rpow_le_rpow_of_nonpos h𝔪0 hVm (by norm_num))
  have hmesh1 : g.mesh ≤ 𝔪 ^ (-(1 : ℝ)) :=
    (hmc 1 ((le_max_right _ _).trans (le_max_right _ _))).trans (hneg 1 le_rfl)
  have hmeshle : g.mesh ≤ 1 :=
    hmesh1.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num))
  -- the rates
  set b₀ := 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * (dExp * Real.log 𝔟))) * (m.im / 𝔪) with hb₀
  have hb0 : 0 ≤ b₀ := by positivity
  have hb : b₀ ≤ 𝔪 ^ (-(0.995 : ℝ)) := tcm_b0 h𝔪1 h𝔟 h𝔟2 hY0 hYC h8C
  obtain ⟨hrν, hrQ, hrK, hrσ⟩ := tcm_rates h𝔪2 hΛ1 hKx hb0 hb hC₂ hC₂' hC₃ (by linarith)
    (by linarith)
  obtain ⟨htν, htQ, hnode, Bad₁, hP₁, hBad₁⟩ := hrun 𝔪 𝔟 h𝔪r h𝔟 h𝔟2 h𝔪𝔟 𝔪 L heven hl hlC E m hfr
    hJ n Ωs P g hT.le (hmc _ (le_max_left _ _))
  have htf : ∀ (ω : GridSpace (Site L) n Ωs) j, TsNode true E 𝔪 𝔟 c ρ m g ω j →
      TsNode false E 𝔪 𝔟 c ρ m g ω j := fun ω j h =>
    ⟨h.1, h.2.1, h.2.2.1, fun h' => by cases h'⟩
  -- the reference forms
  have hUfacts := fun r hr => refU_facts 𝔪 h𝔪0 L E m cg Cg hcg hroot hFG r hr
  have hUlow : ∀ r : ℝ, 0 ≤ r → ∀ f : Site L → ℝ, offConst *ᵥ f = f →
      f ⬝ᵥ f ≤ f ⬝ᵥ (refU d0.Lap c₀ r *ᵥ f) := fun r hr f hf =>
    tcm_refU_low h𝔪0 hcg hroot hFG hY0 hc4 hr hf
  have hSW : ∀ i : ℕ, ∃ S W : Matrix (Site L) (Site L) ℝ, Sᵀ = S ∧ Wᵀ = W ∧
      S * S = refU d0.Lap c₀ ((i : ℝ) + 1) ∧ W * W = refL d0.Lap c₀ ((i : ℝ) + 1) ∧
      S * W = offConst ∧ W * constProj = 0 ∧ ∀ a b, |W a b| ≤ 1 := fun i => by
    have hi : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    obtain ⟨hUT, hU0, hUP, hUd⟩ := hUfacts _ hi
    obtain ⟨S, W, hST, hWT, hSS, hWW, hSWo, -, hWP⟩ := offConst_sqrt hUT hU0 hUP hUd
    exact ⟨S, W, hST, hWT, hSS, hWW, hSWo, hWP, tcm_W_entry hUT hUP (hUlow _ hi) hWT hWW⟩
  choose S W hST hWT hSS hWW hSWo hWP hW1 using hSW
  -- the events of the expansions
  have hσ0 : 0 < 3 * C₂ * Λ * 𝔪 ^ (-(1 / 2 : ℝ)) := by positivity
  have hevi := fun i : ℕ => hev 𝔪 h𝔪e L heven hl hlC E m hfr hO n Ωs P g hTΛ (DS + 1)
    (by linarith) (hmc _ ((le_max_left _ _).trans (le_max_right _ _))) 𝔟 b₀ hb0
    (fun ω j h => (hnode ω j (htf ω j h)).1) ((i : ℝ) + 1) (W i) (hWT i) (hWW i) (hWP i) (hW1 i)
    (Real.sqrt (3 * C₂ * Λ * 𝔪 ^ (-(1 / 2 : ℝ)))) (𝔪 ^ (-(0.21 : ℝ))) (Real.sqrt_pos.2 hσ0)
    (by positivity) (by
      rw [Real.sq_sqrt hσ0.le]
      exact (mul_le_mul_of_nonneg_left hTΛ (by positivity)).trans hrσ)
  choose Bad₂ hP₂ hBad₂ using hevi
  set Nr := ⌊Λ⌋₊ + 1 with hNr
  have hNrΛ : (Nr : ℝ) ≤ Λ + 1 := by
    rw [hNr]; push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ Λ)]
  have hG : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  refine ⟨Bad₁ ∪ ⋃ i ∈ Finset.range Nr, Bad₂ i, ?_, ?_⟩
  · set q := 300 * C₁ ^ 4 * V ^ (-(DS + 1 + 1)) + 2 * V * Real.exp (-(𝔪 ^ (-(0.21 : ℝ))) ^ 2 /
      (2 * (3 * C₂ * Λ * 𝔪 ^ (-(1 / 2 : ℝ))))) with hq
    have hq0 : 0 ≤ q := by positivity
    have hPi : ∀ i ∈ Finset.range Nr, (gridMeasure P).real (Bad₂ i) ≤ q := fun i _ => by
      have h := hP₂ i
      rw [Real.sq_sqrt hσ0.le] at h
      exact h
    have hU : (gridMeasure P).real (⋃ i ∈ Finset.range Nr, Bad₂ i) ≤ (Λ + 1) * q := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hPi).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hNrΛ hq0
    have hun := tcm_union (V := V) (C₁ := C₁) (CL := CL) h𝔪2 hΛ1 hKx hC₂ hDS
      (by linarith) (by linarith) hVm hV2
    rw [← hq] at hun
    refine (measureReal_union_le _ _).trans ?_
    linarith
  intro ω hω k hk hprev
  have hω1 : ω ∉ Bad₁ := fun h => hω (Or.inl h)
  have hω2 : ∀ i < Nr, ω ∉ Bad₂ i := fun i hi h =>
    hω (Or.inr (Set.mem_biUnion (Finset.mem_range.2 hi) h))
  obtain ⟨a1, a2, a3, a4, a5⟩ := hBad₁ ω hω1 k hk fun j hj => htf ω j (hprev j hj)
  set δ := C₃ * Λ ^ 2 * Real.sqrt b₀ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hs0' := (hsb k).1
  -- the inverse form at the node
  set e := C₂' * (C₃ * Λ * Real.sqrt b₀ + (b₀ ^ (2 / 3 : ℝ) + b₀) + 𝔪 ^ (-(1 / 2 : ℝ))) with he
  have he0 : 0 ≤ e := by positivity
  have hy : ∀ j < k, ∀ x, |(tsDk E 𝔪 ρ m g ω j).y x - 1| ≤ δ := fun j hj x => by
    have h := (hBad₁ ω hω1 j (hj.le.trans hk) fun i hi => htf ω i (hprev i (hi.trans hj))).2.2.1
    have e1 : (tsDk E 𝔪 ρ m g ω j).y x - 1 =
        ((tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ)).im := by
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY0.ne']
      rfl
    rw [e1]
    refine (Complex.abs_im_le_norm _).trans (le_trans ?_ h)
    exact le_ciSup (f := fun x => ‖(tsDk E 𝔪 ρ m g ω j).ν x - m / (m.im : ℂ)‖)
      (Set.finite_range _).bddAbove x
  obtain ⟨i, hi, hki, hik⟩ : ∃ i < Nr, gridTime g k ≤ (i : ℝ) + 1 ∧
      (i : ℝ) + 1 ≤ gridTime g k + 1 :=
    ⟨⌊gridTime g k⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (hsΛ k)),
      (Nat.lt_floor_add_one _).le, by linarith [Nat.floor_le hs0']⟩
  have hη : ∀ f : Site L → ℝ, offConst *ᵥ f = f →
      |f ⬝ᵥ (offConstInv (tsDk E 𝔪 ρ m g ω k).Lap *ᵥ f) -
        f ⬝ᵥ (refU d0.Lap c₀ (gridTime g k) *ᵥ f)| ≤
      𝔪 ^ (-(0.19 : ℝ)) / 2 * (f ⬝ᵥ (refU d0.Lap c₀ (gridTime g k) *ᵥ f)) := fun f hf => by
    have h := tcm_Kcmp h𝔪0 hcg hroot hFG hY0 (by positivity : 0 ≤ ρ) g hmeshle ω k hδ0 htν he0
      (by positivity : 0 ≤ 𝔪 ^ (-(0.21 : ℝ)) + 2 * V ^ (-3 : ℝ))
      (hBad₁ ω hω1 0 (Nat.zero_le _) fun j hj => absurd hj (Nat.not_lt_zero j)).1 hy f hf
      (fun j hj => by
        have hN := hprev j hj
        have hd := (hdrift 𝔪 h𝔪d 𝔪 L heven hl hlC E m hfr (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (hsb j).1 (hsΛ j) hN.2.1).2.2.2.2.2 hO
          (hN.2.2.2 rfl)
        refine ⟨_, ?_, hd.1, hd.2.1⟩
        obtain ⟨b1, b2⟩ := hnode ω j (htf ω j hN)
        have hε0 : 0 ≤ (tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m :=
          tsEvent_eps_nonneg hγ.le hY0.le _ _
        have b3 := Real.rpow_le_rpow hε0 b1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have b4 : supNorm (tsDk E 𝔪 ρ m g ω j).v +
            Real.sqrt ((tsDk E 𝔪 ρ m g ω j).J 0 / (tsDk E 𝔪 ρ m g ω j).m) ≤
              C₃ * Λ * Real.sqrt b₀ := by
          refine le_trans ?_ b2
          unfold bQty
          linarith [tsEvent_opNorm_nonneg (tsDk E 𝔪 ρ m g ω j).Vc]
        refine mul_le_mul_of_nonneg_left ?_ hC₂'.le
        exact add_le_add (add_le_add b4 (add_le_add b3 b1)) le_rfl)
      ((i : ℝ) + 1) (S i) (W i) hki hik (hST i) (hWT i) (hSS i) (hSWo i)
      (hBad₂ i ω (hω2 i hi) k hk hki hprev)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ((Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _ : (0 : ℝ) ≤ f ⬝ᵥ f).trans (hUlow _ hs0' f hf)))
    refine le_trans ?_ (hrK g.mesh (V ^ (-3 : ℝ)) hmesh1 (hneg 3 (by norm_num)))
    have := mul_le_mul_of_nonneg_right (hsΛ k) he0
    linarith
  obtain ⟨hUT, hU0, hUP, hUd⟩ := hUfacts _ hs0'
  have hRL0 : LoewnerLe 0 (refL d0.Lap c₀ (gridTime g k)) :=
    lateSteps_refL_nonneg h𝔪0 hcg hroot hFG hs0'
  have hLT : (tsDk E 𝔪 ρ m g ω k).Lapᵀ = (tsDk E 𝔪 ρ m g ω k).Lap :=
    tcm_lapT E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
  have hLP : (tsDk E 𝔪 ρ m g ω k).Lap * constProj = 0 :=
    tcm_lapP (q := (gridX g (1 / 𝔪) k ω, gridTime g k)) hγ hY0 a2
  have hη0 : 0 ≤ 𝔪 ^ (-(0.19 : ℝ)) / 2 := by positivity
  have hinv := tcm_invert (U := refU d0.Lap c₀ (gridTime g k)) (Lp := (tsDk E 𝔪 ρ m g ω k).Lap)
    (h𝔪2.trans hVm) hUT hU0 hUP hUd hLT hLP (hUlow _ hs0') hRL0 hη0 (by linarith) hη
  rw [mul_div_cancel₀ _ (two_ne_zero)] at hinv
  have hlo : LoewnerLe ((1 - 𝔪 ^ (-(0.19 : ℝ))) • refL d0.Lap c₀ (gridTime g k))
    (tsDk E 𝔪 ρ m g ω k).Lap := hinv.1
  have hhi : LoewnerLe (tsDk E 𝔪 ρ m g ω k).Lap
    ((1 + 𝔪 ^ (-(0.19 : ℝ))) • refL d0.Lap c₀ (gridTime g k)) := hinv.2
  -- the conditions at the node
  have hcs0 : 0 < min 1 c := lt_min one_pos hc
  have hQop : OpNormLe (analyticQ (tsDk E 𝔪 ρ m g ω k).G (tsDk E 𝔪 ρ m g ω k).β -
      refQ (analyticQ d0.G d0.β) (gridTime g k)) (min 1 c / 8) :=
    tsEvent_op_mono (by positivity) htQ a4
  have hJk : (tsDk E 𝔪 ρ m g ω k).J 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k) := by
    have : 0 ≤ 𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * gridTime g k) := by positivity
    linarith
  have hNk : TsNode true E 𝔪 𝔟 c ρ m g ω k := by
    refine ⟨a1, ⟨a2, a3.trans htν, hQop⟩, hJk, fun _ => ⟨a2, a3.trans htν, hQop, ?_, ?_⟩⟩
    · exact fun f => (stb_smul_mono hRL0 (by linarith) f).trans (hlo f)
    · exact fun f => (hhi f).trans (stb_smul_mono hRL0 (by linarith) f)
  refine ⟨hNk, fun Ca hCa => ?_⟩
  obtain ⟨b1, b2⟩ := hnode ω k (htf ω k hNk)
  have hexp : ∀ x y : ℝ, x ≤ y → 𝔪 ^ x ≤ 𝔪 ^ y := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_le h𝔪1 hxy
  have hsum : bSum g (tsDk E 𝔪 ρ m g ω) k ≤ δ := by
    calc bSum g (tsDk E 𝔪 ρ m g ω) k ≤ ∑ j ∈ Finset.range k,
          (gridTime g (j + 1) - gridTime g j) * (C₃ * Λ * Real.sqrt b₀) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (hnode ω j (htf ω j (hprev j (Finset.mem_range.1 hj)))).2 (hΔ0 j)
      _ = gridTime g k * (C₃ * Λ * Real.sqrt b₀) := by rw [← Finset.sum_mul, hΔs]
      _ ≤ Λ * (C₃ * Λ * Real.sqrt b₀) := mul_le_mul_of_nonneg_right (hsΛ k) (by positivity)
      _ = δ := by rw [hδ]; ring
  have hbk : bQty (tsDk E 𝔪 ρ m g ω k) ≤ δ := by
    refine b2.trans ?_
    calc C₃ * Λ * Real.sqrt b₀ ≤ C₃ * Λ ^ 2 * Real.sqrt b₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛΛ hC₃.le) (Real.sqrt_nonneg _)
      _ = δ := rfl
  obtain ⟨hI, hIn⟩ := tcm_refQ_inv h𝔪0 hc hcg hroot hY0 hFG (fun ξ => (hfr.2.2.2.2.2 ξ).1) hs0'
  have hmul : 2 / min 1 c * (min 1 c / 8) = 1 / 4 := by field_simp; norm_num
  obtain ⟨hI1, hI2⟩ := tcm_inv_perturb (by positivity) (by positivity) (by rw [hmul]; norm_num)
    hI hIn hQop
  refine ⟨hJk, b1.trans (hb.trans (hexp _ _ (by norm_num))), ?_, hI1, ?_, ?_, hlo, hhi⟩
  · refine le_trans ?_ hrν
    linarith
  · refine tsEvent_op_mono (div_nonneg (by positivity) (by rw [hmul]; norm_num)) ?_ hI2
    refine le_trans ?_ hCa
    rw [hmul, div_div, div_le_div_iff₀ (by positivity) hcs0]
    linarith
  · exact (tsEvent_opNorm_le_iff _ (by positivity)).2
      (tsEvent_op_mono (by positivity) hrQ a4)

/-- (19.4) [ts:flow] on `[0, s₀]` at `γ = 1/𝔪`: on the window (19.1) [ts:range] with the free
estimates, outside probability `𝔪^{−D_*}` the stop of §19.2 (with the form conditions) is not
reached at any node `k ≤ n` and (19.4) holds at every node, for every `C_a ≥ C_a⁰`. -/
theorem ts_compare (κ c C : ℝ) (hκ : 0 < κ ∧ κ < 4) (hc : 0 < c) (hC : 0 < C) :
    ∃ Ca₀ : ℝ, 0 < Ca₀ ∧ ∀ CL DS Ab aρ : ℝ, 7 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∃ Ag 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    ∀ Ca : ℝ, Ca₀ ≤ Ca →
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | tsNodeStop true E 𝔪 𝔟 c ρ m g ω ≤ n ∨
      ∃ k : ℕ, k ≤ n ∧ ¬ TsFlowAt (tsDk E 𝔪 ρ m g ω k) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
        m (gridTime g k) 𝔪 𝔟 Ca (bSum g (tsDk E 𝔪 ρ m g ω) k)} ≤ 𝔪 ^ (-DS) := by
  refine ⟨4 / min 1 c, div_pos (by norm_num) (lt_min one_pos hc), ?_⟩
  intro CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨Ag, 𝔪₀, hcore⟩ := tcm_core c C hc hC CL DS Ab aρ hCL hDS hAb haρ
  refine ⟨Ag, max 𝔪₀ 1, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L _ hev hl hlC E hE m hm hfree n Ωs _ P _ g hT hmesh ρ Ca hCa
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    simpa using Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
  obtain ⟨hR, hA, hJ⟩ := hfree.2 𝔪 h13 le_rfl m hm
  have hfr : TsNodeFrame L 𝔪 𝔪 E m c C :=
    ⟨h13, le_rfl, hE.2.trans (by linarith [hκ.1]), hm, hR, hA⟩
  obtain ⟨Bad, hP, hBad⟩ := hcore 𝔪 𝔟 ((le_max_left _ _).trans h𝔪) h𝔟 h𝔟2 h𝔪𝔟 L hev hl hlC E m
    hfr hJ hfree.1 n Ωs P g hT hmesh
  have hG : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono fun ω hω => ?_) hP
  by_contra hnot
  have hall : ∀ k, k ≤ n → TsNode true E 𝔪 𝔟 c ρ m g ω k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      exact (hBad ω hnot k hk fun j hj => ih j hj (hj.le.trans hk)).1
  rcases hω with hω | ⟨k, hk, hω⟩
  · have := ((tsNodeStop_isStopIdx true E 𝔪 𝔟 c ρ m g).2 ω).2 hall
    omega
  · exact hω ((hBad ω hnot k hk fun j hj => hall j (hj.le.trans hk)).2 Ca hCa)

end Anderson2D.PathWarm
