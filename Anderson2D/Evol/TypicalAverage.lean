module

public import Anderson2D.Evol.TypicalStop

/-!
# The spatial average and the column drift of §13.6

The first assertion of (13.25) at a positive root, the second for the coefficients stopped at a
translation-invariant stop, and (13.26) for a translation-invariant event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Norms in `μ` -/

/-- `‖f‖_{2,μ}² = η∑|f|²`. -/
private theorem ta_mu2 {η : ℝ} (hη : 0 ≤ η) (f : Site l → ℂ) :
    muNorm l η 2 f ^ 2 = η * ∑ x, ‖f x‖ ^ 2 := by
  rw [muNorm]
  simp only [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `‖f‖_{q,μ} ≥ 0` for `η ≥ 0`. -/
private theorem ta_mu_nonneg {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (f : Site l → ℂ) :
    0 ≤ muNorm l η q f :=
  Real.rpow_nonneg (mul_nonneg hη (Finset.sum_nonneg fun x _ => by positivity)) _

/-- The norm `‖f‖_{q,μ}` of a translated vector. -/
private theorem ta_mu_shift (η q : ℝ) (f : Site l → ℂ) (a : Site l) :
    muNorm l η q (fun j => f (j + a)) = muNorm l η q f := by
  unfold muNorm
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun j => rfl

/-! ### Borel measurability of the drift -/

/-- Complex matrix inversion is Borel. -/
private theorem ta_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

omit [NeZero l] in
/-- An entry of a Borel matrix function is Borel. -/
private theorem ta_meas_entry {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) (a b : Site l) :
    Measurable fun q => M q a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

omit [NeZero l] in
/-- A matrix function with Borel entries is Borel. -/
private theorem ta_meas_of {α : Type*} [MeasurableSpace α] {f : α → Site l → Site l → ℂ}
    (h : ∀ a b, Measurable fun q => f q a b) : Measurable fun q => (of (f q) : Matrix _ _ ℂ) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => h a b

/-- The product of Borel matrix functions is Borel. -/
private theorem ta_meas_mul {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q * B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_mul.measurable2 hA hB

/-- The difference of Borel matrix functions is Borel. -/
private theorem ta_meas_sub {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q - B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_sub.measurable2 hA hB

/-- `𝒵` of (13.21) [cl:physical] is a Borel function of the resolvent and the field, at fixed
`𝔪` and `β`. -/
private theorem ta_physZ_measurable {α : Type*} [MeasurableSpace α] (N β Y : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) :
    Measurable fun q => physZ (⟨N, β, G q, ν q⟩ : RespData l) Y := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  set d : α → RespData l := fun q => ⟨N, β, G q, ν q⟩ with hd
  change Measurable fun q => physZ (d q) Y
  have hGd : Measurable fun q => (d q).G := hG
  have hm : ∀ q, (d q).m = N := fun q => rfl
  have hβ : ∀ q, (d q).β = β := fun q => rfl
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm, hβ]
    exact measurable_const.mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply, hβ]
    have := ta_meas_entry hGd a b
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hCm : Measurable fun q => (d q).C := ta_meas_of hC
  have hQd : Measurable fun q => (d q).Qd := by
    refine ta_meas_of fun a b => ?_
    simp only [hβ]
    have := ta_meas_entry hGd a b
    have := hy a
    have := hy b
    fun_prop
  have hS : Measurable fun q => (d q).S := ta_meas_inv (ta_meas_sub measurable_const hQd)
  have hZ : ∀ j, Measurable fun q => (d q).Zdir j := fun j => by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.Zdir, hm]
    split_ifs
    · have := hmass j
      fun_prop
    · exact measurable_const
  have hu : ∀ j, Measurable fun q => (d q).u j := fun j => by
    simp only [RespData.u]
    exact ((Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      ((ta_meas_mul hS hQd).prodMk (hZ j))).neg
  have hdiag : ∀ {w : α → Site l → ℂ}, Measurable w → Measurable fun q => diagonal (w q) :=
    fun hw => (continuous_id.matrix_diagonal).measurable.comp hw
  have hB : Measurable fun q => (d q).B := by
    simp only [RespData.B]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ta_meas_sub (ta_meas_sub
      (ta_meas_mul (ta_meas_mul (hdiag (hu j)) hCm) (hdiag (hu j)))
      (ta_meas_mul (ta_meas_mul (hdiag (hZ j)) hCm) (hdiag (hu j))))
      (ta_meas_mul (ta_meas_mul (hdiag (hu j)) hCm) (hdiag (hZ j)))
  have hgd : Measurable fun q => (d q).gd := by
    refine measurable_pi_iff.mpr fun a => ?_
    simp only [RespData.gd, hm]
    have := ta_meas_entry (ta_meas_mul (ta_meas_mul hCm hB) hCm) a a
    have := hmass a
    fun_prop
  have hv : Measurable fun q => (d q).v := by
    simp only [RespData.v]
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hS.prodMk hgd)
  have hAQ : Measurable fun q => analyticQ (d q).G (d q).β := by
    refine ta_meas_of fun a b => ?_
    simp only [hβ]
    have := ta_meas_entry hGd a b
    fun_prop
  have hPS : Measurable fun q => physS (d q) := ta_meas_inv (ta_meas_sub measurable_const hAQ)
  have hZ0 : Measurable fun q => physZ0 (d q) Y := by
    simp only [physZ0]
    refine (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp ?_
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
    have h1 := ta_meas_entry hGd a b
    have h2 := ta_meas_entry (ta_meas_sub (B := fun _ => (1 : Matrix (Site l) (Site l) ℂ))
      (ta_meas_mul hPS hPS) measurable_const) a b
    exact h1.mul h2
  have hW : Measurable fun q => fun a => (((d q).y a / Y : ℝ) : ℂ) * (d q).v a := by
    refine measurable_pi_iff.mpr fun a => ?_
    have := hy a
    have := (measurable_pi_apply a).comp hv
    fun_prop
  simp only [physZ]
  exact continuous_add.measurable2 hZ0 (hdiag hW)

section Grid

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at node `k` is Borel. -/
private theorem ta_gridX_measurable (g : GridNodes n) (γ : ℝ) (k : ℕ) :
    Measurable (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ k ω x) := by
  refine measurable_pi_iff.mpr fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i x) := by fun_prop
    exact hi.const_mul _
  · exact measurable_const

/-- The resolvent `G̃` and the field `ν` at node `k` are Borel. -/
private theorem ta_data_measurable (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) ∧
      Measurable (fun ω : GridSpace (Site l) n Ωs => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) := by
  have hX := ta_gridX_measurable (Ωs := Ωs) (l := l) g (1 / 𝔪) k
  have hν := ((rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k).2).mono
    (gridPast_le k) le_rfl
  have hP : Continuous fun q : (Site l → ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1) E (remVar (1 / 𝔪) (gridTime g k)) q.2 := by
    simp only [fieldPencil, respHam]
    fun_prop
  have e : (fun ω : GridSpace (Site l) n Ωs => (typData E 𝔪 ρ m g ω k).G) =
      fun ω => (fieldPencil (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0))⁻¹ := by
    funext ω
    rfl
  rw [e]
  refine ⟨ta_meas_inv ?_, hν⟩
  exact Continuous.measurable2 (c := fun (Z : Site l → ℝ) (ν : Site l → ℂ) =>
    fieldPencil (respHam Z) E (remVar (1 / 𝔪) (gridTime g k)) ν) hP hX hν

/-- The drift `D₁` at node `k` is Borel. -/
private theorem ta_drift_measurable (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    Measurable fun ω : GridSpace (Site l) n Ωs => typDrift E 𝔪 ρ m g ω k := by
  obtain ⟨hG, hν⟩ := ta_data_measurable (Ωs := Ωs) (l := l) E 𝔪 ρ m g k
  have hZ := ta_physZ_measurable 𝔪 (remVar (1 / 𝔪) (gridTime g k)) m.im hG hν
  exact (continuous_const_smul _).measurable.comp (ta_meas_mul (ta_meas_mul hG hZ) hG)

/-- The site shift is a measurable embedding. -/
private theorem ta_shift_emb (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (a : Site l) : MeasurableEmbedding (siteShift (n := n) (Ωs := Ωs) a) := by
  have h1 := (siteShift_measurePreserving (n := n) P a).measurable
  have h2 := (siteShift_measurePreserving (n := n) P (-a)).measurable
  exact (MeasurableEquiv.mk ⟨siteShift a, siteShift (-a), fun ω => by simp [siteShift],
    fun ω => by simp [siteShift]⟩ h1 h2).measurableEmbedding

/-- Integrals are invariant under the site shift. -/
private theorem ta_shift_integral (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (a : Site l) (φ : GridSpace (Site l) n Ωs → ℝ) :
    ∫ ω, φ (siteShift a ω) ∂(gridMeasure P) = ∫ ω, φ ω ∂(gridMeasure P) :=
  (siteShift_measurePreserving P a).integral_comp (ta_shift_emb P a) φ

/-- Integrability is invariant under the site shift. -/
private theorem ta_shift_integrable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (a : Site l) (φ : GridSpace (Site l) n Ωs → ℝ) :
    Integrable (fun ω => φ (siteShift a ω)) (gridMeasure P) ↔ Integrable φ (gridMeasure P) :=
  (siteShift_measurePreserving P a).integrable_comp_emb (ta_shift_emb P a)

end Grid

/-- Weighted Cauchy–Schwarz: `(∑ w c)² ≤ (∑ w)(∑ w c²)` for `w ≥ 0`. -/
private theorem ta_wcs {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * c i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * c i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * c i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * c i) = w i * c i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * c i) ^ 2 = w i * c i ^ 2 := fun i => by
    rw [mul_pow, e2]
  simp only [e1, e2, e3] at h
  exact h

/-- (13.26): for a measurable translation-invariant event `A`, a node `k` and a
deterministic `f`, with `D₂` of `μ`-kernel `|(D₁)_ij|²` and `d'_i = ‖D₁e_i‖²_{2,μ}`,
`E[1_A‖D₂f‖²_{2,μ}] ≤ E[1_A (d'_0)²] ‖f‖²_{2,μ}`. -/
theorem typ_average {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    (E 𝔪 ρ : ℝ) (m : ℂ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (A : Set (GridSpace (Site l) n Ωs))
    (hA : MeasurableSet A) (hAs : ∀ a ω, siteShift a ω ∈ A ↔ ω ∈ A) (k : ℕ)
    (f : Site l → ℂ) :
    let η := 1 / 𝔪 * m.im
    let D : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ := fun ω =>
      typDrift E 𝔪 ρ m g ω k
    let d0 : GridSpace (Site l) n Ωs → ℝ := fun ω => muNorm l η 2 (fun j => D ω j 0) ^ 2
    let F : GridSpace (Site l) n Ωs → ℝ := fun ω =>
      muNorm l η 2 (muApply l η (of fun i j => ((‖D ω i j‖ ^ 2 : ℝ) : ℂ)) f) ^ 2
    Integrable (A.indicator fun ω => d0 ω ^ 2) (gridMeasure P) →
    Integrable (A.indicator F) (gridMeasure P) ∧
      ∫ ω, A.indicator F ω ∂(gridMeasure P) ≤
        (∫ ω, A.indicator (fun ω => d0 ω ^ 2) ω ∂(gridMeasure P)) * muNorm l η 2 f ^ 2 := by
  intro η D d0 F hint
  have hη : 0 ≤ η := by positivity
  set μ := gridMeasure (ι := Site l) P with hμ
  have hDs : ∀ (a : Site l) ω i j, D (siteShift a ω) i j = D ω (i + a) (j + a) :=
    fun a ω i j => by
      have := congrFun (congrFun (typDrift_shift E 𝔪 ρ m g a ω k).1 i) j
      simpa [D] using this
  have hDt : ∀ ω i j, D ω j i = D ω i j := fun ω i j =>
    congrFun (congrFun (typDrift_shift E 𝔪 ρ m g 0 ω k).2 i) j
  have hDm : Measurable D := ta_drift_measurable E 𝔪 ρ m g k
  have hDe : ∀ i j, Measurable fun ω => D ω i j := fun i j => ta_meas_entry hDm i j
  -- the column masses `d'_i` and their translation
  set c : GridSpace (Site l) n Ωs → Site l → ℝ := fun ω i => η * ∑ j, ‖D ω j i‖ ^ 2 with hc
  have hc0 : ∀ ω, d0 ω = c ω 0 := fun ω => ta_mu2 hη _
  have hcn : ∀ ω i, 0 ≤ c ω i := fun ω i => by positivity
  have hcs : ∀ (a : Site l) ω i, c (siteShift a ω) i = c ω (i + a) := fun a ω i => by
    simp only [hc, hDs]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun j => rfl
  have hrow : ∀ ω i, η * ∑ j, ‖D ω i j‖ ^ 2 = c ω i := fun ω i => by
    simp only [hc, hDt]
  have hcm : ∀ i, Measurable fun ω => c ω i := fun i =>
    measurable_const.mul (Finset.measurable_sum _ fun j _ => ((hDe j i).norm.pow_const 2))
  -- `G_j = η ∑_i d'_i |D_ij|²`
  set Gj : GridSpace (Site l) n Ωs → Site l → ℝ := fun ω j => η * ∑ i, c ω i * ‖D ω i j‖ ^ 2
    with hGj
  have hGn : ∀ ω j, 0 ≤ Gj ω j := fun ω j =>
    mul_nonneg hη (Finset.sum_nonneg fun i _ => mul_nonneg (hcn ω i) (sq_nonneg _))
  have hGm : ∀ j, Measurable fun ω => Gj ω j := fun j =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (hcm i).mul ((hDe i j).norm.pow_const 2))
  have hGs : ∀ (a : Site l) ω, Gj (siteShift a ω) 0 = Gj ω a := fun a ω => by
    simp only [hGj, hcs, hDs, zero_add]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun i => rfl
  have hGle : ∀ ω j, Gj ω j ≤ ∑ i, c ω i ^ 2 := fun ω j => by
    simp only [hGj, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : η * ‖D ω i j‖ ^ 2 ≤ c ω i := by
      rw [← hrow ω i]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => ‖D ω i j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)) hη
    have := mul_le_mul_of_nonneg_left h1 (hcn ω i)
    nlinarith
  have hGsum : ∀ ω, ∑ j, Gj ω j = ∑ i, c ω i ^ 2 := fun ω => by
    simp only [hGj, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← hrow]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the pointwise Cauchy–Schwarz bound
  have hF : ∀ ω, F ω ≤ η * ∑ j, ‖f j‖ ^ 2 * Gj ω j := fun ω => by
    have e : F ω = η * ∑ i, ‖muApply l η (of fun i j => ((‖D ω i j‖ ^ 2 : ℝ) : ℂ)) f i‖ ^ 2 :=
      ta_mu2 hη _
    rw [e]
    have hi : ∀ i, ‖muApply l η (of fun i j => ((‖D ω i j‖ ^ 2 : ℝ) : ℂ)) f i‖ ^ 2 ≤
        c ω i * (η * ∑ j, ‖D ω i j‖ ^ 2 * ‖f j‖ ^ 2) := fun i => by
      have h1 : ‖muApply l η (of fun i j => ((‖D ω i j‖ ^ 2 : ℝ) : ℂ)) f i‖ ≤
          η * ∑ j, ‖D ω i j‖ ^ 2 * ‖f j‖ := by
        simp only [muApply, of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) hη
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := ta_wcs Finset.univ (fun j => ‖D ω i j‖ ^ 2) (fun j => ‖f j‖)
        (fun j => sq_nonneg _)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [← hrow ω i]
      calc _ ≤ (η * ∑ j, ‖D ω i j‖ ^ 2 * ‖f j‖) ^ 2 := h3
        _ = η ^ 2 * (∑ j, ‖D ω i j‖ ^ 2 * ‖f j‖) ^ 2 := by ring
        _ ≤ η ^ 2 * ((∑ j, ‖D ω i j‖ ^ 2) * ∑ j, ‖D ω i j‖ ^ 2 * ‖f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = _ := by ring
    calc η * ∑ i, ‖muApply l η (of fun i j => ((‖D ω i j‖ ^ 2 : ℝ) : ℂ)) f i‖ ^ 2
        ≤ η * ∑ i, c ω i * (η * ∑ j, ‖D ω i j‖ ^ 2 * ‖f j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) hη
      _ = η * ∑ j, ‖f j‖ ^ 2 * Gj ω j := by
          congr 1
          simp only [hGj, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- integrability
  have hsh : ∀ (a : Site l) (φ : GridSpace (Site l) n Ωs → ℝ) ω,
      A.indicator φ (siteShift a ω) = A.indicator (fun ω => φ (siteShift a ω)) ω :=
    fun a φ ω => by
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem ((hAs a ω).2 h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (fun h' => h ((hAs a ω).1 h')), Set.indicator_of_notMem h]
  have hci : ∀ i, Integrable (A.indicator fun ω => c ω i ^ 2) μ := fun i => by
    have h := (ta_shift_integrable P i (A.indicator fun ω => d0 ω ^ 2)).2 hint
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [hsh, hc0, hcs, zero_add]
  have hcI : ∀ i, ∫ ω, A.indicator (fun ω => c ω i ^ 2) ω ∂μ =
      ∫ ω, A.indicator (fun ω => d0 ω ^ 2) ω ∂μ := fun i => by
    rw [← ta_shift_integral P i (A.indicator fun ω => d0 ω ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hsh, hc0, hcs, zero_add]
  have hdom : Integrable (fun ω => ∑ i, A.indicator (fun ω => c ω i ^ 2) ω) μ :=
    integrable_finsetSum _ fun i _ => hci i
  have hGi : ∀ j, Integrable (A.indicator fun ω => Gj ω j) μ := fun j => by
    refine hdom.mono' (((hGm j).indicator hA).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h, Real.norm_of_nonneg (hGn ω j)]
      exact hGle ω j
    · simp only [Set.indicator_of_notMem h, norm_zero, Finset.sum_const_zero, le_refl]
  have hFm : Measurable F := by
    have e : F = fun ω =>
        η * ∑ i, ‖muApply l η (of fun i j => ((‖D ω i j‖ ^ 2 : ℝ) : ℂ)) f i‖ ^ 2 :=
      funext fun ω => ta_mu2 hη _
    rw [e]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    simp only [muApply, of_apply]
    refine (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)).norm.pow_const 2
    exact (Complex.measurable_ofReal.comp ((hDe i j).norm.pow_const 2)).mul measurable_const
  have hRi : Integrable (fun ω => η * ∑ j, ‖f j‖ ^ 2 * A.indicator (fun ω => Gj ω j) ω) μ :=
    (integrable_finsetSum _ fun j _ => (hGi j).const_mul _).const_mul _
  have hFle : ∀ ω, A.indicator F ω ≤ η * ∑ j, ‖f j‖ ^ 2 * A.indicator (fun ω => Gj ω j) ω :=
    fun ω => by
      by_cases h : ω ∈ A
      · simp only [Set.indicator_of_mem h]
        exact hF ω
      · simp only [Set.indicator_of_notMem h, mul_zero, Finset.sum_const_zero, le_refl]
  have hFn : ∀ ω, 0 ≤ A.indicator F ω := fun ω =>
    Set.indicator_nonneg (fun ω _ => sq_nonneg _) ω
  have hFi : Integrable (A.indicator F) μ := by
    refine hRi.mono' ((hFm.indicator hA).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hFn ω)]
    exact hFle ω
  refine ⟨hFi, ?_⟩
  -- the two translations
  have hGI : ∀ j, ∫ ω, A.indicator (fun ω => Gj ω j) ω ∂μ =
      ∫ ω, A.indicator (fun ω => Gj ω 0) ω ∂μ := fun j => by
    rw [← ta_shift_integral P j (A.indicator fun ω => Gj ω 0)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hsh, hGs]
  have hsum : ∑ j, ∫ ω, A.indicator (fun ω => Gj ω j) ω ∂μ =
      ∑ i, ∫ ω, A.indicator (fun ω => c ω i ^ 2) ω ∂μ := by
    rw [← integral_finsetSum _ fun j _ => hGi j, ← integral_finsetSum _ fun i _ => hci i]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A
    · simp only [Set.indicator_of_mem h, hGsum]
    · simp only [Set.indicator_of_notMem h, Finset.sum_const_zero]
  simp only [hGI, hcI, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  have hG0 : ∫ ω, A.indicator (fun ω => Gj ω 0) ω ∂μ =
      ∫ ω, A.indicator (fun ω => d0 ω ^ 2) ω ∂μ := mul_left_cancel₀ hcard.ne' hsum
  calc ∫ ω, A.indicator F ω ∂μ
      ≤ ∫ ω, η * ∑ j, ‖f j‖ ^ 2 * A.indicator (fun ω => Gj ω j) ω ∂μ :=
        integral_mono hFi hRi hFle
    _ = η * ∑ j, ‖f j‖ ^ 2 * ∫ ω, A.indicator (fun ω => Gj ω j) ω ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (hGi j).const_mul _]
        simp only [integral_const_mul]
    _ = (∫ ω, A.indicator (fun ω => d0 ω ^ 2) ω ∂μ) * muNorm l η 2 f ^ 2 := by
        simp only [hGI, hG0, ta_mu2 hη f, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The first assertion of (13.25) -/

/-- The data of §13 at a root `ν` of (4.2) is a positive root of the pencil of `YH` at energy
`YE`: the hypotheses of (8.1)–(8.2) in the units of (11.1). -/
private theorem ta_cl_root {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) (hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    ((Y : ℂ) • respHam p.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p.1) x z).im = 0) ∧
      0 < (clData E γ Y p ν).β ∧ 0 < (clData E γ Y p ν).m ∧
      IsPositiveRoot ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
        (clData E γ Y p ν).ν ∧
      (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
        (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  set A := fieldPencil (respHam p.1) E (remVar γ p.2) ν with hA
  have hP : fieldPencil ((Y : ℂ) • respHam p.1) (Y * E) (clData E γ Y p ν).β
      (clData E γ Y p ν).ν = (Y : ℂ) • A := by
    ext x z
    simp only [hA, fieldPencil, clData, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      field_simp
    · push_cast
      ring
  have hmul : ((Y : ℂ) • A) * (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hroot.1, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hYc, one_smul]
  have hG : (clData E γ Y p ν).G = (fieldPencil ((Y : ℂ) • respHam p.1) (Y * E)
      (clData E γ Y p ν).β (clData E γ Y p ν).ν)⁻¹ := by
    rw [hP, inv_eq_right_inv hmul]
    rfl
  refine ⟨(gen_herm p.1).smul (show IsSelfAdjoint (Y : ℂ) from Complex.conj_ofReal Y),
    fun x z => ?_, ?_, ?_, ⟨?_, fun x => ?_, fun x => ?_⟩, hG⟩
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, gen_real p.1 x z, mul_zero]
  · change 0 < Y ^ 2 * remVar γ p.2
    have : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
    positivity
  · change 0 < 1 / (γ * Y)
    positivity
  · rw [hP]
    exact Matrix.isUnit_det_of_right_inverse hmul
  · rw [← hG]
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • A⁻¹) x x
    rw [Matrix.smul_apply, smul_eq_mul, ← hroot.2.1 x]
    push_cast
    rw [div_eq_inv_mul]
  · change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hroot.2.2 x) hY

/-- Ward at a positive root in the normalization of (5.9): `C` is symmetric and
`∑_b |C_ab|² = 𝔪c_a`. -/
private theorem ta_ward {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian)
    (hHr : ∀ x z, (H x z).im = 0) {E : ℝ} (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hν : IsPositiveRoot H E d.β d.ν) (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    (∀ a b, d.C b a = d.C a b) ∧ ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH hHr hν.1 x z
  have hsym : ∀ a b, d.C b a = d.C a b := fun a b => by
    simp only [RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  refine ⟨hsym, fun a => ?_⟩
  have e : (d.C * d.Cᴴ) a a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun b _ => by
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  have e2 := congrArg Complex.im (congrFun (congrFun hskew' a) a)
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, e, smul_eq_mul] at e2
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat] at e2
  rw [← hdiag a]
  linarith

/-- Complex Cauchy–Schwarz: `|∑ xy|² ≤ (∑|x|²)(∑|y|²)`. -/
private theorem ta_ccs (x y : Site l → ℂ) :
    ‖∑ c, x c * y c‖ ^ 2 ≤ (∑ c, ‖x c‖ ^ 2) * ∑ c, ‖y c‖ ^ 2 := by
  have h1 : ‖∑ c, x c * y c‖ ≤ ∑ c, ‖x c‖ * ‖y c‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- `‖x‖_{2,c}² = ∑|x|²` for the weighted norm of exponent `2`. -/
private theorem ta_wNorm2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_two]

/-- The first assertion of (13.25): in the window and the low ratio, at a
positive root with `Y/2 ≤ ỹ ≤ 2Y`, the inverse bound and polynomial size, and
`L' ≤ L_b` with `L_b⁴ ≤ Y`, the field `v` of (13.9) has
`L^{−2} Σ_i |v_i|⁴ ≤ C Y^{−4}`. -/
theorem typ_fourthAvg (aE C₀ a : ℝ) (haE : 0 < aE) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (Z : Site l → ℝ) (s : ℝ) (ν : Site l → ℂ) (Lb : ℝ),
    0 ≤ s → IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) ν →
    (∀ x, m.im / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * m.im) →
    let d := clData E (1 / 𝔪) m.im (Z, s) ν
    let Gt := (fieldPencil (respHam Z) E (remVar (1 / 𝔪) s) ν)⁻¹
    InvBound d C₀ → PolySize d 𝔪 a →
    (∀ x, muNorm l z.im 4 (wCol l z Gt x) ≤ Lb) → Lb ^ 4 ≤ m.im →
    ((l : ℝ) ^ 2)⁻¹ * ∑ i, ‖d.v i‖ ^ 4 ≤ C * m.im ^ (-4 : ℝ) := by
  obtain ⟨CW, hCW, hWI⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨Csf, 𝔪₁, hCsf, hsf⟩ := cl_smallFourth aE haE
  refine ⟨16 * CW ^ 5 * Csf ^ 2, max 𝔪₁ 2, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z _ Z s ν Lb hs hν hy d Gt hinv hsize hL hLb
  have h𝔪1 : 1 < 𝔪 := by linarith [le_max_right 𝔪₁ 2]
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by
    have h := hm.1
    have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
    rw [e] at h
    exact pos_of_mul_pos_right h hγ.le
  obtain ⟨hH, hHr, hβ, hm', hν', hG⟩ := ta_cl_root hγ hY (Z, s) ν hν
  have hW := hWI l ((m.im : ℂ) • respHam Z) (m.im * E) 𝔪 d hH hHr hβ hm' h𝔪1 hν' hG hinv hsize
  obtain ⟨hCs, hCr⟩ := ta_ward hH hHr d hm' hβ hν' hG
  have hε := (hsf 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm Z s ν Lb (fun x => (hy x).1)
    hLb hL).2
  set ε := d.J 0 / d.m with hεdef
  have hJ0 : 0 ≤ d.J 0 := by
    simp only [RespData.J]
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun b _ => by
      have : 0 ≤ d.mass b := by
        simp only [RespData.mass, RespData.h]
        exact mul_nonneg (div_nonneg hβ.le hm'.le) (sq_nonneg _)
      simp only [mul_zero, pow_zero, mul_one]
      exact mul_nonneg this (sq_nonneg _)
  have hε0 : 0 ≤ ε := div_nonneg hJ0 hm'.le
  have hεY : ε ≤ Csf / m.im ^ 2 := by
    refine hε.trans ?_
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    gcongr
    linarith [mul_le_mul_of_nonneg_left this hCsf.le]
  -- the operator `B` in `ℓ²` and the pointwise bound on `g`
  have hBop := hW.2.2.2.2.2.2 (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two
    (fun x => by simp [hCs x, hCr x]) (fun x => by simp [hCs x, hCr x])
  have hmc : ∀ x, 0 < d.m * d.mass x := fun x => by
    have hyx := hν'.2.2 x
    have : 0 < d.mass x := by
      simp only [RespData.mass, RespData.h]
      exact mul_pos (div_pos hβ hm') (pow_pos hyx 2)
    positivity
  have hgd : ∀ x, ‖d.gd x‖ ≤ CW * Real.sqrt ε := fun x => by
    set u : Site l → ℂ := fun b => d.C b x with hu
    have hu2 : ∑ b, ‖u b‖ ^ 2 = d.m * d.mass x := by
      simp only [hu, hCs]
      exact hCr x
    have hBu := hBop u
    simp only [Complex.ofReal_one, one_mul, div_one, mul_one, ta_wNorm2, hu2] at hBu
    have hBu2 : ∑ b, ‖(d.B *ᵥ u) b‖ ^ 2 ≤ (CW * Real.sqrt ε) ^ 2 * (d.m * d.mass x) := by
      have h0 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hBu 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), mul_pow,
        Real.sq_sqrt (hmc x).le] at h0
      exact h0
    have hCBC : (d.C * d.B * d.C) x x = ∑ c, d.C x c * (d.B *ᵥ u) c := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, hu, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    have h1 := ta_ccs (fun c => d.C x c) (d.B *ᵥ u)
    rw [← hCBC, hCr x] at h1
    have h2 : ‖(d.C * d.B * d.C) x x‖ ^ 2 ≤ ((CW * Real.sqrt ε) * (d.m * d.mass x)) ^ 2 := by
      calc _ ≤ d.m * d.mass x * ((CW * Real.sqrt ε) ^ 2 * (d.m * d.mass x)) :=
            h1.trans (mul_le_mul_of_nonneg_left hBu2 (hmc x).le)
        _ = _ := by ring
    have h3 : ‖(d.C * d.B * d.C) x x‖ ≤ (CW * Real.sqrt ε) * (d.m * d.mass x) :=
      le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (hmc x).le) h2
    rw [RespData.gd, norm_div, Complex.norm_real, Real.norm_of_nonneg (hmc x).le,
      div_le_iff₀ (hmc x)]
    exact h3
  -- the `L⁴` bound of `𝒮` and the masses
  have h4 := hW.2.2.2.1 d.gd
  have hh : 0 < d.h := div_pos hβ hm'
  have hyd : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := fun x => by
    change 1 / 2 ≤ (ν x / (m.im : ℂ)).im ∧ (ν x / (m.im : ℂ)).im ≤ 2
    rw [Complex.div_ofReal_im, le_div_iff₀ hY, div_le_iff₀ hY]
    constructor <;> linarith [(hy x).1, (hy x).2]
  have hmlo : ∀ x, d.h / 4 ≤ d.mass x := fun x => by
    simp only [RespData.mass]
    have h1 := (hyd x).1
    have hy2 : 1 / 4 ≤ d.y x ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hy2 hh.le]
  have hmhi : ∀ x, d.mass x ≤ 4 * d.h := fun x => by
    simp only [RespData.mass]
    have h1 := (hyd x).1
    have h2 := (hyd x).2
    have hy2 : d.y x ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hy2 hh.le]
  have hg4 : ∀ x, ‖d.gd x‖ ^ 4 ≤ CW ^ 4 * ε ^ 2 := fun x => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hgd x) 4
    rw [mul_pow, show Real.sqrt ε ^ 4 = (Real.sqrt ε ^ 2) ^ 2 by ring, Real.sq_sqrt hε0] at this
    exact this
  have hsum : d.h / 4 * ∑ x, ‖d.v x‖ ^ 4 ≤ CW * (4 * d.h * (Fintype.card (Site l)) *
      (CW ^ 4 * ε ^ 2)) := by
    calc d.h / 4 * ∑ x, ‖d.v x‖ ^ 4 = ∑ x, d.h / 4 * ‖d.v x‖ ^ 4 := Finset.mul_sum _ _ _
      _ ≤ ∑ x, d.mass x * ‖(d.S *ᵥ d.gd) x‖ ^ 4 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hmlo x) (by positivity)
      _ ≤ CW * ∑ x, d.mass x * ‖d.gd x‖ ^ 4 := h4
      _ ≤ CW * ∑ _x : Site l, 4 * d.h * (CW ^ 4 * ε ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hCW.le
          exact mul_le_mul (hmhi x) (hg4 x) (by positivity) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [hcard] at hsum
  have hl0 : 0 < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hv : ((l : ℝ) ^ 2)⁻¹ * ∑ i, ‖d.v i‖ ^ 4 ≤ 16 * CW ^ 5 * ε ^ 2 := by
    rw [inv_mul_le_iff₀ hl0]
    nlinarith
  have hε2 : ε ^ 2 ≤ (Csf / m.im ^ 2) ^ 2 := pow_le_pow_left₀ hε0 hεY 2
  have hY4 : m.im ^ (-4 : ℝ) = (m.im ^ 2)⁻¹ ^ 2 := by
    rw [Real.rpow_neg hY.le, ← inv_pow]
    norm_num
    ring
  calc _ ≤ 16 * CW ^ 5 * ε ^ 2 := hv
    _ ≤ 16 * CW ^ 5 * (Csf / m.im ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hε2 (by positivity)
    _ = 16 * CW ^ 5 * Csf ^ 2 * m.im ^ (-4 : ℝ) := by
        rw [hY4, div_pow, div_eq_mul_inv]
        ring

/-! ### The second assertion of (13.25): one node -/

/-- `‖cf‖_{q,μ} = c‖f‖_{q,μ}` for `c ≥ 0`, `q > 0`. -/
private theorem ta_mu_smul {η : ℝ} (hη : 0 ≤ η) {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (f : Site l → ℂ) : muNorm l η q (fun j => (c : ℂ) * f j) = c * muNorm l η q f := by
  unfold muNorm
  have e : ∀ j, ‖(c : ℂ) * f j‖ ^ q = c ^ q * ‖f j‖ ^ q := fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg _)]
  simp only [e, ← Finset.mul_sum]
  rw [show η * (c ^ q * ∑ j, ‖f j‖ ^ q) = c ^ q * (η * ∑ j, ‖f j‖ ^ q) by ring,
    Real.mul_rpow (Real.rpow_nonneg hc _)
      (mul_nonneg hη (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul hc, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- The column `D₁e_i` of `D₁ = aηG𝒵G` with `𝒵 = 𝒵₀ + diag(w)`, from `‖𝖠‖_{2→q} ≤ K` in `μ`,
`‖𝒵₀‖ ≤ z₀` and the column bound `∑_j|G_ji|² ≤ g`:
`‖D₁e_i‖⁴_{q,μ} ≤ 8a⁴K⁴η²(z₀⁴g² + g∑_j|w_j|⁴|G_ji|²)`. -/
private theorem ta_col_bound {G Z0 : Matrix (Site l) (Site l) ℂ} {w : Site l → ℂ}
    {η a K g z0 q : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hq : 0 < q)
    (hA : ∀ f, muNorm l η q (muApply l η G f) ≤ K * muNorm l η 2 f) (hZ0 : OpNormLe Z0 z0)
    (hcol : ∀ i, ∑ j, ‖G j i‖ ^ 2 ≤ g) (i : Site l) :
    muNorm l η q (fun j => ((((a * η : ℝ) : ℂ) • (G * (Z0 + diagonal w) * G)) j i)) ^ 4 ≤
      8 * a ^ 4 * K ^ 4 * η ^ 2 * (z0 ^ 4 * g ^ 2 + g * ∑ j, ‖w j‖ ^ 4 * ‖G j i‖ ^ 2) := by
  set gi : Site l → ℂ := fun k => G k i with hgi
  set h : Site l → ℂ := (Z0 + diagonal w) *ᵥ gi with hh
  have hcolv : (fun j => ((((a * η : ℝ) : ℂ) • (G * (Z0 + diagonal w) * G)) j i)) =
      fun j => (a : ℂ) * muApply l η G h j := by
    funext j
    rw [Matrix.mul_assoc, Matrix.smul_apply, Matrix.mul_apply]
    simp only [muApply, hh, hgi, mulVec, dotProduct, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hcolv, ta_mu_smul hη.le hq ha]
  have hg0 : 0 ≤ g := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hcol i)
  have h1 : a * muNorm l η q (muApply l η G h) ≤ a * K * muNorm l η 2 h := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA h) ha
  have h2 := pow_le_pow_left₀ (mul_nonneg ha (ta_mu_nonneg hη.le q _)) h1 4
  have h4 : muNorm l η 2 h ^ 4 = (η * ∑ k, ‖h k‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, ta_mu2 hη.le]
  -- the vector `h = 𝒵₀ gᵢ + diag(w) gᵢ`
  have hsplit : ∀ k, h k = (Z0 *ᵥ gi) k + w k * gi k := fun k => by
    simp only [hh, add_mulVec, mulVec_diagonal, Pi.add_apply]
  have hS : ∑ k, ‖h k‖ ^ 2 ≤ 2 * (z0 ^ 2 * g) + 2 * ∑ k, ‖w k‖ ^ 2 * ‖G k i‖ ^ 2 := by
    have hZg : ∑ k, ‖(Z0 *ᵥ gi) k‖ ^ 2 ≤ z0 ^ 2 * g :=
      (hZ0 gi).trans (mul_le_mul_of_nonneg_left (hcol i) (sq_nonneg _))
    have hsq : ∀ k, ‖h k‖ ^ 2 ≤ 2 * ‖(Z0 *ᵥ gi) k‖ ^ 2 + 2 * (‖w k‖ ^ 2 * ‖G k i‖ ^ 2) :=
      fun k => by
        rw [hsplit k]
        have t := norm_add_le ((Z0 *ᵥ gi) k) (w k * gi k)
        rw [norm_mul] at t
        have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
        nlinarith [sq_nonneg (‖(Z0 *ᵥ gi) k‖ - ‖w k‖ * ‖gi k‖)]
    calc ∑ k, ‖h k‖ ^ 2 ≤ ∑ k, (2 * ‖(Z0 *ᵥ gi) k‖ ^ 2 + 2 * (‖w k‖ ^ 2 * ‖G k i‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ => hsq k
      _ = 2 * (∑ k, ‖(Z0 *ᵥ gi) k‖ ^ 2) + 2 * ∑ k, ‖w k‖ ^ 2 * ‖G k i‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hW := ta_wcs Finset.univ (fun k => ‖G k i‖ ^ 2) (fun k => ‖w k‖ ^ 2)
    (fun k => sq_nonneg _)
  have hW' : (∑ k, ‖w k‖ ^ 2 * ‖G k i‖ ^ 2) ^ 2 ≤ g * ∑ k, ‖w k‖ ^ 4 * ‖G k i‖ ^ 2 := by
    have e1 : ∑ k, ‖G k i‖ ^ 2 * ‖w k‖ ^ 2 = ∑ k, ‖w k‖ ^ 2 * ‖G k i‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, ‖G k i‖ ^ 2 * (‖w k‖ ^ 2) ^ 2 = ∑ k, ‖w k‖ ^ 4 * ‖G k i‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2] at hW
    exact hW.trans (mul_le_mul_of_nonneg_right (hcol i)
      (Finset.sum_nonneg fun k _ => by positivity))
  have hS0 : 0 ≤ ∑ k, ‖h k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hT0 : 0 ≤ ∑ k, ‖w k‖ ^ 2 * ‖G k i‖ ^ 2 := Finset.sum_nonneg fun k _ => by positivity
  have hS2 : (∑ k, ‖h k‖ ^ 2) ^ 2 ≤ 8 * (z0 ^ 4 * g ^ 2 + g * ∑ k, ‖w k‖ ^ 4 * ‖G k i‖ ^ 2) := by
    have := pow_le_pow_left₀ hS0 hS 2
    nlinarith [sq_nonneg (z0 ^ 2 * g - ∑ k, ‖w k‖ ^ 2 * ‖G k i‖ ^ 2)]
  calc (a * muNorm l η q (muApply l η G h)) ^ 4 ≤ (a * K * muNorm l η 2 h) ^ 4 := h2
    _ = a ^ 4 * K ^ 4 * η ^ 2 * (∑ k, ‖h k‖ ^ 2) ^ 2 := by rw [mul_pow, h4]; ring
    _ ≤ a ^ 4 * K ^ 4 * η ^ 2 * (8 * (z0 ^ 4 * g ^ 2 + g * ∑ k, ‖w k‖ ^ 4 * ‖G k i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = _ := by ring

/-- The average of the columns of `D₁` for a symmetric `G`:
`L^{−2}∑_i‖D₁e_i‖⁴_{q,μ} ≤ 8a⁴K⁴η²g²(z₀⁴ + L^{−2}∑_j|w_j|⁴)`. -/
private theorem ta_avg_bound {G Z0 : Matrix (Site l) (Site l) ℂ} {w : Site l → ℂ}
    {η a K g z0 q : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hq : 0 < q)
    (hA : ∀ f, muNorm l η q (muApply l η G f) ≤ K * muNorm l η 2 f) (hZ0 : OpNormLe Z0 z0)
    (hcol : ∀ i, ∑ j, ‖G j i‖ ^ 2 ≤ g) (hsym : ∀ i j, G j i = G i j) :
    ((l : ℝ) ^ 2)⁻¹ * ∑ i, muNorm l η q
        (fun j => ((((a * η : ℝ) : ℂ) • (G * (Z0 + diagonal w) * G)) j i)) ^ 4 ≤
      8 * a ^ 4 * K ^ 4 * η ^ 2 * g ^ 2 * (z0 ^ 4 + ((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖w j‖ ^ 4) := by
  have hg0 : 0 ≤ g := (Finset.sum_nonneg fun j _ => sq_nonneg _).trans (hcol 0)
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl0 : 0 < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hsum : ∑ i, ∑ j, ‖w j‖ ^ 4 * ‖G j i‖ ^ 2 ≤ g * ∑ j, ‖w j‖ ^ 4 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum, mul_comm g]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ i, ‖G j i‖ ^ 2 = ∑ i, ‖G i j‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hsym]
      _ ≤ g := hcol j
  have hc := fun i => ta_col_bound (w := w) hη ha hq hA hZ0 hcol i
  have hW0 : 0 ≤ ∑ j, ‖w j‖ ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  calc ((l : ℝ) ^ 2)⁻¹ * ∑ i, muNorm l η q
        (fun j => ((((a * η : ℝ) : ℂ) • (G * (Z0 + diagonal w) * G)) j i)) ^ 4
      ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ i, 8 * a ^ 4 * K ^ 4 * η ^ 2 *
          (z0 ^ 4 * g ^ 2 + g * ∑ j, ‖w j‖ ^ 4 * ‖G j i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hc i) (by positivity)
    _ = ((l : ℝ) ^ 2)⁻¹ * (8 * a ^ 4 * K ^ 4 * η ^ 2) *
          ((Fintype.card (Site l) : ℝ) * (z0 ^ 4 * g ^ 2) +
            g * ∑ i, ∑ j, ‖w j‖ ^ 4 * ‖G j i‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ ((l : ℝ) ^ 2)⁻¹ * (8 * a ^ 4 * K ^ 4 * η ^ 2) *
          ((l : ℝ) ^ 2 * (z0 ^ 4 * g ^ 2) + g * (g * ∑ j, ‖w j‖ ^ 4)) := by
        rw [hcard]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hg0) _
    _ = _ := by
        have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
        field_simp

/-- Ward at a positive root with `Im ν ∈ [Y/2, 2Y]`: `β̃ ∑_j |G̃_ji|² ≤ 4` for `β̃ ≥ 0`. -/
private theorem ta_ward_col (Z : Site l → ℝ) {E β Y : ℝ} (hβ : 0 ≤ β) (hY : 0 < Y)
    {ν : Site l → ℂ} (hν : IsPositiveRoot (respHam Z) E β ν)
    (hy : ∀ x, Y / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 * Y) (i : Site l) :
    β * ∑ j, ‖(fieldPencil (respHam Z) E β ν)⁻¹ j i‖ ^ 2 ≤ 4 := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  have hHs : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (β : ℂ) * ν z)) * G = 1 := by
    have e : fieldPencil (respHam Z) E β ν =
        respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (β : ℂ) * ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hw := Ward.weighted_column hHs hGK i
  have hGi : G i i = ν i := (hν.2.1 i).symm
  rw [hGi] at hw
  have hsum : β * (Y / 2) * ∑ j, ‖G j i‖ ^ 2 ≤ (ν i).im := by
    rw [hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Complex.im_ofReal_mul]
    have := (hy j).1
    have h0 : 0 ≤ ‖G j i‖ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hβ]
  have h2 := (hy i).2
  have hS : 0 ≤ ∑ j, ‖G j i‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

/-- Ward at a positive root with `Im ν ≥ Y/2`: `‖G̃‖ ≤ 2/(β̃Y)`. -/
private theorem ta_G_op (Z : Site l → ℝ) {E β Y : ℝ} (hβ : 0 < β) (hY : 0 < Y)
    {ν : Site l → ℂ} (hν : IsPositiveRoot (respHam Z) E β ν) (hy : ∀ x, Y / 2 ≤ (ν x).im) :
    OpNormLe (fieldPencil (respHam Z) E β ν)⁻¹ (2 / (β * Y)) := by
  set G := (fieldPencil (respHam Z) E β ν)⁻¹ with hG
  set A := respHam Z - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) with hAdef
  have hA : A.IsHermitian :=
    (gen_herm Z).sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  set D : Matrix (Site l) (Site l) ℂ := diagonal (fun z => (β : ℂ) * ν z) with hD
  have hK : fieldPencil (respHam Z) E β ν = A - D := by
    rw [fieldPencil, ← diagonal_smul]
    rfl
  have hKG : (A - D) * G = 1 := by
    rw [← hK, hG]
    exact mul_nonsing_inv _ hν.1
  intro x
  set y := G *ᵥ x with hydef
  have hx : x = (A - D) *ᵥ y := by rw [hydef, mulVec_mulVec, hKG, one_mulVec]
  set Sy := ∑ a, ‖y a‖ ^ 2 with hSy
  set Sx := ∑ a, ‖x a‖ ^ 2 with hSx
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hAim : (star y ⬝ᵥ (A *ᵥ y)).im = 0 :=
    Complex.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm y y)
  have hDv : star y ⬝ᵥ (D *ᵥ y) = ∑ a, (β : ℂ) * ν a * ((‖y a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hD, mulVec_diagonal, dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hDim : (star y ⬝ᵥ (D *ᵥ y)).im = ∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hDv, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hw : (star y ⬝ᵥ x).im = -∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hx, sub_mulVec, dotProduct_sub, Complex.sub_im, hAim, hDim, zero_sub]
  have hlow : β * (Y / 2) * Sy ≤ ∑ a, β * (ν a).im * ‖y a‖ ^ 2 := by
    rw [hSy, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy a) hβ.le) (sq_nonneg _)
  have hup : ∑ a, β * (ν a).im * ‖y a‖ ^ 2 ≤ ∑ a, ‖y a‖ * ‖x a‖ := by
    have h1 : -(star y ⬝ᵥ x).im ≤ ‖star y ⬝ᵥ x‖ := by
      have := Complex.abs_im_le_norm (star y ⬝ᵥ x)
      linarith [neg_abs_le (star y ⬝ᵥ x).im]
    have h2 : ‖star y ⬝ᵥ x‖ ≤ ∑ a, ‖y a‖ * ‖x a‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, Pi.star_apply, norm_star])
    linarith
  have hCS : (∑ a, ‖y a‖ * ‖x a‖) ^ 2 ≤ Sy * Sx := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc : 0 < β * (Y / 2) := by positivity
  have h3 : (β * (Y / 2) * Sy) ^ 2 ≤ Sy * Sx :=
    (pow_le_pow_left₀ (by positivity) (hlow.trans hup) 2).trans hCS
  rcases hSy0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 : (β * (Y / 2)) ^ 2 * Sy ≤ Sx := by
      have : (β * (Y / 2)) ^ 2 * Sy * Sy ≤ Sx * Sy := by nlinarith
      exact le_of_mul_le_mul_right this h0
    have e : (2 / (β * Y)) ^ 2 * Sx = Sx / (β * (Y / 2)) ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith

/-- The second assertion of (13.25) at one state of a branch in the window and the low ratio,
deterministic: with `T = e^s ≤ T₀`, `1 ≤ T₀`, `T₀⁴ ≤ Y`, `ỹ ∈ [Y/2, 2Y]` and the column tests
(13.18) at levels `T₀`, the columns of `D₁ = a_sηG̃𝒵G̃` have
`L^{−2}∑_i‖D₁e_i‖⁴_{q,μ} ≤ K T₀⁴ Y^{−2}` for `q ∈ {2, 4}`. -/
private theorem ta_node (aE C₀ a : ℝ) (haE : 0 < aE) (hC₀ : 1 ≤ C₀) (ha : 0 < a) :
    ∃ K 𝔪₀ : ℝ, 0 < K ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    |E| / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
    ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ)) (Z : Site l → ℝ)
      (s T₀ : ℝ),
    BranchState E (1 / 𝔪) m.im a C₀ 𝔪 ν U (Z, s) →
    0 ≤ s → Real.exp s ≤ T₀ → 1 ≤ T₀ → T₀ ^ 4 ≤ m.im →
    (∀ x, m.im / 2 ≤ (ν (Z, s) x).im ∧ (ν (Z, s) x).im ≤ 2 * m.im) →
    ColTests l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m) (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).G T₀ T₀ T₀ →
    ∀ q : ℝ, (q = 2 ∨ q = 4) →
    ((l : ℝ) ^ 2)⁻¹ * ∑ i, muNorm l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im q (fun j =>
      (((Real.exp (-s) * (1 / 𝔪 * m.im) : ℝ) : ℂ) •
        ((branchData 𝔪 E (1 / 𝔪) ν (Z, s)).G * physZ (branchData 𝔪 E (1 / 𝔪) ν (Z, s)) m.im *
          (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).G)) j i) ^ 4 ≤ K * T₀ ^ 4 * m.im ^ (-2 : ℝ) := by
  obtain ⟨CFA, 𝔪a, hCFA, hFA⟩ := typ_fourthAvg aE C₀ a haE hC₀ ha
  obtain ⟨Cpb, 𝔪b, hCpb, hPB⟩ := cl_physical_bound aE C₀ a haE hC₀ ha
  obtain ⟨Clg, 𝔪c, hClg, hLG⟩ := cl_legs aE haE
  refine ⟨128 * (2 + Clg) ^ 4 * (Cpb ^ 4 + 16 * CFA), max (max 𝔪a 𝔪b) (max 𝔪c 2),
    by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm hlow ν U Z s T₀ hst hs hT hT1 hT4 hy hcol q hq
  have h𝔪a : 𝔪a ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪b : 𝔪b ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪c : 𝔪c ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪2 : 2 ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := hst.2.1
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = 1 / 𝔪 * m.im := by simp
  have hη : 0 < ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im := by rw [hzim]; positivity
  have hroot : IsPositiveRoot (respHam Z) E (remVar (1 / 𝔪) s) (ν (Z, s)) :=
    hst.2.2.2.1.2.2 (Z, s) hst.2.2.2.2.1
  have hinv : InvBound (clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))) C₀ := hst.2.2.2.2.2.1
  have hsize : PolySize (clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))) 𝔪 a := hst.2.2.2.2.2.2
  have hv4 := hFA 𝔪 h𝔪a l hl E hE m hm hlow Z s (ν (Z, s)) T₀ hs hroot hy hinv hsize hcol.1 hT4
  have hZ0 := hPB 𝔪 h𝔪b l hl E hE m hm 𝔪 ν U Z s T₀ hst hy hT4 hcol.1
  have hlegs := (hLG 𝔪 h𝔪c l hl E hE m hm hlow Z s (ν (Z, s)) T₀ T₀ T₀ hs hroot hy hT1 hT1 hT1
    hcol).2.1
  set as := Real.exp (-s) with has
  have has0 : 0 < as := Real.exp_pos _
  have has1 : as ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hβ : remVar (1 / 𝔪) s = 1 / 𝔪 * as := rfl
  have hβ0 : 0 < remVar (1 / 𝔪) s := by rw [hβ]; positivity
  set Gt := (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).G with hGt
  have hcolG : ∀ i, ∑ j, ‖Gt j i‖ ^ 2 ≤ 4 / remVar (1 / 𝔪) s := fun i => by
    rw [le_div_iff₀ hβ0, mul_comm]
    exact ta_ward_col Z hβ0.le hY hroot hy i
  have hop := ta_G_op Z hβ0 hY hroot (fun x => (hy x).1)
  have hsym : ∀ i j, Gt j i = Gt i j := fun i j =>
    root_resolvent_symm (gen_herm Z) (gen_real Z) hroot.1 i j
  -- the field `v` and the diagonal part of `𝒵`
  have hvv : (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).v = (clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))).v := by
    have h := (branchCl_unitFree (E := E) hγ hY ν (Z, s)).2.2.2.2.2.2.1
    rw [one_div_one_div] at h
    exact h.symm
  set w : Site l → ℂ := fun x => (((branchData 𝔪 E (1 / 𝔪) ν (Z, s)).y x / m.im : ℝ) : ℂ) *
    (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).v x with hw
  have hZsplit : physZ (branchData 𝔪 E (1 / 𝔪) ν (Z, s)) m.im =
      physZ0 (branchData 𝔪 E (1 / 𝔪) ν (Z, s)) m.im + diagonal w := rfl
  have hY4 : m.im ^ (-4 : ℝ) = 1 / m.im ^ 4 := by
    rw [Real.rpow_neg hY.le, one_div]
    norm_num
  have hY2 : m.im ^ (-2 : ℝ) = 1 / m.im ^ 2 := by
    rw [Real.rpow_neg hY.le, one_div]
    norm_num
  have hw4 : ((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖w j‖ ^ 4 ≤ 16 * CFA / m.im ^ 4 := by
    have hwj : ∀ j, ‖w j‖ ^ 4 ≤ 16 * ‖(clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))).v j‖ ^ 4 :=
      fun j => by
        rw [hw, norm_mul, Complex.norm_real, hvv]
        have hyj : (branchData 𝔪 E (1 / 𝔪) ν (Z, s)).y j = (ν (Z, s) j).im := rfl
        have h1 : ‖(branchData 𝔪 E (1 / 𝔪) ν (Z, s)).y j / m.im‖ ≤ 2 := by
          rw [hyj, Real.norm_eq_abs, abs_div, abs_of_pos hY, div_le_iff₀ hY,
            abs_of_pos (by linarith [(hy j).1])]
          exact (hy j).2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 4
        rw [mul_pow]
        nlinarith [pow_nonneg (norm_nonneg ((clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))).v j)) 4]
    have hl0 : 0 ≤ ((l : ℝ) ^ 2)⁻¹ := by positivity
    calc ((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖w j‖ ^ 4
        ≤ ((l : ℝ) ^ 2)⁻¹ * ∑ j, 16 * ‖(clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))).v j‖ ^ 4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hwj j) hl0
      _ = 16 * (((l : ℝ) ^ 2)⁻¹ *
            ∑ j, ‖(clData E (1 / 𝔪) m.im (Z, s) (ν (Z, s))).v j‖ ^ 4) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 16 * (CFA * m.im ^ (-4 : ℝ)) := mul_le_mul_of_nonneg_left hv4 (by norm_num)
      _ = 16 * CFA / m.im ^ 4 := by rw [hY4]; ring
  -- `‖𝖠‖_{2→q} ≤ (2 + C)T₀` in `μ`
  set K := (2 + Clg) * T₀ with hK
  have hT0 : 0 < T₀ := by linarith
  have hK0 : 0 ≤ K := by positivity
  have hA : ∀ f, muNorm l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im q
      (muApply l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im Gt f) ≤
      K * muNorm l ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im 2 f := by
    set η := ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im with hηdef
    rcases hq with rfl | rfl
    · intro f
      have hmu : ∀ x, ‖muApply l η Gt f x‖ ^ 2 = η ^ 2 * ‖(Gt *ᵥ f) x‖ ^ 2 := fun x => by
        simp only [muApply, mulVec, dotProduct, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hη.le, mul_pow]
      have hL : muNorm l η 2 (muApply l η Gt f) ^ 2 = η ^ 3 * ∑ x, ‖(Gt *ᵥ f) x‖ ^ 2 := by
        rw [ta_mu2 hη.le]
        simp only [hmu, ← Finset.mul_sum]
        ring
      have hc : η * (2 / (remVar (1 / 𝔪) s * m.im)) ≤ K := by
        have e : η * (2 / (remVar (1 / 𝔪) s * m.im)) = 2 * Real.exp s := by
          rw [hzim, hβ, has, Real.exp_neg]
          field_simp
        rw [e, hK]
        nlinarith
      have h2 : muNorm l η 2 (muApply l η Gt f) ^ 2 ≤ (K * muNorm l η 2 f) ^ 2 := by
        rw [hL, mul_pow, ta_mu2 hη.le]
        have h3 := hop f
        have h4 : (η * (2 / (remVar (1 / 𝔪) s * m.im))) ^ 2 ≤ K ^ 2 :=
          pow_le_pow_left₀ (by positivity) hc 2
        have hS : 0 ≤ ∑ x, ‖f x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
        calc η ^ 3 * ∑ x, ‖(Gt *ᵥ f) x‖ ^ 2
            ≤ η ^ 3 * ((2 / (remVar (1 / 𝔪) s * m.im)) ^ 2 * ∑ x, ‖f x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (η * (2 / (remVar (1 / 𝔪) s * m.im))) ^ 2 * (η * ∑ x, ‖f x‖ ^ 2) := by ring
          _ ≤ K ^ 2 * (η * ∑ x, ‖f x‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hK0 (ta_mu_nonneg hη.le 2 f)) h2
    · intro f
      refine (hlegs f).trans (mul_le_mul_of_nonneg_right ?_ (ta_mu_nonneg hη.le 2 f))
      have hT : Real.exp s ≤ T₀ := hT
      have h1 : Real.exp s ^ (1 / 3 : ℝ) ≤ T₀ ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hT (by norm_num)
      have h2 : T₀ ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ) = T₀ := by
        rw [← Real.rpow_add hT0]
        norm_num
      have h3 : Real.exp s * (Real.exp s ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ)) ≤ T₀ ^ 2 := by
        have h4 : Real.exp s ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ) ≤ T₀ := by
          calc _ ≤ T₀ ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT0.le _)
            _ = T₀ := h2
        calc _ ≤ T₀ * T₀ := mul_le_mul hT h4 (by positivity) hT0.le
          _ = T₀ ^ 2 := by ring
      have h5 : Real.sqrt (Real.exp s * (Real.exp s ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ))) ≤ T₀ := by
        exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq hT0.le)
      calc Clg * Real.sqrt (Real.exp s * (Real.exp s ^ (1 / 3 : ℝ) * T₀ ^ (2 / 3 : ℝ)))
          ≤ Clg * T₀ := mul_le_mul_of_nonneg_left h5 hClg.le
        _ ≤ K := by rw [hK]; nlinarith
  have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  have hz0 : 0 ≤ Cpb * Real.sqrt as / m.im := by positivity
  have hb := ta_avg_bound (w := w) hη has0.le hq0 hA hZ0 hcolG hsym
  rw [hZsplit, show (1 / 𝔪 * m.im) = ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im from hzim.symm]
  refine hb.trans ?_
  -- the arithmetic
  have e1 : as ^ 4 * ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ^ 2 * (4 / remVar (1 / 𝔪) s) ^ 2 =
      16 * as ^ 2 * m.im ^ 2 := by
    rw [hzim, hβ]
    field_simp
    ring
  have e2 : (Cpb * Real.sqrt as / m.im) ^ 4 = Cpb ^ 4 * as ^ 2 / m.im ^ 4 := by
    rw [div_pow, mul_pow, show Real.sqrt as ^ 4 = (Real.sqrt as ^ 2) ^ 2 by ring,
      Real.sq_sqrt has0.le]
  have has2 : as ^ 2 ≤ 1 := by nlinarith
  calc 8 * as ^ 4 * K ^ 4 * ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ^ 2 *
        (4 / remVar (1 / 𝔪) s) ^ 2 *
        ((Cpb * Real.sqrt as / m.im) ^ 4 + ((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖w j‖ ^ 4)
      = 8 * K ^ 4 * (as ^ 4 * ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ^ 2 *
          (4 / remVar (1 / 𝔪) s) ^ 2) *
          ((Cpb * Real.sqrt as / m.im) ^ 4 + ((l : ℝ) ^ 2)⁻¹ * ∑ j, ‖w j‖ ^ 4) := by ring
    _ ≤ 8 * K ^ 4 * (16 * as ^ 2 * m.im ^ 2) * (Cpb ^ 4 * as ^ 2 / m.im ^ 4 +
          16 * CFA / m.im ^ 4) := by
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hw4 _) (by positivity)
    _ = 128 * K ^ 4 * (as ^ 2 * (Cpb ^ 4 * as ^ 2 + 16 * CFA)) / m.im ^ 2 := by
        field_simp
        ring
    _ ≤ 128 * K ^ 4 * (Cpb ^ 4 + 16 * CFA) / m.im ^ 2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        calc as ^ 2 * (Cpb ^ 4 * as ^ 2 + 16 * CFA) ≤ 1 * (Cpb ^ 4 * 1 + 16 * CFA) :=
              mul_le_mul has2 (add_le_add_left (mul_le_mul_of_nonneg_left has2 (by positivity)) _)
                (by positivity) zero_le_one
          _ = Cpb ^ 4 + 16 * CFA := by ring
    _ = 128 * (2 + Clg) ^ 4 * (Cpb ^ 4 + 16 * CFA) * T₀ ^ 4 * m.im ^ (-2 : ℝ) := by
        rw [hY2, hK]
        ring

/-! ### The second assertion of (13.25) -/

/-- In the window `Y = Im m ≥ 1`. -/
private theorem ta_Y1 (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → 1 ≤ m.im := by
  obtain ⟨Cw, hCw, hW⟩ := freeRoot_window aE haE
  obtain ⟨𝔪₁, h𝔪₁⟩ := hW 1 one_pos
  refine ⟨max 𝔪₁ (Real.exp Cw), fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  obtain ⟨hz, -, -, hlog⟩ := h𝔪₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE m hm
  have he : Real.exp Cw ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := (Real.exp_pos _).trans_le he
  have hlog𝔪 : Cw ≤ Real.log 𝔪 := by
    rw [← Real.log_exp Cw]
    exact Real.log_le_log (Real.exp_pos _) he
  have hzim : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im = m.im / 𝔪 := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    ring
  rw [hzim] at hz hlog
  have hY : 0 < m.im := by
    have := mul_pos hz h𝔪0
    rwa [div_mul_cancel₀ _ h𝔪0.ne'] at this
  by_contra hlt
  push Not at hlt
  have hlY : Real.log m.im < 0 := Real.log_neg hY hlt
  have h1 : Real.log 𝔪 - Real.log m.im ≤ |Real.log (m.im / 𝔪)| := by
    rw [Real.log_div hY.ne' h𝔪0.ne']
    rw [abs_sub_comm]
    exact le_abs_self _
  nlinarith

/-- The node times are nonnegative, increasing, and at most the horizon. -/
private theorem ta_gridTime {n : ℕ} (g : GridNodes n) :
    Monotone (gridTime g) ∧ (∀ k, 0 ≤ gridTime g k) ∧ ∀ k, gridTime g k ≤ g.time (Fin.last n) := by
  have hmono : Monotone (gridTime g) := fun j k hjk =>
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n hjk))
  refine ⟨hmono, fun k => ?_, fun k => g.strictMono.monotone (Fin.le_last _)⟩
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  rw [← h0]
  exact hmono (Nat.zero_le k)

/-- A node `k ≤ k_{T₀}` with `T₀ ≥ 1` has `s_k ≤ log T₀`. -/
private theorem ta_nodeT0 {n : ℕ} (g : GridNodes n) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {k : ℕ}
    (hk : k ≤ nodeT0 g T₀) : gridTime g k ≤ Real.log T₀ := by
  classical
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  have hne : ((Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨by simp, by rw [h0]; exact Real.log_nonneg hT₀⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ hne id
  have hkj : k ≤ j := by
    have e : nodeT0 g T₀ = ((Finset.range (n + 1)).filter fun k =>
        gridTime g k ≤ Real.log T₀).sup id := by
      unfold nodeT0
      congr
    rw [e, hjs] at hk
    exact hk
  exact ((ta_gridTime g).1 hkj).trans (Finset.mem_filter.1 hj).2

/-- The norm `‖f‖_{q,μ}` is continuous for `q > 0`. -/
private theorem ta_muNorm_continuous (η q : ℝ) (hq : 0 < q) :
    Continuous fun f : Site l → ℂ => muNorm l η q f := by
  unfold muNorm
  exact (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_apply x).norm.rpow_const fun _ => Or.inr hq.le)).rpow_const
    fun _ => Or.inr (one_div_nonneg.2 hq.le)

/-- The second assertion of (13.25): in the window and the low ratio, with
`T₀ = Y^δ` for small `δ`, for a translation-invariant stopping index `τ`, a node
`k ≤ k_{T₀}`, a site `i` and `q ∈ {2, 4}`, the coefficients set to zero after the stop have
`E‖D₁e_i‖_{q,μ}⁴ ≤ C T₀^{C'} Y^{−2}`. -/
theorem typ_driftCol (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL CT aρ : ℝ, 4 ≤ CL → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ C C' δ₀ : ℝ, 0 < C ∧ 0 ≤ C' ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → (∀ a ω, τ (siteShift a ω) = τ ω) →
    ∀ k ≤ nodeT0 g T₀, ∀ (i : Site l) (q : ℝ), (q = 2 ∨ q = 4) →
    let f := {ω | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω k}.indicator fun ω =>
      muNorm l z.im q (fun j => typDrift E 𝔪 ρ m g ω k j i) ^ 4
    Integrable f (gridMeasure P) ∧ ∫ ω, f ω ∂(gridMeasure P) ≤ C * T₀ ^ C' * m.im ^ (-2 : ℝ) := by
  intro CL CT aρ hCL hCT0 hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  obtain ⟨K, 𝔪n, hK, hnode⟩ := ta_node aE (4 / min 1 cg) (2 * CL + 10) haE hCa (by linarith)
  refine ⟨K, 4, 1 / 4, hK, by norm_num, by norm_num, fun δ hδ hδ₀ => ?_⟩
  obtain ⟨𝔪b, -, hbr⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hstop⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, hY1⟩ := ta_Y1 aE haE
  refine ⟨max (max 𝔪n 𝔪b) (max 𝔪s 𝔪y), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT ρ T₀ τ hτ hτs k hk i q hq f
  have h𝔪n : 𝔪n ≤ 𝔪 := (le_max_left _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪b : 𝔪b ≤ 𝔪 := (le_max_right _ _).trans ((le_max_left _ _).trans h𝔪)
  have h𝔪s : 𝔪s ≤ 𝔪 := (le_max_left _ _).trans ((le_max_right _ _).trans h𝔪)
  have h𝔪y : 𝔪y ≤ 𝔪 := (le_max_right _ _).trans ((le_max_right _ _).trans h𝔪)
  have hY : 1 ≤ m.im := hY1 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hT1 : 1 ≤ T₀ := Real.one_le_rpow hY hδ.le
  have hT4 : T₀ ^ 4 ≤ m.im := by
    have e : T₀ ^ 4 = m.im ^ (4 * δ) := by
      rw [show T₀ = m.im ^ δ from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
      norm_num
      ring_nf
    rw [e]
    calc m.im ^ (4 * δ) ≤ m.im ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = m.im := Real.rpow_one _
  have hs0 := (ta_gridTime g).2.1 k
  have hsT : gridTime g k ≤ CT * Real.log 𝔪 := ((ta_gridTime g).2.2 k).trans hT
  have hexp : Real.exp (gridTime g k) ≤ T₀ := by
    have := ta_nodeT0 g hT1 hk
    calc Real.exp (gridTime g k) ≤ Real.exp (Real.log T₀) := Real.exp_le_exp.2 this
      _ = T₀ := Real.exp_log (by linarith)
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  set A := {ω : GridSpace (Site l) n Ωs | typLive E 𝔪 cg ρ m g T₀ T₀ T₀ τ ω k} with hA
  set Φ : Site l → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
    muNorm l z.im q (fun j => typDrift E 𝔪 ρ m g ω k j i) ^ 4 with hΦ
  set B := K * T₀ ^ 4 * m.im ^ (-2 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hq0 : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  have hη : 0 < z.im := hm.1
  have hΦ0 : ∀ i ω, 0 ≤ Φ i ω := fun i ω => pow_nonneg (ta_mu_nonneg hη.le q _) 4
  -- the average over the columns on the event
  have havg : ∀ ω ∈ A, ((l : ℝ) ^ 2)⁻¹ * ∑ i, Φ i ω ≤ B := by
    intro ω hω
    obtain ⟨⟨hsome, hmarg⟩, hcolT⟩ := hω.2 k le_rfl
    obtain ⟨hst, hνp, -, hyd, -, -⟩ := hbr 𝔪 h𝔪b l hl hlC E hE m hm hgap
      (gridX g (1 / 𝔪) k ω, gridTime g k) ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0) hs0 hsT hmarg
    set ν := fun q : (Site l → ℝ) × ℝ =>
      (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) q ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)).getD 0
      with hν
    have hy : ∀ x, m.im / 2 ≤ (ν (gridX g (1 / 𝔪) k ω, gridTime g k) x).im ∧
        (ν (gridX g (1 / 𝔪) k ω, gridTime g k) x).im ≤ 2 * m.im := fun x => by
      rw [hνp]
      have h := hyd x
      change 1 / 2 ≤ ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0 x / (m.im : ℂ)).im ∧
        ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0 x / (m.im : ℂ)).im ≤ 2 at h
      rw [Complex.div_ofReal_im, le_div_iff₀ hY0, div_le_iff₀ hY0] at h
      constructor <;> linarith [h.1, h.2]
    have hdata : branchData 𝔪 E (1 / 𝔪) ν (gridX g (1 / 𝔪) k ω, gridTime g k) =
        typData E 𝔪 ρ m g ω k := by
      simp only [typData, branchData, hνp]
    have h := hnode 𝔪 h𝔪n l hl E hE m hm hlow ν _ (gridX g (1 / 𝔪) k ω) (gridTime g k) T₀ hst
      hs0 hexp hT1 hT4 hy (by rw [hdata]; exact hcolT) q hq
    rw [hdata] at h
    exact h
  -- translation
  have hDs : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs) i j,
      typDrift E 𝔪 ρ m g (siteShift a ω) k i j = typDrift E 𝔪 ρ m g ω k (i + a) (j + a) :=
    fun a ω i j => by
      have := congrFun (congrFun (typDrift_shift E 𝔪 ρ m g a ω k).1 i) j
      simpa using this
  have hΦs : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs), Φ 0 (siteShift a ω) = Φ a ω := by
    intro a ω
    simp only [hΦ, hDs, zero_add]
    rw [ta_mu_shift z.im q (fun j => typDrift E 𝔪 ρ m g ω k j a) a]
  have hAs : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs), siteShift a ω ∈ A ↔ ω ∈ A := by
    intro a ω
    simp only [hA, Set.mem_ofPred_eq, typLive, hτs]
    exact and_congr Iff.rfl (forall₂_congr fun j _ =>
      (typTests_shift E 𝔪 cg ρ m g T₀ T₀ T₀ 0 0 a ω j).1)
  -- measurability
  have hAm : MeasurableSet A := by
    have e : A = {ω | τ ω ≤ k}ᶜ ∩ ⋂ j, ⋂ (_ : j ≤ k),
        {ω | typNode E 𝔪 cg ρ m g T₀ T₀ T₀ ω j} := by
      ext ω
      simp only [hA, typLive, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iInter, not_le]
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
    · have h := hτ k
      rw [Nat.zero_add] at h
      exact (gridPast_le k _ h).compl
    · exact gridPast_le j _ ((hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT T₀ T₀ T₀ T₀ 0 0 0 0).1
        j).1
  have hD := ta_drift_measurable (Ωs := Ωs) (l := l) E 𝔪 ρ m g k
  have hΦm : ∀ i, Measurable (Φ i) := fun i => by
    have hc : Measurable fun ω => fun j => typDrift E 𝔪 ρ m g ω k j i :=
      measurable_pi_iff.mpr fun j => ta_meas_entry hD j i
    exact ((ta_muNorm_continuous z.im q hq0).measurable.comp hc).pow_const 4
  -- the pointwise bound of the sum over the columns
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hl0 : 0 < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hsum : ∀ ω, ∑ j, A.indicator (Φ j) ω ≤ (l : ℝ) ^ 2 * B := fun ω => by
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      have := havg ω hω
      rw [inv_mul_le_iff₀ hl0] at this
      exact this
    · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero]
      positivity
  have hfi : ∀ j, Integrable (A.indicator (Φ j)) μ := fun j => by
    refine (integrable_const ((l : ℝ) ^ 2 * B)).mono'
      (((hΦm j).indicator hAm).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun ω _ => hΦ0 j ω) ω)]
    exact (Finset.single_le_sum (f := fun j => A.indicator (Φ j) ω)
      (fun j _ => Set.indicator_nonneg (fun ω _ => hΦ0 j ω) ω) (Finset.mem_univ j)).trans
      (hsum ω)
  refine ⟨hfi i, ?_⟩
  -- every column has the same expectation
  have hsh : ∀ (a : Site l) (ω : GridSpace (Site l) n Ωs),
      A.indicator (Φ 0) (siteShift a ω) = A.indicator (Φ a) ω :=
    fun a ω => by
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem ((hAs a ω).2 h), Set.indicator_of_mem h, hΦs]
      · rw [Set.indicator_of_notMem (fun h' => h ((hAs a ω).1 h')), Set.indicator_of_notMem h]
  have hI : ∀ j, ∫ ω, A.indicator (Φ j) ω ∂μ = ∫ ω, A.indicator (Φ 0) ω ∂μ := fun j => by
    rw [← ta_shift_integral P j (A.indicator (Φ 0))]
    exact integral_congr_ae (ae_of_all _ fun ω => (hsh j ω).symm)
  have hS : ∑ j, ∫ ω, A.indicator (Φ j) ω ∂μ ≤ (l : ℝ) ^ 2 * B := by
    rw [← integral_finsetSum _ fun j _ => hfi j]
    calc ∫ ω, ∑ j, A.indicator (Φ j) ω ∂μ ≤ ∫ _ω, (l : ℝ) ^ 2 * B ∂μ :=
          integral_mono (integrable_finsetSum _ fun j _ => hfi j) (integrable_const _) hsum
      _ = (l : ℝ) ^ 2 * B := by simp
  simp only [hI, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hS
  have h0 : ∫ ω, A.indicator (Φ 0) ω ∂μ ≤ B := le_of_mul_le_mul_left hS hl0
  have hT4' : T₀ ^ (4 : ℝ) = T₀ ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change ∫ ω, A.indicator (Φ i) ω ∂μ ≤ K * T₀ ^ (4 : ℝ) * m.im ^ (-2 : ℝ)
  rw [hI i, hT4']
  exact h0

end Anderson2D.Evol
