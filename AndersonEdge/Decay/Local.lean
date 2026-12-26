module

public import AndersonEdge.Count.TorusTally
public import AndersonEdge.Cuts.Apriori
public import AndersonEdge.Cuts.Sign
public import AndersonEdge.Decay.Crossing

/-!
# Spectral averages over a common shift

The local estimate (4.13) [fmm:local] and the bound (4.14) [fmm:root] on a torus, for the operator
`H` itself and energies near either edge.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-! ### Norms on finite sets -/

/-- The norm on a finite set is homogeneous. -/
private theorem decayLocal_vecOn_smul {m : Type*} (c : ℂ) (ψ : m → ℂ) (X : Finset m) :
    vecOn (c • ψ) X = ‖c‖ * vecOn ψ X := by
  simp only [vecOn, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The norm on a finite set is nonnegative. -/
private theorem decayLocal_vecOn_nonneg {m : Type*} (ψ : m → ℂ) (X : Finset m) : 0 ≤ vecOn ψ X :=
  Real.sqrt_nonneg _

/-- The norm on a finite set is a Borel function of the vector. -/
private theorem decayLocal_vecOn_measurable {m : Type*} (X : Finset m) :
    Measurable fun ψ : m → ℂ => vecOn ψ X := by
  unfold vecOn
  fun_prop

/-- The square of the norm on a finite set. -/
private theorem decayLocal_vecOn_sq {m : Type*} (ψ : m → ℂ) (X : Finset m) :
    vecOn ψ X ^ 2 = ∑ x ∈ X, ‖ψ x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A vector that vanishes on `D` has norm zero on every subset of `D`. -/
private theorem decayLocal_vecOn_null {m : Type*} {ψ : m → ℂ} {X D : Finset m} (hX : X ⊆ D)
    (h : ∀ x ∈ D, ψ x = 0) : vecOn ψ X = 0 := by
  rw [vecOn, Finset.sum_eq_zero fun x hx => by simp [h x (hX hx)], Real.sqrt_zero]

/-- Sums over states of measurable block weights are almost everywhere measurable. -/
theorem torusSum_block_aemeasurable {l : ℕ} [NeZero l] {M : ℝ} (hM : 0 < M) {J : Set ℝ}
    (hJ : MeasurableSet J) (X Y : Finset (Site l)) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (torusSum M J fun _ ψ => g (vecOn ψ X, vecOn ψ Y)) (noiseLaw l) := by
  refine aemeasurable_torusSum hM hJ (g := fun _ ψ => g (vecOn ψ X, vecOn ψ Y)) ?_ ?_
  · exact hg.comp (((decayLocal_vecOn_measurable X).comp measurable_snd).prodMk
      ((decayLocal_vecOn_measurable Y).comp measurable_snd))
  · intro e ψ c hc
    rw [decayLocal_vecOn_smul, decayLocal_vecOn_smul, hc, one_mul, one_mul]

/-- The mark `‖P_X ψ‖²` of (4.13) [fmm:local]. -/
private theorem decayLocal_mark_sq {m : Type*} {X D : Finset m} (hX : X ⊆ D) :
    StateMark D fun ψ : m → ℂ => ENNReal.ofReal (vecOn ψ X ^ 2) where
  smul c ψ := by
    rw [decayLocal_vecOn_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  null ψ h := by simp [decayLocal_vecOn_null hX h]

/-- The mark of (4.14) [fmm:root]: the product of the two norms on the states with the smaller mass
on `Y`. -/
private theorem decayLocal_mark_root {m : Type*} {X D : Finset m} (hX : X ⊆ D) (Y : Finset m) :
    StateMark D fun ψ : m → ℂ =>
      if vecOn ψ Y ≤ vecOn ψ X then ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) else 0 where
  smul c ψ := by
    simp only [decayLocal_vecOn_smul]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
      simp only [mul_le_mul_iff_right₀ hc']
      split_ifs
      · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
      · rw [mul_zero]
  null ψ h := by simp [decayLocal_vecOn_null hX h]

/-! ### The average over the common shift -/

variable {l : ℕ} [NeZero l]

/-- The noise law is a probability measure. -/
private theorem decayLocal_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- Equal self-adjoint matrices have the same eigenvalues. -/
private theorem decayLocal_congr {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues = hB.eigenvalues := by
  subst h
  rfl

/-- The splitting of the mean over `B` for almost everywhere measurable functions,
§4.2 [ext:3.2]. -/
private theorem decayLocal_split (B : Finset (Site l)) {G : (Site l → ℝ) → ℝ≥0∞}
    (hG : AEMeasurable G (noiseLaw l)) :
    ∫⁻ V, G V ∂noiseLaw l = ∫⁻ V, ∫⁻ g, G (withMean B g V)
      ∂ProbabilityTheory.gaussianReal 0 1 ∂noiseLaw l := by
  set N := toMeasurable (noiseLaw l) {V | ¬G V = hG.mk G V} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : noiseLaw l N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hG.ae_eq_mk
  have hw : Measurable fun p : (Site l → ℝ) × ℝ => withMean B p.2 p.1 := by
    refine Measurable.of_eval fun x => ?_
    unfold withMean centreOn
    split_ifs <;> fun_prop
  have h1 : ∫⁻ V, ∫⁻ g, N.indicator 1 (withMean B g V) ∂ProbabilityTheory.gaussianReal 0 1
      ∂noiseLaw l = 0 := by
    rw [← noise_split_mean B (measurable_one.indicator hNm), lintegral_indicator_one hNm, hN0]
  have hm : Measurable fun p : (Site l → ℝ) × ℝ =>
      N.indicator (1 : (Site l → ℝ) → ℝ≥0∞) (withMean B p.2 p.1) :=
    (measurable_one.indicator hNm).comp hw
  rw [lintegral_congr_ae hG.ae_eq_mk, noise_split_mean B hG.measurable_mk]
  refine lintegral_congr_ae ?_
  rw [lintegral_eq_zero_iff hm.lintegral_prod_right'] at h1
  filter_upwards [h1] with V hV
  have h2 : (fun g => N.indicator (1 : (Site l → ℝ) → ℝ≥0∞) (withMean B g V))
      =ᵐ[ProbabilityTheory.gaussianReal 0 1] 0 :=
    (lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hV
  refine lintegral_congr_ae ?_
  filter_upwards [h2] with g hg
  by_contra hne
  have h3 : withMean B g V ∈ N := subset_toMeasurable _ _ fun h => hne h.symm
  simp [Set.indicator_of_mem h3] at hg

/-- The sum over states at the noise `sg V` is a sum over an eigenbasis of `torusH`, when the
spectrum is simple; §4 [ext:3]. -/
private theorem decayLocal_states {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) (J : Set ℝ)
    {D : Finset (Site l)} {m : (Site l → ℂ) → ℝ≥0∞} (hm : StateMark D m)
    {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (V : Site l → ℝ)
    (hAV : A = torusH sg lam V)
    (hs : Function.Injective hA.eigenvalues) :
    torusSum (invDisorder lam) J (fun _ => m) (fun x => sg * V x) =
      ∑ i, ((fun e => sg * e) ⁻¹' J).indicator (fun _ => m ⇑(hA.eigenvectorBasis i))
        (hA.eigenvalues i) := by
  have hsq : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hH : hamiltonian (invDisorder lam) (fun x => sg * V x) = (sg : ℂ) • A := by
    rw [hamiltonian_invDisorder hlam, hAV, torusH, smul_add, smul_smul, ← Complex.ofReal_mul, hsq,
      Complex.ofReal_one, one_smul, ← Matrix.diagonal_smul]
    congr 2
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hF : simpleFrame (invDisorder lam) (fun x => sg * V x) (fun i => sg * hA.eigenvalues i)
      (hA.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ) := by
    refine ⟨fun i j h => hs ?_, ?_, ?_⟩
    · have := congrArg (fun a => sg * a) h
      simpa only [← mul_assoc, hsq, one_mul] using this
    · exact Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.property
    · rw [hH, Matrix.smul_mul]
      ext x j
      have h2 := congrFun (hA.mulVec_eigenvectorBasis j) x
      have h3 : (A * (hA.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)) x j =
          A.mulVec ⇑(hA.eigenvectorBasis j) x := rfl
      rw [Matrix.smul_apply, h3, h2, Matrix.mul_diagonal,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      ring
  rw [torusSum_eq_frame hF J (g := fun _ => m) fun _ ψ c hc => by rw [hm.smul, hc]; simp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- The operator with the mean over `D` replaced lies on the line of shifts of §4.5 [ext:3.5]. -/
private theorem decayLocal_line (sg lam : ℝ) {κ : ℝ} (hκ : 0 < κ) (D : Finset (Site l)) (g : ℝ)
    (V : Site l → ℝ) : torusH sg lam (withMean D g V) =
      crossH (torusH sg lam (withMean D 0 V)) D κ (-(κ * lam / Real.sqrt D.card * g)) := by
  rw [torusH, torusH, crossH, add_sub_assoc, Matrix.diagonal_sub]
  congr 2
  funext x
  by_cases h : x ∈ D
  · simp only [withMean, h, ite_true, zero_div, add_zero, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  · simp [withMean, h]

/-- The spectrum is simple off finitely many shifts of the operator with the mean over `D`
removed, §4.5 [ext:3.5]. -/
private theorem decayLocal_simple {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (D : Finset (Site l)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ V ∂noiseLaw l, {t : ℝ | ¬Function.Injective (crossH_isHermitian
      (torusH_isHermitian sg lam (withMean D 0 V)) D κ t).1.eigenvalues}.Finite := by
  filter_upwards [crossing_ae_simple hsg hlam D hκ] with V hV
  set t₀ : ℝ := κ * lam * ((∑ y ∈ D, V y) / D.card) with ht₀
  refine (hV.preimage (f := fun t => t₀ + t) (add_right_injective t₀).injOn).subset fun t ht => ?_
  have h : crossH (torusH sg lam (withMean D 0 V)) D κ t =
      crossH (torusH sg lam V) D κ (t₀ + t) := by
    rw [torusH, torusH, crossH, crossH, add_sub_assoc, add_sub_assoc, Matrix.diagonal_sub,
      Matrix.diagonal_sub]
    congr 2
    funext x
    by_cases h : x ∈ D
    · simp only [withMean, h, ite_true, zero_div, add_zero, ← Complex.ofReal_sub, centreOn, ht₀]
      congr 1
      field_simp
      ring
    · simp [withMean, h]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht ⊢
  rwa [← decayLocal_congr h (crossH_isHermitian (torusH_isHermitian sg lam _) D κ t).1]

/-- The mean of a sum over states with a mark on `D`: the average over the common shift on `D`
turned into an integral over the energy, §4.5 [ext:3.5]. -/
private theorem decayLocal_mean {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (D : Finset (Site l)) {κ : ℝ} (hκ : 0 < κ) {σ : NNReal}
    (hσ : (σ : ℝ) = κ * lam / Real.sqrt D.card) (hσ0 : 0 < σ) {J : Set ℝ} (hJ : MeasurableSet J)
    {m : (Site l → ℂ) → ℝ≥0∞} (hmm : Measurable m) (hm : StateMark D m)
    (hG : AEMeasurable (torusSum (invDisorder lam) J fun _ => m) (noiseLaw l)) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun _ => m) V ∂noiseLaw l =
      ∫⁻ V, (ENNReal.ofReal κ * ∫⁻ E in (fun e => sg * e) ⁻¹' J, ∑ i : D,
        ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-(schurOn_isHermitian (torusK_isHermitian sg lam κ
          E (withMean D 0 V)) D).eigenvalues i) *
          m (crossVec (torusK sg lam κ E (withMean D 0 V)) D ⇑((schurOn_isHermitian
            (torusK_isHermitian sg lam κ E (withMean D 0 V)) D).eigenvectorBasis i)))
        ∂noiseLaw l := by
  have hP := noiseLaw_sign (l := l) hsg
  have hG' : AEMeasurable (fun V : Site l → ℝ =>
      torusSum (invDisorder lam) J (fun _ => m) fun x => sg * V x) (noiseLaw l) :=
    hG.comp_quasiMeasurePreserving hP.quasiMeasurePreserving
  have h1 : ∫⁻ V, torusSum (invDisorder lam) J (fun _ => m) V ∂noiseLaw l =
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ => m) (fun x => sg * V x) ∂noiseLaw l := by
    conv_lhs => rw [← hP.map_eq]
    exact lintegral_map' (by rwa [hP.map_eq]) hP.measurable.aemeasurable
  rw [h1, decayLocal_split D hG']
  refine lintegral_congr_ae ?_
  filter_upwards [decayLocal_simple hsg hlam D hκ] with V hV
  have hv : σ ^ 2 ≠ 0 := (pow_pos hσ0 2).ne'
  have hσ' : (0 : ℝ) < σ := hσ0
  have hJ' : MeasurableSet ((fun e : ℝ => sg * e) ⁻¹' J) := measurable_const_mul sg hJ
  set H := torusH sg lam (withMean D 0 V) with hH
  have hHh : H.IsHermitian := torusH_isHermitian sg lam _
  set F : ℝ → ℝ≥0∞ := fun t => ∑ i, ((fun e => sg * e) ⁻¹' J).indicator
    (fun _ => m ⇑((crossH_isHermitian hHh D κ t).1.eigenvectorBasis i))
      ((crossH_isHermitian hHh D κ t).1.eigenvalues i) with hF
  have hgp : MeasurePreserving (fun g : ℝ => -(σ : ℝ) * g)
      (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 (σ ^ 2)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (neg_sq _)
  have hemb : MeasurableEmbedding fun g : ℝ => -(σ : ℝ) * g :=
    (MeasurableEquiv.mulLeft₀ _ (neg_ne_zero.2 hσ'.ne')).measurableEmbedding
  have hna := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
  have h2 : ∫⁻ g, torusSum (invDisorder lam) J (fun _ => m) (fun x => sg * withMean D g V x)
      ∂ProbabilityTheory.gaussianReal 0 1 =
        ∫⁻ t, F t ∂ProbabilityTheory.gaussianReal 0 (σ ^ 2) := by
    rw [← hgp.lintegral_comp_emb hemb]
    refine lintegral_congr_ae ?_
    filter_upwards [hgp.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 (hV.measure_zero _))] with g hg
    refine decayLocal_states hsg hlam J hm (crossH_isHermitian hHh D κ _).1 _ ?_ (not_not.1 hg)
    rw [decayLocal_line sg lam hκ, hσ, neg_mul]
  rw [h2, ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ProbabilityTheory.measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
  have hdeg : ∀ ψ : Site l → ℂ, ENNReal.ofReal (vecOn ψ D ^ 2) *
      m (((vecOn ψ D)⁻¹ : ℂ) • ψ) = m ψ := by
    intro ψ
    rcases eq_or_ne (vecOn ψ D) 0 with h | h
    · rw [h]
      have h0 := decayLocal_vecOn_sq ψ D
      rw [h, zero_pow two_ne_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ => sq_nonneg _] at h0
      rw [hm.null ψ fun x hx => by simpa using h0 x hx]
      simp
    · rw [hm.smul, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (decayLocal_vecOn_nonneg _ _), ← mul_pow, mul_inv_cancel₀ h]
      simp
  have h3 := crossing_formula hHh D hκ hV (ProbabilityTheory.measurable_gaussianPDF 0 (σ ^ 2))
    (Φ := fun _ _ => m) (hmm.comp (measurable_snd.comp measurable_snd))
    (fun _ _ ψ c hc => by rw [hm.smul, hc]; simp) hJ'
  simp only [hdeg] at h3
  exact h3

/-! ### Summation over shells -/

/-- Nonnegative numbers with quadratic growth of the partial sums, summed over the shells
`n ≤ |τ| < n + 1` against a Gaussian density of standard deviation at most two; the summation before
(4.13) [fmm:local] and (4.14) [fmm:root]. -/
private theorem decayLocal_shells : ∃ C : ℝ, 1 ≤ C ∧ ∀ σ : NNReal, 0 < σ → (σ : ℝ) ≤ 2 →
    ∀ {ι : Type} [Fintype ι] (τ a : ι → ℝ) (B : ℝ), (∀ i, 0 ≤ a i) → 0 ≤ B →
      (∀ T : ℝ, 0 ≤ T → ∑ i with |τ i| ≤ T, a i ≤ B * (1 + T) ^ 2) →
        ∑ i, ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-τ i) * ENNReal.ofReal (a i) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * B) := by
  have hsm : Summable fun n : ℕ => Real.exp (-(n : ℝ) ^ 2 / 8) * ((n : ℝ) + 2) ^ 2 := by
    have h1 := ((summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 2
      (r := 1 / 8) (by norm_num))).mul_left (Real.exp (1 / 4))
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have h3 : Real.exp (-(n : ℝ) ^ 2 / 8) ≤
        Real.exp (1 / 4) * Real.exp (-(1 / 8) * ((n + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    calc _ ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8) * ((n + 2 : ℕ) : ℝ)) * ((n : ℝ) + 2) ^ 2 := by
          gcongr
      _ = _ := by push_cast; ring
  set S := ∑' n : ℕ, Real.exp (-(n : ℝ) ^ 2 / 8) * ((n : ℝ) + 2) ^ 2 with hS
  refine ⟨max 1 S, le_max_left _ _, fun σ hσ hσ2 ι _ τ a B ha hB h => ?_⟩
  have hσ' : (0 : ℝ) < σ := hσ
  have hpdf : ∀ t : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (-t) ≤
      (σ : ℝ)⁻¹ * Real.exp (-(⌊|t|⌋₊ : ℝ) ^ 2 / 8) := by
    intro t
    rw [ProbabilityTheory.gaussianPDFReal]
    have h1 : (σ : ℝ) ≤ Real.sqrt (2 * Real.pi * ((σ ^ 2 : NNReal) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      push_cast
      nlinarith [Real.pi_gt_three, sq_nonneg (σ : ℝ)]
    have h2 : (⌊|t|⌋₊ : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (abs_nonneg t)) 2
    refine mul_le_mul (inv_anti₀ hσ' h1) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    push_cast
    rw [sub_zero, neg_sq, neg_div, neg_div, neg_le_neg_iff]
    refine div_le_div₀ (sq_nonneg _) h2 (by positivity) ?_
    nlinarith
  have hmain : ∑ i, Real.exp (-(⌊|τ i|⌋₊ : ℝ) ^ 2 / 8) * a i ≤ S * B := by
    set R := Finset.univ.image fun i => ⌊|τ i|⌋₊ with hR
    rw [← Finset.sum_fiberwise_of_maps_to (t := R) (g := fun i => ⌊|τ i|⌋₊)
      fun i hi => Finset.mem_image_of_mem _ hi]
    calc _ ≤ ∑ n ∈ R, Real.exp (-(n : ℝ) ^ 2 / 8) * ((n : ℝ) + 2) ^ 2 * B := by
          refine Finset.sum_le_sum fun n _ => ?_
          have h1 : ∑ i with ⌊|τ i|⌋₊ = n, Real.exp (-(⌊|τ i|⌋₊ : ℝ) ^ 2 / 8) * a i =
              Real.exp (-(n : ℝ) ^ 2 / 8) * ∑ i with ⌊|τ i|⌋₊ = n, a i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
          rw [h1, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have h2 := h ((n : ℝ) + 1) (by positivity)
          calc _ ≤ ∑ i with |τ i| ≤ (n : ℝ) + 1, a i := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ha i
                have h3 := (Finset.mem_filter.1 hi).2
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                rw [← h3]
                exact (Nat.lt_floor_add_one _).le
            _ ≤ _ := h2
            _ = _ := by ring
      _ = (∑ n ∈ R, Real.exp (-(n : ℝ) ^ 2 / 8) * ((n : ℝ) + 2) ^ 2) * B := by
          rw [Finset.sum_mul]
      _ ≤ S * B := mul_le_mul_of_nonneg_right
          (hsm.sum_le_tsum _ fun n _ => by positivity) hB
  calc _ = ∑ i, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (-τ i) * a i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [ProbabilityTheory.gaussianPDF, ENNReal.ofReal_mul
            (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
    _ = ENNReal.ofReal (∑ i, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (-τ i) * a i) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (ha i)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ ∑ i, (σ : ℝ)⁻¹ * (Real.exp (-(⌊|τ i|⌋₊ : ℝ) ^ 2 / 8) * a i) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hpdf _) (ha i)
          _ = (σ : ℝ)⁻¹ * ∑ i, Real.exp (-(⌊|τ i|⌋₊ : ℝ) ^ 2 / 8) * a i := by rw [Finset.mul_sum]
          _ ≤ (σ : ℝ)⁻¹ * (S * B) := by gcongr
          _ ≤ (σ : ℝ)⁻¹ * (max 1 S * B) := by gcongr; exact le_max_right _ _
          _ = _ := by ring

/-- Hölder's inequality with exponents `2/(2-p)` and `2/p` in the form used before
(4.14) [fmm:root]. -/
private theorem decayLocal_holder {ι : Type} (s : Finset ι) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, a i ^ (2 - p) * b i ^ p ≤
      (∑ i ∈ s, a i ^ 2) ^ (1 - p / 2) * (∑ i ∈ s, b i ^ 2) ^ (p / 2) := by
  have hpq : (1 - p / 2)⁻¹.HolderConjugate (p / 2)⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ (by linarith)).2 (by linarith), ?_⟩
    rw [inv_inv, inv_inv]
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq (f := fun i => a i ^ (2 - p))
    (g := fun i => b i ^ p) (fun i _ => Real.rpow_nonneg (ha i) _)
    fun i _ => Real.rpow_nonneg (hb i) _
  have h1 : ∀ i, (a i ^ (2 - p)) ^ (1 - p / 2)⁻¹ = a i ^ 2 := fun i => by
    rw [← Real.rpow_mul (ha i), show (2 - p) * (1 - p / 2)⁻¹ = (2 : ℕ) by
      have : 1 - p / 2 ≠ 0 := by linarith
      push_cast
      rw [← div_eq_mul_inv, div_eq_iff this]
      ring, Real.rpow_natCast]
  have h2 : ∀ i, (b i ^ p) ^ (p / 2)⁻¹ = b i ^ 2 := fun i => by
    rw [← Real.rpow_mul (hb i), show p * (p / 2)⁻¹ = (2 : ℕ) by
      push_cast
      field_simp, Real.rpow_natCast]
  simpa only [h1, h2, one_div, inv_inv] using h

/-- For `β ≤ α` the product is at most `α^{2-p} β^p`, before (4.14) [fmm:root]. -/
private theorem decayLocal_interp {a b p : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hp' : p < 1) :
    a * b ≤ a ^ (2 - p) * b ^ p := by
  rcases hb.eq_or_lt with rfl | hb0
  · rw [mul_zero]
    positivity
  have ha0 : 0 < a := hb0.trans_le hab
  calc a * b = a * (b ^ (1 - p) * b ^ p) := by
        rw [← Real.rpow_add hb0, sub_add_cancel, Real.rpow_one]
    _ ≤ a * (a ^ (1 - p) * b ^ p) := by
        have := Real.rpow_le_rpow hb hab (by linarith : 0 ≤ 1 - p)
        gcongr
    _ = a ^ (2 - p) * b ^ p := by
        rw [← mul_assoc, show (2 : ℝ) - p = 1 + (1 - p) by ring, Real.rpow_add ha0, Real.rpow_one]

/-! ### Weights and parameters -/

/-- A compression of `K` depends only on the potential on the set. -/
private theorem decayLocal_compress_congr (sg lam κ E : ℝ) {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) :
    compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D := by
  ext x y
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply]
  by_cases hxy : (x : Site l) = y
  · rw [hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h _ y.property]
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]

/-- The weight of a compression depends only on the compression. -/
private theorem decayLocal_weight_congr {sg lam κ E : ℝ} {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D) :
    boxWeight sg lam κ E D V = boxWeight sg lam κ E D V' := by
  simp only [boxWeight, h]

/-- The weight is at least one. -/
private theorem decayLocal_one_le (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    1 ≤ boxWeight sg lam κ E D V := (opWeight_spec _).1

/-- The size of the shift by the mean over a set of `N` sites with `L² ≤ N ≤ (m L)²`: at most two,
and at least a multiple of `1 / √s`, §4.2 [ext:3.2]. -/
private theorem decayLocal_sigma {lam s κ : ℝ} (hS : IsScale lam s κ) {N : ℕ} {m : ℝ} (hm : 0 ≤ m)
    (hN : scaleLen lam s ^ 2 ≤ N) (hN' : (N : ℝ) ≤ (m * scaleLen lam s) ^ 2) :
    ∃ σ : NNReal, (σ : ℝ) = κ * lam / Real.sqrt N ∧ 0 < σ ∧ (σ : ℝ) ≤ 2 ∧
      (σ : ℝ)⁻¹ ≤ 2 * m * Real.sqrt s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hS.one_le
  have hl := hS.lam_pos
  have hh : 0 < lam * Real.sqrt s := by positivity
  have hh1 := hS.h_le
  have hκ := hS.le_kappa
  have hκL := hS.kappa_le
  have hL : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hL1 : 1 ≤ scaleLen lam s := Nat.one_le_ceil_iff.2 (by positivity)
  have hL1' : (1 : ℝ) ≤ scaleLen lam s := by exact_mod_cast hL1
  have hN0 : (scaleLen lam s : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
  change κ ≤ (scaleLen lam s : ℝ) ^ 2 at hκL
  set L : ℝ := (scaleLen lam s : ℝ)
  have hLh : L * (lam * Real.sqrt s) ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hL.le hh.le
    rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
    linarith
  have hκ0 : 0 < κ := by
    by_contra hc
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (sq_nonneg (lam * Real.sqrt s))]
  have hNL : L ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hN0
  have hNm : Real.sqrt N ≤ m * L := Real.sqrt_le_left (by positivity) |>.2 hN'
  have hNpos : 0 < Real.sqrt N := by linarith
  have hσ : 0 < κ * lam / Real.sqrt N := by positivity
  refine ⟨⟨_, hσ.le⟩, rfl, hσ, ?_, ?_⟩
  · change κ * lam / Real.sqrt N ≤ 2
    rw [div_le_iff₀ hNpos]
    have h1 : lam * L ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ lam * L)]
    calc κ * lam ≤ L ^ 2 * lam := by gcongr
      _ = lam * L * L := by ring
      _ ≤ 2 * Real.sqrt N := by gcongr
  · change (κ * lam / Real.sqrt N)⁻¹ ≤ _
    rw [inv_div, div_le_iff₀ (by positivity)]
    calc Real.sqrt N ≤ m * L := hNm
      _ ≤ m * L * (κ * (lam * Real.sqrt s) ^ 2) := le_mul_of_one_le_right (by positivity) hκ
      _ = m * (L * (lam * Real.sqrt s)) * (Real.sqrt s * (κ * lam)) := by ring
      _ ≤ m * 2 * (Real.sqrt s * (κ * lam)) := by gcongr
      _ = _ := by ring

/-- The signs of the parameters of §4 [ext:3]. -/
private theorem decayLocal_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < κ ∧ 1 ≤ scaleLen lam s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  refine ⟨?_, Nat.one_le_ceil_iff.2 (by positivity)⟩
  by_contra hc
  linarith [hS.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
    (sq_nonneg (lam * Real.sqrt s))]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem decayLocal_card_ge (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- A ball of radius `r` on a torus of any side has at most `(2 r + 1)²` sites. -/
private theorem decayLocal_card_le (x : Site l) (r : ℕ) : (tball x r).card ≤ (2 * r + 1) ^ 2 := by
  have h1 : ∀ a b : ZMod l, cyclicDist b a ≤ r →
      b ∈ (Finset.range (2 * r + 1)).image fun k : ℕ => a - (r : ZMod l) + (k : ZMod l) := by
    intro a b h
    refine Finset.mem_image.2 ?_
    rcases min_le_iff.1 h with h | h
    · refine ⟨r + (b - a).val, Finset.mem_range.2 (by omega), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · refine ⟨r - (a - b).val, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      ring
  have h2 : tball x r ⊆
      ((Finset.range (2 * r + 1)).image fun k : ℕ => x.1 - (r : ZMod l) + (k : ZMod l)) ×ˢ
        ((Finset.range (2 * r + 1)).image fun k : ℕ => x.2 - (r : ZMod l) + (k : ZMod l)) := by
    intro z hz
    have h := (Finset.mem_filter.1 hz).2
    exact Finset.mem_product.2 ⟨h1 _ _ ((le_max_left _ _).trans h),
      h1 _ _ ((le_max_right _ _).trans h)⟩
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.card_product, sq]
  gcongr <;> exact Finset.card_image_le.trans (Finset.card_range _).le

/-- (4.4) [fmm:trace] with a constant at least one. -/
private theorem decayLocal_trace : ∃ C : ℝ, 1 ≤ C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
    IsScale lam s κ → ∀ (l : ℕ) [NeZero l] (V : Site l → ℝ) (D : Finset (Site l)) (z : Site l)
    (ρ : ℕ), 4 * scaleLen lam s ≤ ρ → 2 * ρ + 2 ≤ l → tball z ρ ⊆ D →
      TraceGrowth (schurOn_isHermitian (torusK_isHermitian sg lam κ E V) D)
        (Finset.univ.filter fun x : D => torusDist (x : Site l) z ≤ ρ - 4 * scaleLen lam s)
        (C * boxWeight sg lam κ E (tball z ρ) V) := by
  obtain ⟨C, hC, h⟩ := schur_traceGrowth
  refine ⟨max 1 C, le_max_left _ _, fun sg lam s κ E hsg hS l _ V D z ρ h1 h2 h3 => ?_⟩
  refine fun T hT => (h sg lam s κ E hsg hS l V D z ρ h1 h2 h3 T hT).trans ?_
  have := zero_le_one.trans (decayLocal_one_le sg lam κ E (tball z ρ) V)
  gcongr
  exact le_max_right _ _

/-- A ball of smaller radius is contained in the larger one. -/
private theorem decayLocal_ball_mono (x : Site l) {r r' : ℕ} (h : r ≤ r') :
    tball x r ⊆ tball x r' := fun _ hy =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.trans h⟩

/-- With the mean over `D` removed, the potential on `D` is the centred one. -/
private theorem decayLocal_weight_mean (sg lam κ E : ℝ) {D D' : Finset (Site l)} (h : D' ⊆ D)
    (V : Site l → ℝ) :
    boxWeight sg lam κ E D' (withMean D 0 V) = boxWeight sg lam κ E D' (centreOn D V) :=
  decayLocal_weight_congr (decayLocal_compress_congr _ _ _ _ fun x hx => by
    simp [withMean, h hx])

/-- The weight with the mean removed is a Borel function of the energy and the potential. -/
private theorem decayLocal_weight_measurable (sg lam κ : ℝ) (D : Finset (Site l)) :
    Measurable fun q : ℝ × (Site l → ℝ) => barWeight sg lam κ q.1 D q.2 := by
  refine (opWeight_continuous (fun q : ℝ × (Site l → ℝ) => compress_isHermitian
    (torusK_isHermitian sg lam κ q.1 (centreOn D q.2)) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq, centreOn]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The norm of an extended vector on a subset of `D` is the norm of its values there. -/
private theorem decayLocal_vecOn_cross {K : Matrix (Site l) (Site l) ℂ} {D : Finset (Site l)}
    {z : Site l} {r : ℕ} (h : tball z r ⊆ D) (v : D → ℂ) :
    vecOn (crossVec K D v) (tball z r) ^ 2 =
      ∑ x ∈ Finset.univ.filter (fun x : D => torusDist (x : Site l) z ≤ r), ‖v x‖ ^ 2 := by
  have h1 : ∀ x : D, ‖v x‖ ^ 2 = ‖crossVec K D v x‖ ^ 2 := fun x => by simp [crossVec]
  rw [decayLocal_vecOn_sq, Finset.sum_filter]
  simp only [h1]
  rw [Finset.sum_coe_sort D fun y =>
    if torusDist y z ≤ r then ‖crossVec K D v y‖ ^ 2 else 0, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
  constructor
  · intro hy
    exact Finset.mem_filter.2 ⟨h hy, (Finset.mem_filter.1 hy).2⟩
  · intro hy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩

/-- An integral over the energies `sg E` with `E` in `J`. -/
private theorem decayLocal_reflect {sg : ℝ} (hsg : IsEdgeSign sg) (J : Set ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ E in (fun e => sg * e) ⁻¹' J, f E = ∫⁻ E in J, f (sg * E) := by
  have hsq : ∀ e, sg * (sg * e) = e := fun e => by
    rcases hsg with rfl | rfl <;> ring
  have hp : MeasurePreserving (fun e : ℝ => sg * e) volume volume := by
    rcases hsg with rfl | rfl
    · simp only [one_mul]
      exact MeasurePreserving.id _
    · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  have h0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have := hp.setLIntegral_comp_preimage_emb (MeasurableEquiv.mulLeft₀ sg h0).measurableEmbedding
    (fun e => f (sg * e)) J
  simpa only [hsq] using this

/-! ### The local estimate -/

/-- (4.13) [fmm:local] for a ball of any radius `ρ ≥ L`. The factor `h⁻²` is at most `L²`; at
`s = 1` it is the unit of energy of §10.4 [ss:two-cuts:4], and the bound is linear in `T`. -/
theorem local_mass_le : ∃ C : ℝ, 0 < C ∧ ∀ sg lam s T : ℝ, IsEdgeSign sg → 0 < lam → lam ≤ 1 →
    1 ≤ s → lam * Real.sqrt s ≤ 1 → 1 ≤ T → ∀ J : Set ℝ, MeasurableSet J →
    (∀ E ∈ J, shiftedEdge lam ≤ sg * E + (T - 1) * (lam * Real.sqrt s) ^ 2) →
    ∀ (l : ℕ) [NeZero l] (x : Site l) (ρ : ℕ), scaleLen lam s ≤ ρ →
      2 * (ρ + 4 * scaleLen lam s) + 2 ≤ l →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal (vecOn ψ (tball x ρ) ^ 2)) V
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.sqrt s * ((lam * Real.sqrt s) ^ 2)⁻¹ *
            ((ρ : ℝ) / scaleLen lam s) ^ 3 * T) * volume J := by
  obtain ⟨C₁, hC₁, hsh⟩ := decayLocal_shells
  obtain ⟨C₂, hC₂, htr⟩ := decayLocal_trace
  obtain ⟨A, hA⟩ := dirWeight_centred_moment
  refine ⟨C₁ * 22 * (C₂ * (max 1 (A 1) * 25)), by positivity, ?_⟩
  intro sg lam s T hsg hl hl1 hs hh hT J hJ hE l _ x ρ hρ hρl
  have := decayLocal_prob l
  have hh0 : 0 < lam * Real.sqrt s := mul_pos hl (Real.sqrt_pos.2 (by linarith))
  set κ := ((lam * Real.sqrt s) ^ 2)⁻¹ with hκ
  have hS : IsScale lam s κ := by
    refine ⟨hl, hl1, hs, hh, (inv_mul_cancel₀ (by positivity)).ge, ?_⟩
    rw [hκ, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
  obtain ⟨hκ0, hL1⟩ := decayLocal_scale hS
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast hL1
  have hρ' : (scaleLen lam s : ℝ) ≤ ρ := by exact_mod_cast hρ
  set L := scaleLen lam s with hLdef
  set D := tball x (ρ + 4 * L) with hD
  have hX : tball x ρ ⊆ D := decayLocal_ball_mono x (by omega)
  have hN : L ^ 2 ≤ D.card :=
    (Nat.pow_le_pow_left (by omega) 2).trans (decayLocal_card_ge x (by omega))
  have hN' : (D.card : ℝ) ≤ (11 * ((ρ : ℝ) / L) * L) ^ 2 := by
    have h1 : D.card ≤ (11 * ρ) ^ 2 :=
      (decayLocal_card_le x _).trans (Nat.pow_le_pow_left (by omega) 2)
    rw [mul_assoc, div_mul_cancel₀ _ hL0.ne']
    exact_mod_cast h1
  obtain ⟨σ, hσ, hσ0, hσ2, hσi⟩ := decayLocal_sigma hS (by positivity) hN hN'
  have hσ' : (0 : ℝ) < σ := hσ0
  have hsq2 : Measurable fun ψ : Site l → ℂ => ENNReal.ofReal (vecOn ψ (tball x ρ) ^ 2) :=
    ((decayLocal_vecOn_measurable _).pow_const 2).ennreal_ofReal
  have hJ' : MeasurableSet ((fun e : ℝ => sg * e) ⁻¹' J) := measurable_const_mul sg hJ
  have hvol : volume ((fun e : ℝ => sg * e) ⁻¹' J) = volume J := by
    have := decayLocal_reflect hsg J fun _ => 1
    simpa using this
  have hW1 : ∀ E V, 1 ≤ barWeight sg lam κ E D V := fun E V => decayLocal_one_le _ _ _ _ _ _
  have hWm := decayLocal_weight_measurable sg lam κ D
  have hpt : ∀ (V : Site l → ℝ) (E : ℝ), ∑ i : D,
      ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-(schurOn_isHermitian (torusK_isHermitian sg lam κ
        E (withMean D 0 V)) D).eigenvalues i) *
        ENNReal.ofReal (vecOn (crossVec (torusK sg lam κ E (withMean D 0 V)) D
          ⇑((schurOn_isHermitian (torusK_isHermitian sg lam κ E (withMean D 0 V))
            D).eigenvectorBasis i)) (tball x ρ) ^ 2) ≤
      ENNReal.ofReal (C₁ * (σ : ℝ)⁻¹ * C₂) * ENNReal.ofReal (barWeight sg lam κ E D V) := by
    intro V E
    have h0 := zero_le_one.trans (hW1 E V)
    refine (hsh σ hσ0 hσ2 _ _ (C₂ * barWeight sg lam κ E D V) (fun i => sq_nonneg _)
      (by positivity) fun U hU => ?_).trans ?_
    · have h1 := htr sg lam s κ E hsg hS l (withMean D 0 V) D x (ρ + 4 * L) (by omega) (by omega)
        subset_rfl U hU
      rw [decayLocal_weight_mean sg lam κ E subset_rfl, ← hLdef, Nat.add_sub_cancel] at h1
      simp only [decayLocal_vecOn_cross hX]
      refine h1.trans ?_
      change C₂ * barWeight sg lam κ E D V * (1 + U) ≤ _
      gcongr
      nlinarith
    · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  have hG : AEMeasurable (torusSum (invDisorder lam) J fun _ (ψ : Site l → ℂ) =>
      ENNReal.ofReal (vecOn ψ (tball x ρ) ^ 2)) (noiseLaw l) :=
    torusSum_block_aemeasurable (inv_pos.2 (by positivity)) hJ (tball x ρ) (tball x ρ)
      (g := fun q => ENNReal.ofReal (q.1 ^ 2)) (by fun_prop)
  refine (decayLocal_mean hsg hl D hκ0 hσ hσ0 hJ hsq2 (decayLocal_mark_sq hX) hG).trans_le ?_
  calc _ ≤ ∫⁻ V, (ENNReal.ofReal κ * ∫⁻ E in (fun e => sg * e) ⁻¹' J,
          ENNReal.ofReal (C₁ * (σ : ℝ)⁻¹ * C₂) * ENNReal.ofReal (barWeight sg lam κ E D V))
          ∂noiseLaw l :=
        lintegral_mono fun V => mul_le_mul_right (lintegral_mono fun E => hpt V E) _
    _ = ENNReal.ofReal κ * ∫⁻ E in (fun e => sg * e) ⁻¹' J, ∫⁻ V,
          ENNReal.ofReal (C₁ * (σ : ℝ)⁻¹ * C₂) * ENNReal.ofReal (barWeight sg lam κ E D V)
          ∂noiseLaw l := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
        exact ((hWm.comp measurable_swap).ennreal_ofReal.const_mul _).aemeasurable
    _ ≤ ENNReal.ofReal κ * ∫⁻ _ in (fun e => sg * e) ⁻¹' J,
          ENNReal.ofReal (C₁ * (σ : ℝ)⁻¹ * C₂) *
            ENNReal.ofReal (max 1 (A 1) * (25 * ((ρ : ℝ) / L) ^ 2 * T)) := by
        refine mul_le_mul_right (setLIntegral_mono' hJ' fun E hE' => ?_) _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ?_ _
        have h1 := hA sg lam s κ E T hsg hS hT (by
          have := hE (sg * E) hE'
          rwa [← mul_assoc, show sg * sg = 1 by rcases hsg with rfl | rfl <;> norm_num,
            one_mul] at this) l (by omega) x (ρ + 4 * L) (by omega) D subset_rfl D hN 1
        simp only [pow_one] at h1
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have h2 : ((ρ + 4 * L : ℕ) : ℝ) / L ≤ 5 * ((ρ : ℝ) / L) := by
          rw [← mul_div_assoc]
          gcongr
          push_cast
          linarith
        have h3 : (((ρ + 4 * L : ℕ) : ℝ) / L) ^ 2 ≤ 25 * ((ρ : ℝ) / L) ^ 2 :=
          (pow_le_pow_left₀ (by positivity) h2 2).trans_eq (by ring)
        gcongr
        exact le_max_right _ _
    _ ≤ _ := by
        rw [setLIntegral_const, hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc _ ≤ κ * (C₁ * (2 * (11 * ((ρ : ℝ) / L)) * Real.sqrt s) * C₂ *
              (max 1 (A 1) * (25 * ((ρ : ℝ) / L) ^ 2 * T))) := by gcongr
          _ = _ := by ring

/-! ### The bound at the roots -/

/-- A matrix `t - A` is singular for finitely many real `t` only. -/
private theorem decayLocal_finite {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    {t : ℝ | ¬IsUnit ((t : ℂ) • (1 : Matrix n n ℂ) - A).det}.Finite := by
  refine ((A.charpoly.roots.toFinset.finite_toSet).preimage
    Complex.ofReal_injective.injOn).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at ht
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero, Polynomial.IsRoot.def,
    Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  exact ht

/-- For a fixed potential the operator off `D` is invertible at all but finitely many energies,
§4.5 [ext:3.5]. -/
private theorem decayLocal_finite_energy (sg lam : ℝ) {κ : ℝ} (hκ : 0 < κ) (D : Finset (Site l))
    (V : Site l → ℝ) : {E : ℝ | ¬IsUnit (compress (torusK sg lam κ E V) D).det}.Finite := by
  refine (decayLocal_finite (compress (torusH sg lam V) D)).subset fun E hE h => hE ?_
  have h1 : compress (torusK sg lam κ E V) D =
      (κ : ℂ) • ((E : ℂ) • (1 : Matrix D D ℂ) - compress (torusH sg lam V) D) := by
    ext x y
    by_cases h : x = y
    · subst h
      simp [compress, torusK]
    · have h' : (x : Site l) ≠ y := fun hxy => h (Subtype.ext hxy)
      simp [compress, torusK, Matrix.one_apply_ne h, Matrix.one_apply_ne h']
  rw [h1, Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.2 (by exact_mod_cast hκ.ne')).pow _).mul h

/-- The shifted operator is invertible at all but finitely many shifts, §4.5 [ext:3.5]. -/
private theorem decayLocal_finite_shift {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ}
    {D : Finset n} (hF : IsUnit (compress K Dᶜ).det) :
    {t : ℝ | ¬IsUnit (addOn K D t).det}.Finite := by
  refine (decayLocal_finite (-schurOn K D)).subset fun t ht h => ht ?_
  rw [(schurOn_inv hF t).1]
  rwa [sub_neg_eq_add, add_comm] at h

/-- The sum over `D` of the potential with a new mean over `D`, §4.2 [ext:3.2]. -/
private theorem decayLocal_sum_mean {D : Finset (Site l)} (hD : 0 < D.card) (g : ℝ)
    (V : Site l → ℝ) :
    ∑ y ∈ D, withMean D g V y = D.card * (g / Real.sqrt D.card) := by
  have h0 : (0 : ℝ) < D.card := by exact_mod_cast hD
  rw [Finset.sum_congr rfl fun y hy => show withMean D g V y =
    V y - (∑ y ∈ D, V y) / D.card + g / Real.sqrt D.card by simp [withMean, hy, centreOn]]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ h0.ne', sub_self, zero_add]

/-- The mean of the potential with a new mean over `D`, as the shift `t` of §4.5 [ext:3.5]. -/
private theorem decayLocal_meanShift (lam κ : ℝ) {D : Finset (Site l)} (hD : 0 < D.card) (g : ℝ)
    (V : Site l → ℝ) :
    meanShift lam κ D (withMean D g V) = -(κ * lam / Real.sqrt D.card * g) := by
  have h0 : (0 : ℝ) < D.card := by exact_mod_cast hD
  have h1 := decayLocal_sum_mean hD g V
  rw [meanShift, h1, mul_div_cancel_left₀ _ h0.ne']
  ring

/-- The centred weight does not depend on the mean over `D`. -/
private theorem decayLocal_bar_mean (sg lam κ E : ℝ) {D : Finset (Site l)} (hD : 0 < D.card) (g : ℝ)
    (V : Site l → ℝ) : barWeight sg lam κ E D (withMean D g V) = barWeight sg lam κ E D V := by
  have h0 : (0 : ℝ) < D.card := by exact_mod_cast hD
  refine decayLocal_weight_congr (decayLocal_compress_congr _ _ _ _ fun x hx => ?_)
  have h1 := decayLocal_sum_mean hD g V
  rw [centreOn, h1, mul_div_cancel_left₀ _ h0.ne']
  simp [withMean, hx]

/-- The powers in the shells before (4.14) [fmm:root]: with `U = C W` and `1 ≤ C`, the bound of
Hölder's inequality grows at most quadratically in `T`. -/
private theorem decayLocal_growth {p C W T a Z : ℝ} (hp : 0 < p) (hp' : p < 1) (hC : 1 ≤ C)
    (hW : 0 ≤ W) (hT : 0 ≤ T) (ha : 0 ≤ a) (hZ : 0 ≤ Z) :
    (C * W * (1 + T)) ^ (1 - p / 2) * ((T + a) ^ 2 * Z ^ 2) ^ (p / 2) ≤
      C * (W ^ (1 - p / 2) * (1 + a) ^ p * Z ^ p) * (1 + T) ^ 2 := by
  have h1 : ((T + a) ^ 2 * Z ^ 2) ^ (p / 2) = ((T + a) * Z) ^ p := by
    rw [← mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have h2 : ((T + a) * Z) ^ p ≤ (1 + T) ^ p * (1 + a) ^ p * Z ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hp.le
    gcongr
    nlinarith [mul_nonneg hT ha]
  have h3 : C ^ (1 - p / 2) ≤ C :=
    (Real.rpow_le_rpow_of_exponent_le hC (by linarith)).trans_eq (Real.rpow_one C)
  have h4 : (1 + T) ^ (1 - p / 2) * (1 + T) ^ p ≤ (1 + T) ^ 2 := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hW]
  calc _ ≤ C * W ^ (1 - p / 2) * (1 + T) ^ (1 - p / 2) *
        ((1 + T) ^ p * (1 + a) ^ p * Z ^ p) := by gcongr
    _ = C * (W ^ (1 - p / 2) * (1 + a) ^ p * Z ^ p) *
        ((1 + T) ^ (1 - p / 2) * (1 + T) ^ p) := by ring
    _ ≤ _ := by gcongr

/-- (4.14) [fmm:root] before the integration in the energy, at one second shift `t`. -/
private theorem decayLocal_root_shift {n : Type} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) {K : Matrix n n ℂ} (hK : K.IsHermitian) {D X Y : Finset n}
    (hF : IsUnit (compress K Dᶜ).det) (hY : Disjoint Y D) {C C' W : ℝ} (hC : 0 ≤ C) (hC' : 1 ≤ C')
    (hW : 0 ≤ W) {σ : NNReal} (hσ : 0 < σ)
    (hsh : ∀ {ι : Type} [Fintype ι] (τ a : ι → ℝ) (B : ℝ), (∀ i, 0 ≤ a i) → 0 ≤ B →
      (∀ T : ℝ, 0 ≤ T → ∑ i with |τ i| ≤ T, a i ≤ B * (1 + T) ^ 2) →
        ∑ i, ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-τ i) * ENNReal.ofReal (a i) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * B))
    (htr : ∀ U : ℝ, 0 ≤ U → ∑ i with |(schurOn_isHermitian hK D).eigenvalues i| ≤ U,
      vecOn (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) X ^ 2 ≤
        C' * W * (1 + U)) {t : ℝ} (ht : IsUnit (addOn K D t).det) :
    ∑ i, ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-(schurOn_isHermitian hK D).eigenvalues i) *
        (fun ψ : n → ℂ => if vecOn ψ Y ≤ vecOn ψ X then
          ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) else 0)
          (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) ≤
      ENNReal.ofReal (C * (σ : ℝ)⁻¹ * C') * ENNReal.ofReal
        (W ^ (1 - p / 2) * (1 + |t|) ^ p * hsOn (addOn K D t)⁻¹ Y D ^ p) := by
  have hσ' : (0 : ℝ) < σ := hσ
  set α : D → ℝ := fun i =>
    vecOn (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) X with hα
  set β : D → ℝ := fun i =>
    vecOn (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) Y with hβ
  have hα0 : ∀ i, 0 ≤ α i := fun i => decayLocal_vecOn_nonneg _ _
  have hβ0 : ∀ i, 0 ≤ β i := fun i => decayLocal_vecOn_nonneg _ _
  have hZ0 : 0 ≤ hsOn (addOn K D t)⁻¹ Y D := Real.sqrt_nonneg _
  calc _ ≤ ∑ i, ProbabilityTheory.gaussianPDF 0 (σ ^ 2)
          (-(schurOn_isHermitian hK D).eigenvalues i) *
            ENNReal.ofReal (α i ^ (2 - p) * β i ^ p) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
        change (if β i ≤ α i then ENNReal.ofReal (α i * β i) else 0) ≤ _
        split_ifs with h
        · exact ENNReal.ofReal_le_ofReal (decayLocal_interp (hβ0 i) h hp')
        · exact zero_le
    _ ≤ ENNReal.ofReal (C * (σ : ℝ)⁻¹ * (C' *
          (W ^ (1 - p / 2) * (1 + |t|) ^ p * hsOn (addOn K D t)⁻¹ Y D ^ p))) := by
        refine hsh _ _ _ (fun i => mul_nonneg (Real.rpow_nonneg (hα0 i) _)
          (Real.rpow_nonneg (hβ0 i) _)) (by positivity) fun U hU => ?_
        refine (decayLocal_holder _ hp hp' hα0 hβ0).trans
          (le_trans ?_ (decayLocal_growth hp hp' hC' hW hU (abs_nonneg t) hZ0))
        have h1 : 0 ≤ C' * W * (1 + U) := by positivity
        exact mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (htr U hU) (by linarith))
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (crossVec_tail hK hF hY ht hU) (by linarith))
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) (Real.rpow_nonneg h1 _)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]

/-- (4.14) [fmm:root] before the integration in the energy, averaged over the second shift. -/
private theorem decayLocal_root_average {n : Type} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) {K : Matrix n n ℂ} (hK : K.IsHermitian) {D X Y : Finset n}
    (hF : IsUnit (compress K Dᶜ).det) (hY : Disjoint Y D) {C C' W : ℝ} (hC : 0 ≤ C) (hC' : 1 ≤ C')
    (hW : 0 ≤ W) {σ : NNReal} (hσ : 0 < σ)
    (hsh : ∀ {ι : Type} [Fintype ι] (τ a : ι → ℝ) (B : ℝ), (∀ i, 0 ≤ a i) → 0 ≤ B →
      (∀ T : ℝ, 0 ≤ T → ∑ i with |τ i| ≤ T, a i ≤ B * (1 + T) ^ 2) →
        ∑ i, ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-τ i) * ENNReal.ofReal (a i) ≤
          ENNReal.ofReal (C * (σ : ℝ)⁻¹ * B))
    (htr : ∀ U : ℝ, 0 ≤ U → ∑ i with |(schurOn_isHermitian hK D).eigenvalues i| ≤ U,
      vecOn (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) X ^ 2 ≤
        C' * W * (1 + U)) :
    ∑ i, ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-(schurOn_isHermitian hK D).eigenvalues i) *
        (fun ψ : n → ℂ => if vecOn ψ Y ≤ vecOn ψ X then
          ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) else 0)
          (crossVec K D ⇑((schurOn_isHermitian hK D).eigenvectorBasis i)) ≤
      ∫⁻ g, ENNReal.ofReal (C * (σ : ℝ)⁻¹ * C') * ENNReal.ofReal
        (W ^ (1 - p / 2) * (1 + |-((σ : ℝ) * g)|) ^ p *
          hsOn (addOn K D (-((σ : ℝ) * g)))⁻¹ Y D ^ p) ∂ProbabilityTheory.gaussianReal 0 1 := by
  have hσ' : (0 : ℝ) < σ := hσ
  have hna := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hinj : Function.Injective fun g : ℝ => -((σ : ℝ) * g) := fun a b hab =>
    mul_left_cancel₀ hσ'.ne' (neg_injective hab)
  have hfin := (decayLocal_finite_shift hF).preimage hinj.injOn
  have hav : ∀ (a : ℝ≥0∞) (f : ℝ → ℝ≥0∞), (∀ᵐ g ∂ProbabilityTheory.gaussianReal 0 1, a ≤ f g) →
      a ≤ ∫⁻ g, f g ∂ProbabilityTheory.gaussianReal 0 1 := fun a f h => by
    have := lintegral_mono_ae h
    rwa [lintegral_const, measure_univ, mul_one] at this
  refine hav _ _ ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (hfin.measure_zero (ProbabilityTheory.gaussianReal 0 1))] with g hg
  exact decayLocal_root_shift hp hp' hK hF hY hC hC' hW hσ hsh htr (not_not.1 hg)

/-- The right side of (4.14) [fmm:root] is a Borel function of the energy and the potential. -/
private theorem decayLocal_root_measurable (sg lam κ p : ℝ) (D Y : Finset (Site l)) :
    Measurable fun q : ℝ × (Site l → ℝ) => ENNReal.ofReal
      (barWeight sg lam κ q.1 D q.2 ^ (1 - p / 2) * (1 + |meanShift lam κ D q.2|) ^ p *
        hsOn (torusK sg lam κ q.1 q.2)⁻¹ Y D ^ p) := by
  have h1 : ∀ x y, Measurable fun q : ℝ × (Site l → ℝ) => torusK sg lam κ q.1 q.2 x y := by
    intro x y
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have h2 : Measurable fun q : ℝ × (Site l → ℝ) => hsOn (torusK sg lam κ q.1 q.2)⁻¹ Y D :=
    (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
      (matrix_inv_measurable h1 x y).norm.pow_const 2).sqrt
  have h3 : Measurable fun q : ℝ × (Site l → ℝ) => (1 + |meanShift lam κ D q.2|) ^ p := by
    unfold meanShift
    fun_prop
  exact ((((decayLocal_weight_measurable sg lam κ D).pow_const _).mul h3).mul
    (h2.pow_const p)).ennreal_ofReal

/-- The integrals over the shift, the potential and the energy interchanged: the average over the
mean restores the law of the noise, after (4.14) [fmm:root]. -/
private theorem decayLocal_swap {H : ℝ → (Site l → ℝ) → ℝ≥0∞}
    (hH : Measurable fun q : ℝ × (Site l → ℝ) => H q.1 q.2) (D : Finset (Site l)) (S : Set ℝ)
    (κ c : ℝ) :
    ∫⁻ V, (ENNReal.ofReal κ * ∫⁻ E in S, ∫⁻ g, ENNReal.ofReal c * H E (withMean D g V)
        ∂ProbabilityTheory.gaussianReal 0 1) ∂noiseLaw l =
      ENNReal.ofReal κ * ENNReal.ofReal c * ∫⁻ E in S, ∫⁻ V, H E V ∂noiseLaw l := by
  have := decayLocal_prob l
  have hw : Measurable fun q : (Site l → ℝ) × ℝ => withMean D q.2 q.1 := by
    refine Measurable.of_eval fun x => ?_
    unfold withMean centreOn
    split_ifs <;> fun_prop
  have h3 : Measurable fun r : ((Site l → ℝ) × ℝ) × ℝ => (r.1.2, withMean D r.2 r.1.1) :=
    (measurable_snd.comp measurable_fst).prodMk
      (hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hj : Measurable fun q : (Site l → ℝ) × ℝ =>
      ∫⁻ g, ENNReal.ofReal c * H q.2 (withMean D g q.1) ∂ProbabilityTheory.gaussianReal 0 1 :=
    ((hH.comp h3).const_mul (ENNReal.ofReal c)).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hj.aemeasurable,
    mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun E => ?_
  have h1 : Measurable (H E) := hH.comp measurable_prodMk_left
  rw [← noise_split_mean D (h1.const_mul _), lintegral_const_mul _ h1]

/-- (4.14) [fmm:root] after the average over the second shift: the states with the smaller mass on
`Y`, for any `Y` outside the ball of radius `14L` about `x` and any `0 < p < 1`. -/
theorem root_density_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) : ∃ C : ℝ, 0 < C ∧
    ∀ sg lam s κ : ℝ, IsEdgeSign sg → IsScale lam s κ → ∀ J : Set ℝ, MeasurableSet J →
    ∀ (l : ℕ) [NeZero l], 28 * scaleLen lam s + 2 ≤ l → ∀ (x : Site l) (Y : Finset (Site l)),
      Disjoint Y (tball x (14 * scaleLen lam s)) →
        ∫⁻ V, torusSum (invDisorder lam) J (fun _ ψ =>
            if vecOn ψ Y ≤ vecOn ψ (tball x (10 * scaleLen lam s)) then
              ENNReal.ofReal (vecOn ψ (tball x (10 * scaleLen lam s)) * vecOn ψ Y) else 0) V
            ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.sqrt s * κ) * ∫⁻ E in J, ∫⁻ V, ENNReal.ofReal
            (barWeight sg lam κ (sg * E) (tball x (14 * scaleLen lam s)) V ^ (1 - p / 2) *
              (1 + |meanShift lam κ (tball x (14 * scaleLen lam s)) V|) ^ p *
              hsOn (torusK sg lam κ (sg * E) V)⁻¹ Y (tball x (14 * scaleLen lam s)) ^ p)
            ∂noiseLaw l := by
  obtain ⟨C₁, hC₁, hsh⟩ := decayLocal_shells
  obtain ⟨C₂, hC₂, htr⟩ := decayLocal_trace
  refine ⟨C₁ * 58 * C₂, by positivity, ?_⟩
  intro sg lam s κ hsg hS J hJ l _ hl x Y hY
  have := decayLocal_prob l
  have hlam := hS.lam_pos
  obtain ⟨hκ0, hL1⟩ := decayLocal_scale hS
  set L := scaleLen lam s with hLdef
  set D := tball x (14 * L) with hD
  set X := tball x (10 * L) with hXdef
  have hX : X ⊆ D := decayLocal_ball_mono x (by omega)
  have hN : L ^ 2 ≤ D.card :=
    (Nat.pow_le_pow_left (by omega) 2).trans (decayLocal_card_ge x (by omega))
  have hD0 : 0 < D.card := (pow_pos hL1 2).trans_le hN
  have hN' : (D.card : ℝ) ≤ (29 * L) ^ 2 := by
    have h1 : D.card ≤ (29 * L) ^ 2 :=
      (decayLocal_card_le x _).trans (Nat.pow_le_pow_left (by omega) 2)
    exact_mod_cast h1
  obtain ⟨σ, hσ, hσ0, hσ2, hσi⟩ := decayLocal_sigma hS (by norm_num) hN hN'
  have hσ' : (0 : ℝ) < σ := hσ0
  set w : ℝ × ℝ → ℝ≥0∞ := fun q => if q.2 ≤ q.1 then ENNReal.ofReal (q.1 * q.2) else 0 with hw
  have hwm : Measurable w := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    (by fun_prop) measurable_const
  have hmm : Measurable fun ψ : Site l → ℂ =>
      if vecOn ψ Y ≤ vecOn ψ X then ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) else 0 :=
    hwm.comp ((decayLocal_vecOn_measurable X).prodMk (decayLocal_vecOn_measurable Y))
  have hG : AEMeasurable (torusSum (invDisorder lam) J fun _ (ψ : Site l → ℂ) =>
      if vecOn ψ Y ≤ vecOn ψ X then ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) else 0) (noiseLaw l) :=
    torusSum_block_aemeasurable (inv_pos.2 (by positivity)) hJ X Y hwm
  have hJ' : MeasurableSet ((fun e : ℝ => sg * e) ⁻¹' J) := measurable_const_mul sg hJ
  have hW1 : ∀ E V, 1 ≤ barWeight sg lam κ E D V := fun E V => decayLocal_one_le _ _ _ _ _ _
  set H : ℝ → (Site l → ℝ) → ℝ≥0∞ := fun E V => ENNReal.ofReal
    (barWeight sg lam κ E D V ^ (1 - p / 2) * (1 + |meanShift lam κ D V|) ^ p *
      hsOn (torusK sg lam κ E V)⁻¹ Y D ^ p) with hH
  have hHm : Measurable fun q : ℝ × (Site l → ℝ) => H q.1 q.2 :=
    decayLocal_root_measurable sg lam κ p D Y
  set c : ℝ≥0∞ := ENNReal.ofReal (C₁ * (σ : ℝ)⁻¹ * C₂) with hc
  have hpt : ∀ (V : Site l → ℝ) (E : ℝ),
      IsUnit (compress (torusK sg lam κ E (withMean D 0 V)) Dᶜ).det → ∑ i : D,
      ProbabilityTheory.gaussianPDF 0 (σ ^ 2) (-(schurOn_isHermitian (torusK_isHermitian sg lam κ
        E (withMean D 0 V)) D).eigenvalues i) *
        (fun ψ : Site l → ℂ => if vecOn ψ Y ≤ vecOn ψ X then
          ENNReal.ofReal (vecOn ψ X * vecOn ψ Y) else 0) (crossVec
          (torusK sg lam κ E (withMean D 0 V)) D ⇑((schurOn_isHermitian (torusK_isHermitian sg lam κ
            E (withMean D 0 V)) D).eigenvectorBasis i)) ≤
        ∫⁻ g, c * H E (withMean D g V) ∂ProbabilityTheory.gaussianReal 0 1 := by
    intro V E hF
    have h0 := zero_le_one.trans (hW1 E V)
    refine (decayLocal_root_average hp hp' (torusK_isHermitian sg lam κ E (withMean D 0 V)) hF
      (X := X) hY (zero_le_one.trans hC₁) hC₂ h0 hσ0 (hsh σ hσ0 hσ2) fun U hU => ?_).trans_eq ?_
    · have h1 := htr sg lam s κ E hsg hS l (withMean D 0 V) D x (14 * L) (by omega) (by omega)
        subset_rfl U hU
      rw [decayLocal_weight_mean sg lam κ E subset_rfl, ← hLdef,
        show 14 * L - 4 * L = 10 * L by omega] at h1
      simp only [hXdef, decayLocal_vecOn_cross hX]
      exact h1
    · refine lintegral_congr fun g => ?_
      simp only [hH]
      rw [decayLocal_bar_mean _ _ _ _ hD0, decayLocal_meanShift _ _ hD0,
        torusK_withMean sg lam κ E D g V, ← hσ]
      rfl
  refine (decayLocal_mean hsg hlam D hκ0 hσ hσ0 hJ hmm (decayLocal_mark_root hX Y) hG).trans_le ?_
  calc _ ≤ ∫⁻ V, (ENNReal.ofReal κ * ∫⁻ E in (fun e => sg * e) ⁻¹' J,
          ∫⁻ g, c * H E (withMean D g V) ∂ProbabilityTheory.gaussianReal 0 1) ∂noiseLaw l := by
        refine lintegral_mono fun V => mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Set.Finite.measure_zero
          (decayLocal_finite_energy sg lam hκ0 Dᶜ (withMean D 0 V))
          (volume.restrict ((fun e => sg * e) ⁻¹' J)))] with E hE
        exact hpt V E (not_not.1 hE)
    _ = ENNReal.ofReal κ * c * ∫⁻ E in J, ∫⁻ V, H (sg * E) V ∂noiseLaw l := by
        rw [decayLocal_swap hHm, decayLocal_reflect hsg J]
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [hc, ← ENNReal.ofReal_mul hκ0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ κ * (C₁ * (2 * 29 * Real.sqrt s) * C₂) := by gcongr
          _ = _ := by ring

end AndersonEdge
