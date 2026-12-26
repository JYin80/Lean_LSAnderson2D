module

public import AndersonEdge.Window.Schur

/-!
# The upper bound of the density at far energies

The upper half of (7.1) [high:den] on tori of any side: a state at the energy `v` lives on the sites
where the potential is at least `v - √v`, and one site is averaged over its own variable. The
threshold is the one of the energy of integration.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- The site `x` belongs to the set `D_v` of §7 [ext:6]: `λ V_x ≥ v - √v`. -/
def HighSite {l : ℕ} (lam v : ℝ) (V : Site l → ℝ) (x : Site l) : Prop :=
  v - Real.sqrt v ≤ lam * V x

/-- The density `g_λ(v - √v)` in (7.1) [high:den], with
`g_λ(t) = e^{-t²/(2λ²)} / (√(2π) λ)`. -/
def highGauss (lam v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * lam)⁻¹ * Real.exp (-((v - Real.sqrt v) ^ 2 / (2 * lam ^ 2)))

/-! ### The hopping term -/

/-- The hopping matrix of (2.2) [eq:model] applied to a vector, at a site. -/
private theorem site_hop_apply {l : ℕ} [NeZero l] (ψ : Site l → ℂ) (x : Site l) :
    (hopping l).mulVec ψ x =
      ψ (x + (1, 0)) + ψ (x - (1, 0)) + ψ (x + (0, 1)) + ψ (x - (0, 1)) := by
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The hopping term of (2.2) [eq:model] has norm at most four, on every side. -/
private theorem site_hop_le {l : ℕ} [NeZero l] (ψ : Site l → ℂ) :
    ∑ x, ‖(hopping l).mulVec ψ x‖ ^ 2 ≤ 16 * ∑ x, ‖ψ x‖ ^ 2 := by
  have hadd : ∀ d : Site l, ∑ x, ‖ψ (x + d)‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := fun d =>
    Equiv.sum_comp (Equiv.addRight d) fun y => ‖ψ y‖ ^ 2
  have hsub : ∀ d : Site l, ∑ x, ‖ψ (x - d)‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := fun d =>
    Equiv.sum_comp (Equiv.subRight d) fun y => ‖ψ y‖ ^ 2
  have hfour : ∀ a b c d : ℂ,
      ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    intro a b c d
    have h : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := norm_add₄_le
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
      sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
  calc ∑ x, ‖(hopping l).mulVec ψ x‖ ^ 2
      ≤ ∑ x, 4 * (‖ψ (x + (1, 0))‖ ^ 2 + ‖ψ (x - (1, 0))‖ ^ 2 + ‖ψ (x + (0, 1))‖ ^ 2 +
          ‖ψ (x - (0, 1))‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => (site_hop_apply ψ x).symm ▸ hfour _ _ _ _
    _ = 16 * ∑ x, ‖ψ x‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, hadd, hsub, hadd, hsub]
        ring

/-! ### The mass off `D_v` -/

open Classical in
/-- A state at the energy `v` has mass at most `16 / v` off `D_v`, §7 [ext:6]. -/
theorem high_mass {l : ℕ} [NeZero l] {sg lam e : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam)
    (he : 0 < sg * e) {V : Site l → ℝ} {ψ : Site l → ℂ}
    (hψ : TorusState (invDisorder lam) (fun x => sg * V x) e ψ) :
    ∑ x, (if HighSite lam (sg * e) V x then 0 else ‖ψ x‖ ^ 2) ≤ 16 / (sg * e) := by
  obtain ⟨heq, hunit⟩ := hψ
  have hsq : (sg : ℂ) * sg = 1 := by rcases hsg with rfl | rfl <;> simp
  have hnorm : ‖(sg : ℂ)‖ = 1 := by rcases hsg with rfl | rfl <;> simp
  have key : ∀ x, ‖((sg * e - lam * V x : ℝ) : ℂ) * ψ x‖ = ‖(hopping l).mulVec ψ x‖ := by
    intro x
    have h := congrFun heq x
    rw [hamiltonian_invDisorder hlam, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul] at h
    push_cast at h
    have h' : ((sg * e - lam * V x : ℝ) : ℂ) * ψ x = (sg : ℂ) * (hopping l).mulVec ψ x := by
      push_cast
      linear_combination (-(sg : ℂ)) * h + ((lam : ℂ) * V x * ψ x) * hsq
    rw [h', norm_mul, hnorm, one_mul]
  have hsite : ∀ x, sg * e * (if HighSite lam (sg * e) V x then 0 else ‖ψ x‖ ^ 2) ≤
      ‖(hopping l).mulVec ψ x‖ ^ 2 := by
    intro x
    split_ifs with h
    · rw [mul_zero]
      exact sq_nonneg _
    · rw [← key x, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : Real.sqrt (sg * e) < sg * e - lam * V x := by
        have h2 := not_le.1 h
        linarith
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
      rwa [Real.sq_sqrt he.le] at h3
  have hsum := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hsite x).trans (site_hop_le ψ)
  rw [← Finset.mul_sum, hunit, mul_one] at hsum
  rw [le_div_iff₀ he, mul_comm]
  exact hsum

/-! ### One site averaged over its own variable -/

/-- The value at `x` of the potential with its mean on `{x}` replaced, §4.2 [ext:3.2]. -/
private theorem site_mean_self {l : ℕ} [NeZero l] (x : Site l) (z : ℝ) (V : Site l → ℝ) :
    withMean {x} z V x = z := by
  simp [withMean, centreOn]

/-- Away from `x` the potential with its mean on `{x}` replaced is unchanged, §4.2 [ext:3.2]. -/
private theorem site_mean_other {l : ℕ} [NeZero l] {x y : Site l} (h : y ≠ x) (z : ℝ)
    (V : Site l → ℝ) : withMean {x} z V y = V y := by
  simp [withMean, h]

/-- The sum over states of a mark of the energy, the potential and the state, on the sample `sg V`,
is a.e. measurable in `V`, (2.4) [eq:intensity]. -/
private theorem site_aemeasurable {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) {l : ℕ} [NeZero l]
    {m : ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞}
    (hm : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => m p.1 p.2.1 p.2.2)
    (hph : ∀ e V ψ (c : ℂ), ‖c‖ = 1 → m e V (c • ψ) = m e V ψ) :
    AEMeasurable (fun V => torusSum (invDisorder lam) J (fun e ψ => m e V ψ) (fun y => sg * V y))
      (noiseLaw l) := by
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  have hsq : ∀ a : ℝ, sg * (sg * a) = a := fun a => by rcases hsg with rfl | rfl <;> simp
  have hsign : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
      (p.1, (fun y => sg * p.2.1 y), p.2.2) := by fun_prop
  have hm' : Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
      m p.1 (fun y => sg * p.2.1 y) p.2.2 := hm.comp hsign
  have h := torusSum_mark_aemeasurable (l := l) hM hJ (m := fun e W ψ => m e (fun y => sg * W y) ψ)
    hm' fun e W ψ c hc => hph e _ ψ c hc
  refine (h.comp_quasiMeasurePreserving
    (noiseLaw_sign (l := l) hsg).quasiMeasurePreserving).congr (ae_of_all _ fun V => ?_)
  have hV : (fun y => sg * (sg * V y)) = V := funext fun y => hsq (V y)
  simp only [Function.comp_apply, hV]

/-- A phase does not change the mass at a site. -/
private theorem site_phase {l : ℕ} (x : Site l) (ψ : Site l → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖(c • ψ) x‖ₑ ^ 2 = ‖ψ x‖ₑ ^ 2 := by
  have h1 : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  rw [Pi.smul_apply, smul_eq_mul, eNorm_mul, h1, one_mul]

/-- The mark `F e V |ψ_x|²` of the averaging rule (5.1) [pt:schur] is Borel. -/
private theorem site_mark_measurable {l : ℕ} (x : Site l) {F : ℝ → (Site l → ℝ) → ℝ≥0∞}
    (hF : Measurable fun p : ℝ × (Site l → ℝ) => F p.1 p.2) :
    Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => F p.1 p.2.1 * ‖p.2.2 x‖ₑ ^ 2 :=
  (hF.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (((measurable_pi_apply x).comp measurable_snd.snd).eNorm.pow_const 2)

/-- The averaging rule (5.1) [pt:schur] with `D = {x}`: the sum over states weighted by the mass at
`x` is bounded by any bound of the Gaussian density times the weight at the one root. -/
private theorem site_rule {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) {l : ℕ} [NeZero l] (x : Site l) {F B : ℝ → (Site l → ℝ) → ℝ≥0∞}
    (hF : Measurable fun p : ℝ × (Site l → ℝ) => F p.1 p.2)
    (hB : ∀ E ∈ J, ∀ (V : Site l → ℝ) (z : ℝ), ENNReal.ofReal lam⁻¹ *
      (ProbabilityTheory.gaussianPDF 0 1 z * F E (withMean {x} z V)) ≤ B E V) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ => F e V * ‖ψ x‖ₑ ^ 2) (fun y => sg * V y)
        ∂noiseLaw l ≤ ∫⁻ V, (∫⁻ E in J, B E V) ∂noiseLaw l := by
  have : IsProbabilityMeasure (noiseLaw l) := by
    unfold noiseLaw
    infer_instance
  set f : (Site l → ℝ) → ℝ≥0∞ := fun V =>
    torusSum (invDisorder lam) J (fun e ψ => F e V * ‖ψ x‖ₑ ^ 2) (fun y => sg * V y) with hf
  have hfm : AEMeasurable f (noiseLaw l) :=
    site_aemeasurable hsg hlam hJ (m := fun e V ψ => F e V * ‖ψ x‖ₑ ^ 2)
      (site_mark_measurable x hF) fun e V ψ c hc => by rw [site_phase x ψ hc]
  have hN : 0 < profNorm {x} (fun _ : Site l => (1 : ℝ)) := by simp [profNorm]
  have hT := withProf_measurePreserving (l := l) (D := {x}) (a := fun _ => 1) hN
  have hsplit : ∫⁻ V, f V ∂noiseLaw l =
      ∫⁻ V, ∫⁻ z, f (withMean {x} z V) ∂ProbabilityTheory.gaussianReal 0 1 ∂noiseLaw l := by
    have hfm' : AEMeasurable f (((noiseLaw l).prod (ProbabilityTheory.gaussianReal 0 1)).map
        fun p => withProf {x} (fun _ => 1) p.2 p.1) := by
      rw [hT.map_eq]
      exact hfm
    have h1 := lintegral_map' hfm' hT.measurable.aemeasurable
    rw [hT.map_eq] at h1
    rw [h1, lintegral_prod (fun p => f (withProf {x} (fun _ => 1) p.2 p.1))
      (hfm'.comp_aemeasurable hT.measurable.aemeasurable)]
    simp only [withProf_one]
  rw [hsplit]
  refine lintegral_mono_ae ?_
  filter_upwards [window_schur_mass (l := l) (κ := 1) hsg hlam one_pos
    (Finset.singleton_nonempty x)] with V hV
  have hmass : ∀ ψ : Site l → ℂ, ‖ψ x‖ₑ ^ 2 = ENNReal.ofReal (vecOn ψ {x} ^ 2) := by
    intro ψ
    have h1 : vecOn ψ {x} ^ 2 = ‖ψ x‖ ^ 2 := by
      rw [vecOn, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfz : ∀ z : ℝ, f (withMean {x} z V) =
      torusSum (invDisorder lam) J
        (fun e ψ => F e (withMean {x} z V) * ENNReal.ofReal (vecOn ψ {x} ^ 2))
        (fun y => sg * withMean {x} z V y) := by
    intro z
    simp only [hf, hmass]
  rw [lintegral_congr hfz, hV F hF {x} subset_rfl J hJ, Finset.card_singleton, Nat.cast_one,
    Real.sqrt_one, one_div, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hJ] with E hE
  have hstep : ∀ (z : ℝ) (w : ℝ≥0∞), w ≤ 1 → ENNReal.ofReal lam⁻¹ *
      (ProbabilityTheory.gaussianPDF 0 1 z * F E (withMean {x} z V) * w) ≤ B E V := fun z w hw =>
    (mul_le_mul_right (mul_le_of_le_one_right' hw) _).trans (hB E hE V z)
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => B E V) fun i _ => hstep _ _ ?_).trans (le_of_eq ?_)
  · refine ENNReal.ofReal_le_one.2 ?_
    have hS := schurOn_isHermitian
      (torusK_isHermitian sg lam 1 (sg * E) (withMean {x} 0 V)) {x}
    have h1 : ∑ j, ‖hS.eigenvectorBasis i j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hS.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [vecOn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine le_trans ?_ h1.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, one_smul]

/-- On the event `λ z ≥ v - √v` with `v ≥ 1` the Gaussian density at `z`, divided by `λ`, is at most
the density `g_λ(v - √v)` of (7.1) [high:den]. -/
private theorem site_density {lam v z : ℝ} (hlam : 0 < lam) (hv : 1 ≤ v)
    (hz : v - Real.sqrt v ≤ lam * z) :
    ENNReal.ofReal lam⁻¹ * ProbabilityTheory.gaussianPDF 0 1 z ≤
      ENNReal.ofReal (highGauss lam v) := by
  have h1 : Real.sqrt v ≤ v :=
    Real.sqrt_le_iff.2 ⟨by linarith, le_self_pow₀ hv two_ne_zero⟩
  have h2 : 0 ≤ (v - Real.sqrt v) / lam := div_nonneg (by linarith) hlam.le
  have h3 : (v - Real.sqrt v) / lam ≤ z := by
    rw [div_le_iff₀ hlam, mul_comm]
    exact hz
  have h4 : ((v - Real.sqrt v) / lam) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ h2 h3 2
  have h5 : (v - Real.sqrt v) ^ 2 / (2 * lam ^ 2) = ((v - Real.sqrt v) / lam) ^ 2 / 2 := by
    rw [div_pow, div_div, mul_comm]
  rw [ProbabilityTheory.gaussianPDF, ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ProbabilityTheory.gaussianPDFReal, highGauss, h5, mul_inv, sub_zero, NNReal.coe_one,
    mul_one, mul_one, mul_comm (Real.sqrt (2 * Real.pi))⁻¹ lam⁻¹, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hlam.le)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
  linarith

open Classical in
/-- The spectral mass of a site of `D_v` has density at most `g_λ(v - √v)`, §7 [ext:6]. -/
theorem high_site {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : ∀ E ∈ J, 1 ≤ sg * E) {l : ℕ} [NeZero l] (x : Site l) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ =>
        if HighSite lam (sg * e) V x then ‖ψ x‖ₑ ^ 2 else 0) (fun y => sg * V y) ∂noiseLaw l ≤
      ∫⁻ E in J, ENNReal.ofReal (highGauss lam (sg * E)) := by
  have : IsProbabilityMeasure (noiseLaw l) := by
    unfold noiseLaw
    infer_instance
  set F : ℝ → (Site l → ℝ) → ℝ≥0∞ := fun e W => if HighSite lam (sg * e) W x then 1 else 0 with hF
  have hFm : Measurable fun p : ℝ × (Site l → ℝ) => F p.1 p.2 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (f := fun p : ℝ × (Site l → ℝ) => sg * p.1 - Real.sqrt (sg * p.1))
      (g := fun p => lam * p.2 x) (by fun_prop) (by fun_prop)
  have hmark : ∀ V : Site l → ℝ, (fun (e : ℝ) (ψ : Site l → ℂ) =>
      if HighSite lam (sg * e) V x then ‖ψ x‖ₑ ^ 2 else 0) =
      fun e ψ => F e V * ‖ψ x‖ₑ ^ 2 := by
    intro V
    funext e ψ
    simp only [hF]
    split_ifs <;> simp
  simp only [hmark]
  refine (site_rule hsg hlam hJ x (B := fun E _ => ENNReal.ofReal (highGauss lam (sg * E))) hFm
    fun E hE V z => ?_).trans (le_of_eq (by simp))
  simp only [hF, HighSite, site_mean_self]
  split_ifs with h
  · rw [mul_one]
    exact site_density hlam (hv E hE) h
  · simp

/-- The standard Gaussian tail `P(V ≥ t) ≤ e^{-t²/2}` for `t ≥ 0`, used in §7 [ext:6]. -/
private theorem site_tail {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.gaussianReal 0 1 {z | t ≤ z} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / 2))) := by
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := id)
    (μ := ProbabilityTheory.gaussianReal 0 1) t ht
    (ProbabilityTheory.integrable_exp_mul_gaussianReal t)
  have h2 : Real.exp (-t * t) * ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) t =
      Real.exp (-(t ^ 2 / 2)) := by
    rw [ProbabilityTheory.mgf_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, ← Real.exp_add]
    congr 1
    ring
  rw [h2] at h
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _)).2 ?_
  exact h

open Classical in
/-- With another site of `D_v` there is one more factor `e^{-(v-√v)²/(2λ²)}`, §7 [ext:6]. -/
theorem high_two_site {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : ∀ E ∈ J, 1 ≤ sg * E) {l : ℕ} [NeZero l] {x y : Site l}
    (hxy : y ≠ x) :
    ∫⁻ V, torusSum (invDisorder lam) J (fun e ψ =>
        if HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then ‖ψ x‖ₑ ^ 2 else 0)
          (fun y => sg * V y) ∂noiseLaw l ≤
      ∫⁻ E in J, ENNReal.ofReal (highGauss lam (sg * E) *
        Real.exp (-((sg * E - Real.sqrt (sg * E)) ^ 2 / (2 * lam ^ 2)))) := by
  have : IsProbabilityMeasure (noiseLaw l) := by
    unfold noiseLaw
    infer_instance
  set F : ℝ → (Site l → ℝ) → ℝ≥0∞ :=
    fun e W => if HighSite lam (sg * e) W x ∧ HighSite lam (sg * e) W y then 1 else 0 with hF
  have hset : ∀ w : Site l, MeasurableSet
      {p : ℝ × (Site l → ℝ) | sg * p.1 - Real.sqrt (sg * p.1) ≤ lam * p.2 w} := fun w =>
    measurableSet_le (f := fun p : ℝ × (Site l → ℝ) => sg * p.1 - Real.sqrt (sg * p.1))
      (g := fun p => lam * p.2 w) (by fun_prop) (by fun_prop)
  have hFm : Measurable fun p : ℝ × (Site l → ℝ) => F p.1 p.2 :=
    Measurable.ite ((hset x).inter (hset y)) measurable_const measurable_const
  set B : ℝ → (Site l → ℝ) → ℝ≥0∞ := fun E V => ENNReal.ofReal (highGauss lam (sg * E)) *
    if sg * E - Real.sqrt (sg * E) ≤ lam * V y then 1 else 0 with hBdef
  have hmark : ∀ V : Site l → ℝ, (fun (e : ℝ) (ψ : Site l → ℂ) =>
      if HighSite lam (sg * e) V x ∧ HighSite lam (sg * e) V y then ‖ψ x‖ₑ ^ 2 else 0) =
      fun e ψ => F e V * ‖ψ x‖ₑ ^ 2 := by
    intro V
    funext e ψ
    simp only [hF]
    split_ifs <;> simp
  simp only [hmark]
  refine (site_rule hsg hlam hJ x (B := B) hFm fun E hE V z => ?_).trans ?_
  · simp only [hF, hBdef, HighSite, site_mean_self, site_mean_other hxy]
    by_cases hz : sg * E - Real.sqrt (sg * E) ≤ lam * z
    · by_cases hy : sg * E - Real.sqrt (sg * E) ≤ lam * V y
      · rw [ite_eq_left ⟨hz, hy⟩, ite_eq_left hy, mul_one, mul_one]
        exact site_density hlam (hv E hE) hz
      · rw [ite_eq_right (fun h => hy h.2), mul_zero, mul_zero]
        exact zero_le
    · rw [ite_eq_right (fun h => hz h.1), mul_zero, mul_zero]
      exact zero_le
  have hBm : Measurable fun p : (Site l → ℝ) × ℝ => B p.2 p.1 := by
    refine Measurable.mul ?_ (Measurable.ite ?_ measurable_const measurable_const)
    · unfold highGauss
      fun_prop
    · exact (hset y).preimage (measurable_snd.prodMk measurable_fst)
  rw [lintegral_lintegral_swap (f := fun V E => B E V) hBm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hJ] with E hE
  have h1 : Real.sqrt (sg * E) ≤ sg * E :=
    Real.sqrt_le_iff.2 ⟨by linarith [hv E hE], le_self_pow₀ (hv E hE) two_ne_zero⟩
  set t : ℝ := (sg * E - Real.sqrt (sg * E)) / lam with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hlam.le
  have hev : {V : Site l → ℝ | sg * E - Real.sqrt (sg * E) ≤ lam * V y} =
      Function.eval y ⁻¹' {z | t ≤ z} := by
    ext V
    change _ ↔ t ≤ V y
    rw [Set.mem_ofPred_eq, ht, div_le_iff₀ hlam, mul_comm lam]
  have hev' : MeasurableSet {V : Site l → ℝ | sg * E - Real.sqrt (sg * E) ≤ lam * V y} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hprob : noiseLaw l {V | sg * E - Real.sqrt (sg * E) ≤ lam * V y} ≤
      ENNReal.ofReal (Real.exp (-((sg * E - Real.sqrt (sg * E)) ^ 2 / (2 * lam ^ 2)))) := by
    have hmp : MeasurePreserving (Function.eval y) (noiseLaw l)
        (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) y
    have hmeas : MeasurableSet {z : ℝ | t ≤ z} := measurableSet_le measurable_const measurable_id
    rw [hev, hmp.measure_preimage hmeas.nullMeasurableSet]
    refine (site_tail ht0).trans_eq ?_
    rw [ht, div_pow, div_div, mul_comm (lam ^ 2)]
  have hint : ∫⁻ V, B E V ∂noiseLaw l = ENNReal.ofReal (highGauss lam (sg * E)) *
      noiseLaw l {V | sg * E - Real.sqrt (sg * E) ≤ lam * V y} := by
    have h2 : ∀ V : Site l → ℝ, B E V = ENNReal.ofReal (highGauss lam (sg * E)) *
        {V : Site l → ℝ | sg * E - Real.sqrt (sg * E) ≤ lam * V y}.indicator 1 V := by
      intro V
      simp only [hBdef, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [lintegral_congr h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator_one hev']
  have hg : 0 ≤ highGauss lam (sg * E) :=
    mul_nonneg (inv_nonneg.2 (mul_nonneg (Real.sqrt_nonneg _) hlam.le)) (Real.exp_nonneg _)
  rw [hint, ENNReal.ofReal_mul hg]
  exact mul_le_mul_right hprob _

/-! ### The upper half of (7.1) -/

/-- The upper half of (7.1) [high:den] on tori of any side. -/
theorem high_upper {sg lam : ℝ} (hsg : IsEdgeSign sg) (hlam : 0 < lam) {J : Set ℝ}
    (hJ : MeasurableSet J) (hv : ∀ E ∈ J, 32 ≤ sg * E) (l : ℕ) (hl : 0 < l) :
    (Space.torus l hl).total (invDisorder lam) J (fun _ => 1) ≤
      ∫⁻ E in J, ENNReal.ofReal (2 * highGauss lam (sg * E)) := by
  classical
  have : NeZero l := ⟨hl.ne'⟩
  have hM : 0 < invDisorder lam := inv_pos.2 (pow_pos hlam 2)
  set I : ℝ≥0∞ := ∫⁻ E in J, ENNReal.ofReal (highGauss lam (sg * E)) with hI
  set m : Site l → ℝ → (Site l → ℝ) → (Site l → ℂ) → ℝ≥0∞ :=
    fun x e V ψ => if HighSite lam (sg * e) V x then ‖ψ x‖ₑ ^ 2 else 0 with hm
  set f : Site l → (Site l → ℝ) → ℝ≥0∞ := fun x V =>
    torusSum (invDisorder lam) J (fun e ψ => m x e V ψ) (fun y => sg * V y) with hf
  have hmm : ∀ x : Site l, Measurable fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) =>
      m x p.1 p.2.1 p.2.2 := fun x => by
    refine Measurable.ite ?_
      (((measurable_pi_apply x).comp measurable_snd.snd).eNorm.pow_const 2) measurable_const
    exact measurableSet_le
      (f := fun p : ℝ × (Site l → ℝ) × (Site l → ℂ) => sg * p.1 - Real.sqrt (sg * p.1))
      (g := fun p => lam * p.2.1 x) (by fun_prop) (by fun_prop)
  have hfm : ∀ x : Site l, AEMeasurable (f x) (noiseLaw l) := fun x =>
    site_aemeasurable hsg hlam hJ (hmm x) fun e V ψ c hc => by simp only [hm, site_phase x ψ hc]
  have hsite : ∀ x : Site l, ∫⁻ V, f x V ∂noiseLaw l ≤ I := fun x =>
    high_site hsg hlam hJ (fun E hE => by linarith [hv E hE]) x
  -- The sum over states on the sample `sg V`.
  have hpt : ∀ V : Site l → ℝ,
      torusSum (invDisorder lam) J (fun _ _ => 1) (fun y => sg * V y) ≤ 2 * ∑ x, f x V := by
    intro V
    simp only [hf, torusSum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun e => iSup₂_le fun ψ h => ?_
    have hv32 : 32 ≤ sg * e := hv e h.1
    have hmass := high_mass hsg hlam (by linarith) h.2
    have hsplit : (∑ x, (if HighSite lam (sg * e) V x then ‖ψ x‖ ^ 2 else 0)) +
        (∑ x, (if HighSite lam (sg * e) V x then 0 else ‖ψ x‖ ^ 2)) = 1 := by
      rw [← Finset.sum_add_distrib, ← h.2.2]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have h16 : 16 / (sg * e) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hreal : 1 ≤ 2 * ∑ x, (if HighSite lam (sg * e) V x then ‖ψ x‖ ^ 2 else 0) := by
      linarith
    have hterm : ∀ x : Site l, ENNReal.ofReal
        (if HighSite lam (sg * e) V x then ‖ψ x‖ ^ 2 else 0) = m x e V ψ := by
      intro x
      simp only [hm]
      split_ifs
      · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      · exact ENNReal.ofReal_zero
    have h1 : (1 : ℝ≥0∞) ≤ 2 * ∑ x, m x e V ψ := by
      have h2 := ENNReal.ofReal_le_ofReal hreal
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun x _ => by split_ifs <;> positivity),
        Finset.sum_congr rfl fun x _ => hterm x] at h2
    refine h1.trans (mul_le_mul_right (Finset.sum_le_sum fun x _ => ?_) _)
    exact le_iSup₂_of_le (f := fun (ψ : Site l → ℂ)
      (_ : e ∈ J ∧ TorusState (invDisorder lam) (fun y => sg * V y) e ψ) => m x e V ψ) ψ h le_rfl
  -- The mean over the sample, with the sign moved onto the variables.
  have hone : AEMeasurable (torusSum (invDisorder lam) J fun _ _ => 1) (noiseLaw l) :=
    torusSum_mark_aemeasurable (l := l) hM hJ (m := fun _ _ _ => 1) measurable_const
      fun _ _ _ _ _ => rfl
  have hsign : ∫⁻ ω, torusSum (invDisorder lam) J (fun _ _ => 1) ω ∂noiseLaw l =
      ∫⁻ V, torusSum (invDisorder lam) J (fun _ _ => 1) (fun y => sg * V y) ∂noiseLaw l := by
    have hT := noiseLaw_sign (l := l) hsg
    have h1 := lintegral_map' (μ := noiseLaw l) (g := fun (V : Site l → ℝ) y => sg * V y)
      (f := torusSum (invDisorder lam) J fun _ _ => 1) (by rw [hT.map_eq]; exact hone)
      hT.measurable.aemeasurable
    rwa [hT.map_eq] at h1
  have htot : ∫⁻ ω, torusSum (invDisorder lam) J (fun _ _ => 1) ω ∂noiseLaw l ≤
      2 * I * (l : ℝ≥0∞) ^ 2 := by
    rw [hsign]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_finsetSum' _ fun x _ => hfm x]
    refine (mul_le_mul_right (Finset.sum_le_sum fun x _ => hsite x) _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  have hright : ∫⁻ E in J, ENNReal.ofReal (2 * highGauss lam (sg * E)) = 2 * I := by
    rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact lintegral_congr fun E => by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Space.total, Space.intensity]
  rw [hright]
  exact ENNReal.div_le_of_le_mul htot

end AndersonEdge
