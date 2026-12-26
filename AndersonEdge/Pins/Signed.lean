module

public import Anderson2D.Boundary.Elementary
public import Anderson2D.Sampling.TwoPhase
public import AndersonEdge.Pins.Response
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Two phases and the signed pair

The two-phase integral (48.5) [eq:P63] for two real pins with interval laws, and the lower bound of
the defect, §48.3 [sub:fractional-3].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Pins

open Anderson2D.Boundary (vecSq)

/-- The two readings after the change of the coefficients `-i w` to the real pins `t`, for the
compression `Y` and the readings `u₀` before the change. -/
def pairResp (Y : Matrix (Fin 2) (Fin 2) ℂ) (w : ℝ) (u₀ : Fin 2 → ℂ) (t : Fin 2 → ℝ) : Fin 2 → ℂ :=
  (1 + Y * diagonal fun l => (t l : ℂ) + (w : ℂ) * Complex.I)⁻¹ *ᵥ u₀

/-- `S = I + 2 i w Y`. -/
def pairS (Y : Matrix (Fin 2) (Fin 2) ℂ) (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (2 * (w : ℂ) * Complex.I) • Y

/-! ### The phases of the real pins -/

/-- The denominator of the phase of a real pin does not vanish. -/
private theorem signed_den_ne {w : ℝ} (hw : 0 < w) (s : ℝ) : (s : ℂ) - w * Complex.I ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  linarith

/-- The phase of a real pin is unimodular. -/
private theorem signed_norm_phase {w : ℝ} (hw : 0 < w) (s : ℝ) :
    ‖((s : ℂ) + w * Complex.I) / ((s : ℂ) - w * Complex.I)‖ = 1 := by
  have h : (s : ℂ) + w * Complex.I = (starRingEnd ℂ) ((s : ℂ) - w * Complex.I) := by
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      sub_neg_eq_add]
  rw [norm_div, h, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (signed_den_ne hw s))]

/-- The phase of a real pin is not `1`. -/
private theorem signed_one_sub_phase {w : ℝ} (hw : 0 < w) (s : ℝ) :
    1 - ((s : ℂ) + w * Complex.I) / ((s : ℂ) - w * Complex.I) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rw [eq_div_iff (signed_den_ne hw s), one_mul] at h
  have h1 := congrArg Complex.im h
  simp at h1
  linarith

/-- `I - S Z = (I + Y [t + i w]) (I - Z)`, §48.3 [sub:fractional-3]. -/
private theorem signed_factor {w : ℝ} (hw : 0 < w) (Y : Matrix (Fin 2) (Fin 2) ℂ)
    (t : Fin 2 → ℝ) :
    1 - pairS Y w *
        diagonal (fun l => ((t l : ℂ) + w * Complex.I) / ((t l : ℂ) - w * Complex.I)) =
      (1 + Y * diagonal fun l => (t l : ℂ) + (w : ℂ) * Complex.I) *
        (1 - diagonal fun l => ((t l : ℂ) + w * Complex.I) / ((t l : ℂ) - w * Complex.I)) := by
  have h : (diagonal fun l => (t l : ℂ) + (w : ℂ) * Complex.I) *
      (1 - diagonal fun l => ((t l : ℂ) + w * Complex.I) / ((t l : ℂ) - w * Complex.I)) =
      (-(2 * (w : ℂ) * Complex.I)) •
        diagonal fun l => ((t l : ℂ) + w * Complex.I) / ((t l : ℂ) - w * Complex.I) := by
    rw [← diagonal_one, diagonal_sub, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun l => ?_)
    have hd := signed_den_ne hw (t l)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h, pairS, Matrix.add_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul]
  abel

/-- The two readings in the form of (48.5) [eq:P63], with the unimodular phases
`z_l = (t_l + i w)/(t_l - i w)`. -/
theorem phase_identity {w : ℝ} (hw : 0 < w) (Y : Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 2 → ℝ)
    (hY : (1 + Y * diagonal fun l => (t l : ℂ) + (w : ℂ) * Complex.I).det ≠ 0) (u₀ : Fin 2 → ℂ) :
    let z : Fin 2 → ℂ := fun l => ((t l : ℂ) + (w : ℂ) * Complex.I) / ((t l : ℂ) - w * Complex.I)
    (∀ l, ‖z l‖ = 1) ∧ (1 - pairS Y w * diagonal z).det ≠ 0 ∧
      pairResp Y w u₀ t = (1 - diagonal z) *ᵥ ((1 - pairS Y w * diagonal z)⁻¹ *ᵥ u₀) := by
  intro z
  have hfac : 1 - pairS Y w * diagonal z =
      (1 + Y * diagonal fun l => (t l : ℂ) + (w : ℂ) * Complex.I) * (1 - diagonal z) :=
    signed_factor hw Y t
  have hZ : (1 - diagonal z).det ≠ 0 := by
    rw [← diagonal_one, diagonal_sub, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun l _ => signed_one_sub_phase hw (t l)
  refine ⟨fun l => signed_norm_phase hw (t l), ?_, ?_⟩
  · rw [hfac, det_mul]
    exact mul_ne_zero hY hZ
  · rw [pairResp, hfac, Matrix.mul_inv_rev, mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hZ)]

/-- A pin interval law is at most `5 π` times the Cauchy law of scale `w`. -/
theorem interval_cauchy {w a b : ℝ} (hw : 0 < w) (ha : -(2 * w) ≤ a) (ha' : a ≤ -(w / 2))
    (hb : w / 2 ≤ b) (hb' : b ≤ 2 * w) :
    pinLaw a b ≤ ENNReal.ofReal (5 * Real.pi) • ProbabilityTheory.cauchyMeasure 0 w.toNNReal := by
  have hγ : w.toNNReal ≠ 0 := by simpa using hw
  rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 hγ]
  refine Measure.le_iff.2 fun s hs => ?_
  have hlen : w ≤ b - a := by linarith
  have hden : ∀ x ∈ Set.Icc a b,
      ENNReal.ofReal (5 * Real.pi * w)⁻¹ ≤ ProbabilityTheory.cauchyPDF 0 w.toNNReal x := by
    intro x hx
    rw [ProbabilityTheory.cauchyPDF_def, ProbabilityTheory.cauchyPDFReal_def,
      Real.coe_toNNReal _ hw.le, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx2 : x ^ 2 ≤ (2 * w) ^ 2 :=
      sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
    have hsum : x ^ 2 + w ^ 2 ≤ 5 * w ^ 2 := by linarith
    calc (5 * Real.pi * w)⁻¹ = Real.pi⁻¹ * w * (5 * w ^ 2)⁻¹ := by
          field_simp
      _ ≤ Real.pi⁻¹ * w * (x ^ 2 + w ^ 2)⁻¹ := by
          gcongr
  have hconst : ENNReal.ofReal w⁻¹ =
      ENNReal.ofReal (5 * Real.pi) * ENNReal.ofReal (5 * Real.pi * w)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by field_simp)
  have hmass : (ENNReal.ofReal (b - a))⁻¹ ≤ ENNReal.ofReal w⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hw]
    exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hlen)
  calc pinLaw a b s = (ENNReal.ofReal (b - a))⁻¹ * volume (s ∩ Set.Icc a b) := by
        rw [pinLaw, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    _ ≤ ENNReal.ofReal w⁻¹ * volume (s ∩ Set.Icc a b) := mul_le_mul_left hmass _
    _ = ENNReal.ofReal (5 * Real.pi) *
          (ENNReal.ofReal (5 * Real.pi * w)⁻¹ * volume (s ∩ Set.Icc a b)) := by
        rw [hconst, mul_assoc]
    _ ≤ ENNReal.ofReal (5 * Real.pi) *
          ∫⁻ x in s, ProbabilityTheory.cauchyPDF 0 w.toNNReal x := by
        refine mul_le_mul_right ?_ _
        refine le_trans ?_ (lintegral_mono_set (Set.inter_subset_left (t := Set.Icc a b)))
        rw [← setLIntegral_const]
        exact setLIntegral_mono (ProbabilityTheory.measurable_cauchyPDF 0 _)
          fun x hx => hden x hx.2
    _ = _ := by
        rw [smul_apply, withDensity_apply _ hs, smul_eq_mul]

/-! ### Transfer to the two-phase integral -/

/-- A contraction with defect `ϑ > 0` has `I - S Z` invertible at unimodular `Z`. -/
private theorem signed_det_ne {S : Matrix (Fin 2) (Fin 2) ℂ} {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (S *ᵥ v)) {z : Fin 2 → ℂ} (hz : ∀ l, ‖z l‖ = 1) :
    (1 - S * diagonal z).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
  have h1 : S *ᵥ (diagonal z *ᵥ v) = v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, ← mulVec_mulVec] at hv
    exact hv.symm
  have h2 : vecSq (diagonal z *ᵥ v) = vecSq v := by
    simp [vecSq, mulVec_diagonal, hz]
  have h3 := hS (diagonal z *ᵥ v)
  rw [h1, h2, sub_self] at h3
  refine hv0 (funext fun i => ?_)
  have h4 : ‖v i‖ ^ 2 ≤ vecSq v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h5 : ‖v i‖ ^ 2 = 0 :=
    le_antisymm (h4.trans (nonpos_of_mul_nonpos_right h3 hϑ)) (sq_nonneg _)
  simpa using h5

/-- With a positive defect of `S` the pencil of the two readings is invertible at all real pins. -/
private theorem signed_pencil_ne {w ϑ : ℝ} (hw : 0 < w) {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hϑ : 0 < ϑ) (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (pairS Y w *ᵥ v)) (t : Fin 2 → ℝ) :
    (1 + Y * diagonal fun l => (t l : ℂ) + (w : ℂ) * Complex.I).det ≠ 0 := by
  have h1 := signed_det_ne hϑ hS fun l => signed_norm_phase hw (t l)
  rw [signed_factor hw Y t, det_mul] at h1
  exact (mul_ne_zero_iff.1 h1).1

/-- The integral of the current over two pins is at most `(5 π)²` times the two-phase mean,
§48.3 [sub:fractional-3]. -/
private theorem signed_transfer {w ϑ : ℝ} {a b : Fin 2 → ℝ} (h : PinBox w a b)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (hϑ : 0 < ϑ)
    (hS : ∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (pairS Y w *ᵥ v)) (u₀ : Fin 2 → ℂ) :
    ∫⁻ t, ENNReal.ofReal |(star (pairResp Y w u₀ t 0) * pairResp Y w u₀ t 1).im| ∂boxLaw a b ≤
      ENNReal.ofReal ((5 * Real.pi) ^ 2 * Anderson2D.Sampling.twoPhaseMean (pairS Y w) u₀) := by
  have hw := h.pos
  -- the current as a function of the two phases
  let v : (Fin 2 → ℂ) → Fin 2 → ℂ := fun z =>
    (1 - diagonal z) *ᵥ ((1 - pairS Y w * diagonal z)⁻¹ *ᵥ u₀)
  let G : (Fin 2 → ℂ) → ℝ := fun z => |(star (v z 0) * v z 1).im|
  let T : Set (Fin 2 → ℂ) := Set.univ.pi fun _ => Metric.sphere (0 : ℂ) 1
  have hT : IsCompact T := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hG : ContinuousOn G T := by
    have hA : Continuous fun z : Fin 2 → ℂ => 1 - pairS Y w * diagonal z :=
      continuous_const.sub (continuous_const.matrix_mul continuous_id.matrix_diagonal)
    have hr : ContinuousOn (fun z : Fin 2 → ℂ => ((1 - pairS Y w * diagonal z).det)⁻¹ •
        ((1 - pairS Y w * diagonal z).adjugate *ᵥ u₀)) T :=
      (hA.matrix_det.continuousOn.inv₀ fun z hz => signed_det_ne hϑ hS fun l => by
        simpa using hz l (Set.mem_univ l)).smul
        (hA.matrix_adjugate.matrix_mulVec continuous_const).continuousOn
    have hv : ContinuousOn v T := by
      have e : v = fun z => (1 - diagonal z) *ᵥ (((1 - pairS Y w * diagonal z).det)⁻¹ •
          ((1 - pairS Y w * diagonal z).adjugate *ᵥ u₀)) := by
        funext z
        simp only [v, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec]
      have hB : Continuous fun z : Fin 2 → ℂ => 1 - diagonal z :=
        continuous_const.sub continuous_id.matrix_diagonal
      rw [e]
      exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
        (hB.continuousOn.prodMk hr)
    have hφ : Continuous fun x : Fin 2 → ℂ => |(star (x 0) * x 1).im| := by fun_prop
    exact hφ.comp_continuousOn hv
  obtain ⟨M, hM⟩ := hT.exists_bound_of_continuousOn hG
  -- the same function of the two pins
  have hcp : Continuous (Anderson2D.Transmission.closePhase w) :=
    (Complex.continuous_ofReal.add continuous_const).div
      (Complex.continuous_ofReal.sub continuous_const) (signed_den_ne hw)
  let z : ℝ × ℝ → Fin 2 → ℂ := fun p =>
    ![Anderson2D.Transmission.closePhase w p.1, Anderson2D.Transmission.closePhase w p.2]
  have hzT : ∀ p, z p ∈ T := fun p l _ => by
    rw [mem_sphere_zero_iff_norm]
    fin_cases l
    · exact signed_norm_phase hw p.1
    · exact signed_norm_phase hw p.2
  have hzc : Continuous z := continuous_pi fun l => by
    fin_cases l
    · exact hcp.comp continuous_fst
    · exact hcp.comp continuous_snd
  let F : ℝ × ℝ → ℝ := fun p => G (z p)
  have hF : Continuous F := hG.comp_continuous hzc hzT
  have hFt : ∀ t : Fin 2 → ℝ,
      F (t 0, t 1) = |(star (pairResp Y w u₀ t 0) * pairResp Y w u₀ t 1).im| := fun t => by
    have hz : z (t 0, t 1) =
        fun l => ((t l : ℂ) + w * Complex.I) / ((t l : ℂ) - w * Complex.I) := by
      funext l
      fin_cases l <;> simp [z, Anderson2D.Transmission.closePhase]
    have hP : pairResp Y w u₀ t = v (z (t 0, t 1)) := by
      rw [hz]
      exact (phase_identity hw Y t (signed_pencil_ne hw hϑ hS t) u₀).2.2
    simp only [F, G, hP]
  set μ := ProbabilityTheory.cauchyMeasure 0 w.toNNReal with hμ
  have hFi : Integrable F (μ.prod μ) :=
    Integrable.of_bound hF.aestronglyMeasurable M (Filter.Eventually.of_forall
      fun p => hM _ (hzT p))
  have hmean : ∫ p, F p ∂(μ.prod μ) = Anderson2D.Sampling.twoPhaseMean (pairS Y w) u₀ := by
    have inner : ∀ x : ℝ, ∫ y, F (x, y) ∂μ = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..2 * Real.pi,
          G ![Anderson2D.Transmission.closePhase w x, Complex.exp (φ * Complex.I)] := fun x =>
      Anderson2D.Transmission.haar_closePhase_integral hw
        fun ζ => G ![Anderson2D.Transmission.closePhase w x, ζ]
    have hV : ∀ θ φ : ℝ,
        v ![Complex.exp (θ * Complex.I), Complex.exp (φ * Complex.I)] =
          Anderson2D.Sampling.twoPhaseV (pairS Y w) u₀ θ φ := fun θ φ => by
      simp only [v, Anderson2D.Sampling.twoPhaseV, Anderson2D.Sampling.phaseDiag]
    rw [integral_prod F hFi]
    simp_rw [inner]
    refine (Anderson2D.Transmission.haar_closePhase_integral hw fun ζ => (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..2 * Real.pi, G ![ζ, Complex.exp (φ * Complex.I)]).trans ?_
    rw [smul_eq_mul, intervalIntegral.integral_const_mul, ← mul_assoc,
      Anderson2D.Sampling.twoPhaseMean]
    simp only [G, hV]
    ring
  -- transfer from the interval laws to the Cauchy laws
  have hle : ∀ j, pinLaw (a j) (b j) ≤ ENNReal.ofReal (5 * Real.pi) • μ := fun j =>
    interval_cauchy hw (h.left j).1 (h.left j).2 (h.right j).1 (h.right j).2
  have := μ.smul_finite (c := ENNReal.ofReal (5 * Real.pi)) ENNReal.ofReal_ne_top
  have h0 : IsFiniteMeasure (pinLaw (a 0) (b 0)) := isFiniteMeasure_of_le _ (hle 0)
  have h1 : IsFiniteMeasure (pinLaw (a 1) (b 1)) := isFiniteMeasure_of_le _ (hle 1)
  have hpi : boxLaw a b = Measure.pi ![pinLaw (a 0) (b 0), pinLaw (a 1) (b 1)] := by
    refine congrArg Measure.pi (funext fun j => ?_)
    fin_cases j <;> simp
  have hprod : ∫⁻ t, ENNReal.ofReal |(star (pairResp Y w u₀ t 0) * pairResp Y w u₀ t 1).im|
        ∂boxLaw a b =
      ∫⁻ p, ENNReal.ofReal (F p) ∂(pinLaw (a 0) (b 0)).prod (pinLaw (a 1) (b 1)) := by
    rw [hpi]
    refine Eq.trans ?_ ((measurePreserving_finTwoArrow_vec _ _).lintegral_comp
      (f := fun p => ENNReal.ofReal (F p)) (ENNReal.measurable_ofReal.comp hF.measurable))
    exact lintegral_congr fun t => congrArg ENNReal.ofReal (hFt t).symm
  calc _ = ∫⁻ p, ENNReal.ofReal (F p) ∂(pinLaw (a 0) (b 0)).prod (pinLaw (a 1) (b 1)) := hprod
    _ ≤ ∫⁻ p, ENNReal.ofReal (F p) ∂(ENNReal.ofReal (5 * Real.pi) • μ).prod
          (ENNReal.ofReal (5 * Real.pi) • μ) :=
        lintegral_mono' (Measure.prod_mono (hle 0) (hle 1)) le_rfl
    _ = ENNReal.ofReal (5 * Real.pi) * ENNReal.ofReal (5 * Real.pi) *
          ∫⁻ p, ENNReal.ofReal (F p) ∂μ.prod μ := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure,
          smul_eq_mul]
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hFi
          (Filter.Eventually.of_forall fun p => abs_nonneg _), hmean,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← sq]

/-- (48.5) [eq:P63] for the two readings at real pins with interval laws. Here `b = 2 i w Y₁₂`; the
second bound is multiplied by `|b|`, so that `b = 0` is allowed. -/
theorem signed_two : ∃ C : ℝ, 0 < C ∧ ∀ (w ϑ : ℝ) (a b : Fin 2 → ℝ) (Y : Matrix (Fin 2) (Fin 2) ℂ),
    PinBox w a b → Yᵀ = Y → 0 < ϑ → ϑ ≤ 1 / 2 →
    (∀ v, ϑ * vecSq v ≤ vecSq v - vecSq (pairS Y w *ᵥ v)) → ∀ u₀ : Fin 2 → ℂ,
      let I := ∫⁻ t, ENNReal.ofReal |(star (pairResp Y w u₀ t 0) * pairResp Y w u₀ t 1).im|
        ∂boxLaw a b
      I ≤ ENNReal.ofReal (C * vecSq u₀ / ϑ ^ 2) ∧ ENNReal.ofReal (2 * w * ‖Y 0 1‖) * I ≤
        ENNReal.ofReal (C * vecSq u₀ * (1 + Real.log ϑ⁻¹) ^ 2) := by
  obtain ⟨C, hC, H⟩ := Anderson2D.Sampling.two_phase
  refine ⟨(5 * Real.pi) ^ 2 * C, by positivity, fun w ϑ a b Y hbox hY hϑ hϑ2 hdef u₀ => ?_⟩
  intro I
  have hSs : (pairS Y w)ᵀ = pairS Y w := by
    rw [pairS, transpose_add, transpose_one, transpose_smul, hY]
  obtain ⟨h1, h2⟩ := H (pairS Y w) ϑ hSs hϑ hϑ2 hdef u₀
  have hI : I ≤ ENNReal.ofReal ((5 * Real.pi) ^ 2 *
      Anderson2D.Sampling.twoPhaseMean (pairS Y w) u₀) := signed_transfer hbox Y hϑ hdef u₀
  have h5 : (0 : ℝ) ≤ (5 * Real.pi) ^ 2 := sq_nonneg _
  refine ⟨hI.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · refine (mul_le_mul_of_nonneg_left h1 h5).trans_eq ?_
    ring
  · have hn : 2 * w * ‖Y 0 1‖ = ‖pairS Y w 0 1‖ := by
      simp [pairS, abs_of_pos hbox.pos]
    rw [hn]
    refine (mul_le_mul_right hI _).trans ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_eq_of_le (mul_left_comm _ _ _) ((mul_le_mul_of_nonneg_left h2 h5).trans_eq ?_)
    ring

/-! ### The defect -/

/-- The form of a vector with itself is its squared norm. -/
private theorem signed_self {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = (vecSq x : ℂ) := by
  simp [vecSq, dotProduct, Complex.conj_mul']

/-- The Cauchy-Schwarz inequality for the bilinear pairing. -/
private theorem signed_dot_le {n : Type*} [Fintype n] (x y : n → ℂ) :
    ‖x ⬝ᵥ y‖ ^ 2 ≤ vecSq x * vecSq y := by
  have h : ‖x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The squared norm of `v + 2 i w y`. -/
private theorem signed_vecSq_shift {n : Type*} [Fintype n] (w : ℝ) (v y : n → ℂ) :
    vecSq (v + (2 * (w : ℂ) * Complex.I) • y) =
      vecSq v + 4 * w ^ 2 * vecSq y - 4 * w * (star v ⬝ᵥ y).im := by
  simp only [vecSq, dotProduct, Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Real columns commute with conjugation. -/
private theorem signed_star_col {V : Type*} (J : Matrix V (Fin 2) ℝ) (v : Fin 2 → ℂ) :
    star (colC J *ᵥ v) = colC J *ᵥ star v := by
  ext x
  simp [colC, mulVec, dotProduct]

/-- The imaginary part of the form of the pencil with all coefficients `-i w`. -/
private theorem signed_pencil_im {V : Type*} [Fintype V] (w : ℝ) (A : Matrix V V ℂ)
    (J : Matrix V (Fin 2) ℝ) (g : V → ℂ) :
    (star g ⬝ᵥ (arrA A J (fun _ => -((w : ℂ) * Complex.I)) *ᵥ g)).im =
      (star g ⬝ᵥ (A *ᵥ g)).im - w * vecSq ((colC J)ᵀ *ᵥ g) := by
  have hd : diagonal (fun _ : Fin 2 => -((w : ℂ) * Complex.I)) =
      (-((w : ℂ) * Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (smul_one_eq_diagonal _).symm
  have hC : star g ᵥ* colC J = star ((colC J)ᵀ *ᵥ g) := by
    ext j
    simp [colC, vecMul, mulVec, dotProduct, mul_comm]
  rw [arrA, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, add_mulVec, dotProduct_add,
    smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec (star g) (colC J), hC,
    signed_self]
  simp [Complex.mul_im, sub_eq_add_neg]

open scoped ComplexOrder in
/-- The dissipation of a matrix with height `ε`. -/
private theorem signed_height {V : Type*} [Fintype V] [DecidableEq V] {ε : ℝ} {A : Matrix V V ℂ}
    (h : HasHeight ε A) (g : V → ℂ) : ε * vecSq g ≤ -(star g ⬝ᵥ (A *ᵥ g)).im := by
  have h0 := h.height.dotProduct_mulVec_nonneg g
  have h1 : star g ⬝ᵥ (Aᴴ *ᵥ g) = star (star g ⬝ᵥ (A *ᵥ g)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  have h2 : (2 * Complex.I)⁻¹ * (star (star g ⬝ᵥ (A *ᵥ g)) - star g ⬝ᵥ (A *ᵥ g)) =
      ((-(star g ⬝ᵥ (A *ᵥ g)).im : ℝ) : ℂ) := by
    rw [Complex.star_def, ← neg_sub, Complex.sub_conj]
    push_cast
    field_simp
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, sub_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_sub, h1, smul_eq_mul, smul_eq_mul, h2,
    signed_self, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real] at h0
  linarith

/-- The lower bound of the defect, §48.3 [sub:fractional-3]: if every pair of coefficients has a
lift `φ` whose image under the pencil has norm at most `Λ`, then `I - S^* S ⪰ 4 w ε Λ⁻²`. -/
theorem pair_defect {V : Type*} [Fintype V] [DecidableEq V] {ε w Λ : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hΛ : 0 < Λ) {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V (Fin 2) ℝ)
    (hlift : ∀ c : Fin 2 → ℂ, ∃ φ : V → ℂ, (colC J)ᵀ *ᵥ φ = c ∧
      vecSq (arrA A J (fun _ => -((w : ℂ) * Complex.I)) *ᵥ φ) ≤ Λ ^ 2 * vecSq c) (v : Fin 2 → ℂ) :
    4 * w * ε / Λ ^ 2 * vecSq v ≤ vecSq v -
      vecSq (pairS (arrY A J fun _ => -((w : ℂ) * Complex.I)) w *ᵥ v) := by
  have hz : ∀ j : Fin 2, ((fun _ : Fin 2 => -((w : ℂ) * Complex.I)) j).im ≤ 0 := fun _ => by
    simp [hw.le]
  have hu := (arr_isUnit hε h J hz).1
  set M := arrA A J (fun _ => -((w : ℂ) * Complex.I)) with hM
  set Y := arrY A J (fun _ => -((w : ℂ) * Complex.I)) with hY
  set g := M⁻¹ *ᵥ (colC J *ᵥ v) with hg
  have hMg : M *ᵥ g = colC J *ᵥ v := by
    rw [hg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have hYv : Y *ᵥ v = (colC J)ᵀ *ᵥ g := by
    rw [hg, hY, arrY, arrG, ← hM, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have himY : (star v ⬝ᵥ (Y *ᵥ v)).im = -(star g ⬝ᵥ (M *ᵥ g)).im := by
    have e : star v ⬝ᵥ (Y *ᵥ v) = star (star g ⬝ᵥ (M *ᵥ g)) := by
      rw [hYv, dotProduct_mulVec, vecMul_transpose, ← signed_star_col, ← hMg, star_dotProduct]
    rw [e, Complex.star_def, Complex.conj_im]
  have hP : (star g ⬝ᵥ (M *ᵥ g)).im =
      (star g ⬝ᵥ (A *ᵥ g)).im - w * vecSq ((colC J)ᵀ *ᵥ g) := signed_pencil_im w A J g
  have hSv : pairS Y w *ᵥ v = v + (2 * (w : ℂ) * Complex.I) • (Y *ᵥ v) := by
    rw [pairS, add_mulVec, one_mulVec, smul_mulVec]
  have hdef : vecSq v - vecSq (pairS Y w *ᵥ v) = 4 * w * -(star g ⬝ᵥ (A *ᵥ g)).im := by
    rw [hSv, signed_vecSq_shift, himY, hP, ← hYv]
    ring
  -- the lift of the conjugate coefficients
  obtain ⟨φ, hφ, hφn⟩ := hlift (star v)
  have hsv : vecSq (star v) = vecSq v := by simp [vecSq]
  have hMs : Mᵀ = M := by
    simp [hM, arrA, Matrix.transpose_mul, h.symm, Matrix.mul_assoc]
  have hpair : star v ⬝ᵥ v = (M *ᵥ φ) ⬝ᵥ g := by
    rw [← hφ, mulVec_transpose, ← dotProduct_mulVec, ← hMg, dotProduct_mulVec,
      ← mulVec_transpose, hMs]
  have hv0 : 0 ≤ vecSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg0 : 0 ≤ vecSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : vecSq v ^ 2 ≤ Λ ^ 2 * vecSq v * vecSq g := by
    have h1 := signed_dot_le (M *ᵥ φ) g
    rw [← hpair, signed_self, Complex.norm_real, Real.norm_of_nonneg hv0] at h1
    rw [hsv] at hφn
    exact h1.trans (mul_le_mul_of_nonneg_right hφn hg0)
  have hlow : vecSq v / Λ ^ 2 ≤ vecSq g := by
    rw [div_le_iff₀ (by positivity)]
    rcases hv0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_left ?_ h0
      calc vecSq v * vecSq v = vecSq v ^ 2 := (sq _).symm
        _ ≤ Λ ^ 2 * vecSq v * vecSq g := hsq
        _ = vecSq v * (vecSq g * Λ ^ 2) := by ring
  calc 4 * w * ε / Λ ^ 2 * vecSq v = 4 * w * (ε * (vecSq v / Λ ^ 2)) := by ring
    _ ≤ 4 * w * (ε * vecSq g) := by gcongr
    _ ≤ 4 * w * -(star g ⬝ᵥ (A *ᵥ g)).im :=
        mul_le_mul_of_nonneg_left (signed_height h g) (by positivity)
    _ = _ := hdef.symm

end AndersonEdge.Pins
