module

public import AndersonEdge.Assembly.BulkTails
public import AndersonEdge.Decay.Theorem
public import AndersonEdge.Global.Scalar
public import AndersonEdge.Global.Var

/-!
# Corollary 9 in the bulk and beyond the shifted edge

The two regions of the proof of Corollary 9 [cor:global] that need no periodic test: the central
interval, by the bulk theorem, and the energies beyond `B_λ`, by (2.18) [main:variation] up to a
cutoff `F` and by the second spectral moment above it.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- `M = λ⁻² ≥ 1` for `λ ≤ 1`, and `λ⁻¹ ≤ e^M`. -/
theorem invDisorder_facts {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    1 ≤ invDisorder lam ∧ lam⁻¹ ≤ Real.exp (invDisorder lam) := by
  have h2 : 1 ≤ lam⁻¹ := (one_le_inv₀ h0).2 h1
  have h3 : invDisorder lam = lam⁻¹ ^ 2 := by rw [invDisorder, inv_pow]
  have h4 := Real.add_one_le_exp (invDisorder lam)
  refine ⟨by rw [h3]; nlinarith, ?_⟩
  rw [h3] at h4 ⊢
  nlinarith

/-- `c_λ ≤ M` for `λ ≤ 1`, so `u_E ≤ CM` in the proof of Corollary 9 [cor:global]. -/
theorem edgeShift_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    edgeShift lam ≤ invDisorder lam := by
  have hM := (invDisorder_facts h0 h1).1
  have h3 := Real.log_le_self (show 0 ≤ invDisorder lam by linarith)
  have h4 : 1 / (4 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have h5 : 0 ≤ Real.log (invDisorder lam) := Real.log_nonneg hM
  unfold edgeShift
  nlinarith

/-- **The central interval** `|E| ≤ 4 - κ`, by the bulk theorem with this fixed margin and
`M / h_b(E) ≤ M`, in the proof of Corollary 9 [cor:global]. -/
theorem var_bulk {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 4) : ∃ K lam₀ : ℝ, 1 ≤ K ∧ 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ X : Space,
      X.VarLe (invDisorder lam) {E | |E| ≤ 4 - κ} fun d =>
        ENNReal.ofReal (wideRate K (invDisorder lam) d) := by
  obtain ⟨_, _, c, C, C₀, M₀, -, -, hc, hC, hC₀, hM₀, H⟩ :=
    Anderson2D.bulkTheorem_holds κ 1 1 hκ hκ' one_pos one_pos
  have hset : {E : ℝ | |E| ≤ 4 - κ} = Anderson2D.bulk κ := by
    ext E
    rw [Set.mem_ofPred_eq, abs_le, Anderson2D.bulk, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨1 + 8 * C + (C₀ + c⁻¹), (Real.sqrt M₀)⁻¹, by have := inv_pos.2 hc; nlinarith,
    by positivity, fun lam h0 h1 X => ?_⟩
  have hM₀0 : 0 < M₀ := by linarith
  have hMM : M₀ ≤ invDisorder lam := by
    rw [invDisorder, le_inv_comm₀ hM₀0 (by positivity)]
    calc lam ^ 2 ≤ (Real.sqrt M₀)⁻¹ ^ 2 := by gcongr
      _ = M₀⁻¹ := by rw [inv_pow, Real.sq_sqrt hM₀0.le]
  obtain ⟨M, hMd⟩ : ∃ M, M = invDisorder lam := ⟨_, rfl⟩
  rw [← hMd] at hMM ⊢
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨-, -, HT, μ, hμ, HP, -, -⟩ := H M hMM
  -- the energy integral
  have key : ∀ d : ℕ, C * Real.sqrt M * ∫ v in Anderson2D.bulk κ,
      Real.exp (-c * (d : ℝ) / Real.exp (C₀ * Anderson2D.scale M v)) ≤
        wideRate (1 + 8 * C + (C₀ + c⁻¹)) M d := fun d => by
    have h2 : ∀ v, Real.exp (-c * (d : ℝ) / Real.exp (C₀ * Anderson2D.scale M v)) ≤
        Real.exp (-(c * Real.exp (-(C₀ * M)) * d)) := fun v => by
      have h3 : Anderson2D.scale M v ≤ M := by
        have h4 : 1 ≤ Anderson2D.height M v := by
          unfold Anderson2D.height
          exact le_add_of_nonneg_right (le_max_right _ _)
        exact div_le_self (by linarith) h4
      rw [Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff, div_eq_mul_inv, ← Real.exp_neg]
      calc c * Real.exp (-(C₀ * M)) * d = c * d * Real.exp (-(C₀ * M)) := by ring
        _ ≤ _ := by gcongr
    have h5 : volume (Anderson2D.bulk κ) = ENNReal.ofReal (8 - 2 * κ) := by
      rw [Anderson2D.bulk, Real.volume_Icc]
      exact congrArg ENNReal.ofReal (by ring)
    have h6 : ∫ v in Anderson2D.bulk κ,
        Real.exp (-c * (d : ℝ) / Real.exp (C₀ * Anderson2D.scale M v)) ≤
          8 * Real.exp (-(c * Real.exp (-(C₀ * M)) * d)) := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := Real.exp (-(c * Real.exp (-(C₀ * M)) * d)))
        (by rw [h5]; exact ENNReal.ofReal_lt_top) fun v _ => ?_).trans ?_
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact h2 v
      · rw [Measure.real, h5, ENNReal.toReal_ofReal (by linarith), mul_comm]
        gcongr
        linarith
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine le_wideRate ?_ ?_ d
    · have h7 : Real.sqrt M ≤ Real.exp M := by
        have h8 := Real.add_one_le_exp M
        have h9 : Real.sqrt M ≤ M := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
        linarith
      have h10 := le_exp_const (a := 8 * C) (by positivity) hM1
      calc C * Real.sqrt M * 8 = 8 * C * Real.sqrt M := by ring
        _ ≤ Real.exp (8 * C * M) * Real.exp M := by gcongr
        _ ≤ _ := by
          rw [← Real.exp_add]
          gcongr
          have : 0 ≤ (C₀ + c⁻¹) * M := by positivity
          nlinarith
    · have h11 := exp_const_le hc hM1
      calc _ ≤ Real.exp (-(c⁻¹ * M)) * Real.exp (-(C₀ * M)) := by
            rw [← Real.exp_add]
            gcongr
            have : 0 ≤ (1 + 8 * C) * M := by positivity
            nlinarith
        _ ≤ _ := by gcongr
  rw [hset]
  have hM0 : 0 < M := by linarith
  have hJ : MeasurableSet (Anderson2D.bulk κ) := measurableSet_Icc
  cases X with
  | plane =>
    intro x y
    have h2 := (HP x y _ hJ subset_rfl).2.2.2
    have hker : ∀ᵐ ω ∂planeLaw, (planeKernel M ω y x).variation (Anderson2D.bulk κ) =
        (μ ω y x).variation (Anderson2D.bulk κ) := by
      rw [bridge_planeLaw]
      filter_upwards [hμ] with ω hω
      rw [(Anderson2D.isSpectralKernel_unique hω
        (Anderson2D.isSpectralKernel_spectralKernel M ω)).trans (planeKernel_eq M ω).symm]
    rw [lintegral_congr_ae hker, bridge_planeLaw, bridge_planeDist]
    exact h2.trans (ENNReal.ofReal_le_ofReal (key _))
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    intro x y
    obtain ⟨D, V, -, hV, hae, -, hle⟩ := HT l x y _ hJ subset_rfl
    have h3 : ∀ᵐ ω ∂noiseLaw l, torusVar M (Anderson2D.bulk κ) x y ω = ENNReal.ofReal (V ω) ∧
        0 ≤ V ω := by
      rw [bridge_noiseLaw]
      filter_upwards [hae] with ω hω
      obtain ⟨⟨v, U, h⟩, hall⟩ := hω
      have h' : simpleFrame M ω v U := by
        rw [bridge_simpleFrame]
        exact h
      rw [(hall v U h).2.2]
      refine ⟨?_, Finset.sum_nonneg fun j _ => by split_ifs <;> positivity⟩
      rw [torusVar, torusSum_eq_frame h' _ (fun _ _ c hc => by
        have hc' : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
        simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, hc', one_mul]),
        Anderson2D.frameVariation, ENNReal.ofReal_sum_of_nonneg
          (fun j _ => by split_ifs <;> positivity)]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Anderson2D.atomEntry, norm_mul, norm_star, mul_comm ‖U y j‖,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      · simp
    have hV' : Integrable V (noiseLaw l) := by
      rw [bridge_noiseLaw]
      exact hV
    have hle' : ∫ ω, V ω ∂noiseLaw l ≤ wideRate (1 + 8 * C + (C₀ + c⁻¹)) M (torusDist x y) := by
      rw [bridge_noiseLaw, bridge_torusDist]
      exact hle.trans (key _)
    rw [lintegral_congr_ae (h3.mono fun _ h => h.1),
      ← ofReal_integral_eq_lintegral_ofReal hV' (h3.mono fun _ h => h.2)]
    exact ENNReal.ofReal_le_ofReal hle'

/-- **The region beyond the shifted edge**, `|E| ≥ B_λ + s λ²` with `s = s₀(1)` of
Theorem 8 [main:decay], in the proof of Corollary 9 [cor:global]: (2.18) [main:variation] up to
`|E| = F` and `E |μ_yx|(|E| > F) ≤ 17 F⁻²`, with `F` the square root of the inverse decay. -/
theorem var_outer : ∃ s K lam₀ : ℝ, 0 < s ∧ 1 ≤ K ∧ 0 < lam₀ ∧ lam₀ ≤ 1 ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ X : Space,
      X.VarLe (invDisorder lam) {E | s * lam ^ 2 ≤ |E| - shiftedEdge lam} fun d =>
        ENNReal.ofReal (wideRate K (invDisorder lam) d) := by
  obtain ⟨s₀, hs₀, c, C, hc, hC, H⟩ := decay_holds
  obtain ⟨-, -, -, -, hs, -⟩ := hs₀ 1 one_pos
  set s := s₀ 1 with hsd
  set a := min 1 (Real.sqrt s) with had
  have ha : 0 < a := lt_min one_pos (Real.sqrt_pos.2 hs)
  have hca : 0 < c * a / 2 := by positivity
  set K := 1 + 2 * C + 17 + (c * a / 2)⁻¹ with hK
  have hKi := inv_pos.2 hca
  refine ⟨s, K + 2, min 1 (Real.sqrt s)⁻¹, hs, by linarith, by positivity, min_le_left _ _,
    fun lam h0 h1 X => ?_⟩
  obtain ⟨hM1, hM2⟩ := invDisorder_facts h0 (h1.trans (min_le_left _ _))
  have hls : lam ^ 2 * s ≤ 1 := by
    have h2 : lam * Real.sqrt s ≤ 1 := by
      have := h1.trans (min_le_right _ _)
      calc lam * Real.sqrt s ≤ (Real.sqrt s)⁻¹ * Real.sqrt s := by gcongr
        _ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hs).ne'
    calc lam ^ 2 * s = (lam * Real.sqrt s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]
      _ ≤ 1 := pow_le_one₀ (by positivity) h2
  have hB : Continuous fun E : ℝ => |E| - shiftedEdge lam := by fun_prop
  -- the energy set
  set S : Set ℝ := {E | s * lam ^ 2 ≤ |E| - shiftedEdge lam} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hB.measurable
  have hrate : ∀ E ∈ S, lam * a ≤ min 1 (Real.sqrt (|E| - shiftedEdge lam)) := fun E hE => by
    have h3 : lam ≤ 1 := h1.trans (min_le_left _ _)
    refine le_min ?_ ?_
    · exact (mul_le_mul h3 (min_le_left _ _) ha.le zero_le_one).trans_eq (one_mul 1)
    · calc lam * a ≤ lam * Real.sqrt s := by gcongr; exact min_le_right _ _
        _ = Real.sqrt (s * lam ^ 2) := by
          rw [Real.sqrt_mul hs.le, Real.sqrt_sq h0.le, mul_comm]
        _ ≤ _ := Real.sqrt_le_sqrt hE
  set M := invDisorder lam with hMd
  have hM0 : 0 < M := by linarith
  have hlow : Real.exp (-(K * M)) ≤ c * a / 2 * lam := by
    have h4 := exp_const_le hca hM1
    have h5 : Real.exp (-M) ≤ lam := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h0]
      exact hM2
    calc _ ≤ Real.exp (-((c * a / 2)⁻¹ * M)) * Real.exp (-M) := by
          rw [← Real.exp_add]
          gcongr
          rw [hK]
          have : 0 ≤ (2 * C + 17) * M := by positivity
          nlinarith
      _ ≤ _ := by gcongr
  -- the two parts, at the cutoff `F` of the distance `d`
  have key : ∀ (d : ℕ) (F : ℝ), F = Real.exp (c * a / 2 * lam * d) →
      ENNReal.ofReal (C / lam) * ∫⁻ E in S ∩ {E | |E| ≤ F}, ENNReal.ofReal (Real.exp
        (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * d)) ≤ ENNReal.ofReal (wideRate K M d) ∧
      ENNReal.ofReal (17 / F ^ 2) ≤ ENNReal.ofReal (wideRate K M d) := fun d F hF => by
    have hF0 : 0 < F := by rw [hF]; positivity
    constructor
    · have h6 : ∫⁻ E in S ∩ {E | |E| ≤ F}, ENNReal.ofReal (Real.exp
          (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * d)) ≤
            ENNReal.ofReal (Real.exp (-(c * a * lam * d))) * ENNReal.ofReal (2 * F) := by
        refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (Real.exp (-(c * a * lam * d))))
          (hSm.inter (measurableSet_le measurable_norm measurable_const)) fun E hE => ?_).trans ?_
        · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h7 : c * (lam * a) * d ≤ c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * d := by
            gcongr
            exact hrate E hE.1
          linarith
        · rw [setLIntegral_const]
          gcongr
          refine (measure_mono (s := S ∩ {E | |E| ≤ F}) (t := Set.Icc (-F) F)
            fun E hE => abs_le.1 hE.2).trans_eq ?_
          rw [Real.volume_Icc]
          exact congrArg ENNReal.ofReal (by ring)
      refine (mul_le_mul_right h6 _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : C / lam * (Real.exp (-(c * a * lam * d)) * (2 * F)) =
          2 * C * lam⁻¹ * Real.exp (-(c * a / 2 * lam * d)) := by
        have h9 : Real.exp (-(c * a * lam * d)) * F = Real.exp (-(c * a / 2 * lam * d)) := by
          rw [hF, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        rw [← h9]
        ring
      rw [h8]
      refine le_wideRate ?_ hlow d
      have h10 := le_exp_const (a := 2 * C) (by positivity) hM1
      calc 2 * C * lam⁻¹ ≤ Real.exp (2 * C * M) * Real.exp M := by gcongr
        _ ≤ _ := by
          rw [← Real.exp_add]
          gcongr
          rw [hK]
          have : 0 ≤ (17 + (c * a / 2)⁻¹) * M := by positivity
          nlinarith
    · refine ENNReal.ofReal_le_ofReal ?_
      have h11 : 17 / F ^ 2 ≤ 17 * Real.exp (-(c * a / 2 * lam * d)) := by
        have h12 : 1 ≤ F := by rw [hF]; exact Real.one_le_exp (by positivity)
        rw [Real.exp_neg, ← hF, div_eq_mul_inv]
        gcongr
        exact le_self_pow₀ h12 two_ne_zero
      refine h11.trans (le_wideRate ?_ hlow d)
      have h10 := le_exp_const (a := 17) (by norm_num) hM1
      refine h10.trans (Real.exp_le_exp.2 ?_)
      rw [hK]
      have : 0 ≤ (1 + 2 * C + (c * a / 2)⁻¹) * M := by positivity
      nlinarith
  have hsum : ∀ (d : ℕ), ENNReal.ofReal (wideRate K M d) + ENNReal.ofReal (wideRate K M d) ≤
      ENNReal.ofReal (wideRate (K + 2) M d) := fun d => by
    rw [← ENNReal.ofReal_add (wideRate_pos _ _ _).le (wideRate_pos _ _ _).le, ← two_mul]
    exact ENNReal.ofReal_le_ofReal (mul_wideRate_le le_rfl hM1 (by nlinarith) d)
  have hcov : ∀ F : ℝ, S ⊆ (S ∩ {E | |E| ≤ F}) ∪ {E | F < |E|} := fun F E hE =>
    (le_or_gt |E| F).imp (fun h => ⟨hE, h⟩) fun h => h
  have hSF : ∀ F : ℝ, MeasurableSet (S ∩ {E | |E| ≤ F}) := fun F =>
    hSm.inter (measurableSet_le measurable_norm measurable_const)
  have HH := fun F : ℝ => H lam h0 hls (S ∩ {E | |E| ≤ F}) (hSF F) fun E hE => hE.1
  cases X with
  | plane =>
    intro x y
    obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (c * a / 2 * lam * (planeDist x y : ℝ)) := ⟨_, rfl⟩
    have hF0 : 0 < F := by rw [hF]; positivity
    obtain ⟨k1, k2⟩ := key _ F hF
    refine le_trans ?_ ((add_le_add k1 k2).trans (hsum _))
    refine (lintegral_mono fun ω => (measure_mono (hcov F)).trans (measure_union_le _ _)).trans ?_
    rw [lintegral_add_left (measurable_planeKernel_variation M x y (hSF F))]
    exact add_le_add ((HH F).2 x y).2 (lintegral_planeKernel_far_le hM1 hF0 x y)
  | torus l hl =>
    have : NeZero l := ⟨hl.ne'⟩
    intro x y
    obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (c * a / 2 * lam * (torusDist x y : ℝ)) := ⟨_, rfl⟩
    have hF0 : 0 < F := by rw [hF]; positivity
    obtain ⟨k1, k2⟩ := key _ F hF
    refine le_trans ?_ ((add_le_add k1 k2).trans (hsum _))
    have h1 : (Space.torus l hl).VarLe M (S ∩ {E | |E| ≤ F}) fun d =>
        ENNReal.ofReal (C / lam) * ∫⁻ E in S ∩ {E | |E| ≤ F}, ENNReal.ofReal (Real.exp
          (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * d)) := fun x y => ((HH F).1 l x y).2
    have h2 : (Space.torus l hl).VarLe M {E | F < |E|} fun _ => ENNReal.ofReal (17 / F ^ 2) :=
      fun x y => lintegral_torusVar_far_le hM1 hF0 x y
    exact (h1.union hM0 (hSF F) h2).mono (hcov F) (fun _ => le_rfl) x y

end AndersonEdge
