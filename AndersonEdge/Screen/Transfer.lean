module

public import AndersonEdge.Layers.Main
public import AndersonEdge.Screen.Adapter
public import AndersonEdge.Screen.Expand
public import AndersonEdge.Screen.Height

/-!
# The transfer at a fixed base

The current of the first experiment against the power absorbed at the mark of the second one, for
literal real shifts at the pins and a fixed field, §51.3 [sub:screen-3].
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Screen

open Pins Readings Layers Anderson2D.Boundary

/-! ### The laws of the pins -/

/-- The law of a pin is a probability measure. -/
private lemma transfer_prob {a b : ℝ} (h : a < b) : IsProbabilityMeasure (pinLaw a b) := by
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sub_pos.2 h)).ne' ENNReal.ofReal_ne_top]

/-- The intervals of a box of pins are not empty. -/
private lemma transfer_lt {ι : Type*} {w : ℝ} {a b : ι → ℝ} (h : PinBox w a b) (j : ι) :
    a j < b j := by
  have h1 := (h.left j).2
  have h2 := (h.right j).1
  have h3 := h.pos
  linarith

/-- The law of the box is a probability measure. -/
private lemma transfer_box_prob {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : ∀ j, a j < b j) :
    IsProbabilityMeasure (boxLaw a b) := by
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j => transfer_prob (h j)
  rw [boxLaw]
  infer_instance

/-- Almost all shifts lie in the box. -/
private lemma transfer_box_ae {ι : Type*} [Fintype ι] {w : ℝ} (hw : 0 < w) :
    ∀ᵐ t ∂boxLaw (fun _ : ι => -w) fun _ => w, ∀ l, |t l| ≤ w := by
  have : IsProbabilityMeasure (pinLaw (-w) w) := transfer_prob (by linarith)
  rw [ae_all_iff]
  intro l
  have h1 : ∀ᵐ s ∂pinLaw (-w) w, |s| ≤ w := by
    rw [pinLaw]
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -w) (b := w))] with s hs
    exact abs_le.2 hs
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => pinLaw (-w) w) l).ae h1

/-- The uniform law on a symmetric interval is even. -/
private lemma transfer_even (w : ℝ) :
    (pinLaw (-w) w).map (fun t => -t) = pinLaw (-w) w := by
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (measurableSet_Icc (a := -w) (b := w))
  have h2 : Neg.neg ⁻¹' Set.Icc (-w) w = Set.Icc (-w) w := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  rw [h2] at h1
  rw [pinLaw, Measure.map_smul _ measurable_neg.aemeasurable]
  exact congrArg _ h1.map_eq

/-- The images of the shifts uniform on `[-w, w]` under `t ↦ -t/(1 - c t)`, against independent
uniform coefficients on the image intervals, (49.3) [eq:P67]. -/
theorem hat_box {κ : Type*} [Fintype κ] {w : ℝ} (hw : 0 < w) {c : κ → ℝ}
    (hc : ∀ l, |c l| * w ≤ 1 / 2) (hs : 4 * ∑ l, |c l| * w ≤ Real.log 2) :
    ∃ a b : κ → ℝ, PinBox w a b ∧ ∀ f : (κ → ℝ) → ℝ≥0∞, Measurable f →
      ∫⁻ t, f (hatPin c t) ∂boxLaw (fun _ => -w) (fun _ => w) ≤ 2 * ∫⁻ t, f t ∂boxLaw a b ∧
      ∫⁻ t, f t ∂boxLaw a b ≤ 2 * ∫⁻ t, f (hatPin c t) ∂boxLaw (fun _ => -w) fun _ => w := by
  classical
  have : IsProbabilityMeasure (pinLaw (-w) w) := transfer_prob (by linarith)
  obtain ⟨h1, h2, h3⟩ := substitution_box hw hc
  refine ⟨_, _, h1, fun f hf => ?_⟩
  set μ := boxLaw (fun _ : κ => -w) fun _ => w with hμ
  have hS : Measurable fun (t : κ → ℝ) j => t j / (1 + c j * t j) := by fun_prop
  have hneg : μ.map (fun t j => -(t j)) = μ := by
    rw [hμ, boxLaw]
    refine (Measure.pi_map_pi (μ := fun _ : κ => pinLaw (-w) w) (f := fun _ t => -t) fun _ =>
      measurable_neg.aemeasurable).trans ?_
    simp only [transfer_even w]
  have hE : ENNReal.ofReal (Real.exp (4 * ∑ j, |c j| * w)) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le two_pos).1 hs)
  have key : ∫⁻ t, f (hatPin c t) ∂μ =
      ∫⁻ t, f t ∂μ.map fun (t : κ → ℝ) j => t j / (1 + c j * t j) := by
    rw [lintegral_map hf hS]
    conv_rhs => rw [← hneg]
    rw [lintegral_map (f := fun t : κ → ℝ => f fun j => t j / (1 + c j * t j)) (hf.comp hS)
      (by fun_prop)]
    refine lintegral_congr fun t => congrArg f (funext fun j => ?_)
    rw [hatPin, mul_neg, sub_eq_add_neg]
  rw [key]
  constructor
  · refine (lintegral_mono' h2 le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_left hE _
  · refine (lintegral_mono' h3 le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_left hE _

/-! ### Continuity in the real pins -/

section Pencil

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The response at real pins is continuous. -/
private lemma transfer_continuous {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ} (h : HasHeight ε A)
    (J : Matrix V ι ℝ) (q : V → ℂ) :
    Continuous fun t : ι → ℝ => arrG A J (pinC t) *ᵥ q := by
  have hz : Continuous fun t : ι → ℝ => pinC t :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hM : Continuous fun t : ι → ℝ => arrA A J (pinC t) :=
    continuous_const.add ((continuous_const.matrix_mul hz.matrix_diagonal).matrix_mul
      continuous_const)
  have e : (fun t : ι → ℝ => arrG A J (pinC t)) = fun t =>
      (arrA A J (pinC t)).det⁻¹ • (arrA A J (pinC t)).adjugate := by
    funext t
    rw [arrG, Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : Continuous fun t : ι → ℝ => arrG A J (pinC t) := by
    rw [e]
    exact (hM.matrix_det.inv₀ fun t => (arr_isUnit hε h J (z := pinC t) fun j => by
      rw [pinC, Complex.ofReal_im]).1.ne_zero).smul hM.matrix_adjugate
  exact h1.matrix_mulVec continuous_const

end Pencil

/-! ### Powers and exponentials -/

/-- A power of `u` is absorbed in the exponential of `η u^{0.9}`. -/
private lemma transfer_power (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    u ^ K ≤ Real.exp (η * u ^ (0.9 : ℝ)) := by
  have h1 : (fun u : ℝ => K * Real.log u) =o[Filter.atTop] fun u : ℝ => u ^ (0.9 : ℝ) :=
    (isLittleO_log_rpow_atTop (by norm_num)).const_mul_left _
  obtain ⟨u₀, h2⟩ := Filter.eventually_atTop.1 (h1.bound hη)
  refine ⟨max u₀ 1, le_max_right _ _, fun u hu => ?_⟩
  have u0 : 0 < u := by linarith [(le_max_right u₀ 1).trans hu]
  have h3 := h2 u ((le_max_left _ _).trans hu)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg u0.le _)] at h3
  rw [Real.rpow_def_of_pos u0, mul_comm (Real.log u)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans h3)

/-! ### The sum over the near pairs -/

/-- The transfer for the readings at the height `e^{-Cs u}`: (50.6) [eq:P75] summed over the near
pairs of a piece. -/
theorem reading_transfer : ∀ C Cg Cn : ℝ, 1 ≤ C → 1 ≤ Cg → 1 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ C₃ D η : ℝ, 0 ≤ C₃ → 0 ≤ D → 0 < η → ∃ C₄ : ℝ, ∀ Cs : ℝ, C₄ ≤ Cs → ∃ u₀ : ℝ, ∀ (u : ℝ)
    (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ] (p : Patch N κ) (ι : Type)
    (mid : ι → Finset (Site N)) (β₁ β₂ : Site N → ℝ) (Z₁ Z₂ : Matrix (Site N) (Site N) ℂ)
    (z₀ : ℂ) (a b : κ → ℝ) (q : Site N → ℂ), u₀ ≤ u → IsSquare C Cg Cn u u p →
    IsPiece p.h p.ρ (Real.sqrt u) mid 0 β₁ β₂ → TwoExt u W p z₀ Z₁ Z₂ →
    PinBox (u ^ (-W)) a b → (∀ x, p.radOf x < 80 * Real.sqrt u → q x = 0) → vecSq q ≤ 2 →
    let ε := Real.exp (-(Cs * u))
    let T := p.cellsRing (20 * Real.sqrt u) (76 * Real.sqrt u)
    let v := fun t => arrG (p.matOf ε Z₁) (p.colsOf T) (pinC t) *ᵥ q
    ∫⁻ t, {t | vecSq (v t) ≤ Real.exp (C₃ * u)}.indicator
        (fun t => ENNReal.ofReal |bondCur β₁ β₂ (v t)|) t ∂boxLaw a b ≤
      ENNReal.ofReal (Real.exp (η * u ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
        ENNReal.ofReal (Real.exp (-(D * u))) := by
  intro C Cg Cn hC hCg hCn
  obtain ⟨K, R⟩ := reading_current C Cg Cn hC hCg hCn
  obtain ⟨W₀, L⟩ := layer_transfer C Cg Cn 1 hC hCg hCn le_rfl
  refine ⟨W₀, fun W hW C₃ D η hC₃ hD hη => ?_⟩
  obtain ⟨C₄, R⟩ := R C₃ (D + 1) hC₃ (by linarith)
  refine ⟨max C₄ 1, fun Cs hCs => ?_⟩
  obtain ⟨u₁, R⟩ := R Cs ((le_max_left _ _).trans hCs)
  obtain ⟨u₂, L⟩ := L W hW Cs 1 (D + 1) (η / 2) (by linarith [(le_max_right C₄ 1).trans hCs])
    one_pos (half_pos hη)
  obtain ⟨u₃, -, P₁⟩ := transfer_power (max K 0 + 2 * Cn) (half_pos hη)
  obtain ⟨u₄, -, P₂⟩ := transfer_power (max K 0 + 2 * Cn + 1) one_pos
  refine ⟨max (max u₁ u₂) (max (max u₃ u₄) 2), ?_⟩
  intro u N _ κ _ _ p ι mid β₁ β₂ Z₁ Z₂ z₀ a b q hu hsq hP hZ hB hq hq2 ε T v
  simp only [max_le_iff] at hu
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5⟩ := hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have hprob : IsProbabilityMeasure (boxLaw a b) := transfer_box_prob (transfer_lt hB)
  have hA : HasHeight (ε * p.h ^ 2) (p.matOf ε Z₁) :=
    (ext_solves hsq.patch (Real.exp_pos _) hZ.first).1
  have hεh : 0 < ε * p.h ^ 2 := mul_pos (Real.exp_pos _) (pow_pos hsq.patch.mesh_pos 2)
  obtain ⟨γ, G1, G2, G3⟩ := R u N κ p ι mid β₁ β₂ g1 hsq hP
  have hm : ∀ l m, Measurable fun t => ENNReal.ofReal (pairCur u ε p Z₁ q l m t) := fun l m => by
    have hc : ∀ l, Continuous fun t : κ → ℝ =>
        arrR (p.matOf ε Z₁) (p.colsOf T) (pinC t) q l := fun l =>
      continuous_const.dotProduct (transfer_continuous hεh hA (p.colsOf T) q)
    exact (ENNReal.continuous_ofReal.comp
      (Complex.continuous_im.comp ((hc l).star.mul (hc m))).abs).measurable
  obtain ⟨A, hAd⟩ : ∃ A, A = ENNReal.ofReal (Real.exp (η / 2 * u ^ (0.9 : ℝ))) *
    cenPower ε p Z₂ q a b + ENNReal.ofReal (Real.exp (-((D + 1) * u))) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u ^ (max K 0 + 2 * Cn) := ⟨_, rfl⟩
  have hK : ∀ l m, |γ l m| ≤ u ^ max K 0 := fun l m =>
    (G1 l m).trans (Real.rpow_le_rpow_of_exponent_le u1 (le_max_left _ _))
  have one : ∀ l m, ENNReal.ofReal |γ l m| * ∫⁻ t, ENNReal.ofReal (pairCur u ε p Z₁ q l m t)
      ∂boxLaw a b ≤ ENNReal.ofReal (u ^ max K 0) * A := fun l m => by
    by_cases h : γ l m = 0
    · rw [h, abs_zero, ENNReal.ofReal_zero, zero_mul]
      exact bot_le
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hK l m)) ?_
      rw [hAd]
      refine L u u N κ p Z₁ Z₂ z₀ a b q l m g2 hsq hZ hB (G2 l m h) hq (hq2.trans ?_)
      rw [one_mul]
      linarith [Real.add_one_le_exp u]
  have hsum : ∑ _l : κ, ∑ _m : κ, ENNReal.ofReal (u ^ max K 0) * A ≤ ENNReal.ofReal Q * A := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Q = u ^ Cn * u ^ Cn * u ^ max K 0 := by
      rw [hQ, ← Real.rpow_add u0, ← Real.rpow_add u0]
      ring_nf
    rw [h1]
    have h2 := hsq.card
    gcongr
  have hpt : ∀ t, {t | vecSq (v t) ≤ Real.exp (C₃ * u)}.indicator
      (fun t => ENNReal.ofReal |bondCur β₁ β₂ (v t)|) t ≤
      (∑ l, ∑ m, ENNReal.ofReal |γ l m| * ENNReal.ofReal (pairCur u ε p Z₁ q l m t)) +
        ENNReal.ofReal (Real.exp (-((D + 1) * u))) := fun t => by
    rw [Set.indicator_apply]
    split_ifs with ht
    swap
    · exact bot_le
    refine (ENNReal.ofReal_le_ofReal (G3 Z₁ q t hZ.first hq ht)).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add_left (le_of_eq ?_) _)
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => Finset.sum_nonneg fun m _ => by positivity]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _), pairCur]
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact Real.one_le_rpow u1 (by linarith [le_max_right K 0])
  have hQ2 : Q + 1 ≤ Real.exp u := by
    have h1 := P₂ u g4
    rw [Real.rpow_add_one u0.ne', ← hQ, one_mul] at h1
    have h2 : Real.exp (u ^ (0.9 : ℝ)) ≤ Real.exp u :=
      Real.exp_le_exp.2 (Real.rpow_le_self_of_one_le u1 (by norm_num))
    nlinarith
  calc _ ≤ ∫⁻ t, ((∑ l, ∑ m, ENNReal.ofReal |γ l m| *
          ENNReal.ofReal (pairCur u ε p Z₁ q l m t)) +
            ENNReal.ofReal (Real.exp (-((D + 1) * u)))) ∂boxLaw a b := lintegral_mono hpt
    _ = (∑ l, ∑ m, ENNReal.ofReal |γ l m| *
          ∫⁻ t, ENNReal.ofReal (pairCur u ε p Z₁ q l m t) ∂boxLaw a b) +
            ENNReal.ofReal (Real.exp (-((D + 1) * u))) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun l _ => Finset.measurable_fun_sum _ fun m _ =>
            (hm l m).const_mul _]
        refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_)
        rw [lintegral_finsetSum _ fun m _ => (hm l m).const_mul _]
        exact Finset.sum_congr rfl fun m _ => lintegral_const_mul _ (hm l m)
    _ ≤ ENNReal.ofReal Q * A + ENNReal.ofReal (Real.exp (-((D + 1) * u))) :=
        add_le_add_left ((Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ =>
          one l m).trans hsum) _
    _ = ENNReal.ofReal (Q * Real.exp (η / 2 * u ^ (0.9 : ℝ))) * cenPower ε p Z₂ q a b +
          ENNReal.ofReal ((Q + 1) * Real.exp (-((D + 1) * u))) := by
        rw [hAd, ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by linarith),
          ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one]
        ring
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          (ENNReal.ofReal_le_ofReal ?_)
        · have h1 : Real.exp (η * u ^ (0.9 : ℝ)) =
              Real.exp (η / 2 * u ^ (0.9 : ℝ)) * Real.exp (η / 2 * u ^ (0.9 : ℝ)) := by
            rw [← Real.exp_add]
            ring_nf
          rw [h1, hQ]
          exact mul_le_mul_of_nonneg_right (P₁ u g3) (Real.exp_pos _).le
        · refine (mul_le_mul_of_nonneg_right hQ2 (Real.exp_pos _).le).trans (le_of_eq ?_)
          rw [← Real.exp_add]
          ring_nf
/-! ### The operator on the sites -/

section Sites

variable {N : ℕ} [NeZero N]

/-- The steps of the torus are symmetric. -/
private lemma transfer_hop_symm (x y : Site N) : hopping N x y = hopping N y x := by
  have h1 : ∀ d : Site N, x = y + d ↔ y = x - d := fun d => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have h2 : ∀ d : Site N, x = y - d ↔ y = x + d := fun d => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [hopping, Matrix.of_apply, h1, h2]
  ring

/-- The steps of the torus are real. -/
private lemma transfer_hop_star (x y : Site N) : star (hopping N x y) = hopping N x y := by
  simp only [hopping, Matrix.of_apply, star_add]
  split_ifs <;> simp

/-- The entries of `h² (L_h + V)`. -/
private lemma transfer_lat_apply (h : ℝ) (V : Site N → ℝ) (x y : Site N) :
    latForm h V x y = -hopping N x y + if x = y then (4 : ℂ) + (h ^ 2 * V x : ℝ) else 0 := by
  simp only [latForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The entries of `siteForm`. -/
private lemma transfer_site_apply (h : ℝ) (V a : Site N → ℝ) (x y : Site N) :
    siteForm h V a x y = latForm h V x y - if x = y then Complex.I * a x else 0 := by
  simp only [siteForm, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    mul_ite, mul_zero]

private lemma transfer_lat_symm (h : ℝ) (V : Site N → ℝ) (x y : Site N) :
    latForm h V x y = latForm h V y x := by
  rw [transfer_lat_apply, transfer_lat_apply, transfer_hop_symm]
  by_cases hxy : x = y
  · rw [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

private lemma transfer_site_symm (h : ℝ) (V a : Site N → ℝ) (x y : Site N) :
    siteForm h V a x y = siteForm h V a y x := by
  rw [transfer_site_apply, transfer_site_apply, transfer_lat_symm]
  by_cases hxy : x = y
  · rw [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

/-- The entries of `H - E - i diag(a)`. -/
private lemma transfer_arg_apply (E : ℝ) (v a : Site N → ℝ) (x y : Site N) :
    Anderson2D.Transmission.scatArg (Anderson2D.Sampling.torusHam N v) a E 0 x y =
      hopping N x y + if x = y then (v x : ℂ) - E - Complex.I * a x else 0 := by
  have hre : ((Anderson2D.hopping N x y).re : ℂ) = hopping N x y := by
    simp only [Anderson2D.hopping, hopping, Matrix.of_apply]
    split_ifs <;> simp
  simp only [Anderson2D.Transmission.scatArg, Anderson2D.Sampling.torusHam, Matrix.sub_apply,
    Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Complex.ofReal_add, Complex.ofReal_zero, mul_zero, zero_smul,
    Matrix.zero_apply, sub_zero, hre, smul_eq_mul]
  split_ifs <;> simp
  ring
/-- The imaginary part of the coefficient of the central reading. -/
private lemma transfer_cen_im (c₀ σ : ℝ) : (cenCoef c₀ σ).im = -(σ / (1 + (c₀ * σ) ^ 2)) := by
  have h0 : (1 : ℝ) + (c₀ * σ) ^ 2 ≠ 0 := by positivity
  have h1 : Complex.normSq (1 - Complex.I * (c₀ * σ : ℝ)) = 1 + (c₀ * σ) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [cenCoef, Complex.div_im, h1]
  simp only [Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

open scoped ComplexOrder in
/-- Passivity of the operator with nonnegative absorbers and one dyad with a coefficient in the
lower half plane. -/
private lemma transfer_passive {h : ℝ} {V a g : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) {w : ℂ}
    (hw : w.im ≤ 0) {Z : Matrix (Site N) (Site N) ℂ}
    (hZ : ∀ x y, Z x y = siteForm h V a x y + w * (g x * g y : ℝ)) : HasHeight 0 Z := by
  refine ⟨?_, ?_⟩
  · ext x y
    rw [Matrix.transpose_apply, hZ, hZ, transfer_site_symm, mul_comm (g y)]
  · have h1 : (diagonal fun x => (a x : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun x => by
        rw [Pi.zero_apply]
        exact Complex.zero_le_real.2 (ha x)
    have h2 := Matrix.posSemidef_vecMulVec_self_star
      fun x => ((Real.sqrt (-w.im) * g x : ℝ) : ℂ)
    have e : (2 * Complex.I)⁻¹ • (Zᴴ - Z) - ((0 : ℝ) : ℂ) • 1 = (diagonal fun x => (a x : ℂ)) +
        vecMulVec (fun x => ((Real.sqrt (-w.im) * g x : ℝ) : ℂ))
          (star fun x => ((Real.sqrt (-w.im) * g x : ℝ) : ℂ)) := by
      ext x y
      have hs : ((Real.sqrt (-w.im) : ℝ) : ℂ) * (Real.sqrt (-w.im) : ℝ) = -w.im := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_neg]
      have hc : star w - w = -(2 * Complex.I * w.im) := by
        rw [Complex.star_def, ← neg_sub, Complex.sub_conj]
        push_cast
        ring
      have hl : star (latForm h V y x) = latForm h V x y := by
        rw [transfer_lat_symm h V x y, transfer_lat_apply, star_add, star_neg, transfer_hop_star]
        refine congrArg (-hopping N y x + ·) ?_
        split_ifs
        · simp
        · exact star_zero _
      have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      have hr : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, Matrix.conjTranspose_apply, hZ, transfer_site_apply, star_add, star_sub,
        star_mul', hl, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero, hr,
        Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, star_mul', hr, Complex.star_def, Complex.conj_I]
        rw [Complex.star_def] at hc
        push_cast
        linear_combination ((a x : ℂ) - w.im * (g x * g x)) * hI +
          (2 * Complex.I)⁻¹ * (g x * g x) * hc - (g x * g x : ℂ) * hs
      · simp only [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), star_zero]
        push_cast
        linear_combination (-(w.im : ℂ) * (g x * g y)) * hI +
          (2 * Complex.I)⁻¹ * (g x * g y) * hc - (g x * g y : ℂ) * hs
    rw [e]
    exact h1.add h2

/-- The entries of the inverse of a measurable family of matrices are measurable. -/
private lemma transfer_measurable_inv {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] {F : α → Matrix V V ℂ} (hF : ∀ x y, Measurable fun r => F r x y)
    (i j : V) : Measurable fun r => (F r)⁻¹ i j := by
  have hdet : ∀ G : α → Matrix V V ℂ, (∀ x y, Measurable fun r => G r x y) →
      Measurable fun r => (G r).det := fun G hG => by
    simp only [det_apply']
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => hG _ _)
  have e : (fun r => (F r)⁻¹ i j) =
      fun r => ((F r).det)⁻¹ * ((F r).updateRow j (Pi.single i 1)).det := by
    funext r
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  rw [e]
  refine (hdet F hF).inv.mul (hdet _ fun x y => ?_)
  rcases eq_or_ne x j with rfl | h
  · simp only [updateRow_self]
    exact measurable_const
  · simp only [updateRow_ne h]
    exact hF x y

/-- The source column is a measurable function of the shifts. -/
private lemma transfer_col_measurable {κ : Type*} [Fintype κ] (E M : ℝ) (X a : Site N → ℝ)
    (pos : κ → Site N) (x₀ y : Site N) :
    Measurable fun t : κ → ℝ => srcCol E (shiftPot M X pos t) a x₀ y := by
  simp only [srcCol, Anderson2D.Transmission.scatResolvent_eq]
  refine measurable_const.mul (transfer_measurable_inv (fun x x' => ?_) y x₀)
  have h1 : Measurable fun t : κ → ℝ => shiftPot M X pos t x := by
    unfold shiftPot
    refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    split_ifs
    · exact measurable_pi_apply j
    · exact measurable_const
  simp only [transfer_arg_apply]
  split_ifs
  · fun_prop
  · fun_prop

omit [NeZero N] in
/-- The distance of a site from itself. -/
private lemma transfer_self (h : ℝ) (x : Site N) : sdist h x x = 0 := by
  simp [sdist, torusDist, cyclicDist]

/-- The two pencils of a square agree outside the radius `20 √u`: the exteriors of the two arrays of
§50 [sec:propagation], for any fields and strengths and without a bound of the inverse. -/
private lemma transfer_two {κ : Type*} [Fintype κ] {C Cg Cn u M E ρ W : ℝ}
    {cell : κ → Finset (Site N)} {pos : κ → Site N} {X₁ X₂ a₁ a₂ : Site N → ℝ} {p : Patch N κ}
    {c : κ → ℝ} {c₀ : ℝ} (hu : 0 < u) (hL : IsLayout u Cn p.h ρ cell pos)
    (hp : IsReadings C Cg Cn u M E ρ cell X₂ p c c₀)
    (hX : ∀ x, 20 * Real.sqrt u ≤ sdist p.h x 0 → X₁ x = X₂ x ∧ a₁ x = a₂ x)
    (ha : ∀ x, 0 ≤ a₁ x ∧ 0 ≤ a₂ x) (hcell : ∀ l, ∀ x ∈ cell l, x ≠ 0 → a₂ x = 0)
    (h1 : 2 * a₂ 0 ≤ u ^ (-W)) :
    TwoExt u W p (cenCoef c₀ (a₂ 0)) (siteForm p.h (guardV p.h u (4 - E) X₁) a₁)
      (cenForm p a₂ c₀ (a₂ 0)) := by
  have L0 : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hne : ∀ x : Site N, 20 * Real.sqrt u ≤ sdist p.h x 0 → x ≠ 0 := fun x hx h => by
    rw [h, transfer_self] at hx
    linarith
  -- the central reading vanishes outside the radius `20 √u`
  have ho : ∀ x, 20 * Real.sqrt u ≤ sdist p.h x 0 → p.o x = 0 := fun x hx => by
    obtain ⟨l, h2, h3⟩ := hp.square.centre
    obtain ⟨Q, hQ, -, h4⟩ := h3.supp
    refine h4 x fun h5 => ?_
    have h6 := hQ h5
    rw [hp.cells] at h2 h6
    rcases hL.align l with h7 | h7
    · linarith [h7 x h6]
    · have := h7 0 h2
      rw [transfer_self] at this
      linarith
  have hV : ∀ x : Site N, 20 * Real.sqrt u ≤ sdist p.h x 0 → guardV p.h u (4 - E) X₁ x = p.V x :=
    fun x hx => by rw [hp.pot, guardV, guardV, (hX x hx).1]
  have hupd : ∀ x, 0 ≤ Function.update a₂ 0 0 x := fun x => by
    rw [Function.update_apply]
    split_ifs
    · exact le_rfl
    · exact (ha x).2
  have him : (cenCoef c₀ (a₂ 0)).im ≤ 0 := by
    rw [transfer_cen_im, neg_nonpos]
    exact div_nonneg (ha 0).2 (by positivity)
  refine ⟨⟨?_, fun x hx y => ?_⟩, ⟨?_, fun x hx y => ?_⟩, ⟨him, ?_⟩, fun x y hxy => ?_⟩
  · refine transfer_passive (h := p.h) (V := guardV p.h u (4 - E) X₁) (g := fun _ => 0) (w := 0)
      (fun x => (ha x).1) le_rfl fun x y => ?_
    rw [zero_mul, add_zero]
  · obtain ⟨l, hl, hxl⟩ := hx
    rw [Patch.cellsRing, Finset.mem_filter] at hl
    have h2 : 20 * Real.sqrt u ≤ sdist p.h x 0 := (hl.2 x hxl).1
    rw [hp.cells] at hxl
    rw [transfer_site_apply, transfer_lat_apply, transfer_lat_apply, hV x h2, (hX x h2).2,
      hcell l x hxl (hne x h2), Complex.ofReal_zero, mul_zero, ite_self, sub_zero, zero_mul,
      add_zero]
  · refine transfer_passive (h := p.h) (V := p.V) (g := fun x => p.h ^ 2 * p.o x) hupd him
      fun x y => ?_
    rw [cenForm, Matrix.add_apply, Matrix.of_apply]
    push_cast
    ring
  · obtain ⟨l, -, hxl⟩ := hx
    rw [hp.cells] at hxl
    have h2 : Function.update a₂ 0 0 x = 0 := by
      rw [Function.update_apply]
      split_ifs with h3
      · rfl
      · exact hcell l x hxl h3
    rw [cenForm, Matrix.add_apply, Matrix.of_apply, transfer_site_apply, h2, Complex.ofReal_zero,
      mul_zero, ite_self, sub_zero]
  · have h2 : 1 ≤ ‖1 - Complex.I * (c₀ * a₂ 0 : ℝ)‖ := by
      refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
      simp
    rw [cenCoef, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (ha 0).2]
    exact (div_le_self (ha 0).2 h2).trans (by linarith [(ha 0).2])
  · have h2 : p.o x * p.o y = 0 := by
      rcases hxy with h3 | h3
      · rw [ho x h3, zero_mul]
      · rw [ho y h3, mul_zero]
    rw [cenForm, Matrix.add_apply, Matrix.of_apply, mul_assoc (p.h ^ 4), h2, mul_zero,
      Complex.ofReal_zero, mul_zero, add_zero, transfer_site_apply, transfer_site_apply,
      transfer_lat_apply, transfer_lat_apply]
    by_cases h3 : x = y
    · have h4 : 20 * Real.sqrt u ≤ sdist p.h x 0 := by
        rcases hxy with h | h
        · exact h
        · rw [h3]
          exact h
      rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, hV x h4, (hX x h4).2,
        Function.update_of_ne (hne x h4)]
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]

end Sites

/-! ### A small height -/

section Height

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma transfer_vlen (v : V → ℂ) : Chart.vlen v = ‖WithLp.toLp 2 v‖ := by
  rw [Chart.vlen, EuclideanSpace.norm_eq]

omit [DecidableEq V] in
private lemma transfer_vecSq (v : V → ℂ) : vecSq v = Chart.vlen v ^ 2 := by
  rw [Chart.vlen, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), vecSq]

/-- The response before and after a small height is added. -/
private lemma transfer_height {A : Matrix V V ℂ} {R e : ℝ} (hA : InvLe A R) (hR : 0 ≤ R)
    (he : 0 ≤ e) (h : e * R ≤ 1 / 2) {q : V → ℂ} (hq : Chart.vlen q ≤ 2) :
    let w := A⁻¹ *ᵥ q
    let w' := (A - ((e : ℂ) * Complex.I) • 1)⁻¹ *ᵥ q
    Chart.vlen w ≤ 2 * R ∧ Chart.vlen w' ≤ 4 * R ∧ Chart.vlen (w' - w) ≤ 4 * e * R ^ 2 := by
  intro w w'
  have h1 : Chart.vlen w ≤ 2 * R :=
    (hA.2 q).trans ((mul_le_mul_of_nonneg_left hq hR).trans (by linarith))
  have h2 : Chart.vlen (w' - w) ≤ 4 * e * R ^ 2 := by
    have h3 := (height_perturb hA.1 hA.2 he h).2 q
    rw [Matrix.sub_mulVec] at h3
    exact h3.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans (by linarith))
  refine ⟨h1, ?_, h2⟩
  have h3 : Chart.vlen w' ≤ Chart.vlen (w' - w) + Chart.vlen w := by
    rw [transfer_vlen, transfer_vlen, transfer_vlen]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [← WithLp.toLp_add, sub_add_cancel]
  have h4 : 4 * e * R ^ 2 ≤ 2 * R := by nlinarith
  linarith

/-- A linear functional of the response before and after a small height is added. -/
private lemma transfer_reading {A : Matrix V V ℂ} {R e G : ℝ} (hA : InvLe A R) (hR : 0 ≤ R)
    (he : 0 ≤ e) (h : e * R ≤ 1 / 2) {q : V → ℂ} (hq : Chart.vlen q ≤ 2) {g : V → ℝ}
    (hg : ∑ x, g x ^ 2 ≤ G ^ 2) :
    ‖(fun x => (g x : ℂ)) ⬝ᵥ ((A - ((e : ℂ) * Complex.I) • 1)⁻¹ *ᵥ q)‖ ^ 2 ≤
      2 * ‖(fun x => (g x : ℂ)) ⬝ᵥ (A⁻¹ *ᵥ q)‖ ^ 2 + 32 * G ^ 2 * e ^ 2 * R ^ 4 := by
  obtain ⟨-, -, h1⟩ := transfer_height hA hR he h hq
  set w := A⁻¹ *ᵥ q
  set w' := (A - ((e : ℂ) * Complex.I) • 1)⁻¹ *ᵥ q
  have h2 : ‖(fun x => (g x : ℂ)) ⬝ᵥ (w' - w)‖ ^ 2 ≤ G ^ 2 * (4 * e * R ^ 2) ^ 2 := by
    have h3 : ‖(fun x => (g x : ℂ)) ⬝ᵥ (w' - w)‖ ≤ ∑ x, |g x| * ‖(w' - w) x‖ := by
      rw [dotProduct]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 := (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    simp only [sq_abs] at h4
    refine h4.trans (mul_le_mul hg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    have h5 := transfer_vecSq (w' - w)
    rw [vecSq] at h5
    rw [h5]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h3 : (fun x => (g x : ℂ)) ⬝ᵥ w' = (fun x => (g x : ℂ)) ⬝ᵥ w +
      (fun x => (g x : ℂ)) ⬝ᵥ (w' - w) := by
    rw [← dotProduct_add, add_sub_cancel]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((fun x => (g x : ℂ)) ⬝ᵥ w)
    ((fun x => (g x : ℂ)) ⬝ᵥ (w' - w))) 2
  rw [← h3] at h4
  nlinarith [sq_nonneg (‖(fun x => (g x : ℂ)) ⬝ᵥ w‖ - ‖(fun x => (g x : ℂ)) ⬝ᵥ (w' - w)‖)]

end Height

section Current

variable {N : ℕ} [NeZero N]

/-- The change of the current with the field. -/
private lemma transfer_cur_sub {β₁ β₂ : Site N → ℝ} (h : ∀ x, |β₁ x| ≤ 1 ∧ |β₂ x| ≤ 1)
    (v w : Site N → ℂ) : |bondCur β₁ β₂ v - bondCur β₁ β₂ w| ≤
      2 * Chart.vlen (v - w) * (Chart.vlen v + Chart.vlen w) := by
  have hs : ∀ (f g : Site N → ℂ) (d d' : Site N), ∑ x, ‖f (x + d)‖ * ‖g (x + d')‖ ≤
      Chart.vlen f * Chart.vlen g := fun f g d d' => by
    have h1 : ∀ (f : Site N → ℂ) d, ∑ x, ‖f (x + d)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun f d =>
      Equiv.sum_comp (Equiv.addRight d) fun x => ‖f x‖ ^ 2
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
    rw [h1, h1, Chart.vlen, Chart.vlen]
  have hb : ∀ (b : ℝ) (x d : Site N), |b| ≤ 1 →
      |b * (star (v x) * v (x + d)).im - b * (star (w x) * w (x + d)).im| ≤
        ‖(v - w) (x + 0)‖ * ‖v (x + d)‖ + ‖w (x + 0)‖ * ‖(v - w) (x + d)‖ := fun b x d hb => by
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hb).trans ?_
    have e : star (v x) * v (x + d) - star (w x) * w (x + d) =
        star ((v - w) x) * v (x + d) + star (w x) * (v - w) (x + d) := by
      rw [Pi.sub_apply, Pi.sub_apply, star_sub]
      ring
    rw [← Complex.sub_im, e, add_zero]
    refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans (le_of_eq ?_))
    rw [norm_mul, norm_mul, norm_star, norm_star]
  have hd : ∀ (β : Site N → ℝ) (d : Site N), (∀ x, |β x| ≤ 1) →
      ∑ x, |β x * (star (v x) * v (x + d)).im - β x * (star (w x) * w (x + d)).im| ≤
        Chart.vlen (v - w) * (Chart.vlen v + Chart.vlen w) := fun β d hβ => by
    refine (Finset.sum_le_sum fun x _ => hb (β x) x d (hβ x)).trans ?_
    rw [Finset.sum_add_distrib]
    have h1 := hs (v - w) v 0 d
    have h2 := hs w (v - w) 0 d
    linarith
  have h1 := hd β₁ (1, 0) fun x => (h x).1
  have h2 := hd β₂ (0, 1) fun x => (h x).2
  have e : bondCur β₁ β₂ v - bondCur β₁ β₂ w =
      (∑ x, (β₁ x * (star (v x) * v (x + (1, 0))).im -
          β₁ x * (star (w x) * w (x + (1, 0))).im)) +
        ∑ x, (β₂ x * (star (v x) * v (x + (0, 1))).im -
          β₂ x * (star (w x) * w (x + (0, 1))).im) := by
    rw [bondCur, bondCur, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  linarith

/-- The current is continuous. -/
private lemma transfer_cur_continuous (β₁ β₂ : Site N → ℝ) : Continuous (bondCur β₁ β₂) := by
  have h1 : ∀ d x : Site N, Continuous fun v : Site N → ℂ => (star (v x) * v (x + d)).im :=
    fun d x => Complex.continuous_im.comp
      ((continuous_apply x).star.mul (continuous_apply (x + d)))
  exact continuous_finsetSum _ fun x _ =>
    (continuous_const.mul (h1 (1, 0) x)).add (continuous_const.mul (h1 (0, 1) x))

/-- Fields which differ by the sign and the complex conjugation at the ends of the bonds with weight
not zero have currents of equal modulus. -/
private lemma transfer_cur_conj {β₁ β₂ : Site N → ℝ} {v w : Site N → ℂ}
    (h₁ : ∀ x, β₁ x ≠ 0 → v x = -star (w x) ∧ v (x + (1, 0)) = -star (w (x + (1, 0))))
    (h₂ : ∀ x, β₂ x ≠ 0 → v x = -star (w x) ∧ v (x + (0, 1)) = -star (w (x + (0, 1)))) :
    |bondCur β₁ β₂ v| = |bondCur β₁ β₂ w| := by
  have key : ∀ (b : ℝ) (z z' y y' : ℂ), (b ≠ 0 → z = -star y ∧ z' = -star y') →
      b * (star z * z').im = -(b * (star y * y').im) := fun b z z' y y' hb => by
    by_cases h : b = 0
    · rw [h, zero_mul, zero_mul, neg_zero]
    · obtain ⟨h1, h2⟩ := hb h
      rw [h1, h2, star_neg, star_star, neg_mul_neg, Complex.star_def,
        Complex.mul_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.conj_re,
        Complex.conj_im]
      ring
  have e : bondCur β₁ β₂ v = -bondCur β₁ β₂ w := by
    rw [bondCur, bondCur, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [key _ _ _ _ _ (h₁ x), key _ _ _ _ _ (h₂ x)]
    ring
  rw [e, abs_neg]

end Current

/-! ### The literal shifts -/

/-- The errors of the height `e ≤ e^{-Cs u}` with a bound `e^{B u}` of the inverse. -/
private lemma transfer_rows {B D Cs u e : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hCs : 3 * B + D + 2 ≤ Cs)
    (hu : 1 ≤ u) (he0 : 0 ≤ e) (he : e ≤ Real.exp (-(Cs * u))) :
    e * Real.exp (B * u) ≤ 1 / 2 ∧ e * Real.exp (B * u) ^ 3 ≤ Real.exp (-((D + 2) * u)) ∧
      e ^ 2 * Real.exp (B * u) ^ 4 ≤ Real.exp (-((D + 3) * u)) := by
  have u0 : 0 < u := by linarith
  have a1 : 0 ≤ B * u := by positivity
  have a2 : 0 ≤ D * u := by positivity
  have a3 : (3 * B + D + 2) * u ≤ Cs * u := mul_le_mul_of_nonneg_right hCs u0.le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.exp (-(Cs * u)) * Real.exp (B * u) ≤ Real.exp (-1) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
    exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans (h1.trans h2)
  · refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0 he 2) (by positivity)).trans ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)

/-- The transfer for literal shifts at the pins of a square about `0`, before the height is added
and after it is removed, §51.3 [sub:screen-3]. The two fields `X₁`, `X₂` and the two strengths
agree outside the radius `20 √u`; the first interior is arbitrary, and the second has the mark at
`0`. The mesh is at least `e^{-Cn u}`. -/
theorem ideal_transfer : ∀ Cg Cn : ℝ, 1 ≤ Cg → 7 ≤ Cn → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W →
    ∀ C₃ D η : ℝ, 0 ≤ C₃ → 0 ≤ D → 0 < η → ∃ u₀ : ℝ, ∀ (u M E ρ : ℝ) (N : ℕ) [NeZero N]
    (κ : Type) [Fintype κ] (cell : κ → Finset (Site N)) (pos : κ → Site N) (ι : Type)
    (mid : ι → Finset (Site N)) (X₁ X₂ a₁ a₂ β₁ β₂ : Site N → ℝ) (x₀ : Site N), u₀ ≤ u → u ≤ M →
    Real.log M ≤ 2 * Cn * u → let h := Real.sqrt (u / M)
    IsLayout u Cn h ρ cell pos → GuardOK Cg 1 h {x | ∃ l, x ∈ cell l} (guardV h u (4 - E) X₂) →
    (∀ x, 20 * Real.sqrt u ≤ sdist h x 0 → X₁ x = X₂ x ∧ a₁ x = a₂ x) →
    (∀ x, 0 ≤ a₁ x ∧ 0 ≤ a₂ x ∧ a₂ x ≤ 2) → (∀ l, ∀ x ∈ cell l, x ≠ 0 → a₂ x = 0) → 0 < a₂ 0 →
    2 * a₂ 0 ≤ u ^ (-W) → 80 * Real.sqrt u ≤ sdist h x₀ 0 →
    IsPiece h ρ (Real.sqrt u) mid 0 β₁ β₂ →
    (∀ l, IsOuter u h cell l → ∃ i, pos l ∈ mid i) →
    let μ := boxLaw (fun _ : κ => -(u ^ (-W))) fun _ => u ^ (-W)
    let v₁ := fun t => shiftPot M X₁ pos (outerPins u h cell t)
    let v₂ := fun t => shiftPot M X₂ pos t
    let R := Real.exp (C₃ * u)
    ∫⁻ t, {t | HasCap E R (v₁ t) a₁}.indicator
        (fun t => ENNReal.ofReal |bondCur β₁ β₂ (srcCol E (v₁ t) a₁ x₀)|) t ∂μ ≤
      ENNReal.ofReal (Real.exp (η * u ^ (0.9 : ℝ))) *
        (∫⁻ t, ENNReal.ofReal (‖srcCol E (v₂ t) a₂ x₀ 0‖ ^ 2) ∂μ +
          ENNReal.ofReal (a₂ 0)⁻¹ * μ {t | ¬ HasCap E R (v₂ t) a₂}) +
        ENNReal.ofReal (Real.exp (-(D * u))) := by
  intro Cg Cn hCg hCn
  obtain ⟨C, C', u₁, hC, Hr⟩ := exists_readings Cg Cn hCg hCn
  obtain ⟨W₁, Ht⟩ := reading_transfer C Cg Cn hC hCg (by linarith)
  refine ⟨max W₁ (Cn + 3), fun W hW C₃ D η hC₃ hD hη => ?_⟩
  obtain ⟨hW1, hW2⟩ := max_le_iff.1 hW
  obtain ⟨B, hBd⟩ : ∃ B, B = C₃ + max C' 0 := ⟨_, rfl⟩
  have hB : 0 ≤ B := by linarith [le_max_right C' 0]
  have hBC : C₃ + C' ≤ B := by linarith [le_max_left C' 0]
  obtain ⟨C₄, Ht⟩ := Ht W hW1 (2 * B + 1) (D + 2) (η / 2) (by linarith) (by linarith)
    (half_pos hη)
  obtain ⟨Cs, hCs⟩ : ∃ Cs, Cs = max C₄ (3 * B + D + 2) := ⟨_, rfl⟩
  obtain ⟨u₂, Ht⟩ := Ht Cs (hCs ▸ le_max_left _ _)
  obtain ⟨u₃, -, P₁⟩ := transfer_power 1 (half_pos hη)
  refine ⟨max (max u₁ u₂) (max (max u₃ ((η / 2) ^ (10 : ℝ))) (max 16 (128 * C ^ 2 + 50))), ?_⟩
  intro u M E ρ N _ κ _ cell pos ι mid X₁ X₂ a₁ a₂ β₁ β₂ x₀ hu huM hlog h hL hG hX ha hcell h0 hσ
    hx₀ hP hmid μ v₁ v₂ R
  classical
  simp only [max_le_iff] at hu
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, g5, g6⟩ := hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have L0 : 0 < Real.sqrt u := Real.sqrt_pos.2 u0
  obtain ⟨p, c, c₀, hp, H⟩ := Hr u M E ρ N κ cell pos X₂ g1 huM hlog hL hG
  have ph : p.h = h := hp.scale.1
  have hh : 0 < p.h := hp.square.patch.mesh_pos
  have hh1 : p.h ≤ 1 := hp.square.patch.mesh_le.trans hp.square.patch.scale_le
  -- the size of the shifts
  have w0 : 0 < u ^ (-W) := by positivity
  have hw5 : u ^ (-W) ≤ u ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le u1 (by linarith)
  have hwn : u ^ Cn * (u ^ 2 * u ^ (-W)) ≤ u⁻¹ := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add u0, ← Real.rpow_add u0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le u1 (by push_cast; linarith)
  have hu16 : u⁻¹ ≤ 1 / 16 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) g5
  have hw2 : u ^ 2 * u ^ (-W) ≤ 1 / 16 := by
    refine le_trans ?_ (hwn.trans hu16)
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow u1 (by linarith))
  have hcw : ∀ l, |c l| * u ^ (-W) ≤ u ^ 2 * u ^ (-W) := fun l =>
    mul_le_mul_of_nonneg_right (hp.const.1 l) w0.le
  have hcs : ∑ l, |c l| * u ^ (-W) ≤ 1 / 16 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun l _ => hcw l).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    exact (mul_le_mul_of_nonneg_right hL.card (by positivity)).trans (hwn.trans hu16)
  obtain ⟨a, b, hbox, Hb⟩ := hat_box w0 (c := c) (fun l => (hcw l).trans (by linarith))
    (by linarith [Real.log_two_gt_d9])
  have hμ : IsProbabilityMeasure μ := transfer_box_prob fun _ => by linarith
  have hae : ∀ᵐ t ∂μ, ∀ l, |t l| ≤ u ^ (-W) := transfer_box_ae w0
  -- the two pencils
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z, Z = siteForm h (guardV h u (4 - E) X₁) a₁ := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z, Z = cenForm p a₂ c₀ (a₂ 0) := ⟨_, rfl⟩
  have two : TwoExt u W p (cenCoef c₀ (a₂ 0)) Z₁ Z₂ := by
    have h1 := transfer_two (W := W) (X₁ := X₁) (a₁ := a₁) (a₂ := a₂) u0 (by rw [ph]; exact hL) hp
      (by rw [ph]; exact hX) (fun x => ⟨(ha x).1, (ha x).2.1⟩) hcell hσ
    rw [ph] at h1
    rw [hZ₁, hZ₂]
    exact h1
  -- the source
  have hx1 : a₁ x₀ = a₂ x₀ := (hX x₀ (by linarith)).2
  have hx0 : x₀ ≠ 0 := fun h1 => by
    rw [h1, transfer_self] at hx₀
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = srcVec a₁ x₀ := ⟨_, rfl⟩
  have hq' : srcVec a₂ x₀ = q := by rw [hq, srcVec, srcVec, hx1]
  have hqs : ∀ x, p.radOf x < 80 * Real.sqrt u → q x = 0 := fun x hx => by
    rw [hq, srcVec]
    refine Pi.single_eq_of_ne (fun h1 => ?_) _
    rw [h1, Patch.radOf, ph] at hx
    linarith
  have hq2 : vecSq q ≤ 2 := by
    rw [hq, srcVec, vecSq, Finset.sum_eq_single x₀ (fun x _ hx => by
      rw [Pi.single_eq_of_ne hx, norm_zero, zero_pow two_ne_zero])
      fun h1 => absurd (Finset.mem_univ _) h1, Pi.single_eq_same, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha x₀).1, hx1]
    exact (ha x₀).2.2
  have hq4 : Chart.vlen q ≤ 2 := by
    rw [transfer_vecSq] at hq2
    nlinarith [Real.sqrt_nonneg (∑ i, ‖q i‖ ^ 2)]
  -- the height
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-(Cs * u)) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ε * p.h ^ 2 := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact Real.exp_pos _
  have e0 : 0 < e := by rw [he]; positivity
  have heε : e ≤ Real.exp (-(Cs * u)) := by
    rw [he, ← hε]
    exact mul_le_of_le_one_right ε0.le (pow_le_one₀ hh.le hh1)
  obtain ⟨r1, r2, r3⟩ := transfer_rows hB hD (hCs ▸ le_max_right C₄ _) u1 e0.le heε
  set R' := Real.exp (B * u) with hR'
  have R0 : 0 < R' := Real.exp_pos _
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hmono : ∀ {A : Matrix (Site N) (Site N) ℂ}, InvLe A (R * Real.exp (C' * u)) →
      InvLe A R' := fun h1 => by
    refine ⟨h1.1, fun y => (h1.2 y).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    rw [← Real.exp_add, ← add_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hBC u0.le)
  have hadd : ∀ (Z : Matrix (Site N) (Site N) ℂ) (T : Finset κ) (z : κ → ℂ),
      arrG (p.matOf ε Z) (p.colsOf T) z =
        (arrA Z (p.colsOf T) z - ((e : ℂ) * Complex.I) • 1)⁻¹ := fun Z T z => by
    rw [arrG, arrA, arrA, Patch.matOf, he, sub_add_eq_add_sub]
  obtain ⟨T, hT⟩ : ∃ T, T = p.cellsRing (20 * Real.sqrt u) (76 * Real.sqrt u) := ⟨_, rfl⟩
  have hA₁ : HasHeight e (p.matOf ε Z₁) := by
    rw [he]
    exact (ext_solves hp.square.patch ε0 two.first).1
  have hA₂ : HasHeight e (p.matOf ε Z₂) := by
    rw [he]
    exact (ext_solves hp.square.patch ε0 two.second).1
  -- the first array
  obtain ⟨v, hv⟩ : ∃ v : (κ → ℝ) → Site N → ℂ, ∀ z, v z =
      arrG (p.matOf ε Z₁) (p.colsOf T) (pinC z) *ᵥ q := ⟨_, fun _ => rfl⟩
  have hvc : Continuous v := by
    rw [funext hv]
    exact transfer_continuous e0 hA₁ _ q
  obtain ⟨F, hF⟩ : ∃ F : (κ → ℝ) → ℝ≥0∞, F = {z | vecSq (v z) ≤
      Real.exp ((2 * B + 1) * u)}.indicator fun z => ENNReal.ofReal |bondCur β₁ β₂ (v z)| :=
    ⟨_, rfl⟩
  have hFm : Measurable F := by
    have h1 : Continuous fun z => vecSq (v z) := by
      unfold vecSq
      exact continuous_finsetSum _ fun x _ => (((continuous_apply x).comp hvc).norm.pow 2)
    rw [hF]
    exact ((ENNReal.continuous_ofReal.comp
      ((transfer_cur_continuous β₁ β₂).comp hvc).abs).measurable).indicator
        (isClosed_le h1 continuous_const).measurableSet
  have hfirst : ∀ᵐ t ∂μ, {t | HasCap E R (v₁ t) a₁}.indicator
      (fun t => ENNReal.ofReal |bondCur β₁ β₂ (srcCol E (v₁ t) a₁ x₀)|) t ≤
        F (hatPin c t) + ENNReal.ofReal (48 * Real.exp (-((D + 2) * u))) := by
    filter_upwards [hae] with t ht
    rw [Set.indicator_apply]
    split_ifs with hcap
    swap
    · exact bot_le
    obtain ⟨-, k2, k3⟩ := (H a₁ R t x₀ (fun x => (ha x).1) hR1 (fun l => (ht l).trans hw5) hx₀).1
      X₁ (fun x hx => (hX x hx).1) (fun l hl x hx => by
        have h1 := hl x hx
        rw [(hX x h1).2]
        refine hcell l x hx fun h2 => ?_
        rw [h2, transfer_self] at h1
        linarith) hcap
    rw [← hZ₁, ← hT] at k2 k3
    rw [← hq, arrG] at k3
    obtain ⟨s1, s2, s3⟩ := transfer_height (hmono k2) R0.le e0.le r1 hq4
    have hvt : v (hatPin c t) = (arrA Z₁ (p.colsOf T) (pinC (hatPin c t)) -
        ((e : ℂ) * Complex.I) • 1)⁻¹ *ᵥ q := by rw [hv, hadd]
    rw [← hvt] at s2 s3
    set y := (arrA Z₁ (p.colsOf T) (pinC (hatPin c t)))⁻¹ *ᵥ q with hy
    have hcur : |bondCur β₁ β₂ y| = |bondCur β₁ β₂ (srcCol E (v₁ t) a₁ x₀)| := by
      refine transfer_cur_conj (fun x hx => ⟨k3 x fun h8 l hl => ?_, k3 _ fun h8 l hl => ?_⟩)
        fun x hx => ⟨k3 x fun h8 l hl => ?_, k3 _ fun h8 l hl => ?_⟩
      all_goals
        obtain ⟨i, hi⟩ := hmid l hl
        by_contra hlt
        rw [not_lt] at hlt
      · exact hx (hP.flat₁ h8 i _ hi x (Or.inl hlt))
      · exact hx (hP.flat₁ h8 i _ hi x (Or.inr hlt))
      · exact hx (hP.flat₂ h8 i _ hi x (Or.inl hlt))
      · exact hx (hP.flat₂ h8 i _ hi x (Or.inr hlt))
    have hmem : hatPin c t ∈ {z | vecSq (v z) ≤ Real.exp ((2 * B + 1) * u)} := by
      rw [Set.mem_ofPred_eq, transfer_vecSq]
      have h1 : Real.exp ((2 * B + 1) * u) = R' ^ 2 * Real.exp u := by
        rw [hR', ← Real.exp_natCast_mul, ← Real.exp_add]
        exact congrArg Real.exp (by push_cast; ring)
      have h2 : 16 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) s2 2
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg R')
      rw [h1]
      refine h3.trans ?_
      linarith
    rw [hF, Set.indicator_of_mem hmem, ← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
      ← hcur]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := transfer_cur_sub hP.size (v (hatPin c t)) y
    have h2 : 2 * Chart.vlen (v (hatPin c t) - y) * (Chart.vlen (v (hatPin c t)) + Chart.vlen y) ≤
        2 * (4 * e * R' ^ 2) * (4 * R' + 2 * R') := by
      have h3 : 0 ≤ Chart.vlen (v (hatPin c t)) := Real.sqrt_nonneg _
      have h4 : 0 ≤ Chart.vlen y := Real.sqrt_nonneg _
      gcongr
    have h3 : 2 * (4 * e * R' ^ 2) * (4 * R' + 2 * R') = 48 * (e * R' ^ 3) := by ring
    have h4 := abs_sub_abs_le_abs_sub (bondCur β₁ β₂ y) (bondCur β₁ β₂ (v (hatPin c t)))
    rw [abs_sub_comm] at h4
    linarith
  -- the second array
  obtain ⟨g, hg⟩ : ∃ g : Site N → ℝ, g = fun x => p.h ^ 2 * p.o x := ⟨_, rfl⟩
  have hgC : ∑ x, g x ^ 2 ≤ C ^ 2 := by
    obtain ⟨l, h1⟩ := hp.square.patch.read_o
    have hρ : 0 < p.ρ := hh.trans_le hp.square.patch.mesh_le
    have h2 : p.h * (C / p.ρ) ≤ C := by
      rw [mul_div_assoc', div_le_iff₀ hρ, mul_comm]
      exact mul_le_mul_of_nonneg_left hp.square.patch.mesh_le (by linarith)
    calc ∑ x, g x ^ 2 = p.h ^ 2 * Packet.latMass p.h p.o := by
          simp only [hg, mul_pow, ← Finset.mul_sum, Packet.latMass]
          ring
      _ ≤ p.h ^ 2 * (C / p.ρ) ^ 2 := mul_le_mul_of_nonneg_left h1.mass (sq_nonneg _)
      _ = (p.h * (C / p.ρ)) ^ 2 := by ring
      _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hcσ : |c₀| * a₂ 0 ≤ 1 / 2 := by
    have h1 : |c₀| * a₂ 0 ≤ u ^ 2 * u ^ (-W) :=
      mul_le_mul hp.const.2 (by linarith) h0.le (by positivity)
    linarith
  obtain ⟨G, hGd⟩ : ∃ G : (κ → ℝ) → ℝ≥0∞, G = fun z => ENNReal.ofReal
      (‖arrV (p.matOf ε Z₂) (p.colsOf Finset.univ) (pinC z) q g‖ ^ 2) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hGd]
    exact (ENNReal.continuous_ofReal.comp ((continuous_const.dotProduct
      (transfer_continuous e0 hA₂ (p.colsOf Finset.univ) q)).norm.pow 2)).measurable
  have hcen : cenPower ε p Z₂ q a b = ∫⁻ t, G t ∂boxLaw a b := by rw [cenPower, hGd, hg]
  have hsecond : ∀ᵐ t ∂μ, G (hatPin c t) ≤
      (3 * ENNReal.ofReal (‖srcCol E (v₂ t) a₂ x₀ 0‖ ^ 2) +
        ENNReal.ofReal (32 * C ^ 2 * Real.exp (-((D + 3) * u)))) +
          {t | ¬ HasCap E R (v₂ t) a₂}.indicator
            (fun _ => 2 * ENNReal.ofReal (a₂ 0)⁻¹) t := by
    filter_upwards [hae] with t ht
    rw [hGd]
    by_cases hcap : HasCap E R (v₂ t) a₂
    · refine le_trans ?_ le_self_add
      obtain ⟨-, k2, k3⟩ := (H a₂ R t x₀ (fun x => (ha x).2.1) hR1 (fun l => (ht l).trans hw5)
        hx₀).2 hcell h0 (by linarith) hcap
      rw [← hZ₂] at k2 k3
      rw [hq', ← hg, arrV, arrG] at k3
      have h1 := transfer_reading (hmono k2) R0.le e0.le r1 hq4 hgC
      rw [k3] at h1
      have h2 : ‖-((1 - Complex.I * (c₀ * a₂ 0 : ℝ)) * star (srcCol E (v₂ t) a₂ x₀ 0))‖ ^ 2 ≤
          3 / 2 * ‖srcCol E (v₂ t) a₂ x₀ 0‖ ^ 2 := by
        rw [norm_neg, norm_mul, norm_star, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h3 : (c₀ * a₂ 0) ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs, abs_mul, abs_of_pos h0]
          exact pow_le_pow_left₀ (by positivity) hcσ 2
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [arrV, hadd]
      have h4 := mul_le_mul_of_nonneg_left r3 (show 0 ≤ 32 * C ^ 2 by positivity)
      refine h1.trans ?_
      linarith
    · refine le_trans ?_ le_add_self
      rw [Set.indicator_of_mem (s := {t | ¬ HasCap E R (v₂ t) a₂}) hcap,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := central_passive p Finset.univ (fun x => (ha x).2.1) h0 hcσ ε0 hh
        (z := pinC (hatPin c t)) (fun l => by rw [pinC, Complex.ofReal_im]) hx0
      rw [← hZ₂, hq', ← hg] at h1
      rw [← div_eq_mul_inv, le_div_iff₀ h0]
      linarith
  -- the integrals
  obtain ⟨P, hPd⟩ : ∃ P, P = ∫⁻ t, ENNReal.ofReal (‖srcCol E (v₂ t) a₂ x₀ 0‖ ^ 2) ∂μ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = μ {t | ¬ HasCap E R (v₂ t) a₂} := ⟨_, rfl⟩
  have hI₂ : ∫⁻ t, G (hatPin c t) ∂μ ≤ 3 * P +
      ENNReal.ofReal (32 * C ^ 2 * Real.exp (-((D + 3) * u))) +
        2 * ENNReal.ofReal (a₂ 0)⁻¹ * m := by
    have h1 : Measurable fun t => ENNReal.ofReal (‖srcCol E (v₂ t) a₂ x₀ 0‖ ^ 2) :=
      ((transfer_col_measurable E M X₂ a₂ pos x₀ 0).norm.pow_const 2).ennreal_ofReal
    refine (lintegral_mono_ae hsecond).trans ?_
    rw [lintegral_add_left ((h1.const_mul _).add_const _), lintegral_add_right _ measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_const_mul _ h1, hPd, hm]
    exact add_le_add_right (lintegral_indicator_const_le _ _) _
  have hI₁ : ∫⁻ t, F t ∂boxLaw a b ≤ ENNReal.ofReal (Real.exp (η / 2 * u ^ (0.9 : ℝ))) *
      cenPower ε p Z₂ q a b + ENNReal.ofReal (Real.exp (-((D + 2) * u))) := by
    have h1 := Ht u N κ p ι mid β₁ β₂ Z₁ Z₂ _ a b q g2 hp.square
      (by rw [ph, hp.scale.2]; exact hP) two hbox hqs hq2
    simp only [← hε, ← hT, ← hv] at h1
    rw [hF]
    exact h1
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (η / 2 * u ^ (0.9 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Real.exp (-((D + 2) * u)) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; exact Real.exp_pos _
  have S0 : 0 < S := by rw [hS]; exact Real.exp_pos _
  have hK16 : 16 ≤ K := by
    have h1 := P₁ u g3
    rw [Real.rpow_one, ← hK] at h1
    linarith
  have hKu : K ≤ Real.exp u := by
    rw [hK]
    refine Real.exp_le_exp.2 ?_
    have h1 : η / 2 ≤ u ^ (0.1 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) g4 (show (0 : ℝ) ≤ 0.1 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (10 : ℝ) * 0.1 = 1 by norm_num,
        Real.rpow_one] at h2
    calc η / 2 * u ^ (0.9 : ℝ) ≤ u ^ (0.1 : ℝ) * u ^ (0.9 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = u := by
          rw [← Real.rpow_add u0]
          norm_num
  have hKS : K * Real.exp (-((D + 3) * u)) ≤ S := by
    refine (mul_le_mul_of_nonneg_right hKu (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [hS, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hSD : (128 * C ^ 2 + 50) * S ≤ Real.exp (-(D * u)) := by
    have h1 : 128 * C ^ 2 + 50 ≤ Real.exp (2 * u) := by
      linarith [Real.add_one_le_exp (2 * u)]
    refine (mul_le_mul_of_nonneg_right h1 S0.le).trans (le_of_eq ?_)
    rw [hS, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [← hPd, ← hm]
  calc _ ≤ ∫⁻ t, (F (hatPin c t) + ENNReal.ofReal (48 * S)) ∂μ := by
        rw [hS]
        exact lintegral_mono_ae hfirst
    _ = ∫⁻ t, F (hatPin c t) ∂μ + ENNReal.ofReal (48 * S) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * (ENNReal.ofReal K * (2 * (3 * P +
          ENNReal.ofReal (32 * C ^ 2 * Real.exp (-((D + 3) * u))) +
            2 * ENNReal.ofReal (a₂ 0)⁻¹ * m)) + ENNReal.ofReal S) +
              ENNReal.ofReal (48 * S) := by
        refine add_le_add_left ((Hb F hFm).1.trans (mul_le_mul_right ?_ _)) _
        refine hI₁.trans ?_
        rw [← hK, ← hS, hcen]
        exact add_le_add_left (mul_le_mul_right ((Hb G hGm).2.trans
          (mul_le_mul_right hI₂ _)) _) _
    _ = ENNReal.ofReal K * (12 * P + 8 * (ENNReal.ofReal (a₂ 0)⁻¹ * m)) +
          ENNReal.ofReal (128 * C ^ 2 * (K * Real.exp (-((D + 3) * u))) + 50 * S) := by
        have h1 : ENNReal.ofReal (128 * C ^ 2 * (K * Real.exp (-((D + 3) * u))) + 50 * S) =
            4 * (ENNReal.ofReal K * ENNReal.ofReal (32 * C ^ 2 * Real.exp (-((D + 3) * u)))) +
              2 * ENNReal.ofReal S + ENNReal.ofReal (48 * S) := by
          rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul K0.le,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact congrArg ENNReal.ofReal (by ring)
        rw [h1]
        ring
    _ ≤ ENNReal.ofReal K * (16 * P + 16 * (ENNReal.ofReal (a₂ 0)⁻¹ * m)) +
          ENNReal.ofReal (Real.exp (-(D * u))) := by
        refine add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_left (by norm_num) _)
          (mul_le_mul_left (by norm_num) _)) _) (ENNReal.ofReal_le_ofReal ?_)
        have h1 := mul_le_mul_of_nonneg_left hKS (show 0 ≤ 128 * C ^ 2 by positivity)
        linarith
    _ ≤ _ := by
        refine add_le_add_left ?_ _
        rw [← mul_add, ← mul_assoc]
        refine mul_le_mul_left ?_ _
        have h1 : Real.exp (η * u ^ (0.9 : ℝ)) = K * K := by
          rw [hK, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        rw [h1, ENNReal.ofReal_mul K0.le, ← ENNReal.ofReal_ofNat 16]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hK16) _

end AndersonEdge.Screen
