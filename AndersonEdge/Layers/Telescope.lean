module

public import AndersonEdge.Pins.Response

/-!
# The choice of a layer

The product of the determinant ratios of successive damped layers and the probability that every
layer fails, (50.1) [eq:P70], §50.1 [sub:propagation-1].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Layers

open Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- `det (I - i a Z_R)`: `Z_R` is the compression to the columns in `P \ R` with the damping `-i a`
at the columns in `R` and the real pins `t`. -/
def layerDet (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (a₁ : ℝ) (R P : Finset ι) (t : ι → ℝ) : ℂ :=
  (1 - ((a₁ : ℂ) * Complex.I) • blkOn (arrY A J (dampAt t a₁ R)) (P \ R) (P \ R)).det

/-- The success set `𝓑_R` of §50.1 [sub:propagation-1]: some point of the box with the same pins
outside `R` has `|det (I - i a Z_R)| ≤ B`. It depends on the pins outside `R` only. -/
def SuccessExt (A : Matrix V V ℂ) (J : Matrix V ι ℝ) (a₁ B : ℝ) (a b : ι → ℝ) (R P : Finset ι) :
    Set (ι → ℝ) :=
  {t | ∃ t' ∈ Set.Icc a b, (∀ j ∉ R, t' j = t j) ∧ ‖layerDet A J a₁ R P t'‖ ≤ B}

/-! ### Damped layers -/

omit [Fintype ι] in
/-- Without damped columns the coefficients are the real pins. -/
private theorem telescope_damp_empty (t : ι → ℝ) (a₁ : ℝ) : dampAt t a₁ ∅ = pinC t := by
  funext j
  simp [dampAt, pinC]

omit [Fintype ι] in
/-- A damped coefficient is passive. -/
private theorem telescope_damp_im (t : ι → ℝ) {a₁ : ℝ} (ha : 0 ≤ a₁) (S : Finset ι) (j : ι) :
    (dampAt t a₁ S j).im ≤ 0 := by
  unfold dampAt
  split_ifs <;> simp [ha]

/-- The determinant with damped columns is not zero. -/
private theorem telescope_det_ne {ε a₁ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (t : ι → ℝ) (S : Finset ι) :
    arrD A J (dampAt t a₁ S) ≠ 0 :=
  (arr_isUnit hε h J (telescope_damp_im t ha S)).1.ne_zero

/-- The determinant at real pins is not zero. -/
private theorem telescope_det_ne_real {ε : ℝ} (hε : 0 < ε) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (t : ι → ℝ) : arrD A J (pinC t) ≠ 0 := by
  rw [← telescope_damp_empty t 0]
  exact telescope_det_ne hε le_rfl h J t ∅

/-- The determinant does not decrease when more columns are damped. -/
private theorem telescope_det_mono {ε a₁ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (t : ι → ℝ) {R P : Finset ι} (hRP : R ⊆ P) :
    ‖arrD A J (dampAt t a₁ R)‖ ≤ ‖arrD A J (dampAt t a₁ P)‖ := by
  have h1 := arr_det_damp hε h J (telescope_damp_im t ha R)
    (c := fun j => if j ∈ P \ R then a₁ else 0) (fun j => by split_ifs <;> linarith)
  have h2 : (fun j => dampAt t a₁ R j - ((if j ∈ P \ R then a₁ else 0 : ℝ) : ℂ) * Complex.I) =
      dampAt t a₁ P := by
    funext j
    by_cases hR : j ∈ R
    · simp [dampAt, hR, hRP hR]
    · by_cases hP : j ∈ P <;> simp [dampAt, hR, hP]
  rwa [h2] at h1

/-- A change supported on a set of columns sees only the block of the compression on it. -/
private theorem telescope_det_block (Y : Matrix ι ι ℂ) (c : ℂ) (E : Finset ι) :
    (1 + diagonal (fun j => if j ∈ E then -c else 0) * Y).det = (1 - c • blkOn Y E E).det := by
  set M := 1 + diagonal (fun j => if j ∈ E then -c else 0) * Y with hM
  have h0 : ∀ i, i ∉ E → ∀ j, j ∈ E → M i j = 0 := by
    intro i hi j hj
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    simp [hM, Matrix.diagonal_mul, hi, hij]
  have h1 : M.toSquareBlockProp (fun i => i ∉ E) = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change M i j = (1 : Matrix {i // i ∉ E} {i // i ∉ E} ℂ) ⟨i, hi⟩ ⟨j, hj⟩
    rw [hM, Matrix.add_apply, Matrix.diagonal_mul, ite_eq_right hi, zero_mul, add_zero,
      Matrix.one_apply, Matrix.one_apply]
    exact if_congr Subtype.mk_eq_mk.symm rfl rfl
  have h2 : M.toSquareBlockProp (fun i => i ∈ E) = 1 - c • blkOn Y E E := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change M i j = (1 : Matrix E E ℂ) ⟨i, hi⟩ ⟨j, hj⟩ - c * Y i j
    rw [hM, Matrix.add_apply, Matrix.diagonal_mul, ite_eq_left hi, neg_mul, ← sub_eq_add_neg,
      Matrix.one_apply, Matrix.one_apply]
    exact congrArg (· - c * Y i j) (if_congr Subtype.mk_eq_mk.symm rfl rfl)
  rw [M.twoBlockTriangular_det (fun i => i ∈ E) h0, h1, h2, Matrix.det_one, mul_one]
  convert rfl

/-- One layer multiplies the determinant by the determinant of the layer. -/
private theorem telescope_layer {ε a₁ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (t : ι → ℝ) {R P : Finset ι} (hRP : R ⊆ P) :
    arrD A J (dampAt t a₁ P) = arrD A J (dampAt t a₁ R) * layerDet A J a₁ R P t := by
  have h1 := (arr_update hε h J (telescope_damp_im t ha R) (telescope_damp_im t ha P) 0).2.2
  have h2 : dampAt t a₁ P - dampAt t a₁ R =
      fun j => if j ∈ P \ R then -((a₁ : ℂ) * Complex.I) else 0 := by
    funext j
    by_cases hR : j ∈ R
    · simp [dampAt, hR, hRP hR]
    · by_cases hP : j ∈ P <;> simp [dampAt, hR, hP]
  rw [h1, h2, telescope_det_block, layerDet]

/-- At one configuration the determinant ratios of the layers telescope, and each is at least one.
-/
theorem layer_telescope {ε a₁ : ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) {lay : ℕ → Finset ι} (hl : Monotone lay) (m : ℕ)
    (t : ι → ℝ) :
    (∀ p, 1 ≤ ‖layerDet A J a₁ (lay p) (lay (p + 1)) t‖) ∧
      ∏ p ∈ Finset.range m, ‖layerDet A J a₁ (lay p) (lay (p + 1)) t‖ ≤
        ‖arrD A J (dampAt t a₁ Finset.univ)‖ / ‖arrD A J (pinC t)‖ := by
  have hpos : ∀ S : Finset ι, 0 < ‖arrD A J (dampAt t a₁ S)‖ := fun S =>
    norm_pos_iff.2 (telescope_det_ne hε ha h J t S)
  have hr : ∀ p, ‖layerDet A J a₁ (lay p) (lay (p + 1)) t‖ =
      ‖arrD A J (dampAt t a₁ (lay (p + 1)))‖ / ‖arrD A J (dampAt t a₁ (lay p))‖ := fun p => by
    rw [telescope_layer hε ha h J t (hl (Nat.le_succ p)), norm_mul,
      mul_div_cancel_left₀ _ (hpos _).ne']
  refine ⟨fun p => ?_, ?_⟩
  · rw [hr, one_le_div (hpos _)]
    exact telescope_det_mono hε ha h J t (hl (Nat.le_succ p))
  · have hprod : ∀ n, ∏ p ∈ Finset.range n, ‖layerDet A J a₁ (lay p) (lay (p + 1)) t‖ =
        ‖arrD A J (dampAt t a₁ (lay n))‖ / ‖arrD A J (dampAt t a₁ (lay 0))‖ := by
      intro n
      induction n with
      | zero => rw [Finset.prod_range_zero, div_self (hpos _).ne']
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, hr, mul_comm, div_mul_div_cancel₀ (hpos _).ne']
    have h0 : ‖arrD A J (pinC t)‖ ≤ ‖arrD A J (dampAt t a₁ (lay 0))‖ := by
      rw [← telescope_damp_empty t a₁]
      exact telescope_det_mono hε ha h J t (Finset.empty_subset _)
    rw [hprod]
    exact div_le_div₀ (norm_nonneg _) (telescope_det_mono hε ha h J t (Finset.subset_univ _))
      (norm_pos_iff.2 (telescope_det_ne_real hε h J t)) h0

/-! ### The half moment over one pin -/

/-- The integral of `|u|^{-1/2}` over a centred interval. -/
private theorem telescope_centre {r : ℝ} (hr : 0 < r) :
    ∫⁻ u in Set.Icc (-r) r, (ENNReal.ofReal |u|)⁻¹ ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (4 * Real.sqrt r) := by
  set g : ℝ → ℝ := fun u => |u| ^ (-(1 / 2) : ℝ) with hg
  have heq : Set.EqOn (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) g (Set.uIcc 0 r) := fun u hu => by
    rw [Set.uIcc_of_le hr.le] at hu
    simp [hg, abs_of_nonneg hu.1]
  have hR : IntervalIntegrable g volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).congr
      (heq.mono Set.uIoc_subset_uIcc)
  have hneg : (fun u => g (-u)) = g := by
    funext u
    simp [hg]
  have hL : IntervalIntegrable g volume (-r) 0 := by
    have h1 := ((IntervalIntegrable.iff_comp_neg (by simp)).1 hR).symm
    rwa [hneg, neg_zero] at h1
  have hvR : ∫ u in (0 : ℝ)..r, g u = 2 * Real.sqrt r := by
    rw [← intervalIntegral.integral_congr heq, integral_rpow (Or.inl (by norm_num)),
      show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      ← Real.sqrt_eq_rpow]
    ring
  have hvL : ∫ u in (-r)..0, g u = 2 * Real.sqrt r := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := r) g
    rw [hneg, neg_zero] at h1
    rw [← h1, hvR]
  have hint : IntegrableOn g (Set.Icc (-r) r) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 (hL.trans hR)
  have hval : ∫ u in Set.Icc (-r) r, g u = 4 * Real.sqrt r := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals hL hR, hvL, hvR]
    ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun u => Real.rpow_nonneg (abs_nonneg u) _)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [volume.ae_ne 0] with u hu
  have h0 : 0 < |u| := abs_pos.2 hu
  rw [← ENNReal.ofReal_inv_of_pos h0,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 h0.le) (by norm_num), Real.inv_rpow h0.le,
    ← Real.rpow_neg h0.le]

/-- Among the intervals of one length the centred one gives the largest integral of
`|u|^{-1/2}`. -/
private theorem telescope_bath {c d r : ℝ} (h : d - c = 2 * r) :
    ∫⁻ u in Set.Icc c d, (ENNReal.ofReal |u|)⁻¹ ^ (1 / 2 : ℝ) ≤
      ∫⁻ u in Set.Icc (-r) r, (ENNReal.ofReal |u|)⁻¹ ^ (1 / 2 : ℝ) := by
  set f : ℝ → ℝ≥0∞ := fun u => (ENNReal.ofReal |u|)⁻¹ ^ (1 / 2 : ℝ) with hf
  set E := Set.Icc c d with hE
  set B := Set.Icc (-r) r with hB
  set K : ℝ≥0∞ := (ENNReal.ofReal r)⁻¹ ^ (1 / 2 : ℝ) with hK
  have hEm : MeasurableSet E := measurableSet_Icc
  have hBm : MeasurableSet B := measurableSet_Icc
  have hfm : Measurable f := by
    exact ((measurable_norm.ennreal_ofReal).inv).pow_const _
  have hout : ∀ u ∈ E \ B, f u ≤ K := fun u hu => by
    have h1 : r ≤ |u| := by
      by_contra h2
      exact hu.2 (abs_le.1 (not_le.1 h2).le)
    exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal h1)) (by norm_num)
  have hin : ∀ u ∈ B \ E, K ≤ f u := fun u hu => by
    have h1 : |u| ≤ r := abs_le.2 hu.1
    exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal h1)) (by norm_num)
  have hvol : volume E = volume B := by
    rw [hE, hB, Real.volume_Icc, Real.volume_Icc, h]
    ring_nf
  have hdiff : volume (E \ B) = volume (B \ E) := by
    have h1 := measure_inter_add_sdiff (μ := volume) E hBm
    have h2 := measure_inter_add_sdiff (μ := volume) B hEm
    rw [Set.inter_comm, hvol, ← h2] at h1
    refine (ENNReal.add_right_inj ?_).1 h1
    exact ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
  have key : ∫⁻ u in E \ B, f u ≤ ∫⁻ u in B \ E, f u := by
    calc ∫⁻ u in E \ B, f u ≤ ∫⁻ _ in E \ B, K := setLIntegral_mono measurable_const hout
      _ = ∫⁻ _ in B \ E, K := by rw [setLIntegral_const, setLIntegral_const, hdiff]
      _ ≤ ∫⁻ u in B \ E, f u := setLIntegral_mono hfm hin
  rw [← lintegral_inter_add_sdiff f E hBm, ← lintegral_inter_add_sdiff f B hEm,
    Set.inter_comm B E]
  gcongr

/-- The half moment of the inverse distance to a point, for a uniform pin on an interval of length
at least `w`. -/
private theorem telescope_pin_half {w a b : ℝ} (hw : 0 < w) (hab : w ≤ b - a) (z : ℂ) :
    ∫⁻ s, (‖(s : ℂ) - z‖ₑ)⁻¹ ^ (1 / 2 : ℝ) ∂pinLaw a b ≤
      ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt w) := by
  set f : ℝ → ℝ≥0∞ := fun u => (ENNReal.ofReal |u|)⁻¹ ^ (1 / 2 : ℝ) with hf
  have hfm : Measurable f := by
    exact ((measurable_norm.ennreal_ofReal).inv).pow_const _
  set L := b - a with hL
  have hL0 : 0 < L := hw.trans_le hab
  have hshift : ∫⁻ s in Set.Icc a b, f (s - z.re) = ∫⁻ u in Set.Icc (a - z.re) (b - z.re), f u := by
    have h1 := (measurePreserving_sub_right volume z.re).setLIntegral_comp_preimage
      (s := Set.Icc (a - z.re) (b - z.re)) measurableSet_Icc hfm
    rwa [Set.preimage_sub_const_Icc, sub_add_cancel, sub_add_cancel] at h1
  have hbound : ∫⁻ s in Set.Icc a b, (‖(s : ℂ) - z‖ₑ)⁻¹ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (4 * Real.sqrt (L / 2)) := by
    calc ∫⁻ s in Set.Icc a b, (‖(s : ℂ) - z‖ₑ)⁻¹ ^ (1 / 2 : ℝ)
        ≤ ∫⁻ s in Set.Icc a b, f (s - z.re) := by
          refine lintegral_mono fun s => ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 ?_)
            (by norm_num)
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa using Complex.abs_re_le_norm ((s : ℂ) - z)
      _ = ∫⁻ u in Set.Icc (a - z.re) (b - z.re), f u := hshift
      _ ≤ ∫⁻ u in Set.Icc (-(L / 2)) (L / 2), f u :=
          telescope_bath (by rw [hL]; ring)
      _ = _ := telescope_centre (by positivity)
  have hreal : L⁻¹ * (4 * Real.sqrt (L / 2)) ≤ 2 * Real.sqrt 2 / Real.sqrt w := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
    have h3 : L⁻¹ * (4 * Real.sqrt (L / 2)) = 2 * Real.sqrt 2 / Real.sqrt L := by
      rw [Real.sqrt_div hL0.le]
      field_simp
      rw [sq, sq, h2, hLL]
      ring
    rw [h3]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hw) (Real.sqrt_le_sqrt hab)
  rw [pinLaw, lintegral_smul_measure, smul_eq_mul, ← hL]
  refine (mul_le_mul_right hbound _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hL0, ← ENNReal.ofReal_mul (inv_nonneg.2 hL0.le)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The half moment over one pin of a constant over an affine function. -/
private theorem telescope_fiber {w a b : ℝ} (hw : 0 < w) (hab : w ≤ b - a) (F₀ β c : ℂ) :
    ∫⁻ s, (‖c‖ₑ / ‖F₀ + (s : ℂ) * β‖ₑ) ^ (1 / 2 : ℝ) ∂pinLaw a b ≤
      ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt w) * (‖c‖ₑ / ‖β‖ₑ) ^ (1 / 2 : ℝ) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  by_cases hc : c = 0
  · simp [hc]
  have hc' : ‖c‖ₑ ≠ 0 := by simpa using hc
  by_cases hβ : β = 0
  · have hK : ENNReal.ofReal (2 * Real.sqrt 2 / Real.sqrt w) ≠ 0 := by
      have : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [hβ, eNorm_zero, ENNReal.div_zero hc', ENNReal.top_rpow_of_pos hhalf, ENNReal.mul_top hK]
    exact le_top
  have hβ' : ‖β‖ₑ ≠ 0 := by simpa using hβ
  have hsplit : ∀ s : ℝ, (‖c‖ₑ / ‖F₀ + (s : ℂ) * β‖ₑ) ^ (1 / 2 : ℝ) =
      (‖c‖ₑ / ‖β‖ₑ) ^ (1 / 2 : ℝ) * (‖(s : ℂ) - (-F₀ / β)‖ₑ)⁻¹ ^ (1 / 2 : ℝ) := fun s => by
    have h1 : F₀ + (s : ℂ) * β = β * ((s : ℂ) - (-F₀ / β)) := by
      field_simp
      ring
    have h2 : ∀ x : ℝ≥0∞, ‖c‖ₑ / (‖β‖ₑ * x) = ‖c‖ₑ / ‖β‖ₑ * x⁻¹ := fun x => by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hβ') (Or.inl eNorm_ne_top), ← mul_assoc,
        ← div_eq_mul_inv ‖c‖ₑ]
    rw [h1, eNorm_mul, h2, ENNReal.mul_rpow_of_nonneg _ _ hhalf.le]
  have htop : (‖c‖ₑ / ‖β‖ₑ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hhalf.le (ENNReal.div_ne_top eNorm_ne_top hβ')
  rw [lintegral_congr hsplit, lintegral_const_mul' _ _ htop, mul_comm (ENNReal.ofReal _)]
  exact mul_le_mul_right (telescope_pin_half hw hab _) _

/-! ### The half moment of the ratio -/

/-- A uniform pin on an interval of positive length has a probability law. -/
private theorem telescope_prob {a b : ℝ} (hab : a < b) : IsProbabilityMeasure (pinLaw a b) := by
  constructor
  rw [pinLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' ENNReal.ofReal_ne_top

omit [Fintype ι] [DecidableEq ι] in
/-- The intervals of a box of pins have length at least `w`. -/
private theorem telescope_width {w : ℝ} {a b : ι → ℝ} (hB : PinBox w a b) (j : ι) :
    w ≤ b j - a j := by
  linarith [(hB.left j).2, (hB.right j).1]

omit [Fintype ι] in
/-- The damped coefficients depend continuously on the pins. -/
private theorem telescope_damp_cont (a₁ : ℝ) (S : Finset ι) :
    Continuous fun t : ι → ℝ => dampAt t a₁ S :=
  continuous_pi fun j =>
    (Complex.continuous_ofReal.comp (continuous_apply j)).sub continuous_const

omit [Fintype ι] [DecidableEq ι] in
/-- The real pins depend continuously on the pins. -/
private theorem telescope_pin_cont : Continuous (pinC : (ι → ℝ) → ι → ℂ) :=
  continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)

/-- The determinant of the pencil is continuous in the coefficients. -/
private theorem telescope_det_cont (A : Matrix V V ℂ) (J : Matrix V ι ℝ) :
    Continuous (arrD A J) :=
  Continuous.matrix_det (continuous_const.add
    ((continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const))

/-- The half moment of a multiaffine function with damped columns against its real values: each
damped column costs one factor. -/
private theorem telescope_moment {w a₁ : ℝ} {a b : ι → ℝ} (ha : 0 ≤ a₁) (hB : PinBox w a b)
    (S : Finset ι) (F : (ι → ℂ) → ℂ) (hF : Continuous F) (hM : MultiAffine F) :
    ∫⁻ t, (‖F (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ∂boxLaw a b ≤
      ENNReal.ofReal (1 + Real.sqrt a₁ * (2 * Real.sqrt 2 / Real.sqrt w)) ^ S.card := by
  have hw := hB.pos
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j =>
    telescope_prob (by linarith [telescope_width hB j])
  have : IsProbabilityMeasure (boxLaw a b) := by
    unfold boxLaw
    infer_instance
  set K : ℝ := 2 * Real.sqrt 2 / Real.sqrt w with hK
  set C := ENNReal.ofReal (1 + Real.sqrt a₁ * K) with hC
  have hK0 : 0 ≤ K := by positivity
  have hCadd : C = 1 + ENNReal.ofReal a₁ ^ (1 / 2 : ℝ) * ENNReal.ofReal K := by
    rw [hC, ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.sqrt_nonneg _) hK0),
      ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ← Real.sqrt_eq_rpow]
  induction S using Finset.induction_on generalizing F with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    refine (lintegral_mono fun t => ?_).trans_eq (lintegral_one.trans measure_univ)
    rw [telescope_damp_empty]
    exact ENNReal.rpow_le_one ENNReal.div_self_le_one (by norm_num)
  | insert j S hj ih =>
    set β : (ι → ℂ) → ℂ := fun z => F (Function.update z j 1) - F (Function.update z j 0) with hβ
    have hup : ∀ s : ℂ, Continuous fun z : ι → ℂ => Function.update z j s := fun s =>
      continuous_id.update j continuous_const
    have hβc : Continuous β := (hF.comp (hup 1)).sub (hF.comp (hup 0))
    have hind : ∀ z s, β (Function.update z j s) = β z := fun z s => by
      simp only [hβ, Function.update_idem]
    have hβM : MultiAffine β := fun z i s => by
      rcases eq_or_ne i j with rfl | hij
      · rw [hind, hind, hind]
        ring
      · simp only [hβ, Function.update_comm hij]
        rw [hM (Function.update z j 1) i s, hM (Function.update z j 0) i s]
        ring
    have haff : ∀ z s, F (Function.update z j s) = F (Function.update z j 0) + s * β z :=
      fun z s => by
        rw [hM z j s]
        simp only [hβ]
        ring
    have hsplit : ∀ t : ι → ℝ, F (dampAt t a₁ (insert j S)) =
        F (dampAt t a₁ S) - (a₁ : ℂ) * Complex.I * β (dampAt t a₁ S) := fun t => by
      set u := dampAt t a₁ S with hu
      have huj : u j = t j := by simp [hu, dampAt, hj]
      have hins : dampAt t a₁ (insert j S) =
          Function.update u j ((t j : ℂ) - (a₁ : ℂ) * Complex.I) := by
        funext k
        rcases eq_or_ne k j with rfl | hk
        · simp [dampAt]
        · simp [hu, dampAt, hk]
      have h0 : F u = F (Function.update u j 0) + (t j : ℂ) * β u := by
        rw [← haff, ← huj, Function.update_eq_self]
      rw [hins, haff, h0]
      ring
    have hpt : ∀ t : ι → ℝ,
        (‖F (dampAt t a₁ (insert j S))‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ≤
          (‖F (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal a₁ ^ (1 / 2 : ℝ) *
              (‖β (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) := fun t => by
      have h1 : ‖F (dampAt t a₁ (insert j S))‖ₑ ≤
          ‖F (dampAt t a₁ S)‖ₑ + ENNReal.ofReal a₁ * ‖β (dampAt t a₁ S)‖ₑ := by
        rw [hsplit]
        refine eNorm_sub_le.trans_eq ?_
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (a₁ : ℂ), ← ofReal_norm Complex.I,
          Complex.norm_real, Complex.norm_I, ENNReal.ofReal_one, mul_one,
          Real.norm_of_nonneg ha]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← mul_div_assoc]
      refine (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right h1 _) (by norm_num)).trans ?_
      rw [ENNReal.add_div]
      exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    have hmeas : ∀ G H : (ι → ℂ) → ℂ, Continuous G → Continuous H →
        Measurable fun t : ι → ℝ => (‖G (dampAt t a₁ S)‖ₑ / ‖H (pinC t)‖ₑ) ^ (1 / 2 : ℝ) :=
      fun G H hG hH =>
        ((hG.comp (telescope_damp_cont a₁ S)).eNorm.measurable.div
          (hH.comp telescope_pin_cont).eNorm.measurable).pow_const _
    have hstep : ∫⁻ t, (‖β (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ∂boxLaw a b ≤
        ∫⁻ t, ENNReal.ofReal K *
          (‖β (dampAt t a₁ S)‖ₑ / ‖β (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ∂boxLaw a b := by
      refine lintegral_le_of_lmarginal_le {j} (hmeas β F hβc hF)
        ((hmeas β β hβc hβc).const_mul _) ?_
      rw [lmarginal_singleton, lmarginal_singleton]
      intro x
      have hdamp : ∀ s : ℝ, dampAt (Function.update x j s) a₁ S =
          Function.update (dampAt x a₁ S) j (s : ℂ) := fun s => by
        funext k
        rcases eq_or_ne k j with rfl | hk
        · simp [dampAt, hj]
        · simp [dampAt, hk]
      have hpin : ∀ s : ℝ, pinC (Function.update x j s) = Function.update (pinC x) j (s : ℂ) :=
        fun s => by
          funext k
          rcases eq_or_ne k j with rfl | hk
          · simp [pinC]
          · simp [pinC, hk]
      simp only [hdamp, hpin, hind, lintegral_const, measure_univ, mul_one]
      refine le_of_eq_of_le (lintegral_congr fun s => ?_) (telescope_fiber hw
        (telescope_width hB j) (F (Function.update (pinC x) j 0)) (β (pinC x))
        (β (dampAt x a₁ S)))
      rw [haff (pinC x) (s : ℂ)]
    have htop : ENNReal.ofReal a₁ ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    calc ∫⁻ t, (‖F (dampAt t a₁ (insert j S))‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ∂boxLaw a b
        ≤ ∫⁻ t, ((‖F (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal a₁ ^ (1 / 2 : ℝ) *
              (‖β (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ)) ∂boxLaw a b :=
          lintegral_mono hpt
      _ = (∫⁻ t, (‖F (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ∂boxLaw a b) +
            ENNReal.ofReal a₁ ^ (1 / 2 : ℝ) *
              ∫⁻ t, (‖β (dampAt t a₁ S)‖ₑ / ‖F (pinC t)‖ₑ) ^ (1 / 2 : ℝ) ∂boxLaw a b := by
          rw [lintegral_add_left (hmeas F F hF hF), lintegral_const_mul' _ _ htop]
      _ ≤ C ^ S.card + ENNReal.ofReal a₁ ^ (1 / 2 : ℝ) * (ENNReal.ofReal K * C ^ S.card) := by
          refine add_le_add (ih F hF hM) (mul_le_mul_right (hstep.trans ?_) _)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (ih β hβc hβM) _
      _ = C ^ (insert j S).card := by
          rw [Finset.card_insert_of_notMem hj, pow_succ', hCadd]
          ring

/-- The half moment of the ratio of the fully damped to the undamped determinant. -/
theorem ratio_half_moment {ε w a₁ : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁)
    {A : Matrix V V ℂ} (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b) :
    ∫⁻ t, ENNReal.ofReal
        ((‖arrD A J (dampAt t a₁ Finset.univ)‖ / ‖arrD A J (pinC t)‖) ^ (1 / 2 : ℝ)) ∂boxLaw a b ≤
      ENNReal.ofReal ((1 + 3 * Real.sqrt (a₁ / w)) ^ Fintype.card ι) := by
  have hw := hB.pos
  have hi : ∀ t : ι → ℝ, ENNReal.ofReal
      ((‖arrD A J (dampAt t a₁ Finset.univ)‖ / ‖arrD A J (pinC t)‖) ^ (1 / 2 : ℝ)) =
        (‖arrD A J (dampAt t a₁ Finset.univ)‖ₑ / ‖arrD A J (pinC t)‖ₑ) ^ (1 / 2 : ℝ) := fun t => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_div_of_pos (norm_pos_iff.2 (telescope_det_ne_real hε h J t)), ofReal_norm,
      ofReal_norm]
  rw [lintegral_congr hi]
  refine (telescope_moment ha hB Finset.univ _ (telescope_det_cont A J)
    (arr_multiAffine A J 0 0).1).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), Finset.card_univ]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
  have h2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h3 : Real.sqrt a₁ * (2 * Real.sqrt 2 / Real.sqrt w) =
      2 * Real.sqrt 2 * (Real.sqrt a₁ / Real.sqrt w) := by ring
  rw [Real.sqrt_div ha, h3]
  gcongr
  linarith

/-- (50.1) [eq:P70] with explicit constants: the probability that `m` successive layers fail. -/
theorem layer_failure {ε w a₁ B : ℝ} {a b : ι → ℝ} (hε : 0 < ε) (ha : 0 ≤ a₁) {A : Matrix V V ℂ}
    (h : HasHeight ε A) (J : Matrix V ι ℝ) (hB : PinBox w a b)
    (hn : (1 + 3 * Real.sqrt (a₁ / w)) ^ Fintype.card ι ≤ 2) (hB1 : 1 ≤ B) {lay : ℕ → Finset ι}
    (hl : Monotone lay) (m : ℕ) :
    boxLaw a b {t | ∀ p < m, t ∉ SuccessExt A J a₁ B a b (lay p) (lay (p + 1))} ≤
      ENNReal.ofReal (2 * B ^ (-(m / 2) : ℝ)) := by
  have hw := hB.pos
  have hB0 : 0 < B := one_pos.trans_le hB1
  have : ∀ j, IsProbabilityMeasure (pinLaw (a j) (b j)) := fun j =>
    telescope_prob (by linarith [telescope_width hB j])
  set f : (ι → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal
    ((‖arrD A J (dampAt t a₁ Finset.univ)‖ / ‖arrD A J (pinC t)‖) ^ (1 / 2 : ℝ)) with hf
  have hfm : Measurable f := by
    have h1 := ((telescope_det_cont A J).comp
      (telescope_damp_cont a₁ Finset.univ)).norm.measurable
    have h2 := ((telescope_det_cont A J).comp telescope_pin_cont).norm.measurable
    exact ((h1.div h2).pow_const _).ennreal_ofReal
  have hae : ∀ᵐ t ∂boxLaw a b, t ∈ Set.Icc a b := by
    have h1 : ∀ j, ∀ᵐ t ∂boxLaw a b, t j ∈ Set.Icc (a j) (b j) := fun j =>
      (measurePreserving_eval (fun j => pinLaw (a j) (b j)) j).quasiMeasurePreserving.ae
        (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _)
    filter_upwards [ae_all_iff.2 h1] with t ht
    exact ⟨fun j => (ht j).1, fun j => (ht j).2⟩
  have hsub : boxLaw a b {t | ∀ p < m, t ∉ SuccessExt A J a₁ B a b (lay p) (lay (p + 1))} ≤
      boxLaw a b {t | ENNReal.ofReal (B ^ ((m : ℝ) / 2)) ≤ f t} := by
    refine measure_mono_ae (hae.mono fun t ht hfail => ?_)
    have hgt : ∀ p ∈ Finset.range m, B ≤ ‖layerDet A J a₁ (lay p) (lay (p + 1)) t‖ :=
      fun p hp => le_of_lt (lt_of_not_ge fun hle =>
        hfail p (Finset.mem_range.1 hp) ⟨t, ht, fun _ _ => rfl, hle⟩)
    have hpow : B ^ m ≤ ‖arrD A J (dampAt t a₁ Finset.univ)‖ / ‖arrD A J (pinC t)‖ := by
      calc B ^ m = ∏ _p ∈ Finset.range m, B := by simp
        _ ≤ ∏ p ∈ Finset.range m, ‖layerDet A J a₁ (lay p) (lay (p + 1)) t‖ :=
            Finset.prod_le_prod₀ (fun _ _ => hB0.le) hgt
        _ ≤ _ := (layer_telescope hε ha h J hl m t).2
    refine ENNReal.ofReal_le_ofReal ?_
    calc B ^ ((m : ℝ) / 2) = (B ^ m) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, mul_one_div]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hB0.le _) hpow (by norm_num)
  have hmk := mul_meas_ge_le_lintegral₀ (μ := boxLaw a b) hfm.aemeasurable
    (ENNReal.ofReal (B ^ ((m : ℝ) / 2)))
  have h2 : ∫⁻ t, f t ∂boxLaw a b ≤ ENNReal.ofReal 2 :=
    (ratio_half_moment hε ha h J hB).trans (ENNReal.ofReal_le_ofReal hn)
  have hBm : 0 < B ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos hB0 _
  have h3 : ENNReal.ofReal (2 * B ^ (-(m / 2) : ℝ)) =
      ENNReal.ofReal 2 / ENNReal.ofReal (B ^ ((m : ℝ) / 2)) := by
    rw [← ENNReal.ofReal_div_of_pos hBm, Real.rpow_neg hB0.le, ← div_eq_mul_inv]
  refine hsub.trans ?_
  rw [h3, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hBm).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmk.trans h2

end AndersonEdge.Layers
