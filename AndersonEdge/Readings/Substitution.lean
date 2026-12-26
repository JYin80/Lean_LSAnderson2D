module

public import AndersonEdge.Pins.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# The exact substitution of readings for sites

The identity (49.3) [eq:P67], its determinants, the solution after the substitution, and the images
of the real intervals, §49.2 [sub:readings-2].
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge.Readings

open Pins

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The algebraic relations between point columns `B`, reading columns `J` and cutoff columns `F` of
a symmetric matrix `A`: `A F = B - J`, `Fᵀ B = diag(f)` and `Jᵀ F + Fᵀ B = diag(c)`. -/
structure IsSubst (A : Matrix V V ℂ) (B J F : Matrix V ι ℂ) (f c : ι → ℂ) : Prop where
  /-- The matrix is symmetric. -/
  symm : Aᵀ = A
  /-- The equation of the cutoff columns. -/
  eqn : A * F = B - J
  /-- The values of the cutoff columns at the points; the supports are disjoint. -/
  value : Fᵀ * B = diagonal f
  /-- The constants of the readings. -/
  const : Jᵀ * F + Fᵀ * B = diagonal c

/-- The coefficient `ẑ = z / (1 + c z)` after the substitution. -/
def hatZ (c z : ι → ℂ) : ι → ℂ := fun j => z j / (1 + c j * z j)

omit [DecidableEq V] [Fintype ι] in
/-- The transposed equation of the cutoff columns, `Fᵀ A = Bᵀ - Jᵀ`, used in (49.3) [eq:P67]. -/
private lemma substitution_left {A : Matrix V V ℂ} {B J F : Matrix V ι ℂ} {f c : ι → ℂ}
    (h : IsSubst A B J F f c) : Fᵀ * A = Bᵀ - Jᵀ := by
  rw [← transpose_sub, ← h.eqn, transpose_mul, h.symm]

omit [DecidableEq V] [Fintype ι] in
/-- The pairing of the reading and cutoff columns, `Jᵀ F = diag(c - f)`, used in (49.3)
[eq:P67]. -/
private lemma substitution_pairing {A : Matrix V V ℂ} {B J F : Matrix V ι ℂ} {f c : ι → ℂ}
    (h : IsSubst A B J F f c) : Jᵀ * F = diagonal c - diagonal f := by
  rw [← h.const, ← h.value, add_sub_cancel_right]

/-- (49.3) [eq:P67]. -/
theorem substitution_identity {A : Matrix V V ℂ} {B J F : Matrix V ι ℂ} {f c : ι → ℂ}
    (h : IsSubst A B J F f c) {z : ι → ℂ} (hz : ∀ j, 1 + c j * z j ≠ 0) :
    (A + J * diagonal (hatZ c z) * Jᵀ) * (1 + F * diagonal z * Bᵀ) =
      (1 - J * diagonal (hatZ c z) * Fᵀ) * (A + B * diagonal z * Bᵀ) := by
  have hkey : diagonal z =
      diagonal (hatZ c z) + diagonal (hatZ c z) * (diagonal c * diagonal z) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
    refine congrArg diagonal (funext fun j => ?_)
    simp only [hatZ]
    rw [← mul_one_add, div_mul_cancel₀ _ (hz j)]
  have hZ : J * (diagonal z * Bᵀ) = J * (diagonal (hatZ c z) * Bᵀ) +
      J * (diagonal (hatZ c z) * (diagonal c * (diagonal z * Bᵀ))) := by
    conv_lhs => rw [hkey]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hAF : A * (F * (diagonal z * Bᵀ)) = B * (diagonal z * Bᵀ) - J * (diagonal z * Bᵀ) := by
    rw [← Matrix.mul_assoc, h.eqn, Matrix.sub_mul]
  have hJF : Jᵀ * (F * (diagonal z * Bᵀ)) =
      diagonal c * (diagonal z * Bᵀ) - diagonal f * (diagonal z * Bᵀ) := by
    rw [← Matrix.mul_assoc, substitution_pairing h, Matrix.sub_mul]
  have hFB : Fᵀ * (B * (diagonal z * Bᵀ)) = diagonal f * (diagonal z * Bᵀ) := by
    rw [← Matrix.mul_assoc, h.value]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]
  rw [hAF, hJF, substitution_left h, hFB]
  simp only [Matrix.mul_sub]
  rw [hZ]
  abel

/-- The determinants of the two outer factors of (49.3) [eq:P67]. -/
theorem substitution_det {A : Matrix V V ℂ} {B J F : Matrix V ι ℂ} {f c : ι → ℂ}
    (h : IsSubst A B J F f c) {z : ι → ℂ} (hz : ∀ j, 1 + c j * z j ≠ 0) :
    (1 + F * diagonal z * Bᵀ).det = ∏ j, (1 + z j * f j) ∧
      (1 - J * diagonal (hatZ c z) * Fᵀ).det = ∏ j, (1 + z j * f j) / (1 + c j * z j) := by
  have hBF : Bᵀ * F = diagonal f := by
    simpa [transpose_mul] using congrArg transpose h.value
  have hFJ : Fᵀ * J = diagonal c - diagonal f := by
    simpa [transpose_mul, transpose_sub] using congrArg transpose (substitution_pairing h)
  constructor
  · rw [Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc, hBF, diagonal_mul_diagonal,
      ← diagonal_one, diagonal_add, det_diagonal]
  · have hstep : Fᵀ * (J * diagonal (hatZ c z)) =
        diagonal (fun j => (c j - f j) * hatZ c z j) := by
      rw [← Matrix.mul_assoc, hFJ, diagonal_sub, diagonal_mul_diagonal]
    rw [det_one_sub_mul_comm, hstep, ← diagonal_one, diagonal_sub, det_diagonal]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := hz j
    simp only [hatZ]
    field_simp
    ring

/-- The new field `v' = (I + F Z Bᵀ) v` for a source `q` off the supports: it solves the equation
with the reading columns, and its readings are `(1 + c z)` times the values of `v`. -/
theorem substitution_solution {A : Matrix V V ℂ} {B J F : Matrix V ι ℂ} {f c : ι → ℂ}
    (h : IsSubst A B J F f c) {z : ι → ℂ} (hz : ∀ j, 1 + c j * z j ≠ 0) {v q : V → ℂ}
    (hv : (A + B * diagonal z * Bᵀ) *ᵥ v = q) (hq : Fᵀ *ᵥ q = 0) :
    let v' := v + F *ᵥ (diagonal z *ᵥ (Bᵀ *ᵥ v))
    (A + J * diagonal (hatZ c z) * Jᵀ) *ᵥ v' = q ∧
      (∀ j, (Jᵀ *ᵥ v') j = (1 + c j * z j) * (Bᵀ *ᵥ v) j) ∧
      ∀ x, (∀ j, F x j = 0) → v' x = v x := by
  intro v'
  have hv' : v' = (1 + F * diagonal z * Bᵀ) *ᵥ v := by
    simp only [v', add_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨?_, fun j => ?_, fun x hx => ?_⟩
  · rw [hv', mulVec_mulVec, substitution_identity h hz, ← mulVec_mulVec, hv, sub_mulVec,
      one_mulVec, ← mulVec_mulVec, hq, mulVec_zero, sub_zero]
  · have hid : Jᵀ * (1 + F * diagonal z * Bᵀ) =
        diagonal (fun j => 1 + c j * z j) * Bᵀ - Fᵀ * (A + B * diagonal z * Bᵀ) := by
      have hd : diagonal (fun j => 1 + c j * z j) = 1 + diagonal c * diagonal z := by
        rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
      have hJF : Jᵀ * (F * (diagonal z * Bᵀ)) =
          diagonal c * (diagonal z * Bᵀ) - diagonal f * (diagonal z * Bᵀ) := by
        rw [← Matrix.mul_assoc, substitution_pairing h, Matrix.sub_mul]
      have hFB : Fᵀ * (B * (diagonal z * Bᵀ)) = diagonal f * (diagonal z * Bᵀ) := by
        rw [← Matrix.mul_assoc, h.value]
      simp only [hd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc]
      rw [hJF, substitution_left h, hFB]
      abel
    rw [hv', mulVec_mulVec, hid, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, hq, sub_zero,
      mulVec_diagonal]
  · have h0 : (F *ᵥ (diagonal z *ᵥ (Bᵀ *ᵥ v))) x = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hx j]
    simp only [v', Pi.add_apply, h0, add_zero]

/-- The density bound `(1 + x) / (1 - x) ≤ e^{4x}` for `0 ≤ x ≤ 1/2`, §49.2 [sub:readings-2]. -/
private lemma substitution_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    1 + x ≤ Real.exp (4 * x) * (1 - x) := by
  have h2 : (4 * x + 1) * (1 - x) ≤ Real.exp (4 * x) * (1 - x) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]

/-- A Lipschitz map of a subset of the line stretches its length by at most the constant, used for
the density of the image in §49.2 [sub:readings-2]. -/
private lemma substitution_volume {g : ℝ → ℝ} {S : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ s ∈ S, ∀ t ∈ S, |g s - g t| ≤ L * |s - t|) :
    volume (g '' S) ≤ ENNReal.ofReal L * volume S := by
  have h : LipschitzOnWith L.toNNReal g S := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hg s hs t ht
  have h' := h.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h'
  exact h'

/-- Comparison of two weighted lengths through an intermediate bound, used for the density of the
image in §49.2 [sub:readings-2]. -/
private lemma substitution_weight {p q r s : ℝ} {m n : ℝ≥0∞} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpq : p * q ≤ r * s) (h : m ≤ ENNReal.ofReal q * n) :
    ENNReal.ofReal p * m ≤ ENNReal.ofReal r * (ENNReal.ofReal s * n) := by
  calc ENNReal.ofReal p * m ≤ ENNReal.ofReal p * (ENNReal.ofReal q * n) := by gcongr
    _ = ENNReal.ofReal (p * q) * n := by rw [ENNReal.ofReal_mul hp, mul_assoc]
    _ ≤ ENNReal.ofReal (r * s) * n := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hr, mul_assoc]

/-- The uniform law on an interval of positive length is finite, §48.1 [sub:fractional-1]. -/
private lemma substitution_finite {a b : ℝ} (hab : a < b) : IsFiniteMeasure (pinLaw a b) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne')

/-- One pin: the law of `t / (1 + c t)`, `t` uniform on `[-w, w]`, and the uniform law on the image
interval bound each other with the constant `e^{4|c|w}`, §49.2 [sub:readings-2]. -/
private lemma substitution_one {w c : ℝ} (hw : 0 < w) (hc : |c| * w ≤ 1 / 2) :
    (pinLaw (-w) w).map (fun t => t / (1 + c * t)) ≤
        ENNReal.ofReal (Real.exp (4 * (|c| * w))) •
          pinLaw (-w / (1 - c * w)) (w / (1 + c * w)) ∧
      pinLaw (-w / (1 - c * w)) (w / (1 + c * w)) ≤
        ENNReal.ofReal (Real.exp (4 * (|c| * w))) •
          (pinLaw (-w) w).map (fun t => t / (1 + c * t)) := by
  set x := |c| * w with hxdef
  have hx0 : 0 ≤ x := mul_nonneg (abs_nonneg _) hw.le
  have hcw : |c * w| = x := by rw [abs_mul, abs_of_pos hw]
  have hcw1 : -x ≤ c * w := (abs_le.1 hcw.le).1
  have hcw2 : c * w ≤ x := (abs_le.1 hcw.le).2
  have hm : 0 < 1 - c * w := by linarith
  have hp : 0 < 1 + c * w := by linarith
  have h1x : 0 < 1 - x := by linarith
  set a := -w / (1 - c * w) with ha
  set b := w / (1 + c * w) with hb
  have ham : a * (1 - c * w) = -w := by rw [ha, div_mul_cancel₀ _ hm.ne']
  have hbp : b * (1 + c * w) = w := by rw [hb, div_mul_cancel₀ _ hp.ne']
  have hφd : ∀ t ∈ Set.Icc (-w) w, 1 - x ≤ 1 + c * t := fun t ht => by
    have : |c * t| ≤ x := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg _)
    linarith [(abs_le.1 this).1]
  have hψd : ∀ s ∈ Set.Icc a b, 1 ≤ (1 + x) * (1 - c * s) := fun s hs => by
    obtain ⟨d, hd0, hdx, hd⟩ : ∃ d, 0 < d ∧ d ≤ 1 + x ∧ 1 ≤ d * (1 - c * s) := by
      rcases le_total 0 c with h | h
      · refine ⟨1 + c * w, hp, by linarith, ?_⟩
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 h) hp.le
        rw [mul_assoc c b, hbp] at this
        linarith
      · refine ⟨1 - c * w, hm, by linarith, ?_⟩
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hs.1 h) hm.le
        rw [mul_assoc c a, ham] at this
        linarith
    have h0 : 0 ≤ 1 - c * s := (pos_of_mul_pos_right (one_pos.trans_le hd) hd0.le).le
    exact hd.trans (mul_le_mul_of_nonneg_right hdx h0)
  have hψ0 : ∀ s ∈ Set.Icc a b, 0 < 1 - c * s := fun s hs =>
    pos_of_mul_pos_right (one_pos.trans_le (hψd s hs)) (by linarith)
  have hφ0 : ∀ t ∈ Set.Icc (-w) w, 0 < 1 + c * t := fun t ht => h1x.trans_le (hφd t ht)
  have hmapφ : ∀ t ∈ Set.Icc (-w) w, t / (1 + c * t) ∈ Set.Icc a b := fun t ht => by
    constructor
    · rw [ha, div_le_div_iff₀ hm (hφ0 t ht)]
      linarith [ht.1]
    · rw [hb, div_le_div_iff₀ (hφ0 t ht) hp]
      linarith [ht.2]
  have hmapψ : ∀ s ∈ Set.Icc a b, s / (1 - c * s) ∈ Set.Icc (-w) w := fun s hs => by
    have h1 : -w ≤ s * (1 - c * w) := (div_le_iff₀ hm).1 hs.1
    have h2 : s * (1 + c * w) ≤ w := (le_div_iff₀ hp).1 hs.2
    constructor
    · rw [le_div_iff₀ (hψ0 s hs)]
      linarith
    · rw [div_le_iff₀ (hψ0 s hs)]
      linarith
  have hlinv : ∀ t ∈ Set.Icc (-w) w,
      t / (1 + c * t) / (1 - c * (t / (1 + c * t))) = t := fun t ht => by
    have h0 := (hφ0 t ht).ne'
    have : 1 - c * (t / (1 + c * t)) = (1 + c * t)⁻¹ := by
      field_simp
      ring
    rw [this, div_inv_eq_mul, div_mul_cancel₀ _ h0]
  have hrinv : ∀ s ∈ Set.Icc a b,
      s / (1 - c * s) / (1 + c * (s / (1 - c * s))) = s := fun s hs => by
    have h0 := (hψ0 s hs).ne'
    have : 1 + c * (s / (1 - c * s)) = (1 - c * s)⁻¹ := by
      field_simp
      ring
    rw [this, div_inv_eq_mul, div_mul_cancel₀ _ h0]
  have hpre : ∀ S : Set ℝ, (fun t => t / (1 + c * t)) ⁻¹' S ∩ Set.Icc (-w) w =
      (fun s => s / (1 - c * s)) '' (S ∩ Set.Icc a b) := fun S => by
    ext t
    constructor
    · rintro ⟨hS, ht⟩
      exact ⟨t / (1 + c * t), ⟨hS, hmapφ t ht⟩, hlinv t ht⟩
    · rintro ⟨s, ⟨hS, hs⟩, rfl⟩
      refine ⟨?_, hmapψ s hs⟩
      rw [Set.mem_preimage, hrinv s hs]
      exact hS
  have himg : ∀ S : Set ℝ, (fun t => t / (1 + c * t)) ''
      ((fun t => t / (1 + c * t)) ⁻¹' S ∩ Set.Icc (-w) w) = S ∩ Set.Icc a b := fun S => by
    ext s
    constructor
    · rintro ⟨t, ⟨hS, ht⟩, rfl⟩
      exact ⟨hS, hmapφ t ht⟩
    · rintro ⟨hS, hs⟩
      refine ⟨s / (1 - c * s), ⟨?_, hmapψ s hs⟩, hrinv s hs⟩
      rw [Set.mem_preimage, hrinv s hs]
      exact hS
  have hvψ : ∀ S : Set ℝ, volume ((fun s => s / (1 - c * s)) '' (S ∩ Set.Icc a b)) ≤
      ENNReal.ofReal ((1 + x) ^ 2) * volume (S ∩ Set.Icc a b) := fun S => by
    refine substitution_volume (sq_nonneg _) fun s hs t ht => ?_
    have h1 := hψ0 s hs.2
    have h2 := hψ0 t ht.2
    have key : s / (1 - c * s) - t / (1 - c * t) =
        (s - t) * ((1 - c * s)⁻¹ * (1 - c * t)⁻¹) := by
      have en : s * (1 - c * t) - (1 - c * s) * t = s - t := by ring
      rw [div_sub_div _ _ h1.ne' h2.ne', en, div_eq_mul_inv, mul_inv]
    have i1 : (1 - c * s)⁻¹ ≤ 1 + x := (inv_le_iff_one_le_mul₀ h1).2 (hψd s hs.2)
    have i2 : (1 - c * t)⁻¹ ≤ 1 + x := (inv_le_iff_one_le_mul₀ h2).2 (hψd t ht.2)
    rw [key, abs_mul, mul_comm, abs_of_nonneg (mul_nonneg (inv_nonneg.2 h1.le)
      (inv_nonneg.2 h2.le)), sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul i1 i2 (inv_nonneg.2 h2.le) (by linarith)) (abs_nonneg _)
  have hvφ : ∀ S : Set ℝ, volume ((fun t => t / (1 + c * t)) ''
        ((fun t => t / (1 + c * t)) ⁻¹' S ∩ Set.Icc (-w) w)) ≤
      ENNReal.ofReal ((1 - x)⁻¹ ^ 2) *
        volume ((fun t => t / (1 + c * t)) ⁻¹' S ∩ Set.Icc (-w) w) := fun S => by
    refine substitution_volume (sq_nonneg _) fun s hs t ht => ?_
    have h1 := hφ0 s hs.2
    have h2 := hφ0 t ht.2
    have key : s / (1 + c * s) - t / (1 + c * t) =
        (s - t) * ((1 + c * s)⁻¹ * (1 + c * t)⁻¹) := by
      have en : s * (1 + c * t) - (1 + c * s) * t = s - t := by ring
      rw [div_sub_div _ _ h1.ne' h2.ne', en, div_eq_mul_inv, mul_inv]
    have i1 : (1 + c * s)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ h1x (hφd s hs.2)
    have i2 : (1 + c * t)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ h1x (hφd t ht.2)
    rw [key, abs_mul, mul_comm, abs_of_nonneg (mul_nonneg (inv_nonneg.2 h1.le)
      (inv_nonneg.2 h2.le)), sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul i1 i2 (inv_nonneg.2 h2.le) (inv_nonneg.2 h1x.le)) (abs_nonneg _)
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hba : b - a = 2 * w / (1 - x ^ 2) := by
    have hsq : x ^ 2 = (c * w) ^ 2 := by rw [← hcw, sq_abs]
    have en : w * (1 - c * w) - (1 + c * w) * -w = 2 * w := by ring
    have ed : (1 + c * w) * (1 - c * w) = 1 - (c * w) ^ 2 := by ring
    rw [hsq, ha, hb, div_sub_div _ _ hp.ne' hm.ne', en, ed]
  have hmeas : Measurable fun t : ℝ => t / (1 + c * t) := by fun_prop
  have hν : ∀ S : Set ℝ, MeasurableSet S →
      (pinLaw (-w) w).map (fun t => t / (1 + c * t)) S = ENNReal.ofReal (2 * w)⁻¹ *
        volume ((fun t => t / (1 + c * t)) ⁻¹' S ∩ Set.Icc (-w) w) := fun S hS => by
    have h2w : w - -w = 2 * w := by ring
    rw [Measure.map_apply hmeas hS, pinLaw, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hmeas hS), h2w, ENNReal.ofReal_inv_of_pos (by linarith)]
  have hU : ∀ S : Set ℝ, MeasurableSet S →
      pinLaw a b S = ENNReal.ofReal ((1 - x ^ 2) / (2 * w)) * volume (S ∩ Set.Icc a b) :=
    fun S hS => by
      have hpos : 0 < 2 * w / (1 - x ^ 2) := div_pos (by linarith) hx2
      rw [pinLaw, smul_apply, smul_eq_mul, Measure.restrict_apply hS, hba,
        ← ENNReal.ofReal_inv_of_pos hpos, inv_div]
  have hexp := substitution_exp hx0 hc
  have hw2 : 0 ≤ (2 * w)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨Measure.le_iff.2 fun S hS => ?_, Measure.le_iff.2 fun S hS => ?_⟩
  · rw [smul_apply, smul_eq_mul, hν S hS, hU S hS, hpre S]
    refine substitution_weight hw2 (Real.exp_pos _).le ?_ (hvψ S)
    have e1 : (2 * w)⁻¹ * (1 + x) ^ 2 = (1 + x) * ((1 + x) / (2 * w)) := by ring
    have e2 : Real.exp (4 * x) * ((1 - x ^ 2) / (2 * w)) =
        Real.exp (4 * x) * (1 - x) * ((1 + x) / (2 * w)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hexp (div_nonneg (by linarith) (by linarith))
  · rw [smul_apply, smul_eq_mul, hν S hS, hU S hS, ← himg S]
    refine substitution_weight (div_nonneg hx2.le (by linarith)) (Real.exp_pos _).le ?_ (hvφ S)
    have e1 : (1 - x ^ 2) / (2 * w) * (1 - x)⁻¹ ^ 2 = (1 + x) / (1 - x) * (2 * w)⁻¹ := by
      have h1' := h1x.ne'
      field_simp
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h1x).2 hexp) hw2

omit [DecidableEq ι] in
/-- A bound of each factor by a multiple gives the bound of the product law by the product of the
constants, used for the joint density in §49.2 [sub:readings-2]. -/
private lemma substitution_pi {μ ν : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    [∀ i, IsFiniteMeasure (ν i)] {K : ι → ℝ≥0∞} (hK : ∀ i, K i ≠ ∞)
    (h : ∀ i, μ i ≤ K i • ν i) : Measure.pi μ ≤ (∏ i, K i) • Measure.pi ν := by
  classical
  have : ∀ i, IsFiniteMeasure (K i • ν i) := fun i => Measure.smul_finite _ (hK i)
  have h1 : Measure.pi (fun i => K i • ν i) = (∏ i, K i) • Measure.pi ν := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]
  rw [← h1]
  set ρ : ι → Measure ℝ := fun i => K i • ν i - μ i with hρ
  have hadd : (fun i => K i • ν i) = fun i => ρ i + μ i :=
    funext fun i => (Measure.sub_add_cancel_of_le (h i)).symm
  have : ∀ i, IsFiniteMeasure (ρ i) := fun i => by rw [hρ]; infer_instance
  have hsum : Measure.pi (fun i => ρ i + μ i) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        Measure.pi fun i => if i ∈ S then ρ i else μ i := by
    have : ∀ S : Finset ι, ∀ i, IsFiniteMeasure (if i ∈ S then ρ i else μ i) := fun S i => by
      split_ifs <;> infer_instance
    refine Measure.pi_eq fun s _ => ?_
    rw [sum_apply]
    simp only [Measure.pi_pi, add_apply]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_congr rfl fun i _ =>
        apply_ite (fun m : Measure ℝ => m (s i)) (i ∈ S) (ρ i) (μ i),
      Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff]
  have h0 : (fun i => if i ∈ (∅ : Finset ι) then ρ i else μ i) = μ :=
    funext fun i => ite_eq_right (Finset.notMem_empty i)
  rw [hadd, hsum]
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset ι).powerset)
    (f := fun S => Measure.pi fun i => if i ∈ S then ρ i else μ i) (fun _ _ => Measure.zero_le _)
    (Finset.empty_mem_powerset _)
  rwa [h0] at hle

/-- The images of uniform pins on `[-w, w]` under `t ↦ t/(1 + c t)`, `|c_j| w ≤ 1/2`: the image
intervals satisfy `PinBox`, and the joint law differs from independent uniform pins by a density
between `exp (∓ 4 Σ |c_j| w)`. -/
theorem substitution_box {w : ℝ} (hw : 0 < w) {c : ι → ℝ} (hc : ∀ j, |c j| * w ≤ 1 / 2) :
    let a : ι → ℝ := fun j => -w / (1 - c j * w)
    let b : ι → ℝ := fun j => w / (1 + c j * w)
    let κ := 4 * ∑ j, |c j| * w
    let μ := (boxLaw (fun _ => -w) fun _ => w).map fun (t : ι → ℝ) j => t j / (1 + c j * t j)
    PinBox w a b ∧ μ ≤ ENNReal.ofReal (Real.exp κ) • boxLaw a b ∧
      boxLaw a b ≤ ENNReal.ofReal (Real.exp κ) • μ := by
  intro a b κ μ
  have hx : ∀ j, -(1 / 2) ≤ c j * w ∧ c j * w ≤ 1 / 2 := fun j =>
    abs_le.1 (by rw [abs_mul, abs_of_pos hw]; exact hc j)
  have hm : ∀ j, 0 < 1 - c j * w := fun j => by linarith [(hx j).2]
  have hp : ∀ j, 0 < 1 + c j * w := fun j => by linarith [(hx j).1]
  have hbox : PinBox w a b := by
    refine ⟨hw, fun j => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩ <;> simp only [a, b]
    all_goals
      have h1 := mul_le_mul_of_nonneg_right (hx j).1 hw.le
      have h2 := mul_le_mul_of_nonneg_right (hx j).2 hw.le
    · rw [le_div_iff₀ (hm j)]; linarith
    · rw [div_le_iff₀ (hm j)]; linarith
    · rw [le_div_iff₀ (hp j)]; linarith
    · rw [div_le_iff₀ (hp j)]; linarith
  have hab : ∀ j, a j < b j := fun j =>
    (hbox.left j).2.trans_lt ((by linarith : -(w / 2) < w / 2).trans_le (hbox.right j).1)
  have : IsFiniteMeasure (pinLaw (-w) w) := substitution_finite (by linarith)
  have : ∀ j, IsFiniteMeasure (pinLaw (a j) (b j)) := fun j => substitution_finite (hab j)
  have hμ : μ = Measure.pi fun j => (pinLaw (-w) w).map fun t => t / (1 + c j * t) :=
    Measure.pi_map_pi fun j =>
      (by fun_prop : Measurable fun t : ℝ => t / (1 + c j * t)).aemeasurable
  have hexp : ENNReal.ofReal (Real.exp κ) =
      ∏ j, ENNReal.ofReal (Real.exp (4 * (|c j| * w))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum]
  refine ⟨hbox, ?_, ?_⟩
  · rw [hμ, hexp]
    exact substitution_pi (fun _ => ENNReal.ofReal_ne_top) fun j => (substitution_one hw (hc j)).1
  · rw [hμ, hexp]
    exact substitution_pi (fun _ => ENNReal.ofReal_ne_top) fun j => (substitution_one hw (hc j)).2

end AndersonEdge.Readings
