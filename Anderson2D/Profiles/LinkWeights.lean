module

public import Anderson2D.Profiles.GridExp
public import Anderson2D.Variation.Links
public import Anderson2D.Profiles.SphereEnds
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The link weights of §43.2.1

The feed `𝒥` and the initial weighted energy `𝓑₀` of the experiment, the symmetric and the
one-sided weights `u_s(r_ik)(g_i + g_k)/2` and `g_i u_s(r_ik)`, the class of spread kernels, and
the facts relating the two weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

namespace Experiment

variable (e : Experiment)

/-- `𝒥 = Σ_j ω_j |μ_j| d_j` of §43.2.1, with `ω_j = n_j p_j` and the angular mean
`μ_j` of one closing copy at `j` (zero without open copies). -/
def feedJ (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) : ℝ :=
  ∑ i, copyOmega e.τ (e.closed A) i * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i

/-- `𝓑₀ = V⁻¹ E Σ_{ik} W_{ik}(0) u_0(r_{ik})` of (43.11), with
`r_{ik} = ‖X_i − X_k‖`. -/
def initB (ψ b : ℝ → ℝ) : ℝ :=
  ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, ∑ i, ∑ k, scatW (e.initial w) i k *
    profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖ ∂e.law

end Experiment

/-- The symmetric weight `w_{ik} = u_s(r_{ik})(g_i + g_k)/2` of (43.11) at the
centre `y`, with `g_i = G y i`. -/
def symWeight {N : ℕ} (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : ℝ :=
  profU ψ (b s) ‖siteVec N i - siteVec N k‖ * (G y i + G y k) / 2

/-- The one-sided weight `w_{ik} = g_i u_s(r_{ik})` of §43.2.1 at the centre `y`. -/
def oneWeight {N : ℕ} (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : ℝ :=
  G y i * profU ψ (b s) ‖siteVec N i - siteVec N k‖

/-- The centre kernel `g_i = G(y − i)` of §43.2.1 at scale `L₀` with constant `C`
(§43.2.2): measurable, `0 ≤ G ≤ C L₀⁻²`, periodic, unit mass on `[0, N)²` and
`∫|g_i − g_k| dy ≤ C min(1, r_{ik}/L₀)`. -/
structure IsSpreadKernel (N : ℕ) (C L₀ : ℝ) (G : ℝ × ℝ → Site N → ℝ) : Prop where
  /-- Measurable in the centre. -/
  meas : ∀ i, Measurable fun y => G y i
  /-- `G ≥ 0`. -/
  nonneg : ∀ y i, 0 ≤ G y i
  /-- `G ≤ C L₀⁻²`. -/
  le : ∀ y i, G y i ≤ C / L₀ ^ 2
  /-- `N`-periodic in the centre. -/
  periodic : ∀ y i, G (y + ((N : ℝ), 0)) i = G y i ∧ G (y + (0, (N : ℝ))) i = G y i
  /-- Unit mass on `[0, N)²`. -/
  mass : ∀ i, ∫ y in torusBox N, G y i = 1
  /-- `∫|g_i − g_k| dy ≤ C min(1, r_{ik}/L₀)`. -/
  spread : ∀ i k, ∫ y in torusBox N, |G y i - G y k| ≤
    C * min 1 (‖siteVec N i - siteVec N k‖ / L₀)

/-! ### Chord geometry on the continuous torus -/

private theorem lw_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- `‖X_x − X_y‖² = ‖X_{x−y} − X_0‖²`. -/
private theorem lw_chord_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
    ‖chordVec N x - chordVec N y‖ ^ 2 = ‖chordVec N (x - y) - chordVec N 0‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : 2 * Real.pi * (x.1 - y.1) / N = 2 * Real.pi * x.1 / N - 2 * Real.pi * y.1 / N := by
    ring
  have h2 : 2 * Real.pi * (x.2 - y.2) / N = 2 * Real.pi * x.2 / N - 2 * Real.pi * y.2 / N := by
    ring
  rw [h1, h2]
  have e1 := lw_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := lw_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

/-- The chord distance is translation invariant. -/
private theorem lw_chord_shift (N : ℕ) (x y t : ℝ × ℝ) :
    ‖chordVec N (x + t) - chordVec N (y + t)‖ = ‖chordVec N x - chordVec N y‖ := by
  have h := lw_chord_sub_sq N (x + t) (y + t)
  rw [show x + t - (y + t) = x - y by abel, ← lw_chord_sub_sq N x y] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

private theorem lw_chord_per1 (N : ℕ) [NeZero N] (x : ℝ × ℝ) :
    chordVec N (x + ((N : ℝ), 0)) = chordVec N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (x.1 + N) / N = 2 * Real.pi * x.1 / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, Prod.fst_add, Prod.snd_add, add_zero, h, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private theorem lw_chord_per2 (N : ℕ) [NeZero N] (x : ℝ × ℝ) :
    chordVec N (x + (0, (N : ℝ))) = chordVec N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (x.2 + N) / N = 2 * Real.pi * x.2 / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, Prod.fst_add, Prod.snd_add, add_zero, h, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private theorem lw_chord_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

/-- `‖X_u − X_0‖² ≤ 4|u|²`. -/
private theorem lw_chord_le (N : ℕ) [NeZero N] (u : ℝ × ℝ) :
    ‖chordVec N u - chordVec N 0‖ ^ 2 ≤ 4 * (u.1 ^ 2 + u.2 ^ 2) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons]
  set a := 2 * Real.pi * u.1 / N
  set b := 2 * Real.pi * u.2 / N
  have ha := Real.one_sub_sq_div_two_le_cos (x := a)
  have hb := Real.one_sub_sq_div_two_le_cos (x := b)
  have sa := Real.sin_sq_add_cos_sq a
  have sb := Real.sin_sq_add_cos_sq b
  have hk : 0 ≤ ((N : ℝ) / Real.pi) ^ 2 := sq_nonneg _
  have e1 : ((N : ℝ) / Real.pi) ^ 2 * a ^ 2 = 4 * u.1 ^ 2 := by
    simp only [a]; field_simp; ring
  have e2 : ((N : ℝ) / Real.pi) ^ 2 * b ^ 2 = 4 * u.2 ^ 2 := by
    simp only [b]; field_simp; ring
  have : ((N : ℝ) / Real.pi * Real.cos a - N / Real.pi * 1) ^ 2 +
      ((N : ℝ) / Real.pi * Real.sin a - 0) ^ 2 +
      ((N : ℝ) / Real.pi * Real.cos b - N / Real.pi * 1) ^ 2 +
      ((N : ℝ) / Real.pi * Real.sin b - 0) ^ 2 =
      ((N : ℝ) / Real.pi) ^ 2 * ((2 - 2 * Real.cos a) + (2 - 2 * Real.cos b)) := by
    linear_combination ((N : ℝ) / Real.pi) ^ 2 * sa + ((N : ℝ) / Real.pi) ^ 2 * sb
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left (show 2 - 2 * Real.cos a ≤ a ^ 2 by linarith) hk,
    mul_le_mul_of_nonneg_left (show 2 - 2 * Real.cos b ≤ b ^ 2 by linarith) hk]

/-! ### Integrals over the fundamental domain `[0, N)²` -/

private theorem lw_box_lt_top (N : ℕ) : volume (torusBox N) < ∞ := by
  rw [torusBox, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top

private theorem lw_box_fin (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) :=
  isFiniteMeasure_restrict.2 (lw_box_lt_top N).ne

private theorem lw_int {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : IntegrableOn f (torusBox N) :=
  haveI := lw_box_fin N
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC x))

private theorem lw_int2 {N : ℕ} {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) :
    Integrable F ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
  haveI := lw_box_fin N
  Integrable.of_bound hF.aestronglyMeasurable C
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hC p))

private theorem lw_ico_sub {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

private theorem lw_ico_neg {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (c - t) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_left]
  have h := hg.intervalIntegral_add_eq (c - T) 0
  rw [zero_add, show c - T + T = c - 0 by ring] at h
  exact h

/-- The integral over `[0, N)²` of a bounded measurable `N`-periodic function is invariant
under translation. -/
private theorem lw_box_sub {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hp : ∀ x, f (x + ((N : ℝ), 0)) = f x ∧ f (x + (0, (N : ℝ))) = f x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    lw_int (hf.comp (measurable_id.sub_const y)) fun x => hC _
  have i2 : IntegrableOn f (torusBox N) := lw_int hf hC
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        refine lw_ico_sub hN (fun b => f (a - y.1, b)) (fun b => ?_) y.2
        have := (hp (a - y.1, b)).2
        rwa [Prod.mk_add_mk, add_zero] at this
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) := by
        refine lw_ico_sub hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b)) (fun a => ?_) y.1
        refine integral_congr_ae (ae_of_all _ fun b => ?_)
        have := (hp (a, b)).1
        rwa [Prod.mk_add_mk, add_zero] at this

/-- The integral over `[0, N)²` of a bounded measurable `N`-periodic function is invariant
under reflection. -/
private theorem lw_box_neg {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hp : ∀ x, f (x + ((N : ℝ), 0)) = f x ∧ f (x + (0, (N : ℝ))) = f x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (y - x) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (y - x)) (torusBox N) :=
    lw_int (hf.comp (measurable_const.sub measurable_id)) fun x => hC _
  have i2 : IntegrableOn f (torusBox N) := lw_int hf hC
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (y - (a, b))
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (y.1 - a, b) := by
        congr 1
        funext a
        refine lw_ico_neg hN (fun b => f (y.1 - a, b)) (fun b => ?_) y.2
        have := (hp (y.1 - a, b)).2
        rwa [Prod.mk_add_mk, add_zero] at this
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) := by
        refine lw_ico_neg hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b)) (fun a => ?_) y.1
        refine integral_congr_ae (ae_of_all _ fun b => ?_)
        have := (hp (a, b)).1
        rwa [Prod.mk_add_mk, add_zero] at this

/-! ### The densities `λ_R` of (42.1) -/

private theorem lw_lamRaw_cont (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => lamRaw N R p.1 p.2 := by
  unfold lamRaw
  have := lw_chord_cont N
  refine continuous_const.div (by fun_prop) fun p => ?_
  have : 0 < 1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem lw_lam_meas (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R p.1 p.2 :=
  (continuous_const.mul (lw_lamRaw_cont N hR)).measurable

private theorem lw_lamRaw_cont1 (N : ℕ) {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    Continuous fun x => lamRaw N R x y := by
  unfold lamRaw
  have := lw_chord_cont N
  refine continuous_const.div (by fun_prop) fun x => ?_
  have : 0 < 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem lw_lamRaw_cont2 (N : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    Continuous fun y => lamRaw N R x y := by
  unfold lamRaw
  have := lw_chord_cont N
  refine continuous_const.div (by fun_prop) fun y => ?_
  have : 0 < 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem lw_lam_meas1 (N : ℕ) {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    Measurable fun x => sphereLam N R x y :=
  (continuous_const.mul (lw_lamRaw_cont1 N hR y)).measurable

private theorem lw_lam_meas2 (N : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    Measurable fun y => sphereLam N R x y :=
  (continuous_const.mul (lw_lamRaw_cont2 N hR x)).measurable

private theorem lw_lamRaw_eq (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    lamRaw N R x y = 4 / R ^ 2 * (1 / (1 + (‖chordVec N x - chordVec N y‖ / R) ^ 2) ^ 2) := by
  unfold lamRaw
  rw [div_pow]
  field_simp

private theorem lw_lamRaw_bd (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 ≤ lamRaw N R x y ∧ lamRaw N R x y ≤ 4 / R ^ 2 := by
  rw [lw_lamRaw_eq N hR]
  have h0 : 0 < 1 / (1 + (‖chordVec N x - chordVec N y‖ / R) ^ 2) ^ 2 := by positivity
  have h1 : 1 / (1 + (‖chordVec N x - chordVec N y‖ / R) ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by nlinarith [sq_nonneg (‖chordVec N x - chordVec N y‖ / R)])
  have h4 : 0 ≤ 4 / R ^ 2 := by positivity
  exact ⟨by positivity, by nlinarith⟩

private theorem lw_lam_le (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) :=
  mul_le_mul_of_nonneg_left (lw_lamRaw_bd N hR x y).2 (sq_nonneg _)

private theorem lw_lam_abs (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    |sphereLam N R x y| ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  rw [abs_of_pos (sphereLam_pos N hR x y)]
  exact lw_lam_le N hR x y

private theorem lw_lam_shift (N : ℕ) (R : ℝ) (x y t : ℝ × ℝ) :
    sphereLam N R (x + t) (y + t) = sphereLam N R x y := by
  simp only [sphereLam, lamRaw, lw_chord_shift]

private theorem lw_lam_perL (N : ℕ) [NeZero N] (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R (x + ((N : ℝ), 0)) y = sphereLam N R x y ∧
      sphereLam N R (x + (0, (N : ℝ))) y = sphereLam N R x y := by
  simp only [sphereLam, lamRaw, lw_chord_per1, lw_chord_per2, and_self]

private theorem lw_lam_perR (N : ℕ) [NeZero N] (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R x (y + ((N : ℝ), 0)) = sphereLam N R x y ∧
      sphereLam N R x (y + (0, (N : ℝ))) = sphereLam N R x y := by
  simp only [sphereLam, lamRaw, lw_chord_per1, lw_chord_per2, and_self]

/-- `∫_{[0,N)²} λ_R^{raw}(x) dx ≥ 4/9` for `0 < R ≤ N`: the square of side `R/2` centred at
`(N/2, N/2)` after a translation. -/
private theorem lw_lamRaw_int_ge (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N) :
    4 / 9 ≤ ∫ x in torusBox N, lamRaw N R x 0 := by
  set c : ℝ × ℝ := ((N : ℝ) / 2, (N : ℝ) / 2) with hc
  have hm : Measurable fun x => lamRaw N R x 0 := (lw_lamRaw_cont1 N hR 0).measurable
  have hb : ∀ x, |lamRaw N R x 0| ≤ 4 / R ^ 2 := fun x => by
    rw [abs_of_nonneg (lw_lamRaw_bd N hR x 0).1]
    exact (lw_lamRaw_bd N hR x 0).2
  have hp : ∀ x, lamRaw N R (x + ((N : ℝ), 0)) 0 = lamRaw N R x 0 ∧
      lamRaw N R (x + (0, (N : ℝ))) 0 = lamRaw N R x 0 := fun x => by
    simp only [lamRaw, lw_chord_per1, lw_chord_per2, and_self]
  rw [← lw_box_sub hm hb hp c]
  set Q : Set (ℝ × ℝ) := Set.Ico ((N : ℝ) / 2 - R / 4) (N / 2 + R / 4) ×ˢ
    Set.Ico ((N : ℝ) / 2 - R / 4) (N / 2 + R / 4) with hQdef
  have hQm : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  have hQ : Q ⊆ torusBox N := by
    intro x hx
    simp only [hQdef, torusBox, Set.mem_prod, Set.mem_Ico] at hx ⊢
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1],
      by linarith [hx.2.2]⟩⟩
  have hvol : volume.real Q = R / 2 * (R / 2) := by
    rw [Measure.real, hQdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpt : ∀ x ∈ Q, 16 / (9 * R ^ 2) ≤ lamRaw N R (x - c) 0 := by
    intro x hx
    simp only [hQdef, Set.mem_prod, Set.mem_Ico] at hx
    have h1 : (x - c).1 ^ 2 ≤ (R / 4) ^ 2 := by
      simp only [Prod.fst_sub, hc]
      nlinarith
    have h2 : (x - c).2 ^ 2 ≤ (R / 4) ^ 2 := by
      simp only [Prod.snd_sub, hc]
      nlinarith
    have hch := lw_chord_le N (x - c)
    set t := ‖chordVec N (x - c) - chordVec N 0‖ ^ 2 / R ^ 2 with ht
    have hR2 : 0 < R ^ 2 := by positivity
    have ht1 : t ≤ 1 / 2 := by
      rw [ht, div_le_iff₀ hR2]
      nlinarith
    have ht0 : 0 ≤ t := by positivity
    have hs : (1 + t) ^ 2 ≤ 9 / 4 := by nlinarith
    change 16 / (9 * R ^ 2) ≤ 4 / (R ^ 2 * (1 + t) ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs hR2.le]
  have hQf : volume Q ≠ ∞ := ((measure_mono hQ).trans_lt (lw_box_lt_top N)).ne
  have hint : IntegrableOn (fun x => lamRaw N R (x - c) 0) (torusBox N) :=
    lw_int (hm.comp (measurable_id.sub_const c)) fun x => hb _
  calc (4 : ℝ) / 9 = 16 / (9 * R ^ 2) * volume.real Q := by
        rw [hvol]; field_simp; ring
    _ ≤ ∫ x in Q, lamRaw N R (x - c) 0 :=
        setIntegral_ge_of_const_le_real hQm hQf hpt (hint.mono_set hQ)
    _ ≤ ∫ x in torusBox N, lamRaw N R (x - c) 0 :=
        setIntegral_mono_set hint (ae_of_all _ fun x => (lw_lamRaw_bd N hR _ 0).1)
          (ae_of_all _ fun x hx => hQ hx)

/-- `λ_R ≤ 9/R²` for `0 < R ≤ N`. -/
private theorem lw_lam_le9 (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    (x y : ℝ × ℝ) : sphereLam N R x y ≤ 9 / R ^ 2 := by
  have hI := lw_lamRaw_int_ge N hR hRN
  set I := ∫ x in torusBox N, lamRaw N R x 0 with hIdef
  have hIpos : 0 < I := by linarith
  have hc2 : sphereC N R ^ 2 = 1 / I := by
    rw [sphereC, div_pow, one_pow, Real.sq_sqrt hIpos.le]
  unfold sphereLam
  rw [hc2, div_mul_eq_mul_div, one_mul, div_le_iff₀ hIpos]
  calc lamRaw N R x y ≤ 4 / R ^ 2 := (lw_lamRaw_bd N hR x y).2
    _ = 9 / R ^ 2 * (4 / 9) := by ring
    _ ≤ 9 / R ^ 2 * I := mul_le_mul_of_nonneg_left hI (by positivity)

private theorem lw_ratio_core {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    |1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2| ≤
      |P - Q| * (1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2) := by
  have hA0 : 0 < 1 + P ^ 2 := by positivity
  have hB0 : 0 < 1 + Q ^ 2 := by positivity
  have e1 : 1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2 =
      ((1 + Q ^ 2) ^ 2 - (1 + P ^ 2) ^ 2) / ((1 + P ^ 2) ^ 2 * (1 + Q ^ 2) ^ 2) := by
    field_simp
  have e2 : 1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2 =
      ((1 + P ^ 2) ^ 2 + (1 + Q ^ 2) ^ 2) / ((1 + P ^ 2) ^ 2 * (1 + Q ^ 2) ^ 2) := by
    field_simp
    ring
  have key : |(1 + Q ^ 2) ^ 2 - (1 + P ^ 2) ^ 2| ≤
      |P - Q| * ((1 + P ^ 2) ^ 2 + (1 + Q ^ 2) ^ 2) := by
    have f : (1 + Q ^ 2) ^ 2 - (1 + P ^ 2) ^ 2 =
        (Q - P) * ((Q + P) * ((1 + P ^ 2) + (1 + Q ^ 2))) := by ring
    rw [f, abs_mul, abs_sub_comm,
      abs_of_nonneg (by positivity : 0 ≤ (Q + P) * ((1 + P ^ 2) + (1 + Q ^ 2)))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs : Q + P ≤ ((1 + P ^ 2) + (1 + Q ^ 2)) / 2 := by
      nlinarith [sq_nonneg (P - 1), sq_nonneg (Q - 1)]
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (1 + P ^ 2) + (1 + Q ^ 2)),
      sq_nonneg ((1 + P ^ 2) - (1 + Q ^ 2))]
  rw [e1, e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + P ^ 2) ^ 2 * (1 + Q ^ 2) ^ 2),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- `|λ_R(z − a) − λ_R(z − b)| ≤ (r_ab/R)(λ_R(z − a) + λ_R(z − b))`. -/
private theorem lw_lam_diff (N : ℕ) {R : ℝ} (hR : 0 < R) (z a b : ℝ × ℝ) :
    |sphereLam N R z a - sphereLam N R z b| ≤
      ‖chordVec N a - chordVec N b‖ / R * (sphereLam N R z a + sphereLam N R z b) := by
  simp only [sphereLam, lw_lamRaw_eq N hR]
  set P := ‖chordVec N z - chordVec N a‖ / R
  set Q := ‖chordVec N z - chordVec N b‖ / R
  have hPQ : |P - Q| ≤ ‖chordVec N a - chordVec N b‖ / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have := abs_norm_sub_norm_le (chordVec N z - chordVec N a) (chordVec N z - chordVec N b)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev (chordVec N b) (chordVec N a)] at this
  have hc := lw_ratio_core (P := P) (Q := Q) (by positivity) (by positivity)
  have hK : 0 ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by positivity
  have e : sphereC N R ^ 2 * (4 / R ^ 2 * (1 / (1 + P ^ 2) ^ 2)) -
      sphereC N R ^ 2 * (4 / R ^ 2 * (1 / (1 + Q ^ 2) ^ 2)) =
      sphereC N R ^ 2 * (4 / R ^ 2) * (1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2) := by ring
  rw [e, abs_mul, abs_of_nonneg hK]
  calc sphereC N R ^ 2 * (4 / R ^ 2) * |1 / (1 + P ^ 2) ^ 2 - 1 / (1 + Q ^ 2) ^ 2|
      ≤ sphereC N R ^ 2 * (4 / R ^ 2) *
          (|P - Q| * (1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hc hK
    _ ≤ sphereC N R ^ 2 * (4 / R ^ 2) * (‖chordVec N a - chordVec N b‖ / R *
          (1 / (1 + P ^ 2) ^ 2 + 1 / (1 + Q ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPQ (by positivity)) hK
    _ = _ := by ring

/-- `∫_z |λ_R(z − a) − λ_R(z − b)| dz ≤ 2 min(1, r_ab/R)`. -/
private theorem lw_lam_l1 (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (a b : ℝ × ℝ) :
    ∫ z in torusBox N, |sphereLam N R z a - sphereLam N R z b| ≤
      2 * min 1 (‖chordVec N a - chordVec N b‖ / R) := by
  set δ := min 1 (‖chordVec N a - chordVec N b‖ / R) with hδ
  have hpt : ∀ z, |sphereLam N R z a - sphereLam N R z b| ≤
      δ * (sphereLam N R z a + sphereLam N R z b) := by
    intro z
    rcases min_cases 1 (‖chordVec N a - chordVec N b‖ / R) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hδ, h, one_mul]
      have ha := (sphereLam_pos N hR z a).le
      have hb := (sphereLam_pos N hR z b).le
      rw [abs_le]
      constructor <;> linarith
    · rw [hδ, h]
      exact lw_lam_diff N hR z a b
  have hm1 : ∀ w, Measurable fun z => sphereLam N R z w := fun w => lw_lam_meas1 N hR w
  have ia := lw_int (N := N) (hm1 a) (lw_lam_abs N hR · a)
  have ib := lw_int (N := N) (hm1 b) (lw_lam_abs N hR · b)
  calc ∫ z in torusBox N, |sphereLam N R z a - sphereLam N R z b|
      ≤ ∫ z in torusBox N, δ * (sphereLam N R z a + sphereLam N R z b) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) ((ia.add ib).const_mul δ)
          (ae_of_all _ hpt)
    _ = δ * ((∫ z in torusBox N, sphereLam N R z a) + ∫ z in torusBox N, sphereLam N R z b) := by
        rw [integral_const_mul, integral_add ia ib]
    _ = 2 * δ := by
        rw [sphereLam_integral N hR a, sphereLam_integral N hR b]
        ring

/-! ### The kernels `P_n` of §42.1 -/

private theorem lw_two_pos (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity

private theorem lw_P_meas (N : ℕ) : ∀ n,
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2
  | 0 => lw_lam_meas N one_pos
  | n + 1 => by
    have hF : StronglyMeasurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 * kerP N n q.2 q.1.2 :=
      (((lw_lam_meas N (lw_two_pos (n + 1))).comp
        (measurable_fst.fst.prodMk measurable_snd)).mul
        ((lw_P_meas N n).comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
    exact (hF.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

private theorem lw_P_meas1 (N n : ℕ) (x : ℝ × ℝ) : Measurable fun z => kerP N n z x :=
  (lw_P_meas N n).comp (measurable_id.prodMk measurable_const : Measurable fun z : ℝ × ℝ => (z, x))

private theorem lw_P_nonneg (N : ℕ) [NeZero N] : ∀ n z x, 0 ≤ kerP N n z x
  | 0, z, x => (sphereLam_pos N one_pos z x).le
  | n + 1, z, x => integral_nonneg fun y =>
      mul_nonneg (sphereLam_pos N (lw_two_pos _) z y).le (lw_P_nonneg N n y x)

/-- `P_n` is bounded and has unit mass in its first argument. -/
private theorem lw_P_bm (N : ℕ) [NeZero N] : ∀ n,
    (∃ B, ∀ z x, kerP N n z x ≤ B) ∧ ∀ x, ∫ z in torusBox N, kerP N n z x = 1
  | 0 => ⟨⟨_, fun z x => lw_lam_le N one_pos z x⟩, fun x => sphereLam_integral N one_pos x⟩
  | n + 1 => by
    obtain ⟨⟨B, hB⟩, hm⟩ := lw_P_bm N n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := lw_two_pos _
    set R : ℝ := 2 ^ (n + 1) with hRdef
    set M := sphereC N R ^ 2 * (4 / R ^ 2) with hMdef
    have hM : 0 ≤ M := by positivity
    have hPa : ∀ y x, |kerP N n y x| ≤ B := fun y x => by
      rw [abs_of_nonneg (lw_P_nonneg N n y x)]
      exact hB y x
    have hint : ∀ z x, IntegrableOn (fun y => sphereLam N R z y * kerP N n y x) (torusBox N) :=
      fun z x => lw_int ((lw_lam_meas2 N hR z).mul (lw_P_meas1 N n x))
        fun y => by
          rw [abs_mul]
          exact mul_le_mul (lw_lam_abs N hR z y) (hPa y x) (abs_nonneg _) hM
    refine ⟨⟨M, fun z x => ?_⟩, fun x => ?_⟩
    · change ∫ y in torusBox N, sphereLam N R z y * kerP N n y x ≤ M
      calc ∫ y in torusBox N, sphereLam N R z y * kerP N n y x
          ≤ ∫ y in torusBox N, M * kerP N n y x :=
            integral_mono (hint z x) ((lw_int (lw_P_meas1 N n x) (hPa · x)).const_mul M)
              fun y => mul_le_mul_of_nonneg_right (lw_lam_le N hR z y) (lw_P_nonneg N n y x)
        _ = M := by rw [integral_const_mul, hm x, mul_one]
    · change ∫ z in torusBox N, ∫ y in torusBox N, sphereLam N R z y * kerP N n y x = 1
      have hI : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R p.1 p.2 * kerP N n p.2 x)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
        lw_int2 ((lw_lam_meas N hR).mul ((lw_P_meas1 N n x).comp measurable_snd))
          fun p => by
            rw [abs_mul]
            exact mul_le_mul (lw_lam_abs N hR p.1 p.2) (hPa p.2 x) (abs_nonneg _) hM
      rw [integral_integral_swap hI]
      simp_rw [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact hm x

private theorem lw_P_abs (N : ℕ) [NeZero N] (n : ℕ) : ∃ B, ∀ z x, |kerP N n z x| ≤ B := by
  obtain ⟨B, hB⟩ := (lw_P_bm N n).1
  exact ⟨B, fun z x => by rw [abs_of_nonneg (lw_P_nonneg N n z x)]; exact hB z x⟩

private theorem lw_P_mass (N : ℕ) [NeZero N] (n : ℕ) (x : ℝ × ℝ) :
    ∫ z in torusBox N, kerP N n z x = 1 :=
  (lw_P_bm N n).2 x

private theorem lw_P_per (N : ℕ) [NeZero N] (n : ℕ) (z x : ℝ × ℝ) :
    kerP N n (z + ((N : ℝ), 0)) x = kerP N n z x ∧
      kerP N n (z + (0, (N : ℝ))) x = kerP N n z x := by
  cases n with
  | zero => exact lw_lam_perL N 1 z x
  | succ n =>
    have h1 : ∀ R y, sphereLam N R (z + ((N : ℝ), 0)) y = sphereLam N R z y :=
      fun R y => (lw_lam_perL N R z y).1
    have h2 : ∀ R y, sphereLam N R (z + (0, (N : ℝ))) y = sphereLam N R z y :=
      fun R y => (lw_lam_perL N R z y).2
    simp only [kerP, h1, h2, and_self]

/-- `P_n(z + t, x + t) = P_n(z, x)`. -/
private theorem lw_P_shift (N : ℕ) [NeZero N] : ∀ n (z x t : ℝ × ℝ),
    kerP N n (z + t) (x + t) = kerP N n z x
  | 0, z, x, t => lw_lam_shift N 1 z x t
  | n + 1, z, x, t => by
    obtain ⟨B, hB⟩ := lw_P_abs N n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := lw_two_pos _
    set R : ℝ := 2 ^ (n + 1) with hRdef
    change ∫ y in torusBox N, sphereLam N R (z + t) y * kerP N n y (x + t) =
      ∫ y in torusBox N, sphereLam N R z y * kerP N n y x
    have e : ∀ y, sphereLam N R (z + t) y * kerP N n y (x + t) =
        sphereLam N R z (y - t) * kerP N n (y - t) x := by
      intro y
      have h1 := lw_lam_shift N R z (y - t) t
      have h2 := lw_P_shift N n (y - t) x t
      rw [sub_add_cancel] at h1 h2
      rw [h1, h2]
    simp only [e]
    refine lw_box_sub (f := fun w => sphereLam N R z w * kerP N n w x)
      ((lw_lam_meas2 N hR z).mul (lw_P_meas1 N n x)) (C := sphereC N R ^ 2 * (4 / R ^ 2) * B)
      (fun w => ?_) (fun w => ?_) t
    · rw [abs_mul]
      exact mul_le_mul (lw_lam_abs N hR z w) (hB w x) (abs_nonneg _) (by positivity)
    · simp only [(lw_lam_perR N R z w).1, (lw_lam_perR N R z w).2, (lw_P_per N n w x).1,
        (lw_P_per N n w x).2, and_self]

/-- `P_n ≤ 9/4^n` for `2^n ≤ N`. -/
private theorem lw_P_le (N : ℕ) [NeZero N] (n : ℕ) (hn : (2 : ℝ) ^ n ≤ N) (z x : ℝ × ℝ) :
    kerP N n z x ≤ 9 / ((2 : ℝ) ^ n) ^ 2 := by
  cases n with
  | zero => simpa [kerP] using lw_lam_le9 N one_pos (by simpa using hn) z x
  | succ n =>
    obtain ⟨B, hB⟩ := lw_P_abs N n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := lw_two_pos _
    set R : ℝ := 2 ^ (n + 1) with hRdef
    change ∫ y in torusBox N, sphereLam N R z y * kerP N n y x ≤ 9 / R ^ 2
    have hint : IntegrableOn (fun y => sphereLam N R z y * kerP N n y x) (torusBox N) :=
      lw_int ((lw_lam_meas2 N hR z).mul (lw_P_meas1 N n x)) fun y => by
        rw [abs_mul]
        exact mul_le_mul (lw_lam_abs N hR z y) (hB y x) (abs_nonneg _) (by positivity)
    calc ∫ y in torusBox N, sphereLam N R z y * kerP N n y x
        ≤ ∫ y in torusBox N, 9 / R ^ 2 * kerP N n y x :=
          integral_mono hint ((lw_int (lw_P_meas1 N n x) (hB · x)).const_mul _)
            fun y => mul_le_mul_of_nonneg_right (lw_lam_le9 N hR hn z y) (lw_P_nonneg N n y x)
      _ = 9 / R ^ 2 := by rw [integral_const_mul, lw_P_mass N n x, mul_one]

/-- `∫_z |P_n(z, x) − P_n(z, x')| dz ≤ 2 min(1, r_{xx'}/2^n)`: the last factor `λ_{2^n}` of
`P_n` is moved next to the site variable by translation invariance. -/
private theorem lw_P_l1 (N : ℕ) [NeZero N] (n : ℕ) (x x' : ℝ × ℝ) :
    ∫ z in torusBox N, |kerP N n z x - kerP N n z x'| ≤
      2 * min 1 (‖chordVec N x - chordVec N x'‖ / 2 ^ n) := by
  cases n with
  | zero => simpa [kerP] using lw_lam_l1 N one_pos x x'
  | succ n =>
    obtain ⟨B, hB⟩ := lw_P_abs N n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := lw_two_pos _
    set R : ℝ := 2 ^ (n + 1) with hRdef
    set M := sphereC N R ^ 2 * (4 / R ^ 2) with hMdef
    have hM : 0 ≤ M := by positivity
    set d := x - x' with hd
    set δ := min 1 (‖chordVec N x - chordVec N x'‖ / R) with hδ
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
    have hlP : ∀ z u v w, |sphereLam N R z u * kerP N n v w| ≤ M * B := fun z u v w => by
      rw [abs_mul]
      exact mul_le_mul (lw_lam_abs N hR z u) (hB v w) (abs_nonneg _) hM
    have hint : ∀ z (e : ℝ × ℝ), IntegrableOn (fun w => sphereLam N R z (w + e) * kerP N n w x')
        (torusBox N) := fun z e =>
      lw_int (((lw_lam_meas2 N hR z).comp (measurable_id.add_const e)).mul (lw_P_meas1 N n x'))
        fun w => hlP z _ w x'
    -- `P_{n+1}(z, x) = ∫_w λ_R(z − w − d) P_n(w, x')`
    have hrep : ∀ z, kerP N (n + 1) z x =
        ∫ w in torusBox N, sphereLam N R z (w + d) * kerP N n w x' := by
      intro z
      change ∫ w in torusBox N, sphereLam N R z w * kerP N n w x = _
      have e : ∀ w, sphereLam N R z w * kerP N n w x =
          sphereLam N R z (w - d + d) * kerP N n (w - d) x' := by
        intro w
        have h2 := lw_P_shift N n (w - d) x' d
        rw [sub_add_cancel, show x' + d = x by rw [hd]; abel] at h2
        rw [sub_add_cancel, h2]
      simp only [e]
      refine lw_box_sub (f := fun w => sphereLam N R z (w + d) * kerP N n w x')
        (((lw_lam_meas2 N hR z).comp (measurable_id.add_const d)).mul (lw_P_meas1 N n x'))
        (fun w => hlP z _ w x') (fun w => ?_) d
      have h1 : w + ((N : ℝ), 0) + d = w + d + ((N : ℝ), 0) := add_right_comm _ _ _
      have h2 : w + (0, (N : ℝ)) + d = w + d + (0, (N : ℝ)) := add_right_comm _ _ _
      simp only [h1, h2, (lw_lam_perR N R z (w + d)).1, (lw_lam_perR N R z (w + d)).2,
        (lw_P_per N n w x').1, (lw_P_per N n w x').2, and_self]
    have hrep' : ∀ z, kerP N (n + 1) z x' =
        ∫ w in torusBox N, sphereLam N R z (w + 0) * kerP N n w x' := by
      intro z
      simp only [add_zero]
      rfl
    set E : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
      |sphereLam N R p.1 (p.2 + d) - sphereLam N R p.1 p.2| * kerP N n p.2 x' with hE
    have hEm : Measurable E :=
      (continuous_abs.measurable.comp
        (((lw_lam_meas N hR).comp (measurable_fst.prodMk (measurable_snd.add_const d))).sub
        (lw_lam_meas N hR))).mul ((lw_P_meas1 N n x').comp measurable_snd)
    have hEi : Integrable E ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
      lw_int2 hEm (C := (M + M) * B) fun p => by
        simp only [hE]
        rw [abs_mul, abs_abs]
        refine mul_le_mul ((abs_sub _ _).trans (add_le_add (lw_lam_abs N hR _ _)
          (lw_lam_abs N hR _ _))) (hB _ _) (abs_nonneg _) (by positivity)
    have hpt : ∀ z, |kerP N (n + 1) z x - kerP N (n + 1) z x'| ≤
        ∫ w in torusBox N, E (z, w) := by
      intro z
      rw [hrep z, hrep' z, ← integral_sub (hint z d) (hint z 0)]
      refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hE, add_zero]
      rw [← sub_mul, abs_mul, abs_of_nonneg (lw_P_nonneg N n w x')]
    have hch : ∀ w, ‖chordVec N (w + d) - chordVec N w‖ = ‖chordVec N x - chordVec N x'‖ := by
      intro w
      have := lw_chord_shift N x x' (w - x')
      rwa [show x + (w - x') = w + d by rw [hd]; abel,
        show x' + (w - x') = w by abel] at this
    have hδ0 : 0 ≤ δ := le_min zero_le_one (by positivity)
    calc ∫ z in torusBox N, |kerP N (n + 1) z x - kerP N (n + 1) z x'|
        ≤ ∫ z in torusBox N, ∫ w in torusBox N, E (z, w) :=
          integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hEi.integral_prod_left
            (ae_of_all _ hpt)
      _ = ∫ w in torusBox N, ∫ z in torusBox N, E (z, w) := integral_integral_swap hEi
      _ = ∫ w in torusBox N, (∫ z in torusBox N,
            |sphereLam N R z (w + d) - sphereLam N R z w|) * kerP N n w x' := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [hE]
          rw [integral_mul_const]
      _ ≤ ∫ w in torusBox N, 2 * δ * kerP N n w x' := by
          refine integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (integral_nonneg
            fun z => abs_nonneg _) (lw_P_nonneg N n w x'))
            ((lw_int (lw_P_meas1 N n x') (hB · x')).const_mul _) (ae_of_all _ fun w => ?_)
          refine mul_le_mul_of_nonneg_right ?_ (lw_P_nonneg N n w x')
          have := lw_lam_l1 N hR (w + d) w
          rwa [hch w] at this
      _ = 2 * δ := by rw [integral_const_mul, lw_P_mass N n x', mul_one]

/-! ### The spread kernel of §45.2.7 -/

/-- `G = λ_{2^m} * π` with `π = g * P_{m−1}`, the kernel of §45.2.7, satisfies the
spread-kernel class at scale `2^m ≤ N` with the absolute constant `15`. -/
theorem isSpreadKernel_gKer {N m : ℕ} [NeZero N] (hm : (2 : ℝ) ^ m ≤ N) {C₀ L : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) :
    IsSpreadKernel N 15 (2 ^ m) fun y i => gKer N (m + 1) g y (siteEmb i) := by
  have hR : (0 : ℝ) < 2 ^ m := lw_two_pos m
  obtain ⟨B, hB⟩ := lw_P_abs N m
  have hgb : ∀ x, |g x| ≤ C₀ / L ^ 2 := fun x => by
    rw [abs_of_nonneg (hg.nonneg x)]
    exact hg.le x
  have hC0 : 0 ≤ C₀ / L ^ 2 := (abs_nonneg _).trans (hgb 0)
  have hgsub : ∀ z, ∫ y in torusBox N, g (y - z) = 1 := fun z =>
    (lw_box_sub hg.meas hgb hg.periodic z).trans hg.mass
  have hgneg : ∀ y, ∫ z in torusBox N, g (y - z) = 1 := fun y =>
    (lw_box_neg hg.meas hgb hg.periodic y).trans hg.mass
  have hG : ∀ y x, gKer N (m + 1) g y x = ∫ z in torusBox N, g (y - z) * kerP N m z x :=
    fun y x => rfl
  have hFm : ∀ x, Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => g (p.1 - p.2) * kerP N m p.2 x :=
    fun x => (hg.meas.comp (measurable_fst.sub measurable_snd)).mul
      ((lw_P_meas1 N m x).comp measurable_snd)
  have hFb : ∀ x (p : (ℝ × ℝ) × (ℝ × ℝ)), |g (p.1 - p.2) * kerP N m p.2 x| ≤ C₀ / L ^ 2 * B :=
    fun x p => by
      rw [abs_mul]
      exact mul_le_mul (hgb _) (hB _ _) (abs_nonneg _) hC0
  have hsec : ∀ x y, IntegrableOn (fun z => g (y - z) * kerP N m z x) (torusBox N) := fun x y =>
    lw_int ((hg.meas.comp (measurable_const.sub measurable_id)).mul (lw_P_meas1 N m x))
      fun z => hFb x (y, z)
  have hgi : ∀ y, IntegrableOn (fun z => g (y - z)) (torusBox N) := fun y =>
    lw_int (hg.meas.comp (measurable_const.sub measurable_id)) fun z => hgb _
  refine ⟨fun i => ?_, fun y i => ?_, fun y i => ?_, fun y i => ?_, fun i => ?_, fun i k => ?_⟩
  · simp only [hG]
    exact ((hFm (siteEmb i)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable
  · simp only [hG]
    exact integral_nonneg fun z => mul_nonneg (hg.nonneg _) (lw_P_nonneg N m z _)
  · simp only [hG]
    calc ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i)
        ≤ ∫ z in torusBox N, g (y - z) * (9 / ((2 : ℝ) ^ m) ^ 2) :=
          integral_mono (hsec _ y) ((hgi y).mul_const _)
            fun z => mul_le_mul_of_nonneg_left (lw_P_le N m hm z _) (hg.nonneg _)
      _ = 9 / ((2 : ℝ) ^ m) ^ 2 := by rw [integral_mul_const, hgneg y, one_mul]
      _ ≤ 15 / ((2 : ℝ) ^ m) ^ 2 := by gcongr; norm_num
  · simp only [hG]
    constructor
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [add_sub_right_comm, (hg.periodic _).1]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only
      rw [add_sub_right_comm, (hg.periodic _).2]
  · simp only [hG]
    have hI : Integrable (Function.uncurry fun y z => g (y - z) * kerP N m z (siteEmb i))
        ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
      lw_int2 (hFm (siteEmb i)) (hFb (siteEmb i))
    rw [integral_integral_swap hI]
    simp_rw [integral_mul_const, hgsub, one_mul]
    exact lw_P_mass N m _
  · simp only [hG]
    set H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
      g (p.1 - p.2) * |kerP N m p.2 (siteEmb i) - kerP N m p.2 (siteEmb k)| with hH
    have hHi : Integrable H ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
      lw_int2 ((hg.meas.comp (measurable_fst.sub measurable_snd)).mul
        (continuous_abs.measurable.comp (((lw_P_meas1 N m _).comp measurable_snd).sub
          ((lw_P_meas1 N m _).comp measurable_snd)))) (C := C₀ / L ^ 2 * (B + B)) fun p => by
        simp only [hH]
        rw [abs_mul, abs_abs]
        exact mul_le_mul (hgb _) ((abs_sub _ _).trans (add_le_add (hB _ _) (hB _ _)))
          (abs_nonneg _) hC0
    have hpt : ∀ y, |(∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i)) -
        ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb k)| ≤
        ∫ z in torusBox N, H (y, z) := by
      intro y
      rw [← integral_sub (hsec _ y) (hsec _ y)]
      refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hH]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hg.nonneg _)]
    have hδ0 : 0 ≤ min 1 (‖siteVec N i - siteVec N k‖ / 2 ^ m) :=
      le_min zero_le_one (by positivity)
    calc ∫ y in torusBox N, |(∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb i)) -
          ∫ z in torusBox N, g (y - z) * kerP N m z (siteEmb k)|
        ≤ ∫ y in torusBox N, ∫ z in torusBox N, H (y, z) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) hHi.integral_prod_left
            (ae_of_all _ hpt)
      _ = ∫ z in torusBox N, ∫ y in torusBox N, H (y, z) := integral_integral_swap hHi
      _ = ∫ z in torusBox N, |kerP N m z (siteEmb i) - kerP N m z (siteEmb k)| := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [hH]
          rw [integral_mul_const, hgsub, one_mul]
      _ ≤ 2 * min 1 (‖siteVec N i - siteVec N k‖ / 2 ^ m) := lw_P_l1 N m _ _
      _ ≤ 15 * min 1 (‖siteVec N i - siteVec N k‖ / 2 ^ m) := by nlinarith

/-! ### The one-sided weight and the feed -/

/-- The one-sided weight has the energy of the symmetric weight for a symmetric matrix
(§43.2.1). -/
theorem oneWeight_energy {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} (hS : Sᵀ = S)
    (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (s : ℝ) (y : ℝ × ℝ) :
    wEnergy S (oneWeight ψ b G s y) = wEnergy S (symWeight ψ b G s y) := by
  have hW : ∀ i k, scatW S k i = scatW S i k := by
    intro i k
    have h1 : (S - 1)ᵀ = S - 1 := by rw [transpose_sub, transpose_one, hS]
    have h2 : (S - 1) k i = (S - 1) i k := by
      rw [← h1, transpose_apply, h1]
    simp only [scatW, h2]
  set u : Site N → Site N → ℝ := fun i k => profU ψ (b s) ‖siteVec N i - siteVec N k‖ with hu
  have hr : ∀ i k, u k i = u i k := fun i k => by simp only [hu, norm_sub_rev]
  have key : ∑ i, ∑ k, scatW S i k * (u i k * G y k) = ∑ i, ∑ k, scatW S i k * (G y i * u i k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hW i k, hr i k]
    ring
  have e : ∀ i k, scatW S i k * symWeight ψ b G s y i k =
      1 / 2 * (scatW S i k * (G y i * u i k)) + 1 / 2 * (scatW S i k * (u i k * G y k)) := by
    intro i k
    simp only [symWeight, hu]
    ring
  unfold wEnergy
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, key]
  simp only [oneWeight, hu]
  ring

/-- The losses of the one-sided weight are at most twice those of the symmetric weight
(§43.2.1). -/
theorem lossP_oneWeight_le {N : ℕ} [NeZero N] (A : ℝ) (S : Matrix (Site N) (Site N) ℂ)
    {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) (b : ℝ → ℝ) {G : ℝ × ℝ → Site N → ℝ}
    (hG : ∀ y i, 0 ≤ G y i) (s : ℝ) (y : ℝ × ℝ) :
    lossP A S (oneWeight ψ b G s y) ≤ 2 * lossP A S (symWeight ψ b G s y) := by
  have hu : ∀ i k : Site N, 0 ≤ profU ψ (b s) ‖siteVec N i - siteVec N k‖ := fun i k => by
    unfold profU
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (hψ _)
    · exact le_rfl
  have hle : ∀ i k, oneWeight ψ b G s y i k ≤ 2 * symWeight ψ b G s y i k := by
    intro i k
    unfold oneWeight symWeight
    nlinarith [mul_nonneg (hu i k) (hG y k)]
  have hmono : lossP A S (oneWeight ψ b G s y) ≤
      lossP A S (fun i k => 2 * symWeight ψ b G s y i k) := by
    unfold lossP
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun k _ => ?_
    have hα : 0 ≤ scatAlpha S j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP : ∀ a, 0 ≤ scatP S j a := fun a => div_nonneg (sq_nonneg _) hα
    have hc : 0 ≤ scatAlpha S j * scatP S j i * scatP S j k :=
      mul_nonneg (mul_nonneg hα (hP i)) (hP k)
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact add_le_add (mul_le_mul_of_nonneg_right (hle i k) Real.posLog_nonneg)
      (mul_le_mul_of_nonneg_right (hle i j) Real.posLog_nonneg)
  refine hmono.trans (le_of_eq ?_)
  unfold lossP
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `ω_j ≤ 1`, so `𝒥 ≤ Σ_j |μ_j| d_j`, the integrand of (41.9). -/
theorem Experiment.feedJ_le (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (w : e.Sample)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    e.feedJ w A y ≤ ∑ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i := by
  unfold Experiment.feedJ
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : 0 ≤ siteEnergy (e.state w A y) i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (by rw [← siteVec_dist_sq]; positivity)
  have hω : copyOmega e.τ (e.closed A) i ≤ 1 := by
    unfold copyOmega copyP copyT
    have hβ : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have hn : (0 : ℝ) ≤ (openCount (e.closed A) i : ℝ) := Nat.cast_nonneg _
    rcases (add_nonneg hτ0 (mul_nonneg hβ hn)).eq_or_lt with h | h
    · rw [← h, div_zero, mul_zero]
      exact zero_le_one
    · rw [mul_div_assoc', div_le_one h]
      nlinarith
  have hm : 0 ≤ ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i :=
    mul_nonneg (norm_nonneg _) hd
  calc copyOmega e.τ (e.closed A) i * ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i
      = copyOmega e.τ (e.closed A) i * (‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) := by
        ring
    _ ≤ 1 * (‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i) :=
        mul_le_mul_of_nonneg_right hω hm
    _ = ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i := one_mul _

end Anderson2D.Variation
