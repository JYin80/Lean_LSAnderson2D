module

public import Anderson2D.Profiles.EntropyLink
public import Anderson2D.Profiles.SpatialTest
public import Anderson2D.Profiles.Retained

/-!
# Kernels and centroids for clipping on weak links, §43.3.1–§43.3.2

The kernel `g = λ_{L₀} ∗ π`, the profile weight, the spread `V`, the test `Z` and the error of
§43.3.1, the convolution bound (43.23), the centre mass and the centroid comparisons, and the
spread and error bounds (43.24)–(43.26).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Kernel

open scoped Classical

/-- `g = λ_{L₀} ∗ π` of §43.3.1. -/
def clipG (N : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)) (z : ℝ × ℝ) : ℝ :=
  ∫ a, stageG N L₀ (z - a) ∂π

/-- `ψ_s(r) = ψ(log₂ r − b)` for `r > 0` and `ψ_s(0) = 0`, (43.21). -/
def profPsi (ψ : ℝ → ℝ) (b r : ℝ) : ℝ := if 0 < r then ψ (Real.logb 2 r - b) else 0

/-- The ordered weight `v_{ik} = g_i w(r_{ik}) 1_{r_{ik} ≤ L₀/2}` of §43.3.2
at the centre `y`, with `g_i = G y i`. -/
def clipV {N : ℕ} (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : ℝ :=
  if ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2 then
    G y i * profU ψ (b s) ‖siteVec N i - siteVec N k‖
  else 0

/-- The weighted tagged centroid `Z'_{ψ,≥}` of §43.3.1: rows with physical
`e_j ≥ r_*²`, weight `Σ_i P_{ji} ψ_s(r_{ij})`, and `α_j |Σ_k P_{jk}(X'_k − X'_j)|²` in the test
`X'_{m,y}`. -/
def clipZ (N : ℕ) [NeZero N] (m : ℕ) (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ)
    (S : Matrix (Site N) (Site N) ℂ) (ψ : ℝ → ℝ) (bs rs : ℝ) : ℝ :=
  testAt N m g y fun f => ∑ j ∈ Finset.univ.filter
      (fun j => rs ^ 2 ≤ rowEn (scatW S) (siteVec N) j / scatAlpha S j),
    (∑ i, scatP S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * rowZ (scatW S) f j

/-- The nonnegative spatial error of §43.3.2: `Δ Σ_j g_j d_j`, the replacements
`v ↦ g_j w` of (43.25) on a triangle, and the differences `|g_i − g_j| w` of
(43.26) against the lengths of the triangle and the row moments `E_i`, `E_j`. -/
def clipErr {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (ψ b : ℝ → ℝ)
    (G : ℝ × ℝ → Site N → ℝ) (L₀ s Δ : ℝ) (y : ℝ × ℝ) : ℝ :=
  let r : Site N → Site N → ℝ := fun i k => ‖siteVec N i - siteVec N k‖
  let w : ℝ → ℝ := profU ψ (b s)
  let v := clipV ψ b G L₀ s y
  let E : Site N → ℝ := fun i => (∑ k, scatP S i k * w (r i k))
  Δ * (∑ j, G y j * rowEn (scatW S) (siteVec N) j) +
    (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
      (|v i k - G y j * w (r i k)| + |v i j - G y j * w (r i j)| +
        |v j k - G y j * w (r j k)| + |G y i - G y j| * (w (r i j) + w (r j k) + w (r i k)))) +
    ∑ i, ∑ j, scatW S i j * |G y i - G y j| * (E i + E j)

/-! ### Chord geometry on the continuous torus -/

private theorem ck_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- `‖X_x − X_y‖² = ‖X_{x−y} − X_0‖²`. -/
private theorem ck_chord_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := ck_chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := ck_chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

/-- `‖X_{x−y} − X_0‖ = ‖X_x − X_y‖`. -/
private theorem ck_chord_sub (N : ℕ) (x y : ℝ × ℝ) :
    ‖chordVec N (x - y) - chordVec N 0‖ = ‖chordVec N x - chordVec N y‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (ck_chord_sub_sq N x y).symm

/-- The chord distance is translation invariant. -/
private theorem ck_chord_shift (N : ℕ) (x y t : ℝ × ℝ) :
    ‖chordVec N (x + t) - chordVec N (y + t)‖ = ‖chordVec N x - chordVec N y‖ := by
  rw [← ck_chord_sub, ← ck_chord_sub N x y, show x + t - (y + t) = x - y by abel]

private theorem ck_chord_per1 (N : ℕ) [NeZero N] (x : ℝ × ℝ) :
    chordVec N (x + ((N : ℝ), 0)) = chordVec N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (x.1 + N) / N = 2 * Real.pi * x.1 / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, Prod.fst_add, Prod.snd_add, add_zero, h, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private theorem ck_chord_per2 (N : ℕ) [NeZero N] (x : ℝ × ℝ) :
    chordVec N (x + (0, (N : ℝ))) = chordVec N x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (x.2 + N) / N = 2 * Real.pi * x.2 / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, Prod.fst_add, Prod.snd_add, add_zero, h, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

private theorem ck_chord_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

/-- The squared chord coordinates of `X_x − X_0`, one per coordinate. -/
private theorem ck_chord_sq_zero (N : ℕ) (x : ℝ × ℝ) :
    ‖chordVec N x - chordVec N 0‖ ^ 2 = sphere_chordE N x.1 + sphere_chordE N x.2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
    Matrix.tail_cons, sphere_chordE]
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.1 / N)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * x.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

private theorem ck_chordE_nonneg (N : ℕ) (t : ℝ) : 0 ≤ sphere_chordE N t := by
  unfold sphere_chordE
  have := Real.cos_le_one (2 * Real.pi * t / N)
  have : 0 ≤ 2 - 2 * Real.cos (2 * Real.pi * t / N) := by linarith
  positivity

/-- `e(t) ≤ 4t²`: the chord is at most the arc. -/
private theorem ck_chordE_le (N : ℕ) [NeZero N] (t : ℝ) : sphere_chordE N t ≤ 4 * t ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * t / N)
  unfold sphere_chordE
  have hq : 0 ≤ ((N : ℝ) / Real.pi) ^ 2 := by positivity
  calc ((N : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi * t / N))
      ≤ ((N : ℝ) / Real.pi) ^ 2 * (2 * Real.pi * t / N) ^ 2 := by
        gcongr
        linarith
    _ = 4 * t ^ 2 := by
        field_simp
        ring

/-- `e(t) ≤ 4 (N/π)²`. -/
private theorem ck_chordE_le' (N : ℕ) (t : ℝ) :
    sphere_chordE N t ≤ 4 * ((N : ℝ) / Real.pi) ^ 2 := by
  unfold sphere_chordE
  have := Real.neg_one_le_cos (2 * Real.pi * t / N)
  have hq : 0 ≤ ((N : ℝ) / Real.pi) ^ 2 := by positivity
  nlinarith

private theorem ck_chordE_eq_sin (N : ℕ) (t : ℝ) :
    sphere_chordE N t = 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * t / N) ^ 2 := by
  unfold sphere_chordE
  rw [show 2 * Real.pi * t / N = 2 * (Real.pi * t / N) by ring, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * t / N)
  linear_combination (-4 * ((N : ℝ) / Real.pi) ^ 2) * this

/-- Jordan's inequality for the chord: `e(u) ≥ 16u²/π²` for `0 ≤ u ≤ N/2`. -/
private theorem ck_chordE_ge_aux (N : ℕ) [NeZero N] {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ N / 2) :
    16 / Real.pi ^ 2 * u ^ 2 ≤
      4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  have hz0 : 0 ≤ Real.pi * u / N := by positivity
  have hz1 : Real.pi * u / N ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hj := Real.mul_le_sin hz0 hz1
  have h2 : 2 / Real.pi * (Real.pi * u / N) = 2 * u / N := by field_simp
  rw [h2] at hj
  have h0 : 0 ≤ 2 * u / N := by positivity
  have hsq : (2 * u / N) ^ 2 ≤ Real.sin (Real.pi * u / N) ^ 2 := pow_le_pow_left₀ h0 hj 2
  calc 16 / Real.pi ^ 2 * u ^ 2 = 4 * ((N : ℝ) / Real.pi) ^ 2 * (2 * u / N) ^ 2 := by
        field_simp
        ring
    _ ≤ 4 * ((N : ℝ) / Real.pi) ^ 2 * Real.sin (Real.pi * u / N) ^ 2 := by gcongr

/-- `e(t) ≥ 16 min(t, N − t)²/π²` on `[0, N]`. -/
private theorem ck_chordE_ge (N : ℕ) [NeZero N] {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ N) :
    16 / Real.pi ^ 2 * t ^ 2 ≤ sphere_chordE N t ∨
      16 / Real.pi ^ 2 * (N - t) ^ 2 ≤ sphere_chordE N t := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [ck_chordE_eq_sin]
  by_cases h : t ≤ N / 2
  · exact Or.inl (ck_chordE_ge_aux N ht0 h)
  · right
    have e : Real.sin (Real.pi * t / N) = Real.sin (Real.pi * (N - t) / N) := by
      rw [show Real.pi * (N - t) / N = Real.pi - Real.pi * t / N by field_simp, Real.sin_pi_sub]
    rw [e]
    exact ck_chordE_ge_aux N (by linarith) (by linarith)

/-- `‖X_x − X_0‖ ≤ N`. -/
private theorem ck_chord_le_N (N : ℕ) (x : ℝ × ℝ) : ‖chordVec N x - chordVec N 0‖ ≤ N := by
  have h := ck_chord_sq_zero N x
  have h1 := ck_chordE_le' N x.1
  have h2 := ck_chordE_le' N x.2
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq : 8 * ((N : ℝ) / Real.pi) ^ 2 ≤ (N : ℝ) ^ 2 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h9 : 9 ≤ Real.pi ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h9 (sq_nonneg (N : ℝ))]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hN two_ne_zero).1 ?_
  linarith

/-! ### Integrals over the fundamental domain `[0, N)²` -/

private theorem ck_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem ck_box_lt_top (N : ℕ) : volume (torusBox N) < ∞ := by
  rw [torusBox, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top

private theorem ck_box_fin (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) :=
  isFiniteMeasure_restrict.2 (ck_box_lt_top N).ne

private theorem ck_int {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : IntegrableOn f (torusBox N) :=
  haveI := ck_box_fin N
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC x))

private theorem ck_int2 {N : ℕ} {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ p, |F p| ≤ C) :
    Integrable F ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
  haveI := ck_box_fin N
  Integrable.of_bound hF.aestronglyMeasurable C
    (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hC p))

private theorem ck_cont_int {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem ck_ico_sub {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

/-- The integral over `[0, N)²` of a bounded measurable `N`-periodic function is invariant
under translation. -/
private theorem ck_box_sub {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hp : ∀ x, f (x + ((N : ℝ), 0)) = f x ∧ f (x + (0, (N : ℝ))) = f x)
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    ck_int (hf.comp (measurable_id.sub_const y)) fun x => hC _
  have i2 : IntegrableOn f (torusBox N) := ck_int hf hC
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        refine ck_ico_sub hN (fun b => f (a - y.1, b)) (fun b => ?_) y.2
        have := (hp (a - y.1, b)).2
        rwa [Prod.mk_add_mk, add_zero] at this
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) := by
        refine ck_ico_sub hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b)) (fun a => ?_) y.1
        refine integral_congr_ae (ae_of_all _ fun b => ?_)
        have := (hp (a, b)).1
        rwa [Prod.mk_add_mk, add_zero] at this

/-! ### The densities `λ_R` of (42.1) -/

private theorem ck_lamRaw_cont (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => lamRaw N R p.1 p.2 := by
  unfold lamRaw
  have := ck_chord_cont N
  refine continuous_const.div (by fun_prop) fun p => ?_
  have : 0 < 1 + ‖chordVec N p.1 - chordVec N p.2‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem ck_lamRaw_cont1 (N : ℕ) {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    Continuous fun x => lamRaw N R x y := by
  unfold lamRaw
  have := ck_chord_cont N
  refine continuous_const.div (by fun_prop) fun x => ?_
  have : 0 < 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem ck_lam_cont (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R p.1 p.2 :=
  continuous_const.mul (ck_lamRaw_cont N hR)

private theorem ck_lam_cont' {X : Type*} [TopologicalSpace X] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f g : X → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => sphereLam N s (f x) (g x) := by
  have h := (ck_lam_cont N hs).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

private theorem ck_stageG_cont (N : ℕ) {R : ℝ} (hR : 0 < R) : Continuous (stageG N R) :=
  ck_lam_cont' N hR continuous_id continuous_const

private theorem ck_lam_meas (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R p.1 p.2 :=
  (ck_lam_cont N hR).measurable

private theorem ck_lam_meas2 (N : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ × ℝ) :
    Measurable fun y => sphereLam N R x y :=
  (ck_lam_cont' N hR continuous_const continuous_id).measurable

/-- `λ_R^{raw}(x − y) = 4R²/(R² + ρ²)²` with `ρ = |X_x − X_y|`. -/
private theorem ck_lamRaw_eq (N : ℕ) {R : ℝ} (hR : R ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N R x y = 4 * R ^ 2 / (R ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2) ^ 2 := by
  have h2 : 0 < R ^ 2 := by positivity
  have h3 : 0 < R ^ 2 + ‖chordVec N x - chordVec N y‖ ^ 2 := by positivity
  unfold lamRaw
  field_simp

private theorem ck_lamRaw_nonneg (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) : 0 ≤ lamRaw N s x y := by
  unfold lamRaw
  positivity

private theorem ck_lam_le (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    sphereLam N R x y ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  unfold sphereLam lamRaw
  have h1 : 1 ≤ 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 :=
    le_add_of_nonneg_right (by positivity)
  have h2 : R ^ 2 ≤ R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2)
    (sq_nonneg _)

private theorem ck_lam_abs (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    |sphereLam N R x y| ≤ sphereC N R ^ 2 * (4 / R ^ 2) := by
  rw [abs_of_pos (sphereLam_pos N hR x y)]
  exact ck_lam_le N hR x y

private theorem ck_lam_shift (N : ℕ) (R : ℝ) (x y t : ℝ × ℝ) :
    sphereLam N R (x + t) (y + t) = sphereLam N R x y := by
  simp only [sphereLam, lamRaw, ck_chord_shift]

private theorem ck_lam_perL (N : ℕ) [NeZero N] (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R (x + ((N : ℝ), 0)) y = sphereLam N R x y ∧
      sphereLam N R (x + (0, (N : ℝ))) y = sphereLam N R x y := by
  simp only [sphereLam, lamRaw, ck_chord_per1, ck_chord_per2, and_self]

private theorem ck_lam_perR (N : ℕ) [NeZero N] (R : ℝ) (x y : ℝ × ℝ) :
    sphereLam N R x (y + ((N : ℝ), 0)) = sphereLam N R x y ∧
      sphereLam N R x (y + (0, (N : ℝ))) = sphereLam N R x y := by
  simp only [sphereLam, lamRaw, ck_chord_per1, ck_chord_per2, and_self]

/-- `λ_s^{raw}(x − y) = sphere_kap s ρ²`. -/
private theorem ck_lamRaw_eq_kap (N : ℕ) {s : ℝ} (hs : s ≠ 0) (x y : ℝ × ℝ) :
    lamRaw N s x y = sphere_kap s (‖chordVec N x - chordVec N y‖ ^ 2) := by
  rw [ck_lamRaw_eq N hs]
  rfl

private theorem ck_continuous_hmaj (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (sphere_hmaj N s) := by
  unfold sphere_hmaj
  refine Continuous.add ?_ ?_
  · exact continuous_const.div (by fun_prop) fun t => by positivity
  · exact continuous_const.div (by fun_prop) fun t => by positivity

private theorem ck_hmaj_nonneg (N : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  positivity

/-- `∫_0^N (s/(s² + κt²) + s/(s² + κ(N − t)²)) dt ≤ π²/4`. -/
private theorem ck_integral_hmaj_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t ≤ Real.pi ^ 2 / 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hπ := Real.pi_pos
  set F : ℝ → ℝ := fun t => Real.pi / 4 * (Real.arctan (4 * t / (Real.pi * s)) -
    Real.arctan (4 * ((N : ℝ) - t) / (Real.pi * s))) with hF
  have hd : ∀ t, HasDerivAt F (sphere_hmaj N s t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 4 * t / (Real.pi * s)) (4 * 1 / (Real.pi * s)) t :=
      ((hasDerivAt_id t).const_mul 4).div_const _
    have h2 : HasDerivAt (fun t : ℝ => 4 * ((N : ℝ) - t) / (Real.pi * s))
        (4 * (-1) / (Real.pi * s)) t :=
      (((hasDerivAt_id t).const_sub (N : ℝ)).const_mul 4).div_const _
    have := (h1.arctan.sub h2.arctan).const_mul (Real.pi / 4)
    convert this using 1
    unfold sphere_hmaj
    field_simp
    ring
  have hint : IntervalIntegrable (sphere_hmaj N s) volume 0 (N : ℝ) :=
    (ck_continuous_hmaj N hs).intervalIntegrable _ _
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hN.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  simp only [hF, sub_self, mul_zero, zero_div, Real.arctan_zero, sub_zero, zero_sub]
  have ha := Real.arctan_lt_pi_div_two (4 * N / (Real.pi * s))
  nlinarith

/-- `s/(s² + e(t)) ≤` the one-dimensional majorant on `[0, N]`. -/
private theorem ck_chord_frac_le (N : ℕ) [NeZero N] {s t : ℝ} (hs : 0 < s) (ht0 : 0 ≤ t)
    (ht : t ≤ N) : s / (s ^ 2 + sphere_chordE N t) ≤ sphere_hmaj N s t := by
  unfold sphere_hmaj
  have h1 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) := by positivity
  have h2 : 0 ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) := by positivity
  rcases ck_chordE_ge N ht0 ht with h | h
  · have : s / (s ^ 2 + sphere_chordE N t) ≤ s / (s ^ 2 + 16 / Real.pi ^ 2 * t ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith
  · have : s / (s ^ 2 + sphere_chordE N t) ≤
        s / (s ^ 2 + 16 / Real.pi ^ 2 * ((N : ℝ) - t) ^ 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)
    linarith

/-- `∫_{[0,N)²} λ_s^{raw} ≤ 64` for every `s > 0`. -/
private theorem ck_lamRaw_int_le (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    ∫ x in torusBox N, lamRaw N s x 0 ≤ 64 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hmeas := ck_box_meas N
  have hgi : Integrable (fun x : ℝ × ℝ => 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2))
      (volume.restrict (torusBox N)) :=
    ck_cont_int (by
      have := ck_continuous_hmaj N hs
      fun_prop)
  have hpt : ∀ x ∈ torusBox N,
      lamRaw N s x 0 ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
    intro x hx
    obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩⟩ := hx
    rw [ck_lamRaw_eq_kap N hs.ne', ck_chord_sq_zero]
    have e1 := ck_chordE_nonneg N x.1
    have e2 := ck_chordE_nonneg N x.2
    have f1 := ck_chord_frac_le N hs h10 h11.le
    have f2 := ck_chord_frac_le N hs h20 h21.le
    have hk : sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2) ≤
        4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := by
      unfold sphere_kap
      rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : (s ^ 2 + sphere_chordE N x.1) * (s ^ 2 + sphere_chordE N x.2) ≤
          (s ^ 2 + (sphere_chordE N x.1 + sphere_chordE N x.2)) ^ 2 := by
        nlinarith [mul_nonneg e1 e2, sq_nonneg s]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * s ^ 2)]
    calc sphere_kap s (sphere_chordE N x.1 + sphere_chordE N x.2)
        ≤ 4 * (s / (s ^ 2 + sphere_chordE N x.1) * (s / (s ^ 2 + sphere_chordE N x.2))) := hk
      _ ≤ 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) := by
        gcongr
        · exact ck_hmaj_nonneg N hs _
  have hle := integral_mono_of_nonneg (ae_of_all _ fun x => ck_lamRaw_nonneg N s x 0) hgi
    (ae_restrict_of_forall_mem hmeas hpt)
  have hprod : ∫ x in torusBox N, 4 * (sphere_hmaj N s x.1 * sphere_hmaj N s x.2) =
      4 * ((∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) *
        ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t) := by
    rw [integral_const_mul, torusBox, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul]
  have hI := ck_integral_hmaj_le N hs
  have hI0 : 0 ≤ ∫ t in Set.Ico 0 (N : ℝ), sphere_hmaj N s t :=
    setIntegral_nonneg measurableSet_Ico fun t _ => ck_hmaj_nonneg N hs t
  have hπ2 : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith
  rw [hprod] at hle
  nlinarith [mul_le_mul hI hI hI0 (by positivity)]

/-- `∫_{[0,N)²} λ_s^{raw}(x − y) dx = c_s^{−2}`. -/
private theorem ck_integral_lamRaw (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) (y : ℝ × ℝ) :
    ∫ x in torusBox N, lamRaw N s x y = (sphereC N s ^ 2)⁻¹ := by
  have h1 := sphereLam_integral N hs y
  simp only [sphereLam] at h1
  rw [integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- `c_s² ≥ 1/64` for every `s > 0`. -/
private theorem ck_c_sq_ge (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 < s) :
    1 / 64 ≤ sphereC N s ^ 2 := by
  have h1 := ck_lamRaw_int_le N hs
  rw [ck_integral_lamRaw N hs] at h1
  have hc : 0 < sphereC N s ^ 2 := by
    have := sphereLam_pos N hs 0 0
    unfold sphereLam at this
    have h0 := ck_lamRaw_nonneg N s 0 0
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (sphereC N s)]
  rw [inv_le_comm₀ hc (by norm_num)] at h1
  linarith

/-- `stageG N s z = c_s² · 4s²/(s² + ρ²)²` with `ρ = |X_z − X_0|`. -/
private theorem ck_stageG_eq (N : ℕ) {s : ℝ} (hs : s ≠ 0) (z : ℝ × ℝ) :
    stageG N s z =
      sphereC N s ^ 2 * (4 * s ^ 2 / (s ^ 2 + ‖chordVec N z - chordVec N 0‖ ^ 2) ^ 2) := by
  unfold stageG sphereLam
  rw [ck_lamRaw_eq N hs]

/-- `λ_s(x − y) = stageG N s (y − x)`. -/
private theorem ck_lam_eq_stageG' (N : ℕ) (s : ℝ) (x y : ℝ × ℝ) :
    sphereLam N s x y = stageG N s (y - x) := by
  unfold stageG sphereLam lamRaw
  rw [ck_chord_sub, norm_sub_rev]


/-! ### The convolution bound (43.23) -/

/-- The dyadic cover of the first moment of the profile `4s²/(s² + t²)²`. -/
private theorem ck_dyadic {s : ℝ} (hs : 0 < s) : ∀ (K : ℕ) {t : ℝ}, 0 ≤ t → t ≤ 2 ^ K * s →
    t * (4 * s ^ 2 / (s ^ 2 + t ^ 2) ^ 2) ≤
      32 * ∑ k ∈ Finset.range (K + 1),
        s * (1 / 2) ^ k * (4 * (2 ^ k * s) ^ 2 / ((2 ^ k * s) ^ 2 + t ^ 2) ^ 2) := by
  intro K
  induction K with
  | zero =>
    intro t ht0 htK
    simp only [pow_zero, one_mul, zero_add, Finset.sum_range_one, mul_one] at htK ⊢
    have h0 : 0 ≤ 4 * s ^ 2 / (s ^ 2 + t ^ 2) ^ 2 := by positivity
    nlinarith
  | succ K ih =>
    intro t ht0 htK
    rw [Finset.sum_range_succ, mul_add]
    have hlast : 0 ≤ s * (1 / 2) ^ (K + 1) *
        (4 * (2 ^ (K + 1) * s) ^ 2 / ((2 ^ (K + 1) * s) ^ 2 + t ^ 2) ^ 2) := by positivity
    have hsum : 0 ≤ ∑ k ∈ Finset.range (K + 1),
        s * (1 / 2) ^ k * (4 * (2 ^ k * s) ^ 2 / ((2 ^ k * s) ^ 2 + t ^ 2) ^ 2) :=
      Finset.sum_nonneg fun k _ => by positivity
    by_cases hc : t ≤ 2 ^ K * s
    · have := ih ht0 hc
      linarith
    · push Not at hc
      set S : ℝ := 2 ^ (K + 1) * s with hSdef
      have hS2 : S = 2 * (2 ^ K * s) := by rw [hSdef, pow_succ]; ring
      have hS0 : 0 < S := by positivity
      have ht : 0 < t := lt_of_le_of_lt (by positivity) hc
      have hSt : S < 2 * t := by rw [hS2]; linarith
      have hco : s * (1 / 2) ^ (K + 1) = s ^ 2 / S := by
        rw [hSdef, one_div, inv_pow]
        field_simp
      rw [hco]
      have hS3 : S ^ 3 ≤ 8 * t ^ 3 := by
        have := pow_le_pow_left₀ hS0.le hSt.le 3
        nlinarith
      have ht4 : t ^ 4 ≤ (s ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg t]
      have h1 : t * (4 * s ^ 2 / (s ^ 2 + t ^ 2) ^ 2) ≤ 32 * s ^ 2 / S ^ 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hst : 0 ≤ s ^ 2 * t := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hS3 (by positivity : (0 : ℝ) ≤ 4 * s ^ 2 * t),
          mul_le_mul_of_nonneg_left ht4 (by positivity : (0 : ℝ) ≤ 32 * s ^ 2)]
      have hden : (S ^ 2 + t ^ 2) ^ 2 ≤ 4 * S ^ 4 := by
        have htS : t ≤ S := htK
        have : t ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ ht.le htS 2
        nlinarith [sq_nonneg (S ^ 2 + t ^ 2), sq_nonneg S]
      have h2 : 32 * s ^ 2 / S ^ 3 ≤ 32 * (s ^ 2 / S * (4 * S ^ 2 / (S ^ 2 + t ^ 2) ^ 2)) := by
        rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 32 * s ^ 2 * S),
          sq_nonneg s]
      linarith

/-- The first moment `∫ |X_z − X_0| λ_u(z) dz ≤ 65536 u` for `1 ≤ u ≤ N`. -/
private theorem ck_moment (N : ℕ) [NeZero N] {u : ℝ} (hu : 1 ≤ u) (huN : u ≤ N) :
    ∫ z in torusBox N, ‖chordVec N z - chordVec N 0‖ * stageG N u z ≤ 65536 * u := by
  have hu0 : 0 < u := by linarith
  have hρc : Continuous fun z : ℝ × ℝ => ‖chordVec N z - chordVec N 0‖ :=
    ((ck_chord_cont N).sub continuous_const).norm
  have hlc : ∀ k : ℕ, Continuous fun z : ℝ × ℝ => lamRaw N (2 ^ k * u) z 0 := fun k =>
    ck_lamRaw_cont1 N (by positivity) 0
  set F : ℝ × ℝ → ℝ := fun z =>
    512 * ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k * lamRaw N (2 ^ k * u) z 0 with hF
  have hpt : ∀ z, ‖chordVec N z - chordVec N 0‖ * stageG N u z ≤ F z := by
    intro z
    have hc := sphere_c_sq_le N hu0 huN
    have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hK : ‖chordVec N z - chordVec N 0‖ ≤ 2 ^ N * u :=
      (ck_chord_le_N N z).trans (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) N])
    have hd := ck_dyadic hu0 N (norm_nonneg _) hK
    have hsum : ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k * lamRaw N (2 ^ k * u) z 0 =
        ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k * (4 * (2 ^ k * u) ^ 2 /
          ((2 ^ k * u) ^ 2 + ‖chordVec N z - chordVec N 0‖ ^ 2) ^ 2) :=
      Finset.sum_congr rfl fun k _ => by rw [ck_lamRaw_eq N (by positivity)]
    change _ ≤ 512 * ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k * lamRaw N (2 ^ k * u) z 0
    rw [hsum, ck_stageG_eq N hu0.ne']
    set X := ‖chordVec N z - chordVec N 0‖ *
        (4 * u ^ 2 / (u ^ 2 + ‖chordVec N z - chordVec N 0‖ ^ 2) ^ 2) with hXdef
    have hA : 0 ≤ X := by positivity
    calc ‖chordVec N z - chordVec N 0‖ * (sphereC N u ^ 2 *
          (4 * u ^ 2 / (u ^ 2 + ‖chordVec N z - chordVec N 0‖ ^ 2) ^ 2))
        = sphereC N u ^ 2 * X := by rw [hXdef]; ring
      _ ≤ 16 * X := mul_le_mul_of_nonneg_right hc hA
      _ ≤ _ := by linarith
  have hFi : Integrable F (volume.restrict (torusBox N)) :=
    ck_cont_int (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (hlc k)))
  have hle : ∫ z in torusBox N, ‖chordVec N z - chordVec N 0‖ * stageG N u z ≤
      ∫ z in torusBox N, F z :=
    integral_mono (ck_cont_int (hρc.mul (ck_stageG_cont N hu0))) hFi hpt
  have hFI : ∫ z in torusBox N, F z =
      512 * ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k *
        ∫ z in torusBox N, lamRaw N (2 ^ k * u) z 0 := by
    simp only [hF]
    rw [integral_const_mul, integral_finsetSum _ fun k _ =>
      Integrable.const_mul (ck_cont_int (hlc k)) _]
    simp only [integral_const_mul]
  have hb : ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k *
      ∫ z in torusBox N, lamRaw N (2 ^ k * u) z 0 ≤
      ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k * 64 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (ck_lamRaw_int_le N (by positivity)) (by positivity)
  have hg : ∑ k ∈ Finset.range (N + 1), u * (1 / 2) ^ k * 64 ≤ 128 * u := by
    have := sum_geometric_two_le (N + 1)
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    nlinarith
  linarith

/-- Near region of (43.23): `(v² + r²)² ≤ (1 + 12t/v)(v² + ρ'²)²` for `r ≤ ρ' + t`,
`4t ≤ r + v`. -/
private theorem ck_near {v r t ρ' : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (htri : r ≤ ρ' + t) (hnear : 4 * t ≤ r + v) :
    (v ^ 2 + r ^ 2) ^ 2 ≤ (1 + 12 * t / v) * (v ^ 2 + ρ' ^ 2) ^ 2 := by
  set D := v ^ 2 + ρ' ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have h1 : r ^ 2 ≤ ρ' ^ 2 + 2 * r * t := by
    by_cases hrt : r ≤ t
    · nlinarith
    · push Not at hrt
      have : r - t ≤ ρ' := by linarith
      have : (r - t) ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      nlinarith
  have h2 : r * v ≤ D := by
    by_cases hrv : r ≤ v
    · nlinarith
    · push Not at hrv
      have : r / 2 ≤ ρ' := by linarith
      have : (r / 2) ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      nlinarith [sq_nonneg (v - r / 2)]
  have h3 : 2 * r * t ≤ 4 * D := by
    by_cases hrv : r ≤ v
    · nlinarith
    · push Not at hrv
      have : r / 2 ≤ ρ' := by linarith
      have : (r / 2) ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      nlinarith
  have hA : v ^ 2 + r ^ 2 ≤ D + 2 * r * t := by linarith
  have hA2 : (v ^ 2 + r ^ 2) ^ 2 ≤ (D + 2 * r * t) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  have hrt0 : 0 ≤ 2 * r * t := by positivity
  have h4 : (D + 2 * r * t) ^ 2 ≤ D ^ 2 + 12 * r * t * D := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hrt0]
  have h5 : 12 * r * t * D ≤ 12 * t * D ^ 2 / v := by
    rw [le_div_iff₀ hv]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 12 * t * D)]
  have h6 : (1 + 12 * t / v) * D ^ 2 = D ^ 2 + 12 * t * D ^ 2 / v := by ring
  rw [h6]
  linarith

/-- Far region of (43.23): `4u²/(u² + t²)² ≤ 256 (u/v) · 4v²/(v² + r²)²` for `r + v < 4t`. -/
private theorem ck_far {u v t r : ℝ} (hu : 0 < u) (huv : u ≤ v) (hr : 0 ≤ r)
    (hfar : r + v < 4 * t) :
    4 * u ^ 2 / (u ^ 2 + t ^ 2) ^ 2 ≤ 256 * (u / v) * (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have ht : 0 < t := by linarith
  have hq : v ^ 2 + r ^ 2 ≤ 16 * t ^ 2 := by nlinarith
  have hq2 : (v ^ 2 + r ^ 2) ^ 2 ≤ 256 * t ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hq 2
    nlinarith
  have hden : t ^ 4 ≤ (u ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg t]
  have e : 256 * (u / v) * (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2) =
      1024 * u * v / (v ^ 2 + r ^ 2) ^ 2 := by
    field_simp
    ring
  rw [e]
  calc 4 * u ^ 2 / (u ^ 2 + t ^ 2) ^ 2 ≤ 4 * u ^ 2 / t ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ 1024 * u * v / (v ^ 2 + r ^ 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have huv2 : u ^ 2 ≤ u * v := by nlinarith
        nlinarith [mul_le_mul huv2 hq2 (by positivity) (by positivity)]

/-- (43.23): `λ_u ∗ λ_v ≤ (1 + C u/v) λ_v` for `1 ≤ u ≤ v ≤ N`. -/
theorem lam_conv_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (u v : ℝ), 1 ≤ u → u ≤ v →
    v ≤ N → ∀ x : ℝ × ℝ,
      ∫ z in torusBox N, stageG N u z * stageG N v (x - z) ≤ (1 + C * u / v) * stageG N v x := by
  refine ⟨1048576, by norm_num, fun N _ u v hu huv hvN x => ?_⟩
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have huN : u ≤ N := huv.trans hvN
  set r := ‖chordVec N x - chordVec N 0‖ with hr
  set Lx := stageG N v x with hLx
  have hLx0 : 0 ≤ Lx := (sphereLam_pos N hv0 x 0).le
  have hpt : ∀ z, stageG N u z * stageG N v (x - z) ≤
      Lx * (stageG N u z + 12 / v * (‖chordVec N z - chordVec N 0‖ * stageG N u z) +
        262144 * (u / v) * stageG N v (x - z)) := by
    intro z
    have huz : 0 ≤ stageG N u z := (sphereLam_pos N hu0 z 0).le
    have hvxz : 0 ≤ stageG N v (x - z) := (sphereLam_pos N hv0 (x - z) 0).le
    have ht0 : 0 ≤ ‖chordVec N z - chordVec N 0‖ := norm_nonneg _
    have hρ' : ‖chordVec N (x - z) - chordVec N 0‖ = ‖chordVec N x - chordVec N z‖ :=
      ck_chord_sub N x z
    have htri : r ≤ ‖chordVec N x - chordVec N z‖ + ‖chordVec N z - chordVec N 0‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    by_cases hnear : 4 * ‖chordVec N z - chordVec N 0‖ ≤ r + v
    · have hn := ck_near hv0 (norm_nonneg _) ht0 htri hnear
      have hcmp : stageG N v (x - z) ≤ (1 + 12 * ‖chordVec N z - chordVec N 0‖ / v) * Lx := by
        rw [hLx, ck_stageG_eq N hv0.ne', ck_stageG_eq N hv0.ne', hρ', ← hr]
        have hq : 4 * v ^ 2 / (v ^ 2 + ‖chordVec N x - chordVec N z‖ ^ 2) ^ 2 ≤
            (1 + 12 * ‖chordVec N z - chordVec N 0‖ / v) * (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2) := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 4 * v ^ 2)]
        calc sphereC N v ^ 2 * (4 * v ^ 2 / (v ^ 2 + ‖chordVec N x - chordVec N z‖ ^ 2) ^ 2)
            ≤ sphereC N v ^ 2 * ((1 + 12 * ‖chordVec N z - chordVec N 0‖ / v) *
              (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2)) := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
          _ = _ := by ring
      have h3 : 0 ≤ Lx * (262144 * (u / v) * stageG N v (x - z)) := by positivity
      calc stageG N u z * stageG N v (x - z)
          ≤ stageG N u z * ((1 + 12 * ‖chordVec N z - chordVec N 0‖ / v) * Lx) :=
            mul_le_mul_of_nonneg_left hcmp huz
        _ = Lx * (stageG N u z + 12 / v * (‖chordVec N z - chordVec N 0‖ * stageG N u z)) := by
            ring
        _ ≤ _ := by nlinarith
    · push Not at hnear
      have hcmp : stageG N u z ≤ 262144 * (u / v) * Lx := by
        rw [hLx, ck_stageG_eq N hu0.ne', ck_stageG_eq N hv0.ne', ← hr]
        have hf := ck_far hu0 huv (norm_nonneg _) hnear
        have hcu := sphere_c_sq_le N hu0 huN
        have hcv := ck_c_sq_ge N hv0
        have hX : 0 ≤ 4 * u ^ 2 / (u ^ 2 + ‖chordVec N z - chordVec N 0‖ ^ 2) ^ 2 := by
          positivity
        have hY : 0 ≤ 4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2 := by positivity
        have huv0 : 0 ≤ u / v := by positivity
        calc sphereC N u ^ 2 * (4 * u ^ 2 / (u ^ 2 + ‖chordVec N z - chordVec N 0‖ ^ 2) ^ 2)
            ≤ 16 * (256 * (u / v) * (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2)) :=
              mul_le_mul hcu hf hX (by norm_num)
          _ = 262144 * (u / v) * (1 / 64 * (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2)) := by ring
          _ ≤ 262144 * (u / v) * (sphereC N v ^ 2 * (4 * v ^ 2 / (v ^ 2 + r ^ 2) ^ 2)) := by
              gcongr
      have h1 : 0 ≤ Lx * (stageG N u z + 12 / v *
          (‖chordVec N z - chordVec N 0‖ * stageG N u z)) := by positivity
      calc stageG N u z * stageG N v (x - z)
          ≤ 262144 * (u / v) * Lx * stageG N v (x - z) :=
            mul_le_mul_of_nonneg_right hcmp hvxz
        _ = Lx * (262144 * (u / v) * stageG N v (x - z)) := by ring
        _ ≤ _ := by nlinarith
  have iA : Integrable (fun z => stageG N u z) (volume.restrict (torusBox N)) :=
    ck_cont_int (ck_stageG_cont N hu0)
  have iB : Integrable (fun z => ‖chordVec N z - chordVec N 0‖ * stageG N u z)
      (volume.restrict (torusBox N)) :=
    ck_cont_int ((((ck_chord_cont N).sub continuous_const).norm).mul (ck_stageG_cont N hu0))
  have iC : Integrable (fun z => stageG N v (x - z)) (volume.restrict (torusBox N)) :=
    ck_cont_int ((ck_stageG_cont N hv0).comp (continuous_const.sub continuous_id))
  have iL : Integrable (fun z => stageG N u z * stageG N v (x - z))
      (volume.restrict (torusBox N)) :=
    ck_cont_int ((ck_stageG_cont N hu0).mul
      ((ck_stageG_cont N hv0).comp (continuous_const.sub continuous_id)))
  have e1 : Integrable (fun z => stageG N u z + 12 / v *
      (‖chordVec N z - chordVec N 0‖ * stageG N u z)) (volume.restrict (torusBox N)) :=
    iA.add (iB.const_mul _)
  have e2 : Integrable (fun z => 262144 * (u / v) * stageG N v (x - z))
      (volume.restrict (torusBox N)) := iC.const_mul _
  have e3 : Integrable (fun z => Lx * (stageG N u z + 12 / v *
      (‖chordVec N z - chordVec N 0‖ * stageG N u z) + 262144 * (u / v) * stageG N v (x - z)))
      (volume.restrict (torusBox N)) := (e1.add e2).const_mul Lx
  have hle := integral_mono iL e3 hpt
  have hI : ∫ z in torusBox N, Lx * (stageG N u z + 12 / v *
      (‖chordVec N z - chordVec N 0‖ * stageG N u z) + 262144 * (u / v) * stageG N v (x - z)) =
      Lx * ((∫ z in torusBox N, stageG N u z) + 12 / v *
        (∫ z in torusBox N, ‖chordVec N z - chordVec N 0‖ * stageG N u z) +
        262144 * (u / v) * ∫ z in torusBox N, stageG N v (x - z)) := by
    rw [integral_const_mul, integral_add e1 e2, integral_add iA (iB.const_mul _),
      integral_const_mul, integral_const_mul]
  have hA1 : ∫ z in torusBox N, stageG N u z = 1 := sphereLam_integral N hu0 0
  have hC1 : ∫ z in torusBox N, stageG N v (x - z) = 1 := by
    simp_rw [← ck_lam_eq_stageG']
    exact sphereLam_integral N hv0 x
  have hB := ck_moment N hu huN
  rw [hI, hA1, hC1] at hle
  have hB' : 12 / v * ∫ z in torusBox N, ‖chordVec N z - chordVec N 0‖ * stageG N u z ≤
      786432 * u / v := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hv0]
    linarith
  have hfin : 1 + 12 / v * (∫ z in torusBox N, ‖chordVec N z - chordVec N 0‖ * stageG N u z) +
      262144 * (u / v) * 1 ≤ 1 + 1048576 * u / v := by
    have : 262144 * (u / v) * 1 = 262144 * u / v := by ring
    rw [this]
    have : 1048576 * u / v = 786432 * u / v + 262144 * u / v := by ring
    linarith
  calc _ ≤ _ := hle
    _ ≤ Lx * (1 + 1048576 * u / v) := mul_le_mul_of_nonneg_left hfin hLx0
    _ = _ := by ring

/-! ### The kernels `P_n` of §42.1 -/

private theorem ck_two_pos (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity

private theorem ck_P_meas (N : ℕ) : ∀ n,
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2
  | 0 => ck_lam_meas N one_pos
  | n + 1 => by
    have hF : StronglyMeasurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 * kerP N n q.2 q.1.2 :=
      (((ck_lam_meas N (ck_two_pos (n + 1))).comp
        (measurable_fst.fst.prodMk measurable_snd)).mul
        ((ck_P_meas N n).comp (measurable_snd.prodMk measurable_fst.snd))).stronglyMeasurable
    exact (hF.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

private theorem ck_P_meas1 (N n : ℕ) (x : ℝ × ℝ) : Measurable fun z => kerP N n z x :=
  (ck_P_meas N n).comp (measurable_id.prodMk measurable_const : Measurable fun z : ℝ × ℝ => (z, x))

private theorem ck_P_nonneg (N : ℕ) [NeZero N] : ∀ n z x, 0 ≤ kerP N n z x
  | 0, z, x => (sphereLam_pos N one_pos z x).le
  | n + 1, z, x => integral_nonneg fun y =>
      mul_nonneg (sphereLam_pos N (ck_two_pos _) z y).le (ck_P_nonneg N n y x)

/-- `P_n` is bounded and has unit mass in its first argument. -/
private theorem ck_P_bm (N : ℕ) [NeZero N] : ∀ n,
    (∃ B, ∀ z x, kerP N n z x ≤ B) ∧ ∀ x, ∫ z in torusBox N, kerP N n z x = 1
  | 0 => ⟨⟨_, fun z x => ck_lam_le N one_pos z x⟩, fun x => sphereLam_integral N one_pos x⟩
  | n + 1 => by
    obtain ⟨⟨B, hB⟩, hm⟩ := ck_P_bm N n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := ck_two_pos _
    set R : ℝ := 2 ^ (n + 1) with hRdef
    set M := sphereC N R ^ 2 * (4 / R ^ 2) with hMdef
    have hM : 0 ≤ M := by positivity
    have hPa : ∀ y x, |kerP N n y x| ≤ B := fun y x => by
      rw [abs_of_nonneg (ck_P_nonneg N n y x)]
      exact hB y x
    have hint : ∀ z x, IntegrableOn (fun y => sphereLam N R z y * kerP N n y x) (torusBox N) :=
      fun z x => ck_int ((ck_lam_meas2 N hR z).mul (ck_P_meas1 N n x))
        fun y => by
          rw [abs_mul]
          exact mul_le_mul (ck_lam_abs N hR z y) (hPa y x) (abs_nonneg _) hM
    refine ⟨⟨M, fun z x => ?_⟩, fun x => ?_⟩
    · change ∫ y in torusBox N, sphereLam N R z y * kerP N n y x ≤ M
      calc ∫ y in torusBox N, sphereLam N R z y * kerP N n y x
          ≤ ∫ y in torusBox N, M * kerP N n y x :=
            integral_mono (hint z x) ((ck_int (ck_P_meas1 N n x) (hPa · x)).const_mul M)
              fun y => mul_le_mul_of_nonneg_right (ck_lam_le N hR z y) (ck_P_nonneg N n y x)
        _ = M := by rw [integral_const_mul, hm x, mul_one]
    · change ∫ z in torusBox N, ∫ y in torusBox N, sphereLam N R z y * kerP N n y x = 1
      have hI : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N R p.1 p.2 * kerP N n p.2 x)
          ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N))) :=
        ck_int2 ((ck_lam_meas N hR).mul ((ck_P_meas1 N n x).comp measurable_snd))
          fun p => by
            rw [abs_mul]
            exact mul_le_mul (ck_lam_abs N hR p.1 p.2) (hPa p.2 x) (abs_nonneg _) hM
      rw [integral_integral_swap hI]
      simp_rw [integral_mul_const, sphereLam_integral N hR, one_mul]
      exact hm x

private theorem ck_P_abs (N : ℕ) [NeZero N] (n : ℕ) : ∃ B, ∀ z x, |kerP N n z x| ≤ B := by
  obtain ⟨B, hB⟩ := (ck_P_bm N n).1
  exact ⟨B, fun z x => by rw [abs_of_nonneg (ck_P_nonneg N n z x)]; exact hB z x⟩

private theorem ck_P_mass (N : ℕ) [NeZero N] (n : ℕ) (x : ℝ × ℝ) :
    ∫ z in torusBox N, kerP N n z x = 1 :=
  (ck_P_bm N n).2 x

private theorem ck_P_per (N : ℕ) [NeZero N] (n : ℕ) (z x : ℝ × ℝ) :
    kerP N n (z + ((N : ℝ), 0)) x = kerP N n z x ∧
      kerP N n (z + (0, (N : ℝ))) x = kerP N n z x := by
  cases n with
  | zero => exact ck_lam_perL N 1 z x
  | succ n =>
    have h1 : ∀ R y, sphereLam N R (z + ((N : ℝ), 0)) y = sphereLam N R z y :=
      fun R y => (ck_lam_perL N R z y).1
    have h2 : ∀ R y, sphereLam N R (z + (0, (N : ℝ))) y = sphereLam N R z y :=
      fun R y => (ck_lam_perL N R z y).2
    simp only [kerP, h1, h2, and_self]

/-- `P_n(z + t, x + t) = P_n(z, x)`. -/
private theorem ck_P_shift (N : ℕ) [NeZero N] : ∀ n (z x t : ℝ × ℝ),
    kerP N n (z + t) (x + t) = kerP N n z x
  | 0, z, x, t => ck_lam_shift N 1 z x t
  | n + 1, z, x, t => by
    obtain ⟨B, hB⟩ := ck_P_abs N n
    have hR : (0 : ℝ) < 2 ^ (n + 1) := ck_two_pos _
    set R : ℝ := 2 ^ (n + 1) with hRdef
    change ∫ y in torusBox N, sphereLam N R (z + t) y * kerP N n y (x + t) =
      ∫ y in torusBox N, sphereLam N R z y * kerP N n y x
    have e : ∀ y, sphereLam N R (z + t) y * kerP N n y (x + t) =
        sphereLam N R z (y - t) * kerP N n (y - t) x := by
      intro y
      have h1 := ck_lam_shift N R z (y - t) t
      have h2 := ck_P_shift N n (y - t) x t
      rw [sub_add_cancel] at h1 h2
      rw [h1, h2]
    simp only [e]
    refine ck_box_sub (f := fun w => sphereLam N R z w * kerP N n w x)
      ((ck_lam_meas2 N hR z).mul (ck_P_meas1 N n x)) (C := sphereC N R ^ 2 * (4 / R ^ 2) * B)
      (fun w => ?_) (fun w => ?_) t
    · rw [abs_mul]
      exact mul_le_mul (ck_lam_abs N hR z w) (hB w x) (abs_nonneg _) (by positivity)
    · simp only [(ck_lam_perR N R z w).1, (ck_lam_perR N R z w).2, (ck_P_per N n w x).1,
        (ck_P_per N n w x).2, and_self]

private theorem ck_swap (N : ℕ) {F : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hF : Integrable (Function.uncurry F)
      ((volume.restrict (torusBox N)).prod (volume.restrict (torusBox N)))) :
    ∫ w in torusBox N, ∫ y in torusBox N, F w y = ∫ y in torusBox N, ∫ w in torusBox N, F w y :=
  integral_integral_swap hF

/-- Fubini for a bounded measurable kernel on the square of the box. -/
private theorem ck_fubini (N : ℕ) {ψ u : ℝ × ℝ → ℝ} {K : ℝ × ℝ → ℝ × ℝ → ℝ}
    (hψ : Measurable ψ) {B₁ : ℝ} (hB₁ : ∀ x, |ψ x| ≤ B₁) (hu : Measurable u) {B₂ : ℝ}
    (hB₂ : ∀ x, |u x| ≤ B₂) (hK : Measurable (Function.uncurry K)) {B₃ : ℝ}
    (hB₃ : ∀ w y, |K w y| ≤ B₃) :
    ∫ y in torusBox N, (∫ w in torusBox N, ψ w * K w y) * u y =
      ∫ w in torusBox N, ψ w * ∫ y in torusBox N, K w y * u y := by
  have h1 : ∀ y, (∫ w in torusBox N, ψ w * K w y) * u y =
      ∫ w in torusBox N, ψ w * (K w y * u y) := by
    intro y
    rw [← integral_mul_const]
    congr 1
    funext w
    ring
  have h2 : ∀ w, ψ w * ∫ y in torusBox N, K w y * u y =
      ∫ y in torusBox N, ψ w * (K w y * u y) := fun w => (integral_const_mul _ _).symm
  simp_rw [h1, h2]
  have hB0 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hB2 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  refine ck_swap N (F := fun y w => ψ w * (K w y * u y)) ?_
  refine ck_int2 ((hψ.comp measurable_snd).mul
    ((hK.comp (measurable_snd.prodMk measurable_fst)).mul (hu.comp measurable_fst)))
    (C := B₁ * (B₃ * B₂)) fun p => ?_
  change |ψ p.2 * (K p.2 p.1 * u p.1)| ≤ _
  rw [abs_mul, abs_mul]
  exact mul_le_mul (hB₁ _) (mul_le_mul (hB₃ _ _) (hB₂ _) (abs_nonneg _)
    ((abs_nonneg _).trans (hB₃ 0 0))) (by positivity) hB0

/-! ### The kernel `g = λ_{L₀} ∗ π` -/

/-- `stageG N s (z − a) = λ_s(z − a)`. -/
private theorem ck_stageG_sub (N : ℕ) (s : ℝ) (z a : ℝ × ℝ) :
    stageG N s (z - a) = sphereLam N s z a := by
  unfold stageG sphereLam lamRaw
  rw [ck_chord_sub]

private theorem ck_stageG_per (N : ℕ) [NeZero N] (s : ℝ) (z : ℝ × ℝ) :
    stageG N s (z + ((N : ℝ), 0)) = stageG N s z ∧ stageG N s (z + (0, (N : ℝ))) = stageG N s z :=
  ck_lam_perL N s z 0

private theorem ck_stageG_per' (N : ℕ) [NeZero N] (s : ℝ) (z : ℝ × ℝ) :
    stageG N s (z - ((N : ℝ), 0)) = stageG N s z ∧
      stageG N s (z - (0, (N : ℝ))) = stageG N s z := by
  constructor
  · have := (ck_stageG_per N s (z - ((N : ℝ), 0))).1
    rw [sub_add_cancel] at this
    exact this.symm
  · have := (ck_stageG_per N s (z - (0, (N : ℝ)))).2
    rw [sub_add_cancel] at this
    exact this.symm

private theorem ck_stageG_bd (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    (z : ℝ × ℝ) : |stageG N R z| ≤ 64 / R ^ 2 := by
  rw [abs_of_nonneg ((stageG_density N hR hRN).nonneg z)]
  exact (stageG_density N hR hRN).le z

private theorem ck_stageG_int (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (hRN : R ≤ N)
    {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] (z : ℝ × ℝ) :
    Integrable (fun a => stageG N R (z - a)) π :=
  Integrable.of_bound ((ck_stageG_cont N hR).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable (64 / R ^ 2)
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans (ck_stageG_bd N hR hRN _))

/-- `g = λ_{L₀} ∗ π` is a torus density with `‖g‖_∞ ≤ 64 L₀⁻²` for `0 < L₀ ≤ N`. -/
private theorem ck_clipG_density (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] : TorusDensity N 64 L₀ (clipG N L₀ π) := by
  have hcont : Continuous (clipG N L₀ π) := by
    unfold clipG
    refine continuous_of_dominated (bound := fun _ => 64 / L₀ ^ 2)
      (fun z => (ck_stageG_int N hL hLN z).aestronglyMeasurable)
      (fun z => ae_of_all _ fun a => (Real.norm_eq_abs _).le.trans (ck_stageG_bd N hL hLN _))
      (integrable_const _) (ae_of_all _ fun _ => ?_)
    exact (ck_stageG_cont N hL).comp (continuous_id.sub continuous_const)
  refine ⟨hcont.measurable, fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · exact integral_nonneg fun a => (stageG_density N hL hLN).nonneg _
  · unfold clipG
    calc ∫ a, stageG N L₀ (z - a) ∂π ≤ ∫ _a, 64 / L₀ ^ 2 ∂π :=
          integral_mono (ck_stageG_int N hL hLN z) (integrable_const _)
            fun a => (stageG_density N hL hLN).le _
      _ = 64 / L₀ ^ 2 := by simp
  · unfold clipG
    constructor
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [show z + ((N : ℝ), 0) - a = z - a + ((N : ℝ), 0) by abel]
      exact (ck_stageG_per N L₀ _).1
    · refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only
      rw [show z + (0, (N : ℝ)) - a = z - a + (0, (N : ℝ)) by abel]
      exact (ck_stageG_per N L₀ _).2
  · unfold clipG
    have := ck_box_fin N
    have hI : Integrable (Function.uncurry fun z a => stageG N L₀ (z - a))
        ((volume.restrict (torusBox N)).prod π) :=
      Integrable.of_bound ((ck_stageG_cont N hL).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable (64 / L₀ ^ 2)
        (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (ck_stageG_bd N hL hLN _))
    rw [integral_integral_swap hI]
    simp_rw [ck_stageG_sub]
    simp [sphereLam_integral N hL]

/-- `∫_z g(y − z) λ_u(z − w) dz ≤ C g(y − w)` for `1 ≤ u ≤ L₀ ≤ N`, from (43.23). -/
private theorem ck_clipG_lam : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (L₀ u : ℝ)
    (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → 1 ≤ u → u ≤ L₀ → L₀ ≤ N → ∀ y w : ℝ × ℝ,
      ∫ z in torusBox N, clipG N L₀ π (y - z) * sphereLam N u z w ≤ C * clipG N L₀ π (y - w) := by
  obtain ⟨C, hC, hconv⟩ := lam_conv_le
  refine ⟨1 + C, by linarith, fun N _ L₀ u π hπ hu huL hLN y w => ?_⟩
  have hu0 : 0 < u := by linarith
  have hL0 : 0 < L₀ := by linarith
  have huN : u ≤ N := huL.trans hLN
  have := ck_box_fin N
  unfold clipG
  have e1 : ∀ z, (∫ a, stageG N L₀ (y - z - a) ∂π) * sphereLam N u z w =
      ∫ a, stageG N L₀ (y - z - a) * sphereLam N u z w ∂π := fun z =>
    (integral_mul_const _ _).symm
  simp_rw [e1]
  have hI : Integrable (Function.uncurry fun z a => stageG N L₀ (y - z - a) * sphereLam N u z w)
      ((volume.restrict (torusBox N)).prod π) := by
    refine Integrable.of_bound (((ck_stageG_cont N hL0).comp
      ((continuous_const.sub continuous_fst).sub continuous_snd)).mul
      (ck_lam_cont' N hu0 continuous_fst continuous_const)).aestronglyMeasurable
      (64 / L₀ ^ 2 * (sphereC N u ^ 2 * (4 / u ^ 2))) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
    exact mul_le_mul (ck_stageG_bd N hL0 hLN _) (ck_lam_abs N hu0 _ _) (abs_nonneg _)
      (by positivity)
  rw [integral_integral_swap hI, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => ?_)
    ((ck_stageG_int N hL0 hLN (y - w)).const_mul _) (ae_of_all _ fun a => ?_)
  · exact setIntegral_nonneg (ck_box_meas N) fun z _ =>
      mul_nonneg ((stageG_density N hL0 hLN).nonneg _) (sphereLam_pos N hu0 z w).le
  · simp only
    set p := y - a - w with hp
    have hH : ∀ z, stageG N L₀ (y - z - a) * sphereLam N u z w =
        (fun z' => stageG N u z' * stageG N L₀ (p - z')) (z - w) := by
      intro z
      change _ = stageG N u (z - w) * stageG N L₀ (p - (z - w))
      rw [ck_stageG_sub N u z w, show p - (z - w) = y - z - a by rw [hp]; abel, mul_comm]
    simp_rw [hH]
    rw [ck_box_sub (f := fun z' => stageG N u z' * stageG N L₀ (p - z'))
      (((ck_stageG_cont N hu0).mul ((ck_stageG_cont N hL0).comp
        (continuous_const.sub continuous_id))).measurable) (C := 64 / u ^ 2 * (64 / L₀ ^ 2))
      (fun z' => by
        rw [abs_mul]
        exact mul_le_mul (ck_stageG_bd N hu0 huN _) (ck_stageG_bd N hL0 hLN _) (abs_nonneg _)
          (by positivity))
      (fun z' => by
        rw [(ck_stageG_per N u z').1, (ck_stageG_per N u z').2,
          show p - (z' + ((N : ℝ), 0)) = p - z' - ((N : ℝ), 0) by abel,
          show p - (z' + (0, (N : ℝ))) = p - z' - (0, (N : ℝ)) by abel,
          (ck_stageG_per' N L₀ _).1, (ck_stageG_per' N L₀ _).2]
        exact ⟨rfl, rfl⟩) w]
    have h := hconv N u L₀ hu huL hLN p
    have hq : C * u / L₀ ≤ C := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right hC.le ((div_le_one hL0).mpr huL)
    have hs : 0 ≤ stageG N L₀ p := (stageG_density N hL0 hLN).nonneg _
    rw [show y - w - a = p by rw [hp]; abel]
    nlinarith

/-- §43.3.2, from (43.23): `(g ∗ P_m)(y − x) ≤ C (g ∗ P_{m−1})(y − x)`. -/
theorem clipG_prev : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ) (π : Measure (ℝ × ℝ)),
    IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N → ∀ y x : ℝ × ℝ,
      gKer N (m + 1) (clipG N L₀ π) y x ≤ C * gKer N m (clipG N L₀ π) y x := by
  obtain ⟨C, hC, hA⟩ := ck_clipG_lam
  refine ⟨C, hC, fun N m _ L₀ π hπ hmL hLN y x => ?_⟩
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L₀ := by linarith
  have hg := ck_clipG_density N hL0 hLN (π := π)
  cases m with
  | zero =>
    change ∫ z in torusBox N, clipG N L₀ π (y - z) * sphereLam N 1 z x ≤
      C * clipG N L₀ π (y - x)
    exact hA N L₀ 1 π hπ le_rfl (by simpa using hmL) hLN y x
  | succ m =>
    obtain ⟨B, hB⟩ := ck_P_abs N m
    have hR : (0 : ℝ) < 2 ^ (m + 1) := ck_two_pos _
    change ∫ z in torusBox N, clipG N L₀ π (y - z) *
        (∫ w in torusBox N, sphereLam N (2 ^ (m + 1)) z w * kerP N m w x) ≤
      C * ∫ z in torusBox N, clipG N L₀ π (y - z) * kerP N m z x
    have hgb : ∀ z, |clipG N L₀ π (y - z)| ≤ 64 / L₀ ^ 2 := fun z => by
      rw [abs_of_nonneg (hg.nonneg _)]
      exact hg.le _
    have hKm : Measurable (Function.uncurry fun z w => sphereLam N (2 ^ (m + 1)) z w) :=
      ck_lam_meas N hR
    have hF := ck_fubini N (ψ := fun z => clipG N L₀ π (y - z)) (u := fun w => kerP N m w x)
      (K := fun z w => sphereLam N (2 ^ (m + 1)) z w)
      (hg.meas.comp (measurable_const.sub measurable_id)) hgb (ck_P_meas1 N m x) (hB · x)
      hKm (ck_lam_abs N hR)
    rw [← hF]
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) ?_ (ae_of_all _ fun w => ?_)
    · exact mul_nonneg (setIntegral_nonneg (ck_box_meas N) fun z _ =>
        mul_nonneg (hg.nonneg _) (sphereLam_pos N hR z w).le) (ck_P_nonneg N m w x)
    · refine Integrable.const_mul ?_ _
      exact ck_int ((hg.meas.comp (measurable_const.sub measurable_id)).mul (ck_P_meas1 N m x))
        (C := 64 / L₀ ^ 2 * B) fun w => by
          rw [abs_mul]
          exact mul_le_mul (hgb w) (hB w x) (abs_nonneg _) (by positivity)
    · simp only
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hA N L₀ _ π hπ (one_le_pow₀ (by norm_num)) hmL hLN y w) (ck_P_nonneg N m w x)

/-! ### The kernel `G_{n,y}` of (42.13) for a torus density -/

private theorem ck_g_abs {N : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (x : ℝ × ℝ) : |g x| ≤ C₀ / L ^ 2 := by
  rw [abs_of_nonneg (hg.nonneg x)]; exact hg.le x

private theorem ck_G_meas {N : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (n : ℕ) : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((ck_P_meas N n).comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

private theorem ck_G_meas2 {N : ℕ} {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g)
    (n : ℕ) (y : ℝ × ℝ) : Measurable fun x => gKer N n g y x :=
  (ck_G_meas hg n).comp (measurable_const.prodMk measurable_id)

/-- `0 ≤ G_{n,y}(x) ≤ ‖g‖_∞`. -/
private theorem ck_G_bound {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    obtain ⟨B, hB⟩ := ck_P_abs N n
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (ck_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (ck_P_nonneg N n z x), ?_⟩
    have hC0 : 0 ≤ C₀ / L ^ 2 := (abs_nonneg _).trans (ck_g_abs hg 0)
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ck_int (ck_P_meas1 N n x) (hB · x)
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine integral_mono (ck_int ((hg.meas.comp (measurable_const.sub measurable_id)).mul
            (ck_P_meas1 N n x)) (C := C₀ / L ^ 2 * B) fun z => ?_) (hPi.const_mul _) fun z =>
            mul_le_mul_of_nonneg_right (hg.le _) (ck_P_nonneg N n z x)
          rw [abs_mul]
          exact mul_le_mul (ck_g_abs hg _) (hB z x) (abs_nonneg _) hC0
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, ck_P_mass, mul_one]

/-- `G_{n,y}(x) = G_{n,y−t}(x − t)`: translation invariance of `G`. -/
private theorem ck_G_shift {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) (n : ℕ) (y x t : ℝ × ℝ) :
    gKer N n g y x = gKer N n g (y - t) (x - t) := by
  cases n with
  | zero =>
    change g (y - x) = g (y - t - (x - t))
    rw [show y - t - (x - t) = y - x by abel]
  | succ n =>
    obtain ⟨B, hB⟩ := ck_P_abs N n
    change ∫ z in torusBox N, g (y - z) * kerP N n z x =
      ∫ z in torusBox N, g (y - t - z) * kerP N n z (x - t)
    have e : ∀ z, g (y - z) * kerP N n z x =
        (fun z' => g (y - t - z') * kerP N n z' (x - t)) (z - t) := by
      intro z
      have h := ck_P_shift N n (z - t) (x - t) t
      rw [sub_add_cancel, sub_add_cancel] at h
      change _ = g (y - t - (z - t)) * kerP N n (z - t) (x - t)
      rw [show y - t - (z - t) = y - z by abel, h]
    simp_rw [e]
    refine ck_box_sub (f := fun z' => g (y - t - z') * kerP N n z' (x - t))
      ((hg.meas.comp (measurable_const.sub measurable_id)).mul (ck_P_meas1 N n _))
      (C := C₀ / L ^ 2 * B) (fun z => ?_) (fun z => ?_) t
    · rw [abs_mul]
      exact mul_le_mul (ck_g_abs hg _) (hB _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (ck_g_abs hg 0))
    · have p1 := (hg.periodic (y - t - (z + ((N : ℝ), 0)))).1
      have p2 := (hg.periodic (y - t - (z + (0, (N : ℝ))))).2
      rw [show y - t - (z + ((N : ℝ), 0)) + ((N : ℝ), 0) = y - t - z by abel] at p1
      rw [show y - t - (z + (0, (N : ℝ))) + (0, (N : ℝ)) = y - t - z by abel] at p2
      exact ⟨by rw [(ck_P_per N n z _).1, ← p1], by rw [(ck_P_per N n z _).2, ← p2]⟩

/-- `λ_L(w − h) ≥ λ_L(w)/9` for `|X_h − X_0| ≤ L`. -/
private theorem ck_stageG_shift (N : ℕ) {L : ℝ} (hL : 0 < L) (w h : ℝ × ℝ)
    (hh : ‖chordVec N h - chordVec N 0‖ ≤ L) : stageG N L w ≤ 9 * stageG N L (w - h) := by
  rw [ck_stageG_eq N hL.ne', ck_stageG_eq N hL.ne']
  have htri : ‖chordVec N (w - h) - chordVec N 0‖ ≤
      ‖chordVec N w - chordVec N 0‖ + ‖chordVec N h - chordVec N 0‖ := by
    rw [ck_chord_sub, norm_sub_rev (chordVec N h)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  set a := ‖chordVec N w - chordVec N 0‖
  set b := ‖chordVec N (w - h) - chordVec N 0‖
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have h1 : L ^ 2 + b ^ 2 ≤ 3 * (L ^ 2 + a ^ 2) := by
    have : b ≤ a + L := by linarith
    have : b ^ 2 ≤ (a + L) ^ 2 := pow_le_pow_left₀ hb0 this 2
    nlinarith [sq_nonneg (a - L)]
  have h2 : (L ^ 2 + b ^ 2) ^ 2 ≤ 9 * (L ^ 2 + a ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hq : 4 * L ^ 2 / (L ^ 2 + a ^ 2) ^ 2 ≤ 9 * (4 * L ^ 2 / (L ^ 2 + b ^ 2) ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * L ^ 2)]
  calc sphereC N L ^ 2 * (4 * L ^ 2 / (L ^ 2 + a ^ 2) ^ 2)
      ≤ sphereC N L ^ 2 * (9 * (4 * L ^ 2 / (L ^ 2 + b ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = _ := by ring

/-- `g(z) ≤ 9 g(z − h)` for `|X_h − X_0| ≤ L₀`. -/
private theorem ck_clipG_shift (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (z h : ℝ × ℝ)
    (hh : ‖chordVec N h - chordVec N 0‖ ≤ L₀) : clipG N L₀ π z ≤ 9 * clipG N L₀ π (z - h) := by
  unfold clipG
  rw [← integral_const_mul]
  refine integral_mono (ck_stageG_int N hL hLN z) ((ck_stageG_int N hL hLN _).const_mul _)
    fun a => ?_
  simp only
  rw [show z - h - a = z - a - h by abel]
  exact ck_stageG_shift N hL _ _ hh

/-- `G_{m,y}(x) ≥ G_{m,y}(j)/9` for `|X_x − X_j| ≤ L₀`. -/
private theorem ck_gKer_near (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (m : ℕ) (y x j : ℝ × ℝ)
    (hxj : ‖chordVec N x - chordVec N j‖ ≤ L₀) :
    gKer N m (clipG N L₀ π) y j ≤ 9 * gKer N m (clipG N L₀ π) y x := by
  have hg := ck_clipG_density N hL hLN (π := π)
  have hh : ‖chordVec N (x - j) - chordVec N 0‖ ≤ L₀ := by rw [ck_chord_sub]; exact hxj
  rw [ck_G_shift hg m y x (x - j), sub_sub_cancel]
  cases m with
  | zero =>
    change clipG N L₀ π (y - j) ≤ 9 * clipG N L₀ π (y - (x - j) - j)
    rw [show y - (x - j) - j = y - j - (x - j) by abel]
    exact ck_clipG_shift N hL hLN _ _ hh
  | succ m =>
    obtain ⟨B, hB⟩ := ck_P_abs N m
    change ∫ z in torusBox N, clipG N L₀ π (y - z) * kerP N m z j ≤
      9 * ∫ z in torusBox N, clipG N L₀ π (y - (x - j) - z) * kerP N m z j
    rw [← integral_const_mul]
    have hC0 : (0 : ℝ) ≤ 64 / L₀ ^ 2 := by positivity
    have hi : ∀ t : ℝ × ℝ, IntegrableOn (fun z => clipG N L₀ π (t - z) * kerP N m z j)
        (torusBox N) := fun t =>
      ck_int ((hg.meas.comp (measurable_const.sub measurable_id)).mul (ck_P_meas1 N m j))
        (C := 64 / L₀ ^ 2 * B) fun z => by
          rw [abs_mul]
          exact mul_le_mul (ck_g_abs hg _) (hB z j) (abs_nonneg _) hC0
    refine integral_mono (hi y) ((hi _).const_mul 9) fun z => ?_
    simp only
    rw [← mul_assoc, show y - (x - j) - z = y - z - (x - j) by abel]
    exact mul_le_mul_of_nonneg_right (ck_clipG_shift N hL hLN _ _ hh) (ck_P_nonneg N m z j)

/-- A square of side `δ ≤ N/4` inside `[0, N)` next to a point `a ∈ [0, N)`. -/
private theorem ck_interval (N : ℕ) {a δ : ℝ} (ha0 : 0 ≤ a) (haN : a < N) (hδ : 0 < δ)
    (hδN : δ ≤ N / 4) : ∃ c : ℝ, Set.Ico c (c + δ) ⊆ Set.Ico 0 (N : ℝ) ∧
      ∀ t ∈ Set.Ico c (c + δ), |t - a| ≤ δ := by
  by_cases h : a ≤ N / 2
  · refine ⟨a, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · push Not at h
    refine ⟨a - δ, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]

/-- §43.3.2: the centre mass `H_j` within chord distance `R_m` of `j` is at least
`c g_j`. -/
theorem centre_mass : ∃ c : ℝ, 0 < c ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ)
    (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ (y : ℝ × ℝ) (j : Site N),
      c * gKer N (m + 1) (clipG N L₀ π) y (siteEmb j) ≤
        ∫ x in torusBox N ∩ {x | ‖chordVec N x - siteVec N j‖ ≤ 2 ^ m},
          sphereLam N (2 ^ m) x (siteEmb j) * gKer N m (clipG N L₀ π) y x := by
  obtain ⟨C₂, hC₂, hprev⟩ := clipG_prev
  refine ⟨1 / (20736 * C₂), by positivity, fun N m _ L₀ π hπ hmL hLN y j => ?_⟩
  have hR : (0 : ℝ) < 2 ^ m := ck_two_pos m
  have hL0 : 0 < L₀ := by linarith
  have hg := ck_clipG_density N hL0 hLN (π := π)
  set R : ℝ := 2 ^ m with hRdef
  set Gj := gKer N (m + 1) (clipG N L₀ π) y (siteEmb j) with hGj
  set f : ℝ × ℝ → ℝ := fun x => sphereLam N R x (siteEmb j) * gKer N m (clipG N L₀ π) y x
    with hf
  have hGj0 : 0 ≤ Gj := (ck_G_bound hg (m + 1) y _).1
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (sphereLam_pos N hR x _).le (ck_G_bound hg m y x).1
  have hfm : Measurable f :=
    (ck_lam_cont' N hR continuous_id continuous_const).measurable.mul (ck_G_meas2 hg m y)
  have hfi : IntegrableOn f (torusBox N) :=
    ck_int hfm (C := sphereC N R ^ 2 * (4 / R ^ 2) * (64 / L₀ ^ 2)) fun x => by
      rw [abs_mul]
      exact mul_le_mul (ck_lam_abs N hR _ _)
        (by rw [abs_of_nonneg (ck_G_bound hg m y x).1]; exact (ck_G_bound hg m y x).2)
        (abs_nonneg _) (by positivity)
  -- the square next to `j`
  have hj1 : (0 : ℝ) ≤ (j.1.val : ℕ) := Nat.cast_nonneg _
  have hj2 : (0 : ℝ) ≤ (j.2.val : ℕ) := Nat.cast_nonneg _
  have hj1N : ((j.1.val : ℕ) : ℝ) < N := by exact_mod_cast ZMod.val_lt j.1
  have hj2N : ((j.2.val : ℕ) : ℝ) < N := by exact_mod_cast ZMod.val_lt j.2
  have hδ : 0 < R / 4 := by positivity
  have hδN : R / 4 ≤ N / 4 := by linarith
  obtain ⟨c1, hc1, hc1d⟩ := ck_interval N hj1 hj1N hδ hδN
  obtain ⟨c2, hc2, hc2d⟩ := ck_interval N hj2 hj2N hδ hδN
  set Q : Set (ℝ × ℝ) := Set.Ico c1 (c1 + R / 4) ×ˢ Set.Ico c2 (c2 + R / 4) with hQ
  have hQm : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  have hQd : ∀ x ∈ Q, ‖chordVec N x - siteVec N j‖ ^ 2 ≤ R ^ 2 / 2 := by
    intro x hx
    have e : ‖chordVec N x - siteVec N j‖ ^ 2 =
        sphere_chordE N (x - siteEmb j).1 + sphere_chordE N (x - siteEmb j).2 := by
      rw [siteVec, ck_chord_sub_sq, ck_chord_sq_zero]
    rw [e]
    have d1 := hc1d x.1 hx.1
    have d2 := hc2d x.2 hx.2
    have e1 := ck_chordE_le N (x - siteEmb j).1
    have e2 := ck_chordE_le N (x - siteEmb j).2
    have q1 : (x - siteEmb j).1 ^ 2 ≤ (R / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d1 2
    have q2 : (x - siteEmb j).2 ^ 2 ≤ (R / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d2 2
    nlinarith
  have hQsub : Q ⊆ torusBox N ∩ {x | ‖chordVec N x - siteVec N j‖ ≤ R} := by
    intro x hx
    refine ⟨⟨hc1 hx.1, hc2 hx.2⟩, ?_⟩
    have h2 := hQd x hx
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 ?_
    nlinarith [sq_nonneg R]
  have hvol : volume.real Q = (R / 4) ^ 2 := by
    rw [hQ, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
      Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hδ.le,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hlow : ∀ x ∈ Q, 1 / (144 * R ^ 2) * (Gj / (9 * C₂)) ≤ f x := by
    intro x hx
    have hd := hQd x hx
    have hxj : ‖chordVec N x - chordVec N (siteEmb j)‖ ≤ L₀ := by
      have := (hQsub hx).2
      exact this.trans hmL
    have hnear := ck_gKer_near N hL0 hLN (π := π) m y x (siteEmb j) hxj
    have hp := hprev N m L₀ π hπ hmL hLN y (siteEmb j)
    have hG : Gj / (9 * C₂) ≤ gKer N m (clipG N L₀ π) y x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hl : 1 / (144 * R ^ 2) ≤ sphereLam N R x (siteEmb j) := by
      rw [sphereLam, ck_lamRaw_eq N hR.ne']
      have hc := ck_c_sq_ge N hR
      have hD : (R ^ 2 + ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2) ^ 2 ≤ (3 / 2 * R ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by rw [← siteVec]; linarith) 2
      have h1 : 4 / (9 * R ^ 2) ≤
          4 * R ^ 2 / (R ^ 2 + ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg R]
      calc 1 / (144 * R ^ 2) = 1 / 64 * (4 / (9 * R ^ 2)) := by field_simp; ring
        _ ≤ 1 / 64 * (4 * R ^ 2 /
            (R ^ 2 + ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2) ^ 2) := by gcongr
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
    exact mul_le_mul hl hG (by positivity) (sphereLam_pos N hR _ _).le
  have h1 := setIntegral_ge_of_const_le_real hQm (by
      rw [hQ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hlow
    ((hfi.mono_set Set.inter_subset_left).mono_set hQsub)
  have h2 : ∫ x in Q, f x ≤ ∫ x in torusBox N ∩ {x | ‖chordVec N x - siteVec N j‖ ≤ R}, f x :=
    setIntegral_mono_set (hfi.mono_set Set.inter_subset_left) (ae_of_all _ hf0)
      (Eventually.of_forall hQsub)
  rw [hvol] at h1
  have h3 : 1 / (20736 * C₂) * Gj = 1 / (144 * R ^ 2) * (Gj / (9 * C₂)) * (R / 4) ^ 2 := by
    field_simp
    ring
  rw [h3]
  exact h1.trans h2

/-! ### The centroid comparison of §43.3.2 -/

private theorem ck_test_cont (N : ℕ) (R : ℝ) (i : Site N) :
    Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := ck_chord_cont N
  have h2 : Continuous fun x => fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x))) ⟨k, h⟩
      else 1 - ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2 := by
    refine continuous_pi fun k => ?_
    by_cases hk : (k : ℕ) < 4
    · simp only [hk, dite_true]
      fun_prop
    · simp only [hk, dite_false]
      fun_prop
  have h1 : Continuous fun x =>
      sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  exact h1.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp h2)

/-- A bounded measurable function times a continuous one is integrable on the box. -/
private theorem ck_int_cont (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (ck_int hψ hB) hu.continuousOn
    (ck_box_meas N) (isCompact_Icc.prod isCompact_Icc)
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- A positive lower bound on `g = λ_{L₀} ∗ π`. -/
private theorem ck_clipG_pos (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (z : ℝ × ℝ) :
    1 / 64 * (4 * L₀ ^ 2 / (L₀ ^ 2 + (N : ℝ) ^ 2) ^ 2) ≤ clipG N L₀ π z := by
  unfold clipG
  have hb : ∀ w, 1 / 64 * (4 * L₀ ^ 2 / (L₀ ^ 2 + (N : ℝ) ^ 2) ^ 2) ≤ stageG N L₀ w := by
    intro w
    rw [ck_stageG_eq N hL.ne']
    have hc := ck_c_sq_ge N hL
    have hρ := ck_chord_le_N N w
    have hρ2 : ‖chordVec N w - chordVec N 0‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hρ 2
    have : 4 * L₀ ^ 2 / (L₀ ^ 2 + (N : ℝ) ^ 2) ^ 2 ≤
        4 * L₀ ^ 2 / (L₀ ^ 2 + ‖chordVec N w - chordVec N 0‖ ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    exact mul_le_mul hc this (by positivity) (sq_nonneg _)
  calc 1 / 64 * (4 * L₀ ^ 2 / (L₀ ^ 2 + (N : ℝ) ^ 2) ^ 2)
      = ∫ _a, 1 / 64 * (4 * L₀ ^ 2 / (L₀ ^ 2 + (N : ℝ) ^ 2) ^ 2) ∂π := by simp
    _ ≤ ∫ a, stageG N L₀ (z - a) ∂π :=
        integral_mono (integrable_const _) (ck_stageG_int N hL hLN z) fun a => hb _

/-- `G_{m+1,y}(x) > 0`. -/
private theorem ck_G_pos (N : ℕ) [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] (m : ℕ) (y x : ℝ × ℝ) :
    0 < gKer N (m + 1) (clipG N L₀ π) y x := by
  set κ := 1 / 64 * (4 * L₀ ^ 2 / (L₀ ^ 2 + (N : ℝ) ^ 2) ^ 2) with hκdef
  have hκ : 0 < κ := by positivity
  have hg := ck_clipG_density N hL hLN (π := π)
  obtain ⟨B, hB⟩ := ck_P_abs N m
  change 0 < ∫ z in torusBox N, clipG N L₀ π (y - z) * kerP N m z x
  have hPi : IntegrableOn (fun z => kerP N m z x) (torusBox N) :=
    ck_int (ck_P_meas1 N m x) (hB · x)
  have : κ ≤ ∫ z in torusBox N, clipG N L₀ π (y - z) * kerP N m z x := by
    calc κ = ∫ z in torusBox N, κ * kerP N m z x := by
          rw [integral_const_mul, ck_P_mass, mul_one]
      _ ≤ _ := by
          refine integral_mono (hPi.const_mul κ) (ck_int ((hg.meas.comp
            (measurable_const.sub measurable_id)).mul (ck_P_meas1 N m x))
            (C := 64 / L₀ ^ 2 * B) fun z => ?_) fun z =>
            mul_le_mul_of_nonneg_right (ck_clipG_pos N hL hLN _) (ck_P_nonneg N m z x)
          rw [abs_mul]
          exact mul_le_mul (ck_g_abs hg _) (hB z x) (abs_nonneg _) (by positivity)
  linarith

private theorem ck_A_cont (N : ℕ) [NeZero N] (R : ℝ) (p : Site N → ℝ) (j : Site N) :
    Continuous fun x => ‖∑ k, p k • (sphereTest N R x k - sphereTest N R x j)‖ := by
  refine Continuous.norm (continuous_finsetSum _ fun k _ => ?_)
  exact ((ck_test_cont N R k).sub (ck_test_cont N R j)).const_smul (p k)

private theorem ck_scatP_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (j k : ι) :
    0 ≤ scatP S j k :=
  div_nonneg (by unfold scatW; positivity)
    (Finset.sum_nonneg fun _ _ => by unfold scatW; positivity)

/-- §43.3.2: the physical centroid `m_j` against the centroid in `X'_{m,y}`,
`|m_j| ≤ C g_j^{−1/2} |Σ_k P_{jk}(X'_k − X'_j)| + C Σ_k P_{jk} r_{jk} min(1, r_{jk}/R_m)`. -/
theorem centroid_compare : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ)
    (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (y : ℝ × ℝ) (j : Site N),
      ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ ≤
        C * Real.sqrt (testAt N m (clipG N L₀ π) y
            (fun f => ‖∑ k, scatP S j k • (f k - f j)‖ ^ 2) /
          gKer N (m + 1) (clipG N L₀ π) y (siteEmb j)) +
        C * ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ *
          min 1 (‖siteVec N j - siteVec N k‖ / 2 ^ m) := by
  obtain ⟨c, hc, hcm⟩ := centre_mass
  obtain ⟨CY, hCY, hid⟩ := sphere_identities
  refine ⟨Real.sqrt (2 / c) + 2 * (CY + 9), by positivity,
    fun N m _ L₀ π hπ hmL hLN S y j => ?_⟩
  set K := CY + 9 with hK
  have hK0 : 0 < K := by positivity
  have hR : (0 : ℝ) < 2 ^ m := ck_two_pos m
  have hR1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L₀ := by linarith
  have hRN : (2 : ℝ) ^ m ≤ N := hmL.trans hLN
  have hg := ck_clipG_density N hL0 hLN (π := π)
  have hP0 := ck_scatP_nonneg S j
  have hH := hcm N m L₀ π hπ hmL hLN y j
  have hGj := ck_G_pos N hL0 hLN (π := π) m y (siteEmb j)
  set R : ℝ := 2 ^ m with hRdef
  set M := ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ with hMdef
  set B := ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ *
    min 1 (‖siteVec N j - siteVec N k‖ / R) with hBdef
  set Gj := gKer N (m + 1) (clipG N L₀ π) y (siteEmb j) with hGjdef
  set Sset := torusBox N ∩ {x | ‖chordVec N x - siteVec N j‖ ≤ R} with hSset
  set H := ∫ x in Sset, sphereLam N R x (siteEmb j) * gKer N m (clipG N L₀ π) y x with hHdef
  set T := testAt N m (clipG N L₀ π) y (fun f => ‖∑ k, scatP S j k • (f k - f j)‖ ^ 2)
    with hTdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hP0 k) (norm_nonneg _)) (le_min zero_le_one (by positivity))
  set A : ℝ × ℝ → ℝ := fun x =>
    ‖∑ k, scatP S j k • (sphereTest N R x k - sphereTest N R x j)‖ with hA
  have hAc : Continuous A := ck_A_cont N R (scatP S j) j
  have hTeq : T = ∫ x in torusBox N, gKer N m (clipG N L₀ π) y x * A x ^ 2 := rfl
  -- the pointwise comparison on the restricted set
  have hkey : ∀ x ∈ Sset, sphereLam N R x (siteEmb j) * M ^ 2 ≤
      2 * A x ^ 2 + 2 * K ^ 2 * B ^ 2 * sphereLam N R x (siteEmb j) := by
    intro x hx
    set lam := sphereLam N R x (siteEmb j) with hlam
    have hlam0 : 0 ≤ lam := (sphereLam_pos N hR _ _).le
    set D := fderiv ℝ (stereo (sphereC N R) R (chordVec N x)) (siteVec N j) with hD
    have hDn : ∀ w, ‖D w‖ = Real.sqrt lam * ‖w‖ := by
      intro w
      have h := (hid N R hR1 hRN x j j).2.1 w
      rw [← Real.sqrt_sq (norm_nonneg (D w)), h, Real.sqrt_mul hlam0, Real.sqrt_sq (norm_nonneg _)]
    have hxj : ‖chordVec N x - siteVec N j‖ ≤ R := hx.2
    have hlamj : 1 / (64 * R ^ 2) ≤ lam := by
      rw [hlam, sphereLam, ck_lamRaw_eq N hR.ne']
      have hcs := ck_c_sq_ge N hR
      have hd2 : ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hxj 2
      have h1 : 1 / R ^ 2 ≤
          4 * R ^ 2 / (R ^ 2 + ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (R ^ 2 + ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2) ^ 2 ≤ (2 * R ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith [sq_nonneg R]
      calc 1 / (64 * R ^ 2) = 1 / 64 * (1 / R ^ 2) := by field_simp
        _ ≤ sphereC N R ^ 2 * (4 * R ^ 2 /
            (R ^ 2 + ‖chordVec N x - chordVec N (siteEmb j)‖ ^ 2) ^ 2) :=
          mul_le_mul hcs h1 (by positivity) (sq_nonneg _)
    have he : ∀ k, ‖sphereTest N R x k - sphereTest N R x j - D (siteVec N k - siteVec N j)‖ ≤
        K * Real.sqrt lam *
          (‖siteVec N j - siteVec N k‖ * min 1 (‖siteVec N j - siteVec N k‖ / R)) := by
      intro k
      rw [norm_sub_rev (siteVec N j)]
      set r := ‖siteVec N k - siteVec N j‖ with hr
      have hr0 : 0 ≤ r := norm_nonneg _
      have hsl : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
      by_cases hrR : r ≤ R
      · have h3 := (hid N R hR1 hRN x k j).2.2
        rw [min_eq_right ((div_le_one hR).mpr hrR)]
        calc _ ≤ CY * Real.sqrt lam * r ^ 2 / R := h3
          _ = CY * Real.sqrt lam * (r * (r / R)) := by ring
          _ ≤ K * Real.sqrt lam * (r * (r / R)) := by
              gcongr
              linarith
      · push Not at hrR
        rw [min_eq_left ((one_le_div hR).mpr hrR.le), mul_one]
        have h1 := (hid N R hR1 hRN x k j).1
        have hlk : sphereLam N R x (siteEmb k) ≤ 4096 * lam := by
          have := ck_lam_le N hR x (siteEmb k)
          have hcs := sphere_c_sq_le N hR hRN
          have : sphereC N R ^ 2 * (4 / R ^ 2) ≤ 64 / R ^ 2 := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
            linarith
          have : 64 / R ^ 2 = 4096 * (1 / (64 * R ^ 2)) := by field_simp; ring
          linarith
        have hkj : ‖sphereTest N R x k - sphereTest N R x j‖ ≤ 8 * r * Real.sqrt lam := by
          refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
          rw [h1, ← hr, mul_pow, mul_pow, Real.sq_sqrt hlam0]
          have hs : Real.sqrt (sphereLam N R x (siteEmb k) * lam) ≤ 64 * lam := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith
          nlinarith [sq_nonneg r]
        calc _ ≤ ‖sphereTest N R x k - sphereTest N R x j‖ + ‖D (siteVec N k - siteVec N j)‖ :=
              norm_sub_le _ _
          _ ≤ 8 * r * Real.sqrt lam + Real.sqrt lam * r := by rw [hDn, ← hr]; linarith
          _ ≤ K * Real.sqrt lam * r := by
              have : 9 ≤ K := by linarith
              nlinarith [mul_nonneg hsl hr0]
    have hsplit : ∑ k, scatP S j k • (sphereTest N R x k - sphereTest N R x j) =
        D (∑ k, scatP S j k • (siteVec N k - siteVec N j)) + ∑ k, scatP S j k •
          (sphereTest N R x k - sphereTest N R x j - D (siteVec N k - siteVec N j)) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [D.map_smul, ← smul_add]
      congr 1
      abel
    have hmain : Real.sqrt lam * M ≤ A x + K * Real.sqrt lam * B := by
      have h1 : Real.sqrt lam * M = ‖D (∑ k, scatP S j k • (siteVec N k - siteVec N j))‖ := by
        rw [hDn]
      have h2 : D (∑ k, scatP S j k • (siteVec N k - siteVec N j)) =
          (∑ k, scatP S j k • (sphereTest N R x k - sphereTest N R x j)) - ∑ k, scatP S j k •
            (sphereTest N R x k - sphereTest N R x j - D (siteVec N k - siteVec N j)) := by
        rw [hsplit]; abel
      have h3 : ‖∑ k, scatP S j k •
          (sphereTest N R x k - sphereTest N R x j - D (siteVec N k - siteVec N j))‖ ≤
          K * Real.sqrt lam * B := by
        refine (norm_sum_le _ _).trans ?_
        rw [hBdef, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP0 k)]
        calc scatP S j k * ‖sphereTest N R x k - sphereTest N R x j -
              D (siteVec N k - siteVec N j)‖
            ≤ scatP S j k * (K * Real.sqrt lam *
              (‖siteVec N j - siteVec N k‖ * min 1 (‖siteVec N j - siteVec N k‖ / R))) :=
              mul_le_mul_of_nonneg_left (he k) (hP0 k)
          _ = _ := by ring
      rw [h1, h2]
      exact (norm_sub_le _ _).trans (by simp only [hA]; linarith)
    have hsq : (Real.sqrt lam * M) ^ 2 ≤ (A x + K * Real.sqrt lam * B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmain 2
    rw [mul_pow, Real.sq_sqrt hlam0] at hsq
    have : (A x + K * Real.sqrt lam * B) ^ 2 ≤ 2 * A x ^ 2 + 2 * K ^ 2 * B ^ 2 * lam := by
      have e : (K * Real.sqrt lam * B) ^ 2 = K ^ 2 * B ^ 2 * lam := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hlam0]; ring
      nlinarith [sq_nonneg (A x - K * Real.sqrt lam * B)]
    linarith
  -- integration over the restricted set
  have hSm : MeasurableSet Sset :=
    (ck_box_meas N).inter (measurableSet_le
      (((ck_chord_cont N).sub continuous_const).norm.measurable) measurable_const)
  have hSsub : Sset ⊆ torusBox N := Set.inter_subset_left
  have hGm := ck_G_meas2 hg m y
  have hGb : ∀ x, |gKer N m (clipG N L₀ π) y x| ≤ 64 / L₀ ^ 2 := fun x => by
    rw [abs_of_nonneg (ck_G_bound hg m y x).1]; exact (ck_G_bound hg m y x).2
  have iGA : IntegrableOn (fun x => gKer N m (clipG N L₀ π) y x * A x ^ 2) (torusBox N) :=
    ck_int_cont N hGm hGb (hAc.pow 2)
  have iLG : IntegrableOn (fun x => sphereLam N R x (siteEmb j) * gKer N m (clipG N L₀ π) y x)
      (torusBox N) := by
    have := ck_int_cont N hGm hGb (ck_lam_cont' N hR continuous_id continuous_const
      (g := fun _ => siteEmb j))
    refine this.congr_fun (fun x _ => ?_) (ck_box_meas N)
    exact mul_comm _ _
  have hineq : ∫ x in Sset, (sphereLam N R x (siteEmb j) * gKer N m (clipG N L₀ π) y x) * M ^ 2 ≤
      ∫ x in Sset, (2 * (gKer N m (clipG N L₀ π) y x * A x ^ 2) +
        2 * K ^ 2 * B ^ 2 * (sphereLam N R x (siteEmb j) * gKer N m (clipG N L₀ π) y x)) := by
    refine setIntegral_mono_on ((iLG.mono_set hSsub).mul_const _)
      (((iGA.mono_set hSsub).const_mul 2).add ((iLG.mono_set hSsub).const_mul _)) hSm
      fun x hx => ?_
    have hk := hkey x hx
    have hG0 := (ck_G_bound hg m y x).1
    nlinarith [mul_le_mul_of_nonneg_left hk hG0]
  rw [integral_mul_const, integral_add ((iGA.mono_set hSsub).const_mul 2)
    ((iLG.mono_set hSsub).const_mul _), integral_const_mul, integral_const_mul] at hineq
  have hGA : ∫ x in Sset, gKer N m (clipG N L₀ π) y x * A x ^ 2 ≤ T := by
    rw [hTeq]
    exact setIntegral_mono_set iGA (ae_of_all _ fun x =>
      mul_nonneg (ck_G_bound hg m y x).1 (sq_nonneg _)) (Eventually.of_forall hSsub)
  have hT0 : 0 ≤ T := by
    rw [hTeq]
    exact setIntegral_nonneg (ck_box_meas N) fun x _ =>
      mul_nonneg (ck_G_bound hg m y x).1 (sq_nonneg _)
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos hc hGj) hH
  have hM2 : M ^ 2 ≤ 2 / c * (T / Gj) + 2 * K ^ 2 * B ^ 2 := by
    have h1 : H * M ^ 2 ≤ 2 * T + 2 * K ^ 2 * B ^ 2 * H := by linarith
    have h2 : M ^ 2 ≤ 2 * T / H + 2 * K ^ 2 * B ^ 2 := by
      rw [div_add' _ _ _ hHpos.ne', le_div_iff₀ hHpos]
      linarith
    have h3 : 2 * T / H ≤ 2 / c * (T / Gj) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hHpos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 2 * T)]
    linarith
  set q := Real.sqrt (T / Gj) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q ^ 2 = T / Gj := Real.sq_sqrt (div_nonneg hT0 hGj.le)
  have hcc : Real.sqrt (2 / c) ^ 2 = 2 / c := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (2 / c) := Real.sqrt_nonneg _
  have hMle : M ≤ Real.sqrt (2 / c) * q + 2 * K * B := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have : (Real.sqrt (2 / c) * q + 2 * K * B) ^ 2 ≥ 2 / c * (T / Gj) + 4 * K ^ 2 * B ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hs0 hq0) (mul_nonneg hK0.le hB0)]
    nlinarith [sq_nonneg B, sq_nonneg K]
  calc M ≤ Real.sqrt (2 / c) * q + 2 * K * B := hMle
    _ ≤ (Real.sqrt (2 / c) + 2 * K) * q + (Real.sqrt (2 / c) + 2 * K) * B := by
        have h1 : 0 ≤ 2 * K * q := by positivity
        have h2 : 0 ≤ Real.sqrt (2 / c) * B := mul_nonneg hs0 hB0
        have e : (Real.sqrt (2 / c) + 2 * K) * q + (Real.sqrt (2 / c) + 2 * K) * B =
            (Real.sqrt (2 / c) * q + 2 * K * B) + (2 * K * q + Real.sqrt (2 / c) * B) := by ring
        rw [e]
        linarith

/-! ### Row algebra of `W`, `α`, `P` -/

private theorem ck_W_nonneg {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℂ)
    (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

private theorem ck_alpha_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => ck_W_nonneg S i k

/-- `α_j P_{jk} = W_{jk}`. -/
private theorem ck_alpha_P {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (j k : ι) : scatAlpha S j * scatP S j k = scatW S j k := by
  by_cases h : scatAlpha S j = 0
  · rw [h, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => ck_W_nonneg S j k).1 h k
      (Finset.mem_univ _)).symm
  · unfold scatP
    field_simp

private theorem ck_sumP_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    (j : ι) : ∑ k, scatP S j k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  change scatAlpha S j / scatAlpha S j ≤ 1
  by_cases h : scatAlpha S j = 0
  · rw [h, div_zero]; exact zero_le_one
  · rw [div_self h]

private theorem ck_rowEn_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] (S : Matrix ι ι ℂ) (X : ι → F) (j : ι) :
    0 ≤ rowEn (scatW S) X j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ck_W_nonneg S j k) (sq_nonneg _)

/-- `α_j Σ_k P_{jk} |X_j − X_k|² = d_j`. -/
private theorem ck_alpha_moment {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] (S : Matrix ι ι ℂ) (X : ι → F) (j : ι) :
    scatAlpha S j * ∑ k, scatP S j k * ‖X j - X k‖ ^ 2 = rowEn (scatW S) X j := by
  rw [Finset.mul_sum]
  unfold rowEn
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ck_alpha_P]

/-- `α_j |m_j|² ≤ d_j` for the centroid `m_j = Σ_k P_{jk}(X_k − X_j)`. -/
private theorem ck_M_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Matrix ι ι ℂ) (X : ι → F) (j : ι) :
    scatAlpha S j * ‖∑ k, scatP S j k • (X k - X j)‖ ^ 2 ≤ rowEn (scatW S) X j := by
  have h1 : ‖∑ k, scatP S j k • (X k - X j)‖ ≤ ∑ k, scatP S j k * ‖X j - X k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ck_scatP_nonneg S j k), norm_sub_rev]
  have h2 : (∑ k, scatP S j k * ‖X j - X k‖) ^ 2 ≤
      (∑ k, scatP S j k * ‖X j - X k‖ ^ 2) * ∑ k, scatP S j k :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun k _ => mul_nonneg (ck_scatP_nonneg S j k) (sq_nonneg _))
      (fun k _ => ck_scatP_nonneg S j k) (fun k _ => le_of_eq (by ring))
  have hm : 0 ≤ ∑ k, scatP S j k * ‖X j - X k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ck_scatP_nonneg S j k) (sq_nonneg _)
  have hs := ck_sumP_le S j
  have h3 : ‖∑ k, scatP S j k • (X k - X j)‖ ^ 2 ≤ ∑ k, scatP S j k * ‖X j - X k‖ ^ 2 := by
    calc _ ≤ (∑ k, scatP S j k * ‖X j - X k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := by nlinarith
  calc _ ≤ scatAlpha S j * ∑ k, scatP S j k * ‖X j - X k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (ck_alpha_nonneg S j)
    _ = _ := ck_alpha_moment S X j

/-- `Z_j = α_j |Σ_k P_{jk}(f_k − f_j)|²`. -/
private theorem ck_rowZ_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Matrix ι ι ℂ) (f : ι → F) (j : ι) :
    rowZ (scatW S) f j = scatAlpha S j * ‖∑ k, scatP S j k • (f k - f j)‖ ^ 2 := by
  have hc : rowCent (scatW S) f j = scatAlpha S j • ∑ k, scatP S j k • (f k - f j) := by
    unfold rowCent
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ck_alpha_P]
  unfold rowZ
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ck_alpha_nonneg S j)]
  change (scatAlpha S j * _) ^ 2 / scatAlpha S j = _
  by_cases h : scatAlpha S j = 0
  · rw [h]; simp
  · field_simp

/-! ### The profile inequalities of §43.3.2 -/

private theorem ck_profPsi_nonneg {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) (b r : ℝ) :
    0 ≤ profPsi ψ b r := by
  unfold profPsi; split_ifs
  · exact hψ _
  · exact le_rfl

private theorem ck_profU_eq (ψ : ℝ → ℝ) (b r : ℝ) : profU ψ b r = r ^ 2 * profPsi ψ b r := by
  unfold profU profPsi; split_ifs <;> simp

/-- `r ψ_s(r) t min(1, t/R) ≤ Δ (r² + t²)`. -/
private theorem ck_psi_K9 {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) {b R Δ : ℝ} (hR : 0 < R)
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - b) * min 1 (r / R) ≤ Δ) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r * profPsi ψ b r * (t * min 1 (t / R)) ≤ Δ * (r ^ 2 + t ^ 2) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    simp only [profPsi, lt_self_iff_false, ite_false, mul_zero, zero_mul]
    positivity
  have hp : profPsi ψ b r = ψ (Real.logb 2 r - b) := by simp only [profPsi, h, ite_true]
  rw [hp]
  have hp0 : 0 ≤ ψ (Real.logb 2 r - b) := hψ _
  have h1 := hΔ r h
  have hm : 0 ≤ min 1 (t / R) := le_min zero_le_one (by positivity)
  by_cases htr : t ≤ r
  · have h2 : t * min 1 (t / R) ≤ r * min 1 (r / R) :=
      mul_le_mul htr (min_le_min_left _ (by gcongr)) hm hr
    calc r * ψ (Real.logb 2 r - b) * (t * min 1 (t / R))
        ≤ r * ψ (Real.logb 2 r - b) * (r * min 1 (r / R)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = r ^ 2 * (ψ (Real.logb 2 r - b) * min 1 (r / R)) := by ring
      _ ≤ r ^ 2 * Δ := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
      _ ≤ Δ * (r ^ 2 + t ^ 2) := by nlinarith [mul_nonneg hΔ0 (sq_nonneg t)]
  · push Not at htr
    by_cases hrR : R ≤ r
    · have hp1 : ψ (Real.logb 2 r - b) ≤ Δ := by
        rwa [min_eq_left ((one_le_div hR).2 hrR), mul_one] at h1
      have h3 : t * min 1 (t / R) ≤ t := by
        have := mul_le_mul_of_nonneg_left (min_le_left 1 (t / R)) ht
        linarith
      have h4 : ψ (Real.logb 2 r - b) * (t * min 1 (t / R)) ≤ Δ * t :=
        mul_le_mul hp1 h3 (by positivity) hΔ0
      calc r * ψ (Real.logb 2 r - b) * (t * min 1 (t / R))
          = r * (ψ (Real.logb 2 r - b) * (t * min 1 (t / R))) := by ring
        _ ≤ r * (Δ * t) := mul_le_mul_of_nonneg_left h4 hr
        _ ≤ Δ * (r ^ 2 + t ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left htr.le (mul_nonneg hΔ0 ht),
            mul_nonneg hΔ0 (sq_nonneg r)]
    · push Not at hrR
      rw [min_eq_right ((div_le_one hR).2 hrR.le)] at h1
      have hpr : ψ (Real.logb 2 r - b) * r ≤ Δ * R := by
        calc ψ (Real.logb 2 r - b) * r = ψ (Real.logb 2 r - b) * (r / R) * R := by
              field_simp
          _ ≤ Δ * R := mul_le_mul_of_nonneg_right h1 hR.le
      have htm : t * min 1 (t / R) ≤ t * (t / R) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht
      calc r * ψ (Real.logb 2 r - b) * (t * min 1 (t / R))
          = ψ (Real.logb 2 r - b) * r * (t * min 1 (t / R)) := by ring
        _ ≤ ψ (Real.logb 2 r - b) * r * (t * (t / R)) :=
          mul_le_mul_of_nonneg_left htm (by positivity)
        _ ≤ Δ * R * (t * (t / R)) := mul_le_mul_of_nonneg_right hpr (by positivity)
        _ = Δ * t ^ 2 := by field_simp
        _ ≤ Δ * (r ^ 2 + t ^ 2) := by nlinarith [mul_nonneg hΔ0 (sq_nonneg r)]

/-- `r ψ_s(r) M ≤ Δ (r² + r M)` for `M ≤ r_*`. -/
private theorem ck_psi_untag {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) {b rs Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - b) * min 1 (rs / r) ≤ Δ) {r M : ℝ} (hr : 0 ≤ r)
    (hM0 : 0 ≤ M) (hM : M ≤ rs) : r * profPsi ψ b r * M ≤ Δ * (r ^ 2 + r * M) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    simp only [profPsi, lt_self_iff_false, ite_false, mul_zero, zero_mul]
    positivity
  have hp : profPsi ψ b r = ψ (Real.logb 2 r - b) := by simp only [profPsi, h, ite_true]
  rw [hp]
  have hp0 : 0 ≤ ψ (Real.logb 2 r - b) := hψ _
  have h1 := hΔ r h
  by_cases hrs' : r ≤ rs
  · rw [min_eq_left ((one_le_div h).2 hrs'), mul_one] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr hM0), mul_nonneg hΔ0 (sq_nonneg r)]
  · push Not at hrs'
    rw [min_eq_right ((div_le_one h).2 hrs'.le)] at h1
    have h2 : ψ (Real.logb 2 r - b) * rs ≤ Δ * r := by
      calc ψ (Real.logb 2 r - b) * rs = ψ (Real.logb 2 r - b) * (rs / r) * r := by
            field_simp
        _ ≤ Δ * r := mul_le_mul_of_nonneg_right h1 hr
    calc r * ψ (Real.logb 2 r - b) * M ≤ r * ψ (Real.logb 2 r - b) * rs :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = r * (ψ (Real.logb 2 r - b) * rs) := by ring
      _ ≤ r * (Δ * r) := mul_le_mul_of_nonneg_left h2 hr
      _ ≤ Δ * (r ^ 2 + r * M) := by nlinarith [mul_nonneg hΔ0 (mul_nonneg hr hM0)]

/-! ### The tagged centroid (43.24) -/

/-- One tagged row of (43.24). -/
private theorem ck_row_tag {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ψ : ℝ → ℝ}
    (hψ : ∀ v, 0 ≤ ψ v) {bs R Δ : ℝ} (hR : 0 < R) (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - bs) * min 1 (r / R) ≤ Δ) (j : Site N)
    {Gj Tj C₃ : ℝ} (hG : 0 < Gj) (hT : 0 ≤ Tj) (hC : 0 < C₃)
    (hM : ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ ≤
      C₃ * Real.sqrt (Tj / Gj) + C₃ * ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ *
        min 1 (‖siteVec N j - siteVec N k‖ / R)) :
    ∑ i, Gj * scatW S j i * ‖siteVec N i - siteVec N j‖ *
        profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
        ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ ≤
      C₃ * Real.sqrt ((∑ k, scatW S j k * (Gj * profU ψ bs ‖siteVec N j - siteVec N k‖)) *
        ((∑ i, scatP S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * scatAlpha S j * Tj)) +
      2 * C₃ * Δ * (Gj * rowEn (scatW S) (siteVec N) j) := by
  set M := ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ with hMdef
  set S1 := ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ *
    profPsi ψ bs ‖siteVec N i - siteVec N j‖ with hS1
  set B := ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ *
    min 1 (‖siteVec N j - siteVec N k‖ / R) with hBdef
  set d := rowEn (scatW S) (siteVec N) j with hd
  have hW := ck_W_nonneg S j
  have hP := ck_scatP_nonneg S j
  have hpp : ∀ i, 0 ≤ profPsi ψ bs ‖siteVec N i - siteVec N j‖ :=
    fun i => ck_profPsi_nonneg hψ _ _
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hW i) (norm_nonneg _)) (hpp i)
  have hd0 : 0 ≤ d := ck_rowEn_nonneg S _ j
  have e1 : ∑ i, Gj * scatW S j i * ‖siteVec N i - siteVec N j‖ *
      profPsi ψ bs ‖siteVec N i - siteVec N j‖ * M = Gj * S1 * M := by
    rw [hS1, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  -- the first term, by Cauchy–Schwarz
  have hA : Gj * S1 * Real.sqrt (Tj / Gj) ≤
      Real.sqrt ((∑ k, scatW S j k * (Gj * profU ψ bs ‖siteVec N j - siteVec N k‖)) *
        ((∑ i, scatP S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * scatAlpha S j * Tj)) := by
    have ex : ∑ k, scatW S j k * (Gj * profU ψ bs ‖siteVec N j - siteVec N k‖) =
        Gj * ∑ i, scatW S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
          ‖siteVec N i - siteVec N j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ck_profU_eq, norm_sub_rev (siteVec N j)]
      ring
    have ez : (∑ i, scatP S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * scatAlpha S j =
        ∑ i, scatW S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ck_alpha_P S j i]
      ring
    have hcs : S1 ^ 2 ≤ (∑ i, scatW S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
          ‖siteVec N i - siteVec N j‖ ^ 2) *
        ∑ i, scatW S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖ :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (mul_nonneg (hW i) (hpp i)) (sq_nonneg _))
        (fun i _ => mul_nonneg (hW i) (hpp i)) (fun i _ => le_of_eq (by ring))
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Gj * S1 * Real.sqrt (Tj / Gj))]
    refine Real.sqrt_le_sqrt ?_
    rw [ex, ez]
    calc (Gj * S1 * Real.sqrt (Tj / Gj)) ^ 2 = Gj * S1 ^ 2 * Tj := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hT hG.le)]
          field_simp
      _ ≤ Gj * ((∑ i, scatW S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
          ‖siteVec N i - siteVec N j‖ ^ 2) *
          ∑ i, scatW S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * Tj := by
          gcongr
      _ = _ := by ring
  -- the second term, by `r ψ_s(r) t min(1, t/R) ≤ Δ (r² + t²)`
  have hB : S1 * B ≤ 2 * Δ * d := by
    have e2 : S1 * B = ∑ i, ∑ k, (scatW S j i * scatP S j k) *
        (‖siteVec N i - siteVec N j‖ * profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
          (‖siteVec N j - siteVec N k‖ * min 1 (‖siteVec N j - siteVec N k‖ / R))) := by
      rw [hS1, hBdef, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ i, ∑ k, (scatW S j i * scatP S j k) *
        (‖siteVec N i - siteVec N j‖ * profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
          (‖siteVec N j - siteVec N k‖ * min 1 (‖siteVec N j - siteVec N k‖ / R))) ≤
        ∑ i, ∑ k, (scatW S j i * scatP S j k) *
          (Δ * (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (ck_psi_K9 hψ hR hΔ0 hΔ (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (hW i) (hP k))
    have e3 : ∑ i, ∑ k, (scatW S j i * scatP S j k) *
          (Δ * (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) =
        Δ * ((∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2) * ∑ k, scatP S j k) +
        Δ * ((∑ i, scatW S j i) * ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ ^ 2) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e4 : ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2 = d := by
      rw [hd]; unfold rowEn
      exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
    have e5 : (∑ i, scatW S j i) * ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ ^ 2 = d :=
      ck_alpha_moment S (siteVec N) j
    have hs := ck_sumP_le S j
    rw [e2]
    refine h2.trans ?_
    rw [e3, e4, e5]
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hΔ0 hd0)]
  have hGS : 0 ≤ Gj * S1 := mul_nonneg hG.le hS10
  calc Gj * S1 * M ≤ Gj * S1 * (C₃ * Real.sqrt (Tj / Gj) + C₃ * B) :=
        mul_le_mul_of_nonneg_left hM hGS
    _ = C₃ * (Gj * S1 * Real.sqrt (Tj / Gj)) + C₃ * (Gj * (S1 * B)) := by ring
    _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hA hC.le
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hG.le) hC.le
        nlinarith

/-- One untagged row of (43.24). -/
private theorem ck_row_untag {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) {bs rs Δ : ℝ} (hrs : 0 < rs) (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - bs) * min 1 (rs / r) ≤ Δ) (j : Site N) {Gj : ℝ}
    (hG : 0 ≤ Gj) (hun : ¬ rs ^ 2 ≤ rowEn (scatW S) (siteVec N) j / scatAlpha S j) :
    ∑ i, Gj * scatW S j i * ‖siteVec N i - siteVec N j‖ *
        profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
        ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ ≤
      2 * Δ * (Gj * rowEn (scatW S) (siteVec N) j) := by
  set M := ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ with hMdef
  set d := rowEn (scatW S) (siteVec N) j with hd
  have hW := ck_W_nonneg S j
  have hd0 : 0 ≤ d := ck_rowEn_nonneg S _ j
  have hM0 : 0 ≤ M := norm_nonneg _
  have hMs := ck_M_sq S (siteVec N) j
  have hMrs : M ≤ rs := by
    by_cases hα : scatAlpha S j = 0
    · have : M = 0 := by
        rw [hMdef]
        simp only [scatP, hα, div_zero, zero_smul, Finset.sum_const_zero, norm_zero]
      rw [this]; exact hrs.le
    · have hα0 : 0 < scatAlpha S j := lt_of_le_of_ne (ck_alpha_nonneg S j) (Ne.symm hα)
      push Not at hun
      rw [div_lt_iff₀ hα0] at hun
      have : M ^ 2 < rs ^ 2 := by nlinarith
      exact (pow_lt_pow_iff_left₀ hM0 hrs.le two_ne_zero).1 this |>.le
  have hcs : (∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖) ^ 2 ≤
      (∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2) * ∑ i, scatW S j i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (hW i) (sq_nonneg _)) (fun i _ => hW i)
      (fun i _ => le_of_eq (by ring))
  have e4 : ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2 = d := by
    rw [hd]; unfold rowEn
    exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
  rw [e4] at hcs
  have hMW : M * ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ≤ d := by
    have hs0 : 0 ≤ ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (norm_nonneg _)
    refine (pow_le_pow_iff_left₀ (mul_nonneg hM0 hs0) hd0 two_ne_zero).1 ?_
    change (M * _) ^ 2 ≤ d ^ 2
    rw [mul_pow]
    have hα : (∑ i, scatW S j i) = scatAlpha S j := rfl
    rw [hα] at hcs
    calc M ^ 2 * (∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖) ^ 2
        ≤ M ^ 2 * (d * scatAlpha S j) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (scatAlpha S j * M ^ 2) * d := by ring
      _ ≤ d * d := mul_le_mul_of_nonneg_right hMs hd0
      _ = d ^ 2 := by ring
  have h1 : ∑ i, Gj * scatW S j i * ‖siteVec N i - siteVec N j‖ *
        profPsi ψ bs ‖siteVec N i - siteVec N j‖ * M ≤
      ∑ i, Gj * scatW S j i * (Δ * (‖siteVec N i - siteVec N j‖ ^ 2 +
        ‖siteVec N i - siteVec N j‖ * M)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := ck_psi_untag hψ hΔ0 hΔ (norm_nonneg (siteVec N i - siteVec N j)) hM0 hMrs
    have hGW : 0 ≤ Gj * scatW S j i := mul_nonneg hG (hW i)
    calc Gj * scatW S j i * ‖siteVec N i - siteVec N j‖ *
          profPsi ψ bs ‖siteVec N i - siteVec N j‖ * M
        = Gj * scatW S j i * (‖siteVec N i - siteVec N j‖ *
          profPsi ψ bs ‖siteVec N i - siteVec N j‖ * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hGW
  have e6 : ∑ i, Gj * scatW S j i * (Δ * (‖siteVec N i - siteVec N j‖ ^ 2 +
        ‖siteVec N i - siteVec N j‖ * M)) =
      Gj * Δ * ((∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖ ^ 2) +
        M * ∑ i, scatW S j i * ‖siteVec N i - siteVec N j‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine h1.trans ?_
  rw [e6, e4]
  have hGD : 0 ≤ Gj * Δ := mul_nonneg hG hΔ0
  nlinarith [mul_le_mul_of_nonneg_left hMW hGD]

/-- The sum over rows in (43.24). -/
private theorem ck_assemble {ι : Type*} [Fintype ι] (F : Finset ι)
    (L x z e : ι → ℝ) {C₃ Δ : ℝ} (hC : 0 < C₃) (hΔ0 : 0 ≤ Δ) (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ j, 0 ≤ z j) (he : ∀ j, 0 ≤ e j)
    (htag : ∀ j ∈ F, L j ≤ C₃ * Real.sqrt (x j * z j) + 2 * C₃ * Δ * e j)
    (hun : ∀ j ∉ F, L j ≤ 2 * Δ * e j) :
    ∑ j, L j ≤ (2 * C₃ + 2) * Real.sqrt ((∑ j, x j) * ∑ j ∈ F, z j) +
      (2 * C₃ + 2) * Δ * ∑ j, e j := by
  rw [← Finset.sum_add_sum_compl F L, ← Finset.sum_add_sum_compl F e]
  have h1 : ∑ j ∈ F, L j ≤ ∑ j ∈ F, (C₃ * Real.sqrt (x j * z j) + 2 * C₃ * Δ * e j) :=
    Finset.sum_le_sum htag
  have h2 : ∑ j ∈ Fᶜ, L j ≤ ∑ j ∈ Fᶜ, 2 * Δ * e j :=
    Finset.sum_le_sum fun j hj => hun j (Finset.mem_compl.1 hj)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  rw [← Finset.mul_sum] at h2
  have h3 : ∑ j ∈ F, Real.sqrt (x j * z j) ≤ Real.sqrt ((∑ j, x j) * ∑ j ∈ F, z j) := by
    calc ∑ j ∈ F, Real.sqrt (x j * z j) = ∑ j ∈ F, Real.sqrt (x j) * Real.sqrt (z j) :=
          Finset.sum_congr rfl fun j _ => Real.sqrt_mul (hx j) _
      _ ≤ Real.sqrt (∑ j ∈ F, x j) * Real.sqrt (∑ j ∈ F, z j) :=
          Real.sum_sqrt_mul_sqrt_le F hx hz
      _ ≤ Real.sqrt (∑ j, x j) * Real.sqrt (∑ j ∈ F, z j) :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg hx)) (Real.sqrt_nonneg _)
      _ = _ := (Real.sqrt_mul (Finset.sum_nonneg fun j _ => hx j) _).symm
  have hEF : 0 ≤ ∑ j ∈ F, e j := Finset.sum_nonneg fun j _ => he j
  have hEc : 0 ≤ ∑ j ∈ Fᶜ, e j := Finset.sum_nonneg fun j _ => he j
  have hsq : 0 ≤ Real.sqrt ((∑ j, x j) * ∑ j ∈ F, z j) := Real.sqrt_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 hC.le
  nlinarith [mul_nonneg hΔ0 hEF, mul_nonneg hC.le (mul_nonneg hΔ0 hEc), mul_nonneg hC.le hsq]

/-- `Z'_{ψ,≥}` as a sum over the tagged rows. -/
private theorem ck_clipZ_eq {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : TorusDensity N C₀ L g) (m : ℕ) (y : ℝ × ℝ) (S : Matrix (Site N) (Site N) ℂ)
    (ψ : ℝ → ℝ) (bs rs : ℝ) :
    clipZ N m g y S ψ bs rs = ∑ j ∈ Finset.univ.filter
        (fun j => rs ^ 2 ≤ rowEn (scatW S) (siteVec N) j / scatAlpha S j),
      (∑ i, scatP S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * scatAlpha S j *
        testAt N m g y (fun f => ‖∑ k, scatP S j k • (f k - f j)‖ ^ 2) := by
  have hGb : ∀ x, |gKer N m g y x| ≤ C₀ / L ^ 2 := fun x => by
    rw [abs_of_nonneg (ck_G_bound hg m y x).1]; exact (ck_G_bound hg m y x).2
  unfold clipZ testAt
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ck_rowZ_eq]
    ring
  · intro j _
    exact (ck_int_cont N (ck_G_meas2 hg m y) hGb
      ((ck_A_cont N (2 ^ m) (scatP S j) j).pow 2)).const_mul _

/-- (43.24) at a fixed matrix and centre:
`Σ_{ji} g_j W_{ji} r_{ij} ψ_s(r_{ij}) |m_j| ≤ C √(D_w Z'_{ψ,≥}) + C Δ Σ_j g_j d_j`. -/
theorem centroid_tagged : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ)
    (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (ψ : ℝ → ℝ) (bs rs Δ : ℝ), (∀ v, 0 ≤ ψ v) → 0 < rs →
      (∀ r, 0 < r → ψ (Real.logb 2 r - bs) * (min 1 (r / 2 ^ m) + min 1 (rs / r)) ≤ Δ) →
    ∀ y : ℝ × ℝ,
      let G : Site N → ℝ := fun i => gKer N (m + 1) (clipG N L₀ π) y (siteEmb i)
      let r : Site N → Site N → ℝ := fun i k => ‖siteVec N i - siteVec N k‖
      ∑ j, ∑ i, G j * scatW S j i * r i j * profPsi ψ bs (r i j) *
          ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ ≤
        C * Real.sqrt (wEnergy S (fun i k => G i * profU ψ bs (r i k)) *
            clipZ N m (clipG N L₀ π) y S ψ bs rs) +
          C * Δ * ∑ j, G j * rowEn (scatW S) (siteVec N) j := by
  obtain ⟨C₃, hC₃, hcomp⟩ := centroid_compare
  refine ⟨2 * C₃ + 2, by positivity, fun N m _ L₀ π hπ hmL hLN S ψ bs rs Δ hψ hrs hΔ y => ?_⟩
  intro G r
  have hR : (0 : ℝ) < 2 ^ m := ck_two_pos m
  have hL0 : 0 < L₀ := lt_of_lt_of_le hR hmL
  have hg := ck_clipG_density N hL0 hLN (π := π)
  have hΔ1 : ∀ t, 0 < t → ψ (Real.logb 2 t - bs) * min 1 (t / 2 ^ m) ≤ Δ := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (le_min zero_le_one (by positivity))) (hψ _)) (hΔ t ht)
  have hΔ2 : ∀ t, 0 < t → ψ (Real.logb 2 t - bs) * min 1 (rs / t) ≤ Δ := fun t ht =>
    le_trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (le_min zero_le_one (by positivity))) (hψ _)) (hΔ t ht)
  have hΔ0 : 0 ≤ Δ :=
    le_trans (mul_nonneg (hψ _) (le_min zero_le_one (by positivity))) (hΔ2 1 one_pos)
  have hG0 : ∀ j, 0 < G j := fun j => ck_G_pos N hL0 hLN (π := π) m y (siteEmb j)
  have hT0 : ∀ j, 0 ≤ testAt N m (clipG N L₀ π) y
      (fun f => ‖∑ k, scatP S j k • (f k - f j)‖ ^ 2) := fun j =>
    setIntegral_nonneg (ck_box_meas N) fun x _ =>
      mul_nonneg (ck_G_bound hg m y x).1 (sq_nonneg _)
  rw [ck_clipZ_eq hg m y S ψ bs rs]
  refine ck_assemble _ _
    (fun j => ∑ k, scatW S j k * (G j * profU ψ bs (r j k)))
    (fun j => (∑ i, scatP S j i * profPsi ψ bs ‖siteVec N i - siteVec N j‖) * scatAlpha S j *
      testAt N m (clipG N L₀ π) y (fun f => ‖∑ k, scatP S j k • (f k - f j)‖ ^ 2))
    (fun j => G j * rowEn (scatW S) (siteVec N) j) hC₃ hΔ0 (fun j => ?_) (fun j => ?_)
    (fun j => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · refine Finset.sum_nonneg fun k _ => mul_nonneg (ck_W_nonneg S j k)
      (mul_nonneg (hG0 j).le ?_)
    rw [ck_profU_eq]
    exact mul_nonneg (sq_nonneg _) (ck_profPsi_nonneg hψ _ _)
  · exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg
      (ck_scatP_nonneg S j i) (ck_profPsi_nonneg hψ _ _)) (ck_alpha_nonneg S j)) (hT0 j)
  · exact mul_nonneg (hG0 j).le (ck_rowEn_nonneg S _ j)
  · exact ck_row_tag S hψ hR hΔ0 hΔ1 j (hG0 j) (hT0 j) hC₃
      (hcomp N m L₀ π hπ hmL hLN S y j)
  · exact ck_row_untag S hψ hrs hΔ0 hΔ2 j (hG0 j).le (fun h => hj (by simp [h]))

/-! ### The spread weight `v` of §43.3.2 -/

private theorem ck_profU_nonneg {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) (b t : ℝ) :
    0 ≤ profU ψ b t := by
  rw [ck_profU_eq]
  exact mul_nonneg (sq_nonneg _) (ck_profPsi_nonneg hψ _ _)

private theorem ck_profU_pos_eq (ψ : ℝ → ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    profU ψ b t = t ^ 2 * ψ (Real.logb 2 t - b) := by
  simp only [profU, ht, ite_true]

/-- `w(t) min(1, ρ/R) ≤ Δ (ρ² + t²)`. -/
private theorem ck_w_spread {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) {b R Δ : ℝ} (hR : 0 < R)
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - b) * min 1 (r / R) ≤ Δ) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) : profU ψ b t * min 1 (ρ / R) ≤ Δ * (ρ ^ 2 + t ^ 2) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    simp only [profU, lt_self_iff_false, ite_false, zero_mul]
    positivity
  rw [ck_profU_pos_eq ψ b h]
  have hu := hψ (Real.logb 2 t - b)
  have h1 := hΔ t h
  have hm0 : 0 ≤ min 1 (ρ / R) := le_min zero_le_one (by positivity)
  by_cases htR : R ≤ t
  · rw [min_eq_left ((one_le_div hR).2 htR), mul_one] at h1
    calc t ^ 2 * ψ (Real.logb 2 t - b) * min 1 (ρ / R) ≤ t ^ 2 * ψ (Real.logb 2 t - b) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ t ^ 2 * Δ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      _ ≤ Δ * (ρ ^ 2 + t ^ 2) := by nlinarith [mul_nonneg hΔ0 (sq_nonneg ρ)]
  · push Not at htR
    rw [min_eq_right ((div_le_one hR).2 htR.le)] at h1
    have hut : ψ (Real.logb 2 t - b) * t ≤ Δ * R := by
      calc ψ (Real.logb 2 t - b) * t = ψ (Real.logb 2 t - b) * (t / R) * R := by field_simp
        _ ≤ Δ * R := mul_le_mul_of_nonneg_right h1 hR.le
    calc t ^ 2 * ψ (Real.logb 2 t - b) * min 1 (ρ / R)
        ≤ t ^ 2 * ψ (Real.logb 2 t - b) * (ρ / R) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = t * ρ * (ψ (Real.logb 2 t - b) * t) / R := by ring
      _ ≤ t * ρ * (Δ * R) / R := by gcongr
      _ = Δ * (t * ρ) := by field_simp
      _ ≤ Δ * (ρ ^ 2 + t ^ 2) := by
          nlinarith [mul_nonneg hΔ0 (sq_nonneg (t - ρ)), mul_nonneg hΔ0 (mul_nonneg h.le hρ)]

/-- `w(t) ≤ 2Δ t²` for `t ≥ R/2`. -/
private theorem ck_w_far {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) {b R Δ : ℝ} (hR : 0 < R)
    (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - b) * min 1 (r / R) ≤ Δ) {t : ℝ} (ht : 0 < t)
    (htR : R ≤ 2 * t) : profU ψ b t ≤ 2 * Δ * t ^ 2 := by
  rw [ck_profU_pos_eq ψ b ht]
  have hu := hψ (Real.logb 2 t - b)
  have h1 := hΔ t ht
  have hu2 : ψ (Real.logb 2 t - b) ≤ 2 * Δ := by
    by_cases h : R ≤ t
    · rw [min_eq_left ((one_le_div hR).2 h), mul_one] at h1
      have : 0 ≤ Δ := hu.trans h1
      linarith
    · push Not at h
      rw [min_eq_right ((div_le_one hR).2 h.le)] at h1
      have hut : ψ (Real.logb 2 t - b) * t ≤ Δ * R := by
        calc ψ (Real.logb 2 t - b) * t = ψ (Real.logb 2 t - b) * (t / R) * R := by field_simp
          _ ≤ Δ * R := mul_le_mul_of_nonneg_right h1 hR.le
      have hΔ0 : 0 ≤ Δ := by
        have : 0 ≤ ψ (Real.logb 2 t - b) * (t / R) := mul_nonneg hu (by positivity)
        linarith
      have : ψ (Real.logb 2 t - b) * t ≤ 2 * Δ * t := by nlinarith
      exact le_of_mul_le_mul_right this ht
  calc t ^ 2 * ψ (Real.logb 2 t - b) ≤ t ^ 2 * (2 * Δ) :=
        mul_le_mul_of_nonneg_left hu2 (sq_nonneg t)
    _ = 2 * Δ * t ^ 2 := by ring

/-- `w(t) ≤ L² Δ / 2` for `t ≤ L/2` and `R ≤ L`. -/
private theorem ck_w_cap {ψ : ℝ → ℝ} (hψ : ∀ v, 0 ≤ ψ v) {b R Δ L : ℝ} (hR : 0 < R)
    (hRL : R ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - b) * min 1 (r / R) ≤ Δ)
    {t : ℝ} (ht : 0 ≤ t) (htL : t ≤ L / 2) : profU ψ b t ≤ L ^ 2 * Δ / 2 := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    simp only [profU, lt_self_iff_false, ite_false]
    positivity
  rw [ck_profU_pos_eq ψ b h]
  have hu := hψ (Real.logb 2 t - b)
  have h1 := hΔ t h
  by_cases htR : R ≤ t
  · rw [min_eq_left ((one_le_div hR).2 htR), mul_one] at h1
    have ht2 : t ^ 2 ≤ L ^ 2 / 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t), mul_le_mul_of_nonneg_right ht2 hΔ0,
      mul_nonneg hΔ0 (sq_nonneg L)]
  · push Not at htR
    rw [min_eq_right ((div_le_one hR).2 htR.le)] at h1
    have hut : ψ (Real.logb 2 t - b) * t ≤ Δ * R := by
      calc ψ (Real.logb 2 t - b) * t = ψ (Real.logb 2 t - b) * (t / R) * R := by field_simp
        _ ≤ Δ * R := mul_le_mul_of_nonneg_right h1 hR.le
    have h2 : t * (ψ (Real.logb 2 t - b) * t) ≤ t * (Δ * L) :=
      mul_le_mul_of_nonneg_left (hut.trans (mul_le_mul_of_nonneg_left hRL hΔ0)) h.le
    have h3 : t * (Δ * L) ≤ L / 2 * (Δ * L) :=
      mul_le_mul_of_nonneg_right htL (mul_nonneg hΔ0 (hR.le.trans hRL))
    nlinarith

private theorem ck_w_le {ψ : ℝ → ℝ} (hψ1 : ∀ v, ψ v ≤ 1) (b t : ℝ) : profU ψ b t ≤ t ^ 2 := by
  unfold profU
  split_ifs
  · nlinarith [hψ1 (Real.logb 2 t - b), sq_nonneg t]
  · exact sq_nonneg t

/-- (43.25), (43.26), and `0 ≤ v_{ik} ≤ 32Δ`, `∫ v_{ik} dy ≤ r_{ik}²`
(§43.3.2). -/
theorem clipV_spread : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ)
    (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ (β : ℝ) (ψ b : ℝ → ℝ) (s Δ : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
      (∀ r, 0 < r → ψ (Real.logb 2 r - b s) * min 1 (r / 2 ^ m) ≤ Δ) →
    let G : ℝ × ℝ → Site N → ℝ := fun y i => gKer N (m + 1) (clipG N L₀ π) y (siteEmb i)
    let r : Site N → Site N → ℝ := fun i k => ‖siteVec N i - siteVec N k‖
    (∀ i j k : Site N, ∫ y in torusBox N,
        |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) (r i k)| ≤
          C * Δ * (r i j ^ 2 + r j k ^ 2)) ∧
    (∀ (i j : Site N) (t : ℝ), 0 ≤ t → ∫ y in torusBox N,
        |G y i - G y j| * profU ψ (b s) t ≤ C * Δ * (r i j ^ 2 + t ^ 2)) ∧
    (∀ y i k, 0 ≤ clipV ψ b G L₀ s y i k ∧ clipV ψ b G L₀ s y i k ≤ 32 * Δ) ∧
    (∀ i k, ∫ y in torusBox N, clipV ψ b G L₀ s y i k ≤ r i k ^ 2) := by
  refine ⟨45, by norm_num, fun N m _ L₀ π hπ hmL hLN β ψ b s Δ _ _ hψ hΔ => ?_⟩
  intro G r
  have hR : (0 : ℝ) < 2 ^ m := ck_two_pos m
  have hL0 : 0 < L₀ := lt_of_lt_of_le hR hmL
  have hg := ck_clipG_density N hL0 hLN (π := π)
  have hK : IsSpreadKernel N 15 (2 ^ m) G := isSpreadKernel_gKer (hmL.trans hLN) hg
  have hψ0 : ∀ v, 0 ≤ ψ v := fun v => (hψ.pos v).le
  have hΔ0 : 0 ≤ Δ :=
    le_trans (mul_nonneg (hψ0 _) (le_min zero_le_one (by positivity))) (hΔ 1 one_pos)
  have hGl : ∀ y i, G y i ≤ 64 / L₀ ^ 2 := fun y i => (ck_G_bound hg (m + 1) y _).2
  have hw0 := ck_profU_nonneg hψ0 (b s)
  have hspread : ∀ (i j : Site N) (t : ℝ), 0 ≤ t → ∫ y in torusBox N,
      |G y i - G y j| * profU ψ (b s) t ≤ 15 * Δ * (r i j ^ 2 + t ^ 2) := by
    intro i j t ht
    rw [integral_mul_const]
    calc (∫ y in torusBox N, |G y i - G y j|) * profU ψ (b s) t
        ≤ 15 * min 1 (r i j / 2 ^ m) * profU ψ (b s) t :=
          mul_le_mul_of_nonneg_right (hK.spread i j) (hw0 t)
      _ = 15 * (profU ψ (b s) t * min 1 (r i j / 2 ^ m)) := by ring
      _ ≤ 15 * (Δ * (r i j ^ 2 + t ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact ck_w_spread hψ0 hR hΔ0 hΔ (norm_nonneg (siteVec N i - siteVec N j)) ht
      _ = _ := by ring
  refine ⟨fun i j k => ?_, fun i j t ht => ?_, fun y i k => ?_, fun i k => ?_⟩
  · have htri : r i k ≤ r i j + r j k :=
      norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (siteVec N j) (siteVec N k)
    have hij : 0 ≤ r i j := norm_nonneg _
    have hjk : 0 ≤ r j k := norm_nonneg _
    have hik : 0 ≤ r i k := norm_nonneg _
    have hik2 : r i k ^ 2 ≤ 2 * r i j ^ 2 + 2 * r j k ^ 2 := by
      have := pow_le_pow_left₀ hik htri 2
      nlinarith [sq_nonneg (r i j - r j k)]
    by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · have e : ∀ y, |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) (r i k)| =
          |G y i - G y j| * profU ψ (b s) (r i k) := by
        intro y
        simp only [clipV, hc, ite_true]
        rw [← sub_mul, abs_mul, abs_of_nonneg (hw0 _)]
      simp_rw [e]
      calc _ ≤ 15 * Δ * (r i j ^ 2 + r i k ^ 2) := hspread i j _ hik
        _ ≤ 45 * Δ * (r i j ^ 2 + r j k ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_left hik2 hΔ0, mul_nonneg hΔ0 (sq_nonneg (r i j)),
              mul_nonneg hΔ0 (sq_nonneg (r j k))]
    · have e : ∀ y, |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) (r i k)| =
          G y j * profU ψ (b s) (r i k) := by
        intro y
        simp only [clipV, hc, ite_false, zero_sub, abs_neg]
        exact abs_of_nonneg (mul_nonneg (hK.nonneg y j) (hw0 _))
      simp_rw [e]
      rw [integral_mul_const, hK.mass, one_mul]
      push Not at hc
      have hpos : 0 < r i k := lt_of_le_of_lt (by positivity) hc
      have hf : profU ψ (b s) (r i k) ≤ 2 * Δ * r i k ^ 2 :=
        ck_w_far hψ0 hR hΔ hpos (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hik2 hΔ0, mul_nonneg hΔ0 (sq_nonneg (r i j)),
        mul_nonneg hΔ0 (sq_nonneg (r j k))]
  · refine (hspread i j t ht).trans ?_
    have h0 : 0 ≤ Δ * (r i j ^ 2 + t ^ 2) := by positivity
    linarith
  · by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · simp only [clipV, hc, ite_true]
      refine ⟨mul_nonneg (hK.nonneg y i) (hw0 _), ?_⟩
      have hw := ck_w_cap hψ0 hR hmL hΔ0 hΔ (norm_nonneg _) hc
      calc G y i * profU ψ (b s) ‖siteVec N i - siteVec N k‖
          ≤ 64 / L₀ ^ 2 * (L₀ ^ 2 * Δ / 2) :=
            mul_le_mul (hGl y i) hw (hw0 _) (by positivity)
        _ = 32 * Δ := by field_simp; ring
    · simp only [clipV, hc, ite_false]
      exact ⟨le_rfl, by linarith⟩
  · by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · have e : ∀ y, clipV ψ b G L₀ s y i k = G y i * profU ψ (b s) (r i k) := fun y => by
        simp only [clipV, hc, ite_true]
        rfl
      simp_rw [e]
      rw [integral_mul_const, hK.mass, one_mul]
      exact ck_w_le hψ.le_one _ _
    · have e : ∀ y, clipV ψ b G L₀ s y i k = 0 := fun y => by
        simp only [clipV, hc, ite_false]
      simp_rw [e]
      simp only [integral_zero]
      exact sq_nonneg _

/-! ### The integrated spatial error of §43.3.2 -/

/-- `Σ_i Σ_k W_{ji} P_{jk} (|X_j − X_i|² + |X_j − X_k|²) ≤ 2 d_j`. -/
private theorem ck_row2 {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [NormedAddCommGroup F] (S : Matrix ι ι ℂ) (X : ι → F) (j : ι) :
    ∑ i, ∑ k, scatW S j i * scatP S j k * (‖X j - X i‖ ^ 2 + ‖X j - X k‖ ^ 2) ≤
      2 * rowEn (scatW S) X j := by
  have h1 : ∑ i, ∑ k, scatW S j i * scatP S j k * ‖X j - X i‖ ^ 2 ≤
      rowEn (scatW S) X j := by
    unfold rowEn
    refine Finset.sum_le_sum fun i _ => ?_
    have e : ∑ k, scatW S j i * scatP S j k * ‖X j - X i‖ ^ 2 =
        scatW S j i * ‖X j - X i‖ ^ 2 * ∑ k, scatP S j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    calc _ ≤ scatW S j i * ‖X j - X i‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (ck_sumP_le S j)
            (mul_nonneg (ck_W_nonneg S j i) (sq_nonneg _))
      _ = _ := mul_one _
  have h2 : ∑ i, ∑ k, scatW S j i * scatP S j k * ‖X j - X k‖ ^ 2 =
      rowEn (scatW S) X j := by
    rw [← ck_alpha_moment S X j]
    unfold scatAlpha
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e : ∑ i, ∑ k, scatW S j i * scatP S j k * (‖X j - X i‖ ^ 2 + ‖X j - X k‖ ^ 2) =
      (∑ i, ∑ k, scatW S j i * scatP S j k * ‖X j - X i‖ ^ 2) +
        ∑ i, ∑ k, scatW S j i * scatP S j k * ‖X j - X k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  linarith

/-- `W_{ij} = W_{ji}` for a symmetric matrix. -/
private theorem ck_W_symm {ι : Type*} [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : Sᵀ = S)
    (i j : ι) : scatW S i j = scatW S j i := by
  have h := congrFun (congrFun hS j) i
  rw [Matrix.transpose_apply] at h
  by_cases hij : i = j
  · rw [hij]
  · simp only [scatW, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.one_apply_ne (Ne.symm hij), h]

private theorem ck_int_add {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun y => f y + g y) μ :=
  hf.add hg

/-- `d = Σ_j d_j`. -/
private theorem ck_transEnergy (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ j, rowEn (scatW S) (siteVec N) j := by
  simp only [transEnergy, rowEn, scatW, siteVec_dist_sq]

/-- §43.3.2: the spatial error is nonnegative and its centre integral is at most
`C Δ d` for a symmetric matrix. -/
theorem clipErr_int : ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ)
    (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ), Sᵀ = S →
    ∀ (β : ℝ) (ψ b : ℝ → ℝ) (s Δ : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
      (∀ r, 0 < r → ψ (Real.logb 2 r - b s) * min 1 (r / 2 ^ m) ≤ Δ) →
    let G : ℝ × ℝ → Site N → ℝ := fun y i => gKer N (m + 1) (clipG N L₀ π) y (siteEmb i)
    (∀ y, 0 ≤ clipErr S ψ b G L₀ s Δ y) ∧
      ∫ y in torusBox N, clipErr S ψ b G L₀ s Δ y ≤ C * Δ * transEnergy S := by
  obtain ⟨C₅, hC₅, hspr⟩ := clipV_spread
  refine ⟨1 + 20 * C₅, by positivity,
    fun N m _ L₀ π hπ hmL hLN S hS β ψ b s Δ hβ hβ' hψ hΔ => ?_⟩
  intro G
  have h1 : ∀ i j k : Site N, ∫ y in torusBox N,
      |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| ≤
        C₅ * Δ * (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2) :=
    (hspr N m L₀ π hπ hmL hLN β ψ b s Δ hβ hβ' hψ hΔ).1
  have h2 : ∀ (i j : Site N) (t : ℝ), 0 ≤ t → ∫ y in torusBox N,
      |G y i - G y j| * profU ψ (b s) t ≤ C₅ * Δ * (‖siteVec N i - siteVec N j‖ ^ 2 + t ^ 2) :=
    (hspr N m L₀ π hπ hmL hLN β ψ b s Δ hβ hβ' hψ hΔ).2.1
  have hR : (0 : ℝ) < 2 ^ m := ck_two_pos m
  have hL0 : 0 < L₀ := lt_of_lt_of_le hR hmL
  have hg := ck_clipG_density N hL0 hLN (π := π)
  have hK : IsSpreadKernel N 15 (2 ^ m) G := isSpreadKernel_gKer (hmL.trans hLN) hg
  have hψ0 : ∀ v, 0 ≤ ψ v := fun v => (hψ.pos v).le
  have hΔ0 : 0 ≤ Δ :=
    le_trans (mul_nonneg (hψ0 _) (le_min zero_le_one (by positivity))) (hΔ 1 one_pos)
  have hw0 := ck_profU_nonneg hψ0 (b s)
  let T : Site N → Site N → Site N → ℝ × ℝ → ℝ := fun i j k y =>
    |clipV ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
      |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| +
      |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖| +
      |G y i - G y j| * (profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
        profU ψ (b s) ‖siteVec N j - siteVec N k‖ + profU ψ (b s) ‖siteVec N i - siteVec N k‖)
  let E : Site N → ℝ := fun i => ∑ k, scatP S i k * profU ψ (b s) ‖siteVec N i - siteVec N k‖
  have hsplit : ∀ y, clipErr S ψ b G L₀ s Δ y =
      Δ * (∑ j, G y j * rowEn (scatW S) (siteVec N) j) +
        (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * T i j k y) +
          ∑ i, ∑ j, scatW S i j * |G y i - G y j| * (E i + E j) := fun y => rfl
  have hE0 : ∀ i, 0 ≤ E i := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (ck_scatP_nonneg S i k) (hw0 _)
  refine ⟨fun y => ?_, ?_⟩
  · rw [hsplit y]
    have hT0 : ∀ i j k, 0 ≤ T i j k y := fun i j k =>
      add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg (hw0 _) (hw0 _)) (hw0 _)))
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg hΔ0
        (Finset.sum_nonneg fun j _ => mul_nonneg (hK.nonneg y j) (ck_rowEn_nonneg S _ j))
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
        fun k _ => mul_nonneg (mul_nonneg (ck_W_nonneg S i j) (ck_scatP_nonneg S j k)) (hT0 i j k)
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (ck_W_nonneg S i j) (abs_nonneg _)) (add_nonneg (hE0 i) (hE0 j))
  -- integrability
  have hGi : ∀ i, Integrable (fun y => G y i) (volume.restrict (torusBox N)) := fun i =>
    ck_int (hK.meas i) (C := 15 / (2 ^ m) ^ 2) fun y => by
      rw [abs_of_nonneg (hK.nonneg y i)]; exact hK.le y i
  have hVi : ∀ i k, Integrable (fun y => clipV ψ b G L₀ s y i k)
      (volume.restrict (torusBox N)) := by
    intro i k
    by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · simp only [clipV, hc, ite_true]
      exact (hGi i).mul_const _
    · simp only [clipV, hc, ite_false]
      exact integrable_zero _ _ _
  have hAbs : ∀ i j k c, Integrable (fun y => |clipV ψ b G L₀ s y i k - G y j * c|)
      (volume.restrict (torusBox N)) :=
    fun i j k c => ((hVi i k).sub ((hGi j).mul_const c)).abs
  have hD : ∀ i j, Integrable (fun y => |G y i - G y j|) (volume.restrict (torusBox N)) :=
    fun i j => ((hGi i).sub (hGi j)).abs
  have hTi : ∀ i j k, Integrable (T i j k) (volume.restrict (torusBox N)) := fun i j k =>
    (((hAbs i j k _).add (hAbs i j j _)).add (hAbs j j k _)).add ((hD i j).mul_const _)
  -- the replacement terms
  have hTb : ∀ i j k, ∫ y in torusBox N, T i j k y ≤
      8 * C₅ * Δ * (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2) := by
    intro i j k
    have hik2 : ‖siteVec N i - siteVec N k‖ ^ 2 ≤
        2 * ‖siteVec N i - siteVec N j‖ ^ 2 + 2 * ‖siteVec N j - siteVec N k‖ ^ 2 := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (siteVec N j) (siteVec N k)
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖siteVec N i - siteVec N j‖ - ‖siteVec N j - siteVec N k‖)]
    have hjj : ‖siteVec N j - siteVec N j‖ = 0 := by simp
    have b1 := h1 i j k
    have b2 := h1 i j j
    have b3 := h1 j j k
    have b4 := h2 i j _ (norm_nonneg (siteVec N i - siteVec N j))
    have b5 := h2 i j _ (norm_nonneg (siteVec N j - siteVec N k))
    have b6 := h2 i j _ (norm_nonneg (siteVec N i - siteVec N k))
    rw [hjj] at b2 b3
    have a1 := hAbs i j k (profU ψ (b s) ‖siteVec N i - siteVec N k‖)
    have a2 := hAbs i j j (profU ψ (b s) ‖siteVec N i - siteVec N j‖)
    have a3 := hAbs j j k (profU ψ (b s) ‖siteVec N j - siteVec N k‖)
    have d1 := (hD i j).mul_const (profU ψ (b s) ‖siteVec N i - siteVec N j‖)
    have d2 := (hD i j).mul_const (profU ψ (b s) ‖siteVec N j - siteVec N k‖)
    have d3 := (hD i j).mul_const (profU ψ (b s) ‖siteVec N i - siteVec N k‖)
    have e : ∫ y in torusBox N, T i j k y =
        ∫ y in torusBox N, (((|clipV ψ b G L₀ s y i k -
            G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| +
          |clipV ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖|) +
          |clipV ψ b G L₀ s y j k - G y j * profU ψ (b s) ‖siteVec N j - siteVec N k‖|) +
          ((|G y i - G y j| * profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
            |G y i - G y j| * profU ψ (b s) ‖siteVec N j - siteVec N k‖) +
            |G y i - G y j| * profU ψ (b s) ‖siteVec N i - siteVec N k‖)) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [T]
      ring
    rw [e, integral_add (ck_int_add (ck_int_add a1 a2) a3) (ck_int_add (ck_int_add d1 d2) d3),
      integral_add (ck_int_add a1 a2) a3, integral_add a1 a2, integral_add (ck_int_add d1 d2) d3,
      integral_add d1 d2]
    have hC₅Δ : 0 ≤ C₅ * Δ := mul_nonneg hC₅.le hΔ0
    nlinarith [mul_le_mul_of_nonneg_left hik2 hC₅Δ,
      mul_nonneg hC₅Δ (sq_nonneg ‖siteVec N i - siteVec N j‖),
      mul_nonneg hC₅Δ (sq_nonneg ‖siteVec N j - siteVec N k‖)]
  -- the moment terms
  have hDw : ∀ (i j l : Site N), (∫ y in torusBox N, |G y i - G y j|) * E l ≤
      C₅ * Δ * ∑ k, scatP S l k *
        (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N l - siteVec N k‖ ^ 2) := by
    intro i j l
    change (∫ y in torusBox N, |G y i - G y j|) *
        ∑ k, scatP S l k * profU ψ (b s) ‖siteVec N l - siteVec N k‖ ≤ _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hb := h2 i j _ (norm_nonneg (siteVec N l - siteVec N k))
    rw [integral_mul_const] at hb
    calc (∫ y in torusBox N, |G y i - G y j|) *
          (scatP S l k * profU ψ (b s) ‖siteVec N l - siteVec N k‖)
        = scatP S l k * ((∫ y in torusBox N, |G y i - G y j|) *
            profU ψ (b s) ‖siteVec N l - siteVec N k‖) := by ring
      _ ≤ scatP S l k * (C₅ * Δ *
            (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N l - siteVec N k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hb (ck_scatP_nonneg S l k)
      _ = _ := by ring
  have hTE := ck_transEnergy N S
  have hA : ∫ y in torusBox N, Δ * ∑ j, G y j * rowEn (scatW S) (siteVec N) j =
      Δ * transEnergy S := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hGi j).mul_const _, hTE]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, hK.mass, one_mul]
  have hB : ∫ y in torusBox N, ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * T i j k y ≤
      16 * C₅ * Δ * transEnergy S := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ => (hTi i j k).const_mul _]
    calc ∑ j, ∫ y in torusBox N, ∑ i, ∑ k, scatW S i j * scatP S j k * T i j k y
        ≤ ∑ j, 8 * C₅ * Δ * ∑ i, ∑ k, scatW S j i * scatP S j k *
            (‖siteVec N j - siteVec N i‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
            (hTi i j k).const_mul _, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => (hTi i j k).const_mul _, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [integral_const_mul, ck_W_symm hS i j, norm_sub_rev (siteVec N j) (siteVec N i)]
          calc scatW S j i * scatP S j k * ∫ y in torusBox N, T i j k y
              ≤ scatW S j i * scatP S j k * (8 * C₅ * Δ *
                  (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hTb i j k)
                  (mul_nonneg (ck_W_nonneg S j i) (ck_scatP_nonneg S j k))
            _ = _ := by ring
      _ ≤ ∑ j, 8 * C₅ * Δ * (2 * rowEn (scatW S) (siteVec N) j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ck_row2 S _ j) (by positivity)
      _ = 16 * C₅ * Δ * transEnergy S := by
          rw [hTE, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hC : ∫ y in torusBox N, ∑ i, ∑ j, scatW S i j * |G y i - G y j| * (E i + E j) ≤
      4 * C₅ * Δ * transEnergy S := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hD i j).const_mul _).mul_const _]
    have hrow : ∀ i j, ∫ y in torusBox N, scatW S i j * |G y i - G y j| * (E i + E j) ≤
        C₅ * Δ * ((∑ k, scatW S i j * scatP S i k *
            (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N i - siteVec N k‖ ^ 2)) +
          ∑ k, scatW S j i * scatP S j k *
            (‖siteVec N j - siteVec N i‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) := by
      intro i j
      rw [integral_mul_const, integral_const_mul]
      have e1 := hDw i j i
      have e2 := hDw i j j
      rw [norm_sub_rev (siteVec N i) (siteVec N j)] at e2
      have hW := ck_W_nonneg S i j
      calc scatW S i j * (∫ y in torusBox N, |G y i - G y j|) * (E i + E j)
          = scatW S i j * ((∫ y in torusBox N, |G y i - G y j|) * E i) +
            scatW S i j * ((∫ y in torusBox N, |G y i - G y j|) * E j) := by ring
        _ ≤ scatW S i j * (C₅ * Δ * ∑ k, scatP S i k *
              (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N i - siteVec N k‖ ^ 2)) +
            scatW S i j * (C₅ * Δ * ∑ k, scatP S j k *
              (‖siteVec N j - siteVec N i‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hW) (mul_le_mul_of_nonneg_left e2 hW)
        _ = _ := by
          rw [← ck_W_symm hS i j]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
    calc ∑ i, ∫ y in torusBox N, ∑ j, scatW S i j * |G y i - G y j| * (E i + E j)
        = ∑ i, ∑ j, ∫ y in torusBox N, scatW S i j * |G y i - G y j| * (E i + E j) :=
          Finset.sum_congr rfl fun i _ =>
            integral_finsetSum _ fun j _ => ((hD i j).const_mul _).mul_const _
      _ ≤ ∑ i, ∑ j, C₅ * Δ * ((∑ k, scatW S i j * scatP S i k *
            (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N i - siteVec N k‖ ^ 2)) +
          ∑ k, scatW S j i * scatP S j k *
            (‖siteVec N j - siteVec N i‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j
      _ = C₅ * Δ * ((∑ i, ∑ j, ∑ k, scatW S i j * scatP S i k *
            (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N i - siteVec N k‖ ^ 2)) +
          ∑ i, ∑ j, ∑ k, scatW S j i * scatP S j k *
            (‖siteVec N j - siteVec N i‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2)) := by
          conv_rhs => rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C₅ * Δ * ((∑ i, 2 * rowEn (scatW S) (siteVec N) i) +
            ∑ j, 2 * rowEn (scatW S) (siteVec N) j) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hC₅.le hΔ0)
          · exact Finset.sum_le_sum fun i _ => ck_row2 S _ i
          · exact le_trans (le_of_eq Finset.sum_comm)
              (Finset.sum_le_sum fun j _ => ck_row2 S _ j)
      _ = 4 * C₅ * Δ * transEnergy S := by
          rw [hTE, ← Finset.mul_sum]
          ring
  have hiA : Integrable (fun y => Δ * ∑ j, G y j * rowEn (scatW S) (siteVec N) j)
      (volume.restrict (torusBox N)) :=
    (integrable_finsetSum _ fun j _ => (hGi j).mul_const _).const_mul _
  have hiB : Integrable (fun y => ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * T i j k y)
      (volume.restrict (torusBox N)) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ => (hTi i j k).const_mul _
  have hiC : Integrable (fun y => ∑ i, ∑ j, scatW S i j * |G y i - G y j| * (E i + E j))
      (volume.restrict (torusBox N)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hD i j).const_mul _).mul_const _
  have hTE0 : 0 ≤ transEnergy S := by
    rw [hTE]; exact Finset.sum_nonneg fun j _ => ck_rowEn_nonneg S _ j
  simp_rw [hsplit]
  rw [integral_add (ck_int_add hiA hiB) hiC, integral_add hiA hiB, hA]
  nlinarith [mul_nonneg (mul_nonneg hC₅.le hΔ0) hTE0]

end Kernel

end Anderson2D.Variation
