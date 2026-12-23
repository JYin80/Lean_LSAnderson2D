module

public import Anderson2D.Variation.Closure
public import Anderson2D.Scatter.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chord coordinates, sphere densities and kernels on the continuous torus, §42.1

The chord coordinates of a point of the continuous torus and of a lattice site, the fundamental
domain, the conformal densities `λ_R` with their normalization `c_R`, the kernels `P_n` and
`K_{m+k,m}`, the convolution with `P_{n−1}`, the normalized `L¹` norm and the pair kernel `k_s`.
-/

@[expose] public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission

/-- The physical chord coordinates `X_x ∈ ℝ⁴` of a point of the continuous torus of side `N`
(§42.1.1): the formula of §37.2.1 at real coordinates. -/
def chordVec (N : ℕ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun ν => (N : ℝ) / Real.pi *
    ![Real.cos (2 * Real.pi * x.1 / N), Real.sin (2 * Real.pi * x.1 / N),
      Real.cos (2 * Real.pi * x.2 / N), Real.sin (2 * Real.pi * x.2 / N)] ν

/-- The lattice site as a point of `[0, N)²`. -/
def siteEmb {N : ℕ} (i : Site N) : ℝ × ℝ := ((i.1.val : ℕ), (i.2.val : ℕ))

/-- The physical chord data `X_i` of a site. -/
def siteVec (N : ℕ) (i : Site N) : EuclideanSpace ℝ (Fin 4) := chordVec N (siteEmb i)

/-- The fundamental domain `[0, N)²` of the continuous torus. -/
def torusBox (N : ℕ) : Set (ℝ × ℝ) := Set.Ico 0 (N : ℝ) ×ˢ Set.Ico 0 (N : ℝ)

/-- `4/(R²(1 + r_xy²/R²)²)` before normalization. -/
def lamRaw (N : ℕ) (R : ℝ) (x y : ℝ × ℝ) : ℝ :=
  4 / (R ^ 2 * (1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2) ^ 2)

/-- `c_R` with `∫_x λ_R(x − i) = 1`. -/
def sphereC (N : ℕ) (R : ℝ) : ℝ := 1 / Real.sqrt (∫ x in torusBox N, lamRaw N R x 0)

/-- `λ_R(x − y) = 4c_R²/(R²(1 + |u|²)²)` (42.1). -/
def sphereLam (N : ℕ) (R : ℝ) (x y : ℝ × ℝ) : ℝ := sphereC N R ^ 2 * lamRaw N R x y

/-- The kernels `P_n` (`n ≥ 0`) as two-point densities: `P_0 = λ_1`,
`P_{n+1} = λ_{2^{n+1}} * P_n`. -/
def kerP (N : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ
  | 0 => fun x z => sphereLam N 1 x z
  | n + 1 => fun x z => ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z

/-- Convolution with `P_{n−1}` (`P_{−1} = δ₀`). -/
def convPrev (N : ℕ) (n : ℕ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  match n with
  | 0 => u x
  | n + 1 => ∫ y in torusBox N, kerP N n x y * u y

/-- `K_{m+k,m} = λ_{2^{m+k}} * ⋯ * λ_{2^{m+1}}` for `k ≥ 1`. -/
def kerK (N : ℕ) (m : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ
  | 0 => fun _ _ => 0
  | 1 => fun x z => sphereLam N (2 ^ (m + 1)) x z
  | k + 2 => fun x z => ∫ y in torusBox N, sphereLam N (2 ^ (m + k + 2)) x y * kerK N m (k + 1) y z

/-- `‖u‖₁ = V⁻¹ ∫_x |u(x)|`. -/
def cNorm1 (N : ℕ) (u : ℝ × ℝ → ℝ) : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∫ x in torusBox N, |u x|

/-- `k_s(x; i, j) = r_ij² √(λ_s(x − i) λ_s(x − j))`. -/
def kSph (N : ℕ) [NeZero N] (s : ℝ) (x : ℝ × ℝ) (i j : Site N) : ℝ :=
  ‖siteVec N i - siteVec N j‖ ^ 2 * Real.sqrt (sphereLam N s x (siteEmb i) *
    sphereLam N s x (siteEmb j))

/-- `(cos a − cos b)² + (sin a − sin b)² = (cos (a − b) − 1)² + sin² (a − b)`. -/
private theorem chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a +
    0 * Real.sin_sq_add_cos_sq b

/-- `‖X_x − X_y‖² = ‖X_{x−y} − X_0‖²`. -/
private theorem chordVec_sub_sq (N : ℕ) (x y : ℝ × ℝ) :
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
  have e1 := chord_pair (2 * Real.pi * x.1 / N) (2 * Real.pi * y.1 / N)
  have e2 := chord_pair (2 * Real.pi * x.2 / N) (2 * Real.pi * y.2 / N)
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * e1 + ((N : ℝ) / Real.pi) ^ 2 * e2

/-- `X_x` is `N`-periodic in the first coordinate. -/
private theorem chordVec_add_fst (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a + N, b) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (a + N) / N = 2 * Real.pi * a / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `X_x` is `N`-periodic in the second coordinate. -/
private theorem chordVec_add_snd (N : ℕ) [NeZero N] (a b : ℝ) :
    chordVec N (a, b + N) = chordVec N (a, b) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : 2 * Real.pi * (b + N) / N = 2 * Real.pi * b / N + 2 * Real.pi := by
    field_simp
  simp only [chordVec, h, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem continuous_chordVec (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;> fun_prop

private theorem lamRaw_pos {N : ℕ} {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) : 0 < lamRaw N R x y := by
  unfold lamRaw
  have : 0 < 1 + ‖chordVec N x - chordVec N y‖ ^ 2 / R ^ 2 := by positivity
  positivity

private theorem continuous_lamRaw (N : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun x => lamRaw N R x 0 := by
  unfold lamRaw
  refine continuous_const.div ?_ fun x => ?_
  · have := continuous_chordVec N
    fun_prop
  · have : 0 < 1 + ‖chordVec N x - chordVec N 0‖ ^ 2 / R ^ 2 := by positivity
    positivity

private theorem lamRaw_eq_sub (N : ℕ) (R : ℝ) (x y : ℝ × ℝ) :
    lamRaw N R x y = lamRaw N R (x - y) 0 := by
  unfold lamRaw
  rw [chordVec_sub_sq N x y]

/-- The integral of an `N`-periodic function over `[0, N)` is translation invariant. -/
private theorem ico_shift {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) (hg : Function.Periodic g T)
    (c : ℝ) : ∫ t in Set.Ico 0 T, g (t - c) = ∫ t in Set.Ico 0 T, g t := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_comp_sub_right]
  have h := hg.intervalIntegral_add_eq (0 - c) 0
  rw [zero_add] at h
  rw [show T - c = 0 - c + T by ring]
  exact h

private theorem integrableOn_torusBox (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (torusBox N) := by
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- The integral over `[0, N)²` of a continuous function, `N`-periodic in each coordinate, is
translation invariant. -/
private theorem box_shift (N : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h1 : ∀ a b, f (a + N, b) = f (a, b)) (h2 : ∀ a b, f (a, b + N) = f (a, b))
    (y : ℝ × ℝ) : ∫ x in torusBox N, f (x - y) = ∫ x in torusBox N, f x := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have i1 : IntegrableOn (fun x => f (x - y)) (torusBox N) :=
    integrableOn_torusBox N (by fun_prop)
  have i2 := integrableOn_torusBox N hf
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  unfold torusBox at i1 i2 ⊢
  rw [setIntegral_prod _ i1, setIntegral_prod _ i2]
  calc ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f ((a, b) - y)
      = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a - y.1, b) := by
        congr 1
        funext a
        exact ico_shift hN (fun b => f (a - y.1, b)) (fun b => h2 _ b) y.2
    _ = ∫ a in Set.Ico 0 (N : ℝ), ∫ b in Set.Ico 0 (N : ℝ), f (a, b) :=
        ico_shift hN (fun a => ∫ b in Set.Ico 0 (N : ℝ), f (a, b))
          (fun a => by simp only [h1]) y.1

private theorem volume_torusBox_pos (N : ℕ) [NeZero N] : 0 < volume (torusBox N) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [torusBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero]
  have : 0 < ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_pos.mpr hN
  exact ENNReal.mul_pos this.ne' this.ne'

/-- The normalizer `∫_{[0,N)²} λ_R^{raw}(x) dx` is positive. -/
private theorem lamRaw_integral_pos (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) :
    0 < ∫ x in torusBox N, lamRaw N R x 0 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (lamRaw_pos hR x 0).le)
    (integrableOn_torusBox N (continuous_lamRaw N hR))]
  have : Function.support (fun x => lamRaw N R x 0) = Set.univ :=
    Set.eq_univ_of_forall fun x => Function.mem_support.mpr (lamRaw_pos hR x 0).ne'
  rw [this, Set.univ_inter]
  exact volume_torusBox_pos N

/-- `λ_R` is positive. -/
theorem sphereLam_pos (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (x y : ℝ × ℝ) :
    0 < sphereLam N R x y := by
  have hI := lamRaw_integral_pos N hR
  have hC : 0 < sphereC N R := by
    unfold sphereC
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hI)
  exact mul_pos (pow_pos hC 2) (lamRaw_pos hR x y)

/-- `λ_R(· − y)` has total mass one on `[0, N)²` for every `y`: the normalization of `c_R`. -/
theorem sphereLam_integral (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 < R) (y : ℝ × ℝ) :
    ∫ x in torusBox N, sphereLam N R x y = 1 := by
  have hI := lamRaw_integral_pos N hR
  have hshift : ∫ x in torusBox N, lamRaw N R x y = ∫ x in torusBox N, lamRaw N R x 0 := by
    simp only [lamRaw_eq_sub N R _ y]
    refine box_shift N (continuous_lamRaw N hR) (fun a b => ?_) (fun a b => ?_) y
    · simp only [lamRaw, chordVec_add_fst]
    · simp only [lamRaw, chordVec_add_snd]
  unfold sphereLam
  rw [integral_const_mul, hshift, sphereC, div_pow, Real.sq_sqrt hI.le]
  field_simp

end Anderson2D.Variation
