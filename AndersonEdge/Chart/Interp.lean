module

public import AndersonEdge.Chart.Blocks
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Affine interpolation on a two-dimensional mesh, §27.1

The interpolant on the triangles of the mesh `δ ℤ²`, the weighted norms on the plane, and the
comparison (27.2) [eq:P11], (27.3) [eq:P12]. The plane of `b = (b₁, b₂)` is `ℂ`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace AndersonEdge.Chart

/-- The mesh point `δ n` in the plane. -/
def latPt (δ : ℝ) (n : Plane) : ℂ := ⟨δ * n.1, δ * n.2⟩

/-- The continuous interpolant, affine on the two triangles of each mesh square cut by its
southwest to northeast diagonal, §27.1 [sub:modes-1]. -/
def interp (δ : ℝ) (f : Plane → ℂ) (z : ℂ) : ℂ :=
  let i := ⌊z.re / δ⌋
  let j := ⌊z.im / δ⌋
  let p := Int.fract (z.re / δ)
  let q := Int.fract (z.im / δ)
  if q ≤ p then f (i, j) + p * (f (i + 1, j) - f (i, j)) + q * (f (i + 1, j + 1) - f (i + 1, j))
  else f (i, j) + q * (f (i, j + 1) - f (i, j)) + p * (f (i + 1, j + 1) - f (i, j + 1))

/-- The weight `ω` on the plane, §26.2 [sub:lattice-2]. -/
def planeW (z : ℂ) : ℝ := Real.exp (-Real.sqrt (1 + ‖z‖ ^ 2))

/-- The squared length of the gradient. -/
def gradSq (F : ℂ → ℂ) (z : ℂ) : ℝ := ‖fderiv ℝ F z 1‖ ^ 2 + ‖fderiv ℝ F z Complex.I‖ ^ 2

/-- The squared second norm of `ω^s F` on the plane. -/
def planeL2 (s : ℤ) (F : ℂ → ℂ) : ENNReal := ∫⁻ z, ENNReal.ofReal ((planeW z ^ s * ‖F z‖) ^ 2)

/-- The squared first norm of `ω^s F` on the plane, §27.1 [sub:modes-1]. -/
def planeH1 (s : ℤ) (F : ℂ → ℂ) : ENNReal :=
  planeL2 s F + ∫⁻ z, ENNReal.ofReal (gradSq (fun z => (planeW z ^ s : ℝ) * F z) z)

/-- The dual norm of a functional on the plane in the weight `ω^s` is at most `t`; tests are smooth
with compact support, §27.1 [sub:modes-1]. -/
def PlaneDualLe (s : ℤ) (Λ : (ℂ → ℂ) → ℂ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
    ‖Λ v‖ ≤ t * Real.sqrt (planeH1 (-s) v).toReal

/-- The functional `(-Δ + α²) F`. -/
def helmPair (α : ℝ) (F v : ℂ → ℂ) : ℂ :=
  ∫ z, (fderiv ℝ F z 1 * fderiv ℝ v z 1 + fderiv ℝ F z Complex.I * fderiv ℝ v z Complex.I +
    (α : ℂ) ^ 2 * F z * v z)

/-- The functional `∂_e F`. -/
def derivPair (e : ℂ) (F v : ℂ → ℂ) : ℂ := ∫ z, fderiv ℝ F z e * v z

/-- The lattice operator `-Δ_δ + α²`, §27.1 [sub:modes-1]. -/
def latHelm (δ α : ℝ) (f : Plane → ℂ) (n : Plane) : ℂ :=
  ((1 / δ ^ 2 : ℝ) : ℂ) * (∑ i, (f n - f (n + unitStep i))) + (α : ℂ) ^ 2 * f n

/-- The centered difference `D⁰_e` in the direction `e`, §27.1 [sub:modes-1]. -/
def latDeriv (δ : ℝ) (e : ℂ) (f : Plane → ℂ) (n : Plane) : ℂ :=
  ((1 / (2 * δ) : ℝ) : ℂ) * (e.re * (f (n + (1, 0)) - f (n - (1, 0))) +
    e.im * (f (n + (0, 1)) - f (n - (0, 1))))

/-- The half open square of side `δ` with lower corner `δ n - (θ, θ)`. -/
local notation "cellQ[" δ ", " θ ", " n "]" =>
  Complex.reProdIm
    (Set.Ico (δ * Int.cast (Prod.fst (n : Plane)) - θ)
      (δ * Int.cast (Prod.fst (n : Plane)) - θ + δ))
    (Set.Ico (δ * Int.cast (Prod.snd (n : Plane)) - θ)
      (δ * Int.cast (Prod.snd (n : Plane)) - θ + δ))

/-! ### Weights -/

private lemma interp_sqrt_lip (z w : ℂ) :
    Real.sqrt (1 + ‖z‖ ^ 2) - Real.sqrt (1 + ‖w‖ ^ 2) ≤ ‖z - w‖ := by
  have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
  have hd : 0 ≤ ‖z - w‖ := norm_nonneg _
  have hs : Real.sqrt (1 + ‖w‖ ^ 2) ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hw : ‖w‖ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have : Real.sqrt (1 + ‖z‖ ^ 2) ≤ Real.sqrt (1 + ‖w‖ ^ 2) + ‖z - w‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hz : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by linarith
    have : ‖z‖ ^ 2 ≤ (‖w‖ + ‖z - w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith [mul_le_mul_of_nonneg_right hw hd]
  linarith

private lemma interp_sqrt_second (z a b : ℂ) :
    |Real.sqrt (1 + ‖z + a + b‖ ^ 2) - Real.sqrt (1 + ‖z + a‖ ^ 2) -
      Real.sqrt (1 + ‖z + b‖ ^ 2) + Real.sqrt (1 + ‖z‖ ^ 2)| ≤ 2 * (‖a‖ * ‖b‖) := by
  set A := Real.sqrt (1 + ‖z + a + b‖ ^ 2) with hA
  set B := Real.sqrt (1 + ‖z + a‖ ^ 2) with hB
  set C := Real.sqrt (1 + ‖z + b‖ ^ 2) with hC
  set D := Real.sqrt (1 + ‖z‖ ^ 2) with hD
  have A2 : A ^ 2 = 1 + ‖z + a + b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have B2 : B ^ 2 = 1 + ‖z + a‖ ^ 2 := Real.sq_sqrt (by positivity)
  have C2 : C ^ 2 = 1 + ‖z + b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have D2 : D ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hA1 : 1 ≤ A := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg (z + a + b)])
  have hB1 : 1 ≤ B := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg (z + a)])
  have key : (A - B - C + D) * (A + B) =
      (C - D) * (C + D - A - B) + 2 * inner ℝ a b := by
    have e1 := norm_add_sq_real (z + a) b
    have e2 := norm_add_sq_real z b
    have e3 : inner ℝ (z + a) b = inner ℝ z b + inner ℝ a b := inner_add_left _ _ _
    linear_combination A2 - B2 - C2 + D2 + e1 - e2 + 2 * e3
  have h1 : |C - D| ≤ ‖b‖ := by
    rw [abs_le]
    have u := interp_sqrt_lip (z + b) z
    have v := interp_sqrt_lip z (z + b)
    rw [show z + b - z = b by ring] at u
    rw [show z - (z + b) = -b by ring, norm_neg] at v
    exact ⟨by linarith, by linarith⟩
  have h2 : |C - A| ≤ ‖a‖ := by
    rw [abs_le]
    have u := interp_sqrt_lip (z + b) (z + a + b)
    have v := interp_sqrt_lip (z + a + b) (z + b)
    rw [show z + b - (z + a + b) = -a by ring, norm_neg] at u
    rw [show z + a + b - (z + b) = a by ring] at v
    exact ⟨by linarith, by linarith⟩
  have h3 : |D - B| ≤ ‖a‖ := by
    rw [abs_le]
    have u := interp_sqrt_lip z (z + a)
    have v := interp_sqrt_lip (z + a) z
    rw [show z - (z + a) = -a by ring, norm_neg] at u
    rw [show z + a - z = a by ring] at v
    exact ⟨by linarith, by linarith⟩
  have h4 : |C + D - A - B| ≤ 2 * ‖a‖ := by
    have : C + D - A - B = (C - A) + (D - B) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  have h5 : |(A - B - C + D) * (A + B)| ≤ 4 * (‖a‖ * ‖b‖) := by
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul h1 h4 (abs_nonneg _) (norm_nonneg b)
    have := abs_real_inner_le_norm a b
    nlinarith
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + B)] at h5
  have : |A - B - C + D| * 2 ≤ |A - B - C + D| * (A + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

private lemma interp_latPt_add (δ : ℝ) (n m : Plane) :
    latPt δ (n + m) = latPt δ n + latPt δ m := by
  apply Complex.ext <;> simp [latPt, mul_add]

private lemma interp_wgt_eq (δ : ℝ) (n : Plane) : wgt δ n = planeW (latPt δ n) := by
  have h : ‖latPt δ n‖ ^ 2 = (δ * lenZ n) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, lenZ, Real.sq_sqrt (by positivity)]
    simp only [latPt]
    ring
  simp only [wgt, planeW, h]

private lemma interp_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

private lemma interp_planeW_pos (z : ℂ) : 0 < planeW z := Real.exp_pos _

private lemma interp_near {δ : ℝ} (hδ1 : δ ≤ 1) (n : Plane) {z : ℂ}
    (h1 : |z.re - δ * n.1| ≤ 3 * δ) (h2 : |z.im - δ * n.2| ≤ 3 * δ) :
    planeW z ≤ Real.exp 6 * wgt δ n ∧ wgt δ n ≤ Real.exp 6 * planeW z := by
  have hd : ‖z - latPt δ n‖ ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (z - latPt δ n).re = z.re - δ * n.1 := by simp [latPt]
    have e2 : (z - latPt δ n).im = z.im - δ * n.2 := by simp [latPt]
    rw [e1, e2]
    linarith
  have hd' : ‖latPt δ n - z‖ ≤ 6 := by rwa [norm_sub_rev]
  have a := interp_sqrt_lip z (latPt δ n)
  have b := interp_sqrt_lip (latPt δ n) z
  rw [interp_wgt_eq]
  unfold planeW
  rw [← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩

private lemma interp_shift {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n m : Plane) (h1 : |m.1| ≤ 3)
    (h2 : |m.2| ≤ 3) :
    wgt δ n ≤ Real.exp 6 * wgt δ (n + m) ∧ wgt δ (n + m) ≤ Real.exp 6 * wgt δ n := by
  have key : ∀ (a b : ℤ), |b| ≤ 3 → |δ * ((a + b : ℤ) : ℝ) - δ * a| ≤ 3 * δ := by
    intro a b hb
    have e : δ * ((a + b : ℤ) : ℝ) - δ * a = δ * b := by push_cast; ring
    have hb' : |(b : ℝ)| ≤ 3 := by exact_mod_cast hb
    rw [e, abs_mul, abs_of_pos hδ, mul_comm 3]
    exact mul_le_mul_of_nonneg_left hb' hδ.le
  have h := interp_near hδ1 n (z := latPt δ (n + m)) (key n.1 m.1 h1) (key n.2 m.2 h2)
  rw [← interp_wgt_eq] at h
  exact ⟨h.2, h.1⟩

private lemma interp_norm_latPt_fwd {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 2) : ‖latPt δ (fwd j)‖ = δ := by
  have : ‖latPt δ (fwd j)‖ ^ 2 = δ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases j <;> simp [latPt, fwd, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) hδ).1 this

private lemma interp_norm_latPt_neg {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin 2) :
    ‖latPt δ (-fwd j)‖ = δ := by
  have : latPt δ (-fwd j) = -latPt δ (fwd j) := by
    apply Complex.ext <;> simp [latPt]
  rw [this, norm_neg, interp_norm_latPt_fwd hδ]

private lemma interp_wdiff {δ : ℝ} (hδ1 : δ ≤ 1) (n a : Plane)
    (ha : ‖latPt δ a‖ = δ) : |wgt δ (n + a) - wgt δ n| ≤ 2 * δ * wgt δ n := by
  set D := Real.sqrt (1 + ‖latPt δ n + latPt δ a‖ ^ 2) - Real.sqrt (1 + ‖latPt δ n‖ ^ 2) with hD
  have hDle : |D| ≤ δ := by
    rw [abs_le]
    have u := interp_sqrt_lip (latPt δ n + latPt δ a) (latPt δ n)
    have v := interp_sqrt_lip (latPt δ n) (latPt δ n + latPt δ a)
    rw [add_sub_cancel_left, ha] at u
    rw [sub_add_cancel_left, norm_neg, ha] at v
    exact ⟨by linarith, by linarith⟩
  have e : wgt δ (n + a) = wgt δ n * Real.exp (-D) := by
    rw [interp_wgt_eq, interp_wgt_eq, interp_latPt_add]
    unfold planeW
    rw [← Real.exp_add, hD]
    ring_nf
  have h2 := Real.abs_exp_sub_one_le (x := -D) (by rw [abs_neg]; linarith)
  rw [abs_neg] at h2
  rw [e, show wgt δ n * Real.exp (-D) - wgt δ n = wgt δ n * (Real.exp (-D) - 1) by ring,
    abs_mul, abs_of_pos (interp_wgt_pos δ n), mul_comm (2 * δ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (interp_wgt_pos δ n).le

private lemma interp_exp_sub_one (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.2 (le_abs_self x)
  have h5 : (1 : ℝ) ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
  have h6 := Real.exp_pos x
  rw [abs_le]
  constructor
  · nlinarith [neg_le_abs x, abs_nonneg x]
  · have h7 : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith
    exact h7.trans (mul_le_mul (le_abs_self x) h4 h6.le (abs_nonneg x))

private lemma interp_wdiff2 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n a b : Plane)
    (ha : ‖latPt δ a‖ = δ) (hb : ‖latPt δ b‖ = δ) :
    |wgt δ (n + a + b) - wgt δ (n + a) - wgt δ (n + b) + wgt δ n| ≤
      200 * δ ^ 2 * wgt δ n := by
  set p := latPt δ n
  set u := latPt δ a
  set v := latPt δ b
  set Da := Real.sqrt (1 + ‖p + u‖ ^ 2) - Real.sqrt (1 + ‖p‖ ^ 2) with hDa
  set Db := Real.sqrt (1 + ‖p + v‖ ^ 2) - Real.sqrt (1 + ‖p‖ ^ 2) with hDb
  set Q := Real.sqrt (1 + ‖p + u + v‖ ^ 2) - Real.sqrt (1 + ‖p + u‖ ^ 2) -
    Real.sqrt (1 + ‖p + v‖ ^ 2) + Real.sqrt (1 + ‖p‖ ^ 2) with hQ
  have lip : ∀ w : ℂ, ‖w‖ = δ → |Real.sqrt (1 + ‖p + w‖ ^ 2) - Real.sqrt (1 + ‖p‖ ^ 2)| ≤ δ := by
    intro w hw
    rw [abs_le]
    have x := interp_sqrt_lip (p + w) p
    have y := interp_sqrt_lip p (p + w)
    rw [add_sub_cancel_left, hw] at x
    rw [sub_add_cancel_left, norm_neg, hw] at y
    exact ⟨by linarith, by linarith⟩
  have hDa' : |Da| ≤ δ := lip u ha
  have hDb' : |Db| ≤ δ := lip v hb
  have hQ' : |Q| ≤ 2 * δ ^ 2 := by
    have := interp_sqrt_second p u v
    rw [ha, hb] at this
    rw [sq]
    exact this
  have wp : wgt δ n = Real.exp (-Real.sqrt (1 + ‖p‖ ^ 2)) := interp_wgt_eq δ n
  have wa : wgt δ (n + a) = Real.exp (-Real.sqrt (1 + ‖p + u‖ ^ 2)) := by
    rw [interp_wgt_eq, interp_latPt_add]
    rfl
  have wb : wgt δ (n + b) = Real.exp (-Real.sqrt (1 + ‖p + v‖ ^ 2)) := by
    rw [interp_wgt_eq, interp_latPt_add]
    rfl
  have wab : wgt δ (n + a + b) = Real.exp (-Real.sqrt (1 + ‖p + u + v‖ ^ 2)) := by
    rw [interp_wgt_eq, interp_latPt_add, interp_latPt_add]
    rfl
  have e1 : wgt δ (n + a) = wgt δ n * Real.exp (-Da) := by
    rw [wa, wp, ← Real.exp_add, hDa]
    congr 1
    ring
  have e2 : wgt δ (n + b) = wgt δ n * Real.exp (-Db) := by
    rw [wb, wp, ← Real.exp_add, hDb]
    congr 1
    ring
  have e3 : wgt δ (n + a + b) = wgt δ n * (Real.exp (-Da) * Real.exp (-Db) * Real.exp (-Q)) := by
    rw [wab, wp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hDa, hDb, hQ]
    congr 1
    ring
  have e : wgt δ (n + a + b) - wgt δ (n + a) - wgt δ (n + b) + wgt δ n =
      wgt δ n * ((Real.exp (-Da) - 1) * (Real.exp (-Db) - 1) +
        Real.exp (-Da) * Real.exp (-Db) * (Real.exp (-Q) - 1)) := by
    rw [e1, e2, e3]
    ring
  have f1 : |Real.exp (-Da) - 1| ≤ 2 * δ := by
    have := Real.abs_exp_sub_one_le (x := -Da) (by rw [abs_neg]; linarith)
    rw [abs_neg] at this
    linarith
  have f2 : |Real.exp (-Db) - 1| ≤ 2 * δ := by
    have := Real.abs_exp_sub_one_le (x := -Db) (by rw [abs_neg]; linarith)
    rw [abs_neg] at this
    linarith
  have he2 : Real.exp 2 ≤ 9 := by
    have := Real.exp_one_lt_three
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h]
    nlinarith [Real.exp_pos 1]
  have f3 : Real.exp (-Da) * Real.exp (-Db) ≤ 9 := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.2 ?_).trans he2
    linarith [neg_le_abs Da, neg_le_abs Db]
  have f4 : |Real.exp (-Q) - 1| ≤ 18 * δ ^ 2 := by
    have := interp_exp_sub_one (-Q)
    rw [abs_neg] at this
    have hQ2 : |Q| ≤ 2 := by nlinarith
    have h9 : Real.exp |Q| ≤ 9 := (Real.exp_le_exp.2 hQ2).trans he2
    refine this.trans ?_
    refine (mul_le_mul hQ' h9 (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))
  rw [e, abs_mul, abs_of_pos (interp_wgt_pos δ n), mul_comm (200 * δ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (interp_wgt_pos δ n).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  have g1 := mul_le_mul f1 f2 (abs_nonneg _) (by positivity)
  have g2 := mul_le_mul f3 f4 (abs_nonneg _) (by norm_num)
  nlinarith [sq_nonneg δ]

/-! ### Lattice sums -/

private lemma interp_fin {β : Type*} [Zero β] {f : Plane → ℂ} (hf : f.support.Finite)
    {g : Plane → β}
    (hg : ∀ n, (∀ s : Plane, |s.1| ≤ 3 → |s.2| ≤ 3 → f (n + s) = 0) → g n = 0) :
    g.support.Finite := by
  classical
  let S : Finset Plane := Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
  refine (S.finite_toSet.biUnion fun s _ => hf.image fun n => n - s).subset fun n hn => ?_
  by_contra h
  refine hn (hg n fun s h1 h2 => ?_)
  by_contra h3
  refine h (Set.mem_biUnion (x := s) ?_ ⟨n + s, h3, by simp⟩)
  simp only [S, Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

private lemma interp_shift_fin {β : Type*} [Zero β] {g : Plane → β} (hg : g.support.Finite)
    (m : Plane) : (fun n => g (n + m)).support.Finite :=
  hg.preimage (add_left_injective m).injOn

private lemma interp_sqs (δ : ℝ) {X : Plane → ℂ} (hX : X.support.Finite) :
    Summable fun n => (wgt δ n * ‖X n‖) ^ 2 :=
  summable_of_hasFiniteSupport (hX.subset fun n hn h => hn (by simp [h]))

private lemma interp_sq_shift {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Plane → ℂ}
    (hX : X.support.Finite) (m : Plane) (h1 : |m.1| ≤ 3) (h2 : |m.2| ≤ 3) :
    ∑' n, (wgt δ n * ‖X (n + m)‖) ^ 2 ≤ Real.exp 6 ^ 2 * ∑' n, (wgt δ n * ‖X n‖) ^ 2 := by
  have hs := interp_sqs δ hX
  have hs' : Summable fun n => (wgt δ (n + m) * ‖X (n + m)‖) ^ 2 :=
    (Equiv.addRight m).summable_iff.2 hs
  have e : ∑' n, (wgt δ (n + m) * ‖X (n + m)‖) ^ 2 = ∑' n, (wgt δ n * ‖X n‖) ^ 2 :=
    (Equiv.addRight m).tsum_eq (fun n => (wgt δ n * ‖X n‖) ^ 2)
  rw [← e, ← tsum_mul_left]
  refine (interp_sqs δ (interp_shift_fin hX m)).tsum_le_tsum (fun n => ?_) (hs'.mul_left _)
  rw [← mul_pow, ← mul_assoc]
  refine pow_le_pow_left₀ (mul_nonneg (interp_wgt_pos _ _).le (norm_nonneg _)) ?_ 2
  exact mul_le_mul_of_nonneg_right (interp_shift hδ hδ1 n m h1 h2).1 (norm_nonneg _)

private lemma interp_h1_eq (δ : ℝ) (f : Plane → ℂ) :
    h1Sq δ 1 0 f = δ ^ 2 * (∑' n, (wgt δ n * ‖f n‖) ^ 2) +
      ∑' n, ∑ j, ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2 := by
  simp [h1Sq, l2Sq]

private lemma interp_l2_le_h1 (δ : ℝ) (f : Plane → ℂ) :
    δ ^ 2 * ∑' n, (wgt δ n * ‖f n‖) ^ 2 ≤ h1Sq δ 1 0 f := by
  rw [interp_h1_eq]
  exact le_add_of_nonneg_right (tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _)

private lemma interp_h1_nonneg (δ : ℝ) (f : Plane → ℂ) : 0 ≤ h1Sq δ 1 0 f :=
  le_trans (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)) (interp_l2_le_h1 δ f)

private lemma interp_sq_add {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma interp_sq_sub {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := interp_sq_add a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at h

/-- The weighted differences are bounded by the first norm. -/
private lemma interp_diff_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : Plane → ℂ}
    (hf : f.support.Finite) (j : Fin 2) :
    ∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤
      (2 + 8 * Real.exp 6 ^ 2) * h1Sq δ 1 0 f := by
  have hj : |(fwd j).1| ≤ 3 ∧ |(fwd j).2| ≤ 3 := by
    fin_cases j <;> simp [fwd]
  set F : Plane → ℂ := fun n => (wgt δ n : ℂ) * f n with hF
  have hFfin : F.support.Finite := hf.subset fun n hn h => hn (by simp [hF, h])
  have hD : Summable fun n => ‖F (n + fwd j) - F n‖ ^ 2 := by
    refine summable_of_hasFiniteSupport ((interp_fin hf
      (g := fun n => ‖F (n + fwd j) - F n‖ ^ 2) fun n h => ?_))
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : f (n + fwd j) = 0 := h _ hj.1 hj.2
    simp [hF, h0, h1]
  have hW : Summable fun n => (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 :=
    (Equiv.addRight (fwd j)).summable_iff.2 (interp_sqs δ hf)
  have hWe : ∑' n, (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 =
      ∑' n, (wgt δ n * ‖f n‖) ^ 2 :=
    (Equiv.addRight (fwd j)).tsum_eq (fun n => (wgt δ n * ‖f n‖) ^ 2)
  have hpt : ∀ n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤
      2 * ‖F (n + fwd j) - F n‖ ^ 2 +
        8 * Real.exp 6 ^ 2 * δ ^ 2 * (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 := by
    intro n
    have e : (wgt δ n : ℂ) * (f (n + fwd j) - f n) = (F (n + fwd j) - F n) -
        ((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * f (n + fwd j) := by
      simp only [hF]
      push_cast
      ring
    have h1 : wgt δ n * ‖f (n + fwd j) - f n‖ =
        ‖(wgt δ n : ℂ) * (f (n + fwd j) - f n)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interp_wgt_pos _ _).le]
    have h2 : ‖((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * f (n + fwd j)‖ ≤
        2 * δ * Real.exp 6 * (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := (interp_wdiff hδ1 n (fwd j) (interp_norm_latPt_fwd hδ.le j)).trans
        (mul_le_mul_of_nonneg_left (interp_shift hδ hδ1 n (fwd j) hj.1 hj.2).1
          (by positivity : 0 ≤ 2 * δ))
      refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (le_of_eq (by ring))
    rw [h1, e]
    refine (interp_sq_sub _ _).trans ?_
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith
  refine (Summable.tsum_le_tsum hpt ?_ ((hD.mul_left 2).add (hW.mul_left _))).trans ?_
  · exact interp_sqs δ (X := fun n => f (n + fwd j) - f n)
      (interp_fin hf fun n h => by
        have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
        have h1 : f (n + fwd j) = 0 := h _ hj.1 hj.2
        simp [h0, h1])
  rw [(hD.mul_left 2).tsum_add (hW.mul_left _), tsum_mul_left, tsum_mul_left, hWe]
  have hDle : ∑' n, ‖F (n + fwd j) - F n‖ ^ 2 ≤ h1Sq δ 1 0 f := by
    have hsum : Summable fun n => ∑ i, ‖F (n + fwd i) - F n‖ ^ 2 := by
      refine summable_of_hasFiniteSupport ((interp_fin hf
        (g := fun n => ∑ i, ‖F (n + fwd i) - F n‖ ^ 2) fun n h => ?_))
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : |(fwd i).1| ≤ 3 ∧ |(fwd i).2| ≤ 3 := by fin_cases i <;> simp [fwd]
      have h1 : f (n + fwd i) = 0 := h _ hi.1 hi.2
      simp [hF, h0, h1]
    refine (hD.tsum_le_tsum (fun n => Finset.single_le_sum
      (f := fun i => ‖F (n + fwd i) - F n‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)) hsum).trans ?_
    rw [interp_h1_eq]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))
  have h4 := interp_l2_le_h1 δ f
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * Real.exp 6 ^ 2)
  linear_combination 2 * hDle + h5

/-! ### Second differences -/

/-- Summation by parts on the plane lattice. -/
private lemma interp_sbp {u : Plane → ℂ} (hu : u.support.Finite) (w : Plane → ℂ) (e : Plane) :
    ∑' n, u n * (w (n + e) - w n) = -∑' n, (u n - u (n - e)) * w n := by
  have s1 : Summable fun n => u n * w (n + e) :=
    summable_of_hasFiniteSupport (hu.subset fun n hn h => hn (by simp [h]))
  have s2 : Summable fun n => u n * w n :=
    summable_of_hasFiniteSupport (hu.subset fun n hn h => hn (by simp [h]))
  have hu' : (fun n => u (n - e)).support.Finite := by
    simpa [sub_eq_add_neg] using interp_shift_fin hu (-e)
  have s3 : Summable fun n => u (n - e) * w n :=
    summable_of_hasFiniteSupport (hu'.subset fun n hn h => hn (by simp [h]))
  have e1 : ∑' n, u n * w (n + e) = ∑' n, u (n - e) * w n := by
    rw [← (Equiv.addRight e).tsum_eq (fun n => u (n - e) * w n)]
    simp
  simp_rw [mul_sub, sub_mul]
  rw [s1.tsum_sub s2, s2.tsum_sub s3, e1]
  ring

/-- The sum of the squared mixed differences as a sum of products of second differences. -/
private lemma interp_mixed {F : Plane → ℂ} (hF : F.support.Finite) (a b : Plane) :
    ∑' n, ((‖F (n + a + b) - F (n + a) - F (n + b) + F n‖ ^ 2 : ℝ) : ℂ) =
      ∑' n, star (F (n + a) - 2 * F n + F (n - a)) * (F (n + b) - 2 * F n + F (n - b)) := by
  set u : Plane → ℂ := fun n => star (F (n + a) - F n) with hu
  set H : Plane → ℂ := fun n => F (n + a + b) - F (n + a) - F (n + b) + F n with hH
  set G : Plane → ℂ := fun n => F (n + b) - 2 * F n + F (n - b) with hG
  have hfa := interp_shift_fin hF a
  have hufin : u.support.Finite := by
    refine (hfa.union hF).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by simp [hu, h.1, h.2])
  have step1 : ∑' n, star (F (n + a) - 2 * F n + F (n - a)) * G n =
      ∑' n, (u n - u (n - a)) * G n := by
    refine tsum_congr fun n => ?_
    congr 1
    simp only [hu, sub_add_cancel, ← star_sub]
    congr 1
    ring
  have step2 : ∑' n, (u n - u (n - a)) * G n = -∑' n, u n * (G (n + a) - G n) := by
    rw [interp_sbp hufin G a, neg_neg]
  have hGH : ∀ n, G (n + a) - G n = H n - H (n - b) := by
    intro n
    simp only [hG, hH]
    have e1 : n - b + a + b = n + a := by abel
    have e2 : n - b + a = n + a - b := by abel
    have e3 : n - b + b = n := by abel
    rw [e1, e2, e3]
    ring
  have s1 : Summable fun n => u n * H n :=
    summable_of_hasFiniteSupport (hufin.subset fun n hn h => hn (by simp [h]))
  have s2 : Summable fun n => u n * H (n - b) :=
    summable_of_hasFiniteSupport (hufin.subset fun n hn h => hn (by simp [h]))
  have s3 : Summable fun n => u (n + b) * H n :=
    summable_of_hasFiniteSupport ((interp_shift_fin hufin b).subset fun n hn h =>
      hn (by simp [h]))
  have e2 : ∑' n, u n * H (n - b) = ∑' n, u (n + b) * H n := by
    rw [← (Equiv.addRight b).tsum_eq (fun n => u n * H (n - b))]
    simp
  have step3 : -∑' n, u n * (G (n + a) - G n) = ∑' n, (u (n + b) - u n) * H n := by
    simp_rw [hGH, mul_sub, sub_mul]
    rw [s1.tsum_sub s2, s3.tsum_sub s1, e2]
    ring
  rw [step1, step2, step3]
  refine tsum_congr fun n => ?_
  have : u (n + b) - u n = star (H n) := by
    simp only [hu, hH, ← star_sub]
    congr 1
    rw [show n + b + a = n + a + b by abel]
    ring
  rw [this, show star (H n) = (starRingEnd ℂ) (H n) from rfl, Complex.conj_mul',
    Complex.ofReal_pow]

/-- The mixed differences are bounded in the second norm by the Laplacian. -/
private lemma interp_mixed_le {F : Plane → ℂ} (hF : F.support.Finite) (i j : Fin 2) :
    ∑' n, ‖F (n + fwd i + fwd j) - F (n + fwd i) - F (n + fwd j) + F n‖ ^ 2 ≤
      ∑' n, ‖∑ k, (F (n + fwd k) - 2 * F n + F (n - fwd k))‖ ^ 2 := by
  set D : Fin 2 → Plane → ℂ := fun k n => F (n + fwd k) - 2 * F n + F (n - fwd k) with hD
  set M : Fin 2 → Fin 2 → Plane → ℝ := fun k l n =>
    ‖F (n + fwd k + fwd l) - F (n + fwd k) - F (n + fwd l) + F n‖ ^ 2 with hM
  have hfin : ∀ g : Plane → ℝ, (∀ n, (∀ s : Plane, |s.1| ≤ 3 → |s.2| ≤ 3 → F (n + s) = 0) →
      g n = 0) → Summable g := fun g h => summable_of_hasFiniteSupport (interp_fin hF h)
  have hfinC : ∀ g : Plane → ℂ, (∀ n, (∀ s : Plane, |s.1| ≤ 3 → |s.2| ≤ 3 → F (n + s) = 0) →
      g n = 0) → Summable g := fun g h => summable_of_hasFiniteSupport (interp_fin hF h)
  have hf1 : ∀ k : Fin 2, |(fwd k).1| ≤ 3 ∧ |(fwd k).2| ≤ 3 ∧ |(-fwd k).1| ≤ 3 ∧
      |(-fwd k).2| ≤ 3 := by
    intro k
    fin_cases k <;> simp [fwd]
  have hD0 : ∀ n, (∀ s : Plane, |s.1| ≤ 3 → |s.2| ≤ 3 → F (n + s) = 0) → ∀ k, D k n = 0 := by
    intro n h k
    have h0 : F n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : F (n + fwd k) = 0 := h _ (hf1 k).1 (hf1 k).2.1
    have h2 : F (n - fwd k) = 0 := by
      rw [sub_eq_add_neg]
      exact h _ (hf1 k).2.2.1 (hf1 k).2.2.2
    simp [hD, h0, h1, h2]
  have hM0 : ∀ k l n, (∀ s : Plane, |s.1| ≤ 3 → |s.2| ≤ 3 → F (n + s) = 0) → M k l n = 0 := by
    intro k l n h
    have h0 : F n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : F (n + fwd k) = 0 := h _ (hf1 k).1 (hf1 k).2.1
    have h2 : F (n + fwd l) = 0 := h _ (hf1 l).1 (hf1 l).2.1
    have h3 : F (n + fwd k + fwd l) = 0 := by
      rw [add_assoc]
      refine h _ ?_ ?_ <;> fin_cases k <;> fin_cases l <;> simp [fwd]
    simp [hM, h0, h1, h2, h3]
  have sM : ∀ k l, Summable (M k l) := fun k l => hfin _ (hM0 k l)
  have sC : ∀ k l, Summable fun n => star (D k n) * D l n := fun k l =>
    hfinC _ fun n h => by simp [hD0 n h]
  have sN : Summable fun n => ‖∑ k, D k n‖ ^ 2 := hfin _ fun n h => by simp [hD0 n h]
  have key : ∑' n, ‖∑ k, D k n‖ ^ 2 = ∑ k, ∑ l, ∑' n, M k l n := by
    have h1 : ((∑' n, ‖∑ k, D k n‖ ^ 2 : ℝ) : ℂ) = ((∑ k, ∑ l, ∑' n, M k l n : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_tsum]
      have : ∀ n, ((‖∑ k, D k n‖ : ℂ)) ^ 2 = ∑ k, ∑ l, star (D k n) * D l n := by
        intro n
        rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
        rfl
      simp_rw [this]
      rw [Summable.tsum_finsetSum fun k _ => summable_sum fun l _ => sC k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Summable.tsum_finsetSum fun l _ => sC k l]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := interp_mixed hF (fwd k) (fwd l)
      simp only [hM, hD]
      exact this.symm
    exact_mod_cast h1
  rw [key]
  have h0 : ∀ k l, 0 ≤ ∑' n, M k l n := fun k l => tsum_nonneg fun n => sq_nonneg _
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => h0 k l)
    (Finset.mem_univ i))
  exact Finset.single_le_sum (fun l _ => h0 i l) (Finset.mem_univ j)

/-- The bound of all second differences in the weighted second norm, (27.3) [eq:P12]. -/
private lemma interp_second : ∃ C : ℝ, 0 < C ∧ ∀ δ α t : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ α → α ≤ 2 →
    ∀ f : Plane → ℂ, f.support.Finite → DualLe δ 1 0 (latHelm δ α f) t → ∀ i j : Fin 2,
    ∑' n, (wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖) ^ 2 ≤
      (C * (t + δ * Real.sqrt (h1Sq δ 1 0 f))) ^ 2 := by
  set W := Real.exp 6 ^ 2 with hW
  set CD := 2 + 8 * W with hCD
  have hW0 : 0 < W := by positivity
  have hCD0 : 0 < CD := by positivity
  set C2 := 4 * (224 + 14 * (4 * CD + 4 * W * CD + 40000) + 40000 * W + 8 * W * CD) with hC2
  refine ⟨C2 + 505, by positivity, ?_⟩
  intro δ α t hδ hδ1 hα hα2 f hf ⟨ht, hdual⟩ i j
  have hf1 : ∀ k : Fin 2, |(fwd k).1| ≤ 3 ∧ |(fwd k).2| ≤ 3 ∧ |(-fwd k).1| ≤ 3 ∧
      |(-fwd k).2| ≤ 3 := by
    intro k
    fin_cases k <;> simp [fwd]
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := interp_h1_nonneg δ f
  set Φ := ∑' n, (wgt δ n * ‖f n‖) ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := tsum_nonneg fun _ => sq_nonneg _
  have hΦE : δ ^ 2 * Φ ≤ E2 := interp_l2_le_h1 δ f
  set g := latHelm δ α f with hg
  have hgfin : g.support.Finite := by
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : ∀ k : Fin 4, f (n + unitStep k) = 0 := by
      intro k
      refine h _ ?_ ?_ <;> fin_cases k <;> simp [unitStep]
    simp [hg, latHelm, h0, h1]
  set Γ := ∑' n, (wgt δ n * ‖g n‖) ^ 2 with hΓ
  have hΓ0 : 0 ≤ Γ := tsum_nonneg fun _ => sq_nonneg _
  have sg := interp_sqs δ hgfin
  have hΓle : δ ^ 4 * Γ ≤ 9 * t ^ 2 := by
    set φ : Plane → ℂ := fun n => ((wgt δ n ^ 2 : ℝ) : ℂ) * g n with hφ
    have hφfin : φ.support.Finite := hgfin.subset fun n hn h => hn (by simp [hφ, h])
    have h := hdual φ hφfin
    have e1 : ∑' n, star (g n) * φ n = (Γ : ℂ) := by
      rw [hΓ, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      simp only [hφ]
      rw [mul_left_comm, show star (g n) = (starRingEnd ℂ) (g n) from rfl, Complex.conj_mul']
      push_cast
      ring
    have eφ : ∀ n, ((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * φ n = (wgt δ n : ℂ) * g n := by
      intro n
      have := (interp_wgt_pos δ n).ne'
      simp only [hφ, zpow_neg_one]
      push_cast
      field_simp
    have nφ : ∀ n, wgt δ n ^ (-1 : ℤ) * ‖φ n‖ = wgt δ n * ‖g n‖ := by
      intro n
      have := congrArg (‖·‖) (eφ n)
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interp_wgt_pos _ _).le,
        Real.norm_of_nonneg (zpow_nonneg (interp_wgt_pos _ _).le _)] using this
    have eh : h1Sq δ (-1) 0 φ = δ ^ 2 * Γ + ∑' n, ∑ k,
        ‖(wgt δ (n + fwd k) : ℂ) * g (n + fwd k) - (wgt δ n : ℂ) * g n‖ ^ 2 := by
      unfold h1Sq l2Sq
      rw [show (1 + (0 : ℝ) ^ 2) = 1 by norm_num, one_mul]
      simp only [nφ, eφ, ← hΓ]
    have hdiff : ∑' n, ∑ k, ‖(wgt δ (n + fwd k) : ℂ) * g (n + fwd k) - (wgt δ n : ℂ) * g n‖ ^ 2 ≤
        8 * Γ := by
      have hn : ∀ n, ‖(wgt δ n : ℂ) * g n‖ = wgt δ n * ‖g n‖ := fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interp_wgt_pos _ _).le]
      have hsh : ∀ k : Fin 2, Summable fun n => (wgt δ (n + fwd k) * ‖g (n + fwd k)‖) ^ 2 :=
        fun k => (Equiv.addRight (fwd k)).summable_iff.2 sg
      have hshe : ∀ k : Fin 2, ∑' n, (wgt δ (n + fwd k) * ‖g (n + fwd k)‖) ^ 2 = Γ :=
        fun k => (Equiv.addRight (fwd k)).tsum_eq (fun n => (wgt δ n * ‖g n‖) ^ 2)
      have hb : Summable fun n => ∑ k : Fin 2,
          (2 * (wgt δ (n + fwd k) * ‖g (n + fwd k)‖) ^ 2 + 2 * (wgt δ n * ‖g n‖) ^ 2) :=
        summable_sum fun k _ => ((hsh k).mul_left 2).add (sg.mul_left 2)
      have ha : Summable fun n => ∑ k,
          ‖(wgt δ (n + fwd k) : ℂ) * g (n + fwd k) - (wgt δ n : ℂ) * g n‖ ^ 2 := by
        refine summable_of_hasFiniteSupport (interp_fin hgfin
          (g := fun n => ∑ k : Fin 2,
            ‖(wgt δ (n + fwd k) : ℂ) * g (n + fwd k) - (wgt δ n : ℂ) * g n‖ ^ 2)
          fun n h => Finset.sum_eq_zero fun k _ => ?_)
        have h0 : g n = 0 := by simpa using h 0 (by simp) (by simp)
        have h1 : g (n + fwd k) = 0 := h _ (hf1 k).1 (hf1 k).2.1
        simp [h0, h1]
      refine (ha.tsum_le_tsum (fun n => Finset.sum_le_sum fun k _ => ?_) hb).trans (le_of_eq ?_)
      · refine (interp_sq_sub _ _).trans (le_of_eq ?_)
        rw [hn, hn]
      · rw [Summable.tsum_finsetSum fun k _ => ((hsh k).mul_left 2).add (sg.mul_left 2)]
        have : ∀ k : Fin 2, ∑' n, (2 * (wgt δ (n + fwd k) * ‖g (n + fwd k)‖) ^ 2 +
            2 * (wgt δ n * ‖g n‖) ^ 2) = 4 * Γ := by
          intro k
          rw [((hsh k).mul_left 2).tsum_add (sg.mul_left 2), tsum_mul_left, tsum_mul_left, hshe,
            ← hΓ]
          ring
        rw [Finset.sum_congr rfl fun k _ => this k, Fin.sum_univ_two]
        ring
    have hh : h1Sq δ (-1) 0 φ ≤ 9 * Γ := by
      rw [eh]
      have : δ ^ 2 * Γ ≤ 1 * Γ := by
        refine mul_le_mul_of_nonneg_right ?_ hΓ0
        nlinarith
      linarith
    have e2 : ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * φ n‖ = δ ^ 2 * Γ := by
      rw [e1, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg hΓ0]
    rw [e2] at h
    have h3 := h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) ht)
    have h4 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg δ) hΓ0) h3 2
    rw [mul_pow t, Real.sq_sqrt (by positivity)] at h4
    rcases hΓ0.eq_or_lt with h0 | h0
    · rw [← h0]
      nlinarith [sq_nonneg t]
    · refine le_of_mul_le_mul_right ?_ h0
      linear_combination h4
  set Δ : Plane → ℂ := fun n => ∑ k, (f (n + fwd k) - 2 * f n + f (n - fwd k)) with hΔ
  have hΔeq : ∀ n, Δ n = (δ : ℂ) ^ 2 * (α : ℂ) ^ 2 * f n - (δ : ℂ) ^ 2 * g n := by
    intro n
    have h1 : n + unitStep 0 = n + fwd 0 := by simp [unitStep, fwd]
    have h2 : n + unitStep 1 = n - fwd 0 := by
      rw [sub_eq_add_neg]
      congr 1
    have h3 : n + unitStep 2 = n + fwd 1 := by simp [unitStep, fwd]
    have h4 : n + unitStep 3 = n - fwd 1 := by
      rw [sub_eq_add_neg]
      congr 1
    have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [hg, latHelm, hΔ, Fin.sum_univ_four, Fin.sum_univ_two, h1, h2, h3, h4]
    push_cast
    field_simp
    ring
  have hΔfin : Δ.support.Finite := by
    refine interp_fin hf fun n h => Finset.sum_eq_zero fun k _ => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : f (n + fwd k) = 0 := h _ (hf1 k).1 (hf1 k).2.1
    have h2 : f (n - fwd k) = 0 := by
      rw [sub_eq_add_neg]
      exact h _ (hf1 k).2.2.1 (hf1 k).2.2.2
    simp [h0, h1, h2]
  have hA : ∑' n, (wgt δ n * ‖Δ n‖) ^ 2 ≤ 32 * (δ ^ 2 * E2) + 18 * t ^ 2 := by
    have sf := interp_sqs δ hf
    have hpt : ∀ n, (wgt δ n * ‖Δ n‖) ^ 2 ≤
        2 * (δ ^ 2 * α ^ 2) ^ 2 * (wgt δ n * ‖f n‖) ^ 2 +
          2 * δ ^ 4 * (wgt δ n * ‖g n‖) ^ 2 := by
      intro n
      have h := interp_sq_sub ((δ : ℂ) ^ 2 * (α : ℂ) ^ 2 * f n) ((δ : ℂ) ^ 2 * g n)
      rw [← hΔeq] at h
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le,
        Real.norm_of_nonneg hα] at h
      have := mul_le_mul_of_nonneg_left h (sq_nonneg (wgt δ n))
      rw [mul_pow]
      linear_combination this
    refine ((interp_sqs δ hΔfin).tsum_le_tsum hpt ((sf.mul_left _).add (sg.mul_left _))).trans ?_
    rw [(sf.mul_left _).tsum_add (sg.mul_left _), tsum_mul_left, tsum_mul_left, ← hΦ, ← hΓ]
    have h16 : α ^ 4 ≤ 16 := by
      have := pow_le_pow_left₀ hα hα2 4
      norm_num at this
      exact this
    have h5 : α ^ 4 * (δ ^ 2 * (δ ^ 2 * Φ)) ≤ 16 * (δ ^ 2 * E2) :=
      mul_le_mul h16 (mul_le_mul_of_nonneg_left hΦE (sq_nonneg _)) (by positivity) (by norm_num)
    linear_combination 2 * h5 + 2 * hΓle
  set F : Plane → ℂ := fun n => (wgt δ n : ℂ) * f n with hF
  have hFfin : F.support.Finite := hf.subset fun n hn h => hn (by simp [hF, h])
  set ΔF : Plane → ℂ := fun n => ∑ k, (F (n + fwd k) - 2 * F n + F (n - fwd k)) with hΔF
  have hΔFfin : ΔF.support.Finite := by
    refine interp_fin hFfin fun n h => Finset.sum_eq_zero fun k _ => ?_
    have h0 : F n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : F (n + fwd k) = 0 := h _ (hf1 k).1 (hf1 k).2.1
    have h2 : F (n - fwd k) = 0 := by
      rw [sub_eq_add_neg]
      exact h _ (hf1 k).2.2.1 (hf1 k).2.2.2
    simp [h0, h1, h2]
  have hnw : ∀ (n : Plane) (z : ℂ), ‖(wgt δ n : ℂ) * z‖ = wgt δ n * ‖z‖ := fun n z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interp_wgt_pos _ _).le]
  have hdifffin : ∀ a : Plane, |a.1| ≤ 3 → |a.2| ≤ 3 →
      (fun n => f (n + a) - f n).support.Finite := fun a h1 h2 =>
    interp_fin hf fun n h => by
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      simp [h0, h a h1 h2]
  have sD : ∀ k : Fin 2, Summable fun n => (wgt δ n * ‖f (n + fwd k) - f n‖) ^ 2 := fun k =>
    interp_sqs δ (hdifffin _ (hf1 k).1 (hf1 k).2.1)
  have hDk : ∀ k : Fin 2, ∑' n, (wgt δ n * ‖f (n + fwd k) - f n‖) ^ 2 ≤ CD * E2 := fun k =>
    interp_diff_le hδ hδ1 hf k
  have sB : ∀ k : Fin 2, Summable fun n => (wgt δ n * ‖f (n - fwd k) - f n‖) ^ 2 := by
    intro k
    refine interp_sqs δ ?_
    simpa only [← sub_eq_add_neg] using hdifffin _ (hf1 k).2.2.1 (hf1 k).2.2.2
  have hBk : ∀ k : Fin 2, ∑' n, (wgt δ n * ‖f (n - fwd k) - f n‖) ^ 2 ≤ W * (CD * E2) := by
    intro k
    have h := interp_sq_shift hδ hδ1 (hdifffin _ (hf1 k).1 (hf1 k).2.1) (-fwd k)
      (hf1 k).2.2.1 (hf1 k).2.2.2
    have e : ∀ n, ‖f (n + -fwd k + fwd k) - f (n + -fwd k)‖ = ‖f (n - fwd k) - f n‖ := by
      intro n
      rw [neg_add_cancel_right, ← sub_eq_add_neg, norm_sub_rev]
    simp only [e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hDk k) hW0.le)
  have hΔFpt : ∀ n, ‖ΔF n‖ ^ 2 ≤ 7 * ((wgt δ n * ‖Δ n‖) ^ 2 +
      ∑ k : Fin 2, (4 * δ ^ 2 * (wgt δ n * ‖f (n + fwd k) - f n‖) ^ 2 +
        4 * δ ^ 2 * (wgt δ n * ‖f (n - fwd k) - f n‖) ^ 2 +
        40000 * δ ^ 4 * (wgt δ n * ‖f n‖) ^ 2)) := by
    intro n
    have e : ΔF n = (wgt δ n : ℂ) * Δ n + ∑ k : Fin 2,
        (((wgt δ (n + fwd k) - wgt δ n : ℝ) : ℂ) * (f (n + fwd k) - f n) +
          ((wgt δ (n - fwd k) - wgt δ n : ℝ) : ℂ) * (f (n - fwd k) - f n) +
          ((wgt δ (n + fwd k) + wgt δ (n - fwd k) - 2 * wgt δ n : ℝ) : ℂ) * f n) := by
      simp only [hΔF, hΔ, hF, Fin.sum_univ_two]
      push_cast
      ring
    have hk : ∀ k : Fin 2, ‖((wgt δ (n + fwd k) - wgt δ n : ℝ) : ℂ) * (f (n + fwd k) - f n) +
        ((wgt δ (n - fwd k) - wgt δ n : ℝ) : ℂ) * (f (n - fwd k) - f n) +
        ((wgt δ (n + fwd k) + wgt δ (n - fwd k) - 2 * wgt δ n : ℝ) : ℂ) * f n‖ ≤
        2 * δ * (wgt δ n * ‖f (n + fwd k) - f n‖) +
          2 * δ * (wgt δ n * ‖f (n - fwd k) - f n‖) +
          200 * δ ^ 2 * (wgt δ n * ‖f n‖) := by
      intro k
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (interp_wdiff hδ1 n _ (interp_norm_latPt_fwd hδ.le k)) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, sub_eq_add_neg n]
        exact mul_le_mul_of_nonneg_right
          (interp_wdiff hδ1 n _ (interp_norm_latPt_neg hδ.le k)) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h := interp_wdiff2 hδ hδ1 n (fwd k) (-fwd k) (interp_norm_latPt_fwd hδ.le k)
          (interp_norm_latPt_neg hδ.le k)
        rw [add_neg_cancel_right, ← sub_eq_add_neg] at h
        rwa [← abs_neg, show -(wgt δ (n + fwd k) + wgt δ (n - fwd k) - 2 * wgt δ n) =
          wgt δ n - wgt δ (n + fwd k) - wgt δ (n - fwd k) + wgt δ n by ring]
    have h1 : ‖ΔF n‖ ≤ wgt δ n * ‖Δ n‖ + ∑ k : Fin 2,
        (2 * δ * (wgt δ n * ‖f (n + fwd k) - f n‖) +
          2 * δ * (wgt δ n * ‖f (n - fwd k) - f n‖) +
          200 * δ ^ 2 * (wgt δ n * ‖f n‖)) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq (hnw n _)) ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [Fin.sum_univ_two] at h2 ⊢
    refine h2.trans ?_
    set x0 := wgt δ n * ‖Δ n‖
    set x1 := 2 * δ * (wgt δ n * ‖f (n + fwd 0) - f n‖) with h1x
    set x2 := 2 * δ * (wgt δ n * ‖f (n - fwd 0) - f n‖) with h2x
    set x3 := 200 * δ ^ 2 * (wgt δ n * ‖f n‖) with h3x
    set y1 := 2 * δ * (wgt δ n * ‖f (n + fwd 1) - f n‖) with h1y
    set y2 := 2 * δ * (wgt δ n * ‖f (n - fwd 1) - f n‖) with h2y
    have s7 : (x0 + (x1 + x2 + x3 + (y1 + y2 + x3))) ^ 2 ≤
        7 * (x0 ^ 2 + (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + (y1 ^ 2 + y2 ^ 2 + x3 ^ 2))) := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![x0, x1, x2, x3, y1, y2, x3])
      simp [Fin.sum_univ_succ] at this
      linear_combination this
    refine s7.trans (le_of_eq ?_)
    simp only [h1x, h2x, h3x, h1y, h2y]
    ring
  have hΔFsum : ∑' n, ‖ΔF n‖ ^ 2 ≤
      7 * (32 * (δ ^ 2 * E2) + 18 * t ^ 2) +
        14 * (4 * CD + 4 * W * CD + 40000) * (δ ^ 2 * E2) := by
    have sΔ := interp_sqs δ hΔfin
    have sf := interp_sqs δ hf
    have sk : ∀ k : Fin 2, Summable fun n =>
        4 * δ ^ 2 * (wgt δ n * ‖f (n + fwd k) - f n‖) ^ 2 +
        4 * δ ^ 2 * (wgt δ n * ‖f (n - fwd k) - f n‖) ^ 2 +
        40000 * δ ^ 4 * (wgt δ n * ‖f n‖) ^ 2 := fun k =>
      (((sD k).mul_left _).add ((sB k).mul_left _)).add (sf.mul_left _)
    have lhs : Summable fun n => ‖ΔF n‖ ^ 2 := summable_of_hasFiniteSupport
      (hΔFfin.subset fun n hn h => hn (by simp [h]))
    refine (lhs.tsum_le_tsum hΔFpt ((sΔ.add (summable_sum fun k _ => sk k)).mul_left 7)).trans ?_
    rw [tsum_mul_left, sΔ.tsum_add (summable_sum fun k _ => sk k),
      Summable.tsum_finsetSum fun k _ => sk k]
    have hk : ∀ k : Fin 2, ∑' n, (4 * δ ^ 2 * (wgt δ n * ‖f (n + fwd k) - f n‖) ^ 2 +
        4 * δ ^ 2 * (wgt δ n * ‖f (n - fwd k) - f n‖) ^ 2 +
        40000 * δ ^ 4 * (wgt δ n * ‖f n‖) ^ 2) ≤
        (4 * CD + 4 * W * CD + 40000) * (δ ^ 2 * E2) := by
      intro k
      rw [(((sD k).mul_left _).add ((sB k).mul_left _)).tsum_add (sf.mul_left _),
        ((sD k).mul_left _).tsum_add ((sB k).mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_mul_left, ← hΦ]
      have a := mul_le_mul_of_nonneg_left (hDk k) (by positivity : 0 ≤ 4 * δ ^ 2)
      have b := mul_le_mul_of_nonneg_left (hBk k) (by positivity : 0 ≤ 4 * δ ^ 2)
      have c := mul_le_mul_of_nonneg_left hΦE (by positivity : 0 ≤ 40000 * δ ^ 2)
      linear_combination a + b + c
    simp only [Fin.sum_univ_two]
    linear_combination 7 * hA + 7 * hk 0 + 7 * hk 1
  have hij : |(fwd i + fwd j).1| ≤ 3 ∧ |(fwd i + fwd j).2| ≤ 3 := by
    fin_cases i <;> fin_cases j <;> simp [fwd]
  have hmixed := (interp_mixed_le hFfin i j).trans hΔFsum
  set M : Plane → ℂ := fun n => F (n + fwd i + fwd j) - F (n + fwd i) - F (n + fwd j) + F n with hM
  have sM : Summable fun n => ‖M n‖ ^ 2 := by
    refine summable_of_hasFiniteSupport (interp_fin hFfin (g := fun n => ‖M n‖ ^ 2) fun n h => ?_)
    have h0 : F n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : F (n + fwd i) = 0 := h _ (hf1 i).1 (hf1 i).2.1
    have h2 : F (n + fwd j) = 0 := h _ (hf1 j).1 (hf1 j).2.1
    have h3 : F (n + fwd i + fwd j) = 0 := by
      rw [add_assoc]
      exact h _ hij.1 hij.2
    simp [hM, h0, h1, h2, h3]
  have s3 : Summable fun n => (wgt δ n * ‖f (n + fwd i + fwd j)‖) ^ 2 := by
    refine interp_sqs δ ?_
    simpa only [add_assoc] using interp_shift_fin hf (fwd i + fwd j)
  have h3 : ∑' n, (wgt δ n * ‖f (n + fwd i + fwd j)‖) ^ 2 ≤ W * Φ := by
    have h := interp_sq_shift hδ hδ1 hf (fwd i + fwd j) hij.1 hij.2
    simpa only [← add_assoc] using h
  have hdiff2 : ∀ a b : Fin 2,
      Summable (fun n => (wgt δ n * ‖f (n + fwd a + fwd b) - f (n + fwd a)‖) ^ 2) ∧
      ∑' n, (wgt δ n * ‖f (n + fwd a + fwd b) - f (n + fwd a)‖) ^ 2 ≤ W * (CD * E2) := by
    intro a b
    refine ⟨interp_sqs δ (interp_shift_fin (hdifffin _ (hf1 b).1 (hf1 b).2.1) (fwd a)), ?_⟩
    exact (interp_sq_shift hδ hδ1 (hdifffin _ (hf1 b).1 (hf1 b).2.1) (fwd a) (hf1 a).1
      (hf1 a).2.1).trans (mul_le_mul_of_nonneg_left (hDk b) hW0.le)
  have hji : ∀ n, f (n + fwd j + fwd i) = f (n + fwd i + fwd j) := fun n => by
    rw [add_right_comm]
  have hpt : ∀ n, (wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖) ^ 2 ≤
      4 * (‖M n‖ ^ 2 + 40000 * δ ^ 4 * (wgt δ n * ‖f (n + fwd i + fwd j)‖) ^ 2 +
        4 * δ ^ 2 * (wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i)‖) ^ 2 +
        4 * δ ^ 2 * (wgt δ n * ‖f (n + fwd j + fwd i) - f (n + fwd j)‖) ^ 2) := by
    intro n
    have e : (wgt δ n : ℂ) * (f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n) =
        M n - ((wgt δ (n + fwd i + fwd j) - wgt δ (n + fwd i) - wgt δ (n + fwd j) +
          wgt δ n : ℝ) : ℂ) * f (n + fwd i + fwd j) -
        ((wgt δ (n + fwd i) - wgt δ n : ℝ) : ℂ) * (f (n + fwd i + fwd j) - f (n + fwd i)) -
        ((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * (f (n + fwd j + fwd i) - f (n + fwd j)) := by
      rw [hji]
      simp only [hM, hF]
      push_cast
      ring
    have b1 : ‖((wgt δ (n + fwd i + fwd j) - wgt δ (n + fwd i) - wgt δ (n + fwd j) +
          wgt δ n : ℝ) : ℂ) * f (n + fwd i + fwd j)‖ ≤
        200 * δ ^ 2 * (wgt δ n * ‖f (n + fwd i + fwd j)‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (interp_wdiff2 hδ hδ1 n _ _
        (interp_norm_latPt_fwd hδ.le i) (interp_norm_latPt_fwd hδ.le j)) (norm_nonneg _)
    have b2 : ∀ (a : Fin 2) (z : ℂ), ‖((wgt δ (n + fwd a) - wgt δ n : ℝ) : ℂ) * z‖ ≤
        2 * δ * (wgt δ n * ‖z‖) := by
      intro a z
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (interp_wdiff hδ1 n _ (interp_norm_latPt_fwd hδ.le a)) (norm_nonneg _)
    have h1 : wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖ ≤
        ‖M n‖ + 200 * δ ^ 2 * (wgt δ n * ‖f (n + fwd i + fwd j)‖) +
        2 * δ * (wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i)‖) +
        2 * δ * (wgt δ n * ‖f (n + fwd j + fwd i) - f (n + fwd j)‖) := by
      rw [← hnw, e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl b1)) (b2 i _))) (b2 j _))
    have h2 := pow_le_pow_left₀ (mul_nonneg (interp_wgt_pos δ n).le (norm_nonneg _)) h1 2
    refine h2.trans ?_
    set x0 := ‖M n‖
    set x1 := 200 * δ ^ 2 * (wgt δ n * ‖f (n + fwd i + fwd j)‖) with h1x
    set x2 := 2 * δ * (wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i)‖) with h2x
    set x3 := 2 * δ * (wgt δ n * ‖f (n + fwd j + fwd i) - f (n + fwd j)‖) with h3x
    have s4 : (x0 + x1 + x2 + x3) ^ 2 ≤ 4 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![x0, x1, x2, x3])
      simpa [Fin.sum_univ_four] using this
    refine s4.trans (le_of_eq ?_)
    simp only [h1x, h2x, h3x]
    ring
  have hfin0 : (fun n => f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) +
      f n).support.Finite := by
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : f (n + fwd i) = 0 := h _ (hf1 i).1 (hf1 i).2.1
    have h2 : f (n + fwd j) = 0 := h _ (hf1 j).1 (hf1 j).2.1
    have h3 : f (n + fwd i + fwd j) = 0 := by
      rw [add_assoc]
      exact h _ hij.1 hij.2
    simp [h0, h1, h2, h3]
  have sa := (hdiff2 i j).1
  have sb := (hdiff2 j i).1
  have hsum := (interp_sqs δ hfin0).tsum_le_tsum hpt
    ((((sM.add (s3.mul_left _)).add (sa.mul_left _)).add (sb.mul_left _)).mul_left 4)
  rw [tsum_mul_left, ((sM.add (s3.mul_left _)).add (sa.mul_left _)).tsum_add (sb.mul_left _),
    (sM.add (s3.mul_left _)).tsum_add (sa.mul_left _), sM.tsum_add (s3.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have c3 : δ ^ 4 * ∑' n, (wgt δ n * ‖f (n + fwd i + fwd j)‖) ^ 2 ≤ W * (δ ^ 2 * E2) := by
    have a := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ ^ 4)
    have b := mul_le_mul_of_nonneg_left hΦE (mul_nonneg hW0.le (sq_nonneg δ))
    linear_combination a + b
  have ca := mul_le_mul_of_nonneg_left (hdiff2 i j).2 (by positivity : 0 ≤ 4 * δ ^ 2)
  have cb := mul_le_mul_of_nonneg_left (hdiff2 j i).2 (by positivity : 0 ≤ 4 * δ ^ 2)
  have total : ∑' n, (wgt δ n *
      ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖) ^ 2 ≤
      504 * t ^ 2 + C2 * (δ ^ 2 * E2) := by
    refine hsum.trans ?_
    simp only [hC2]
    linear_combination 4 * hmixed + 160000 * c3 + 4 * ca + 4 * cb
  refine total.trans ?_
  have hr : (δ * Real.sqrt E2) ^ 2 = δ ^ 2 * E2 := by rw [mul_pow, Real.sq_sqrt hE0]
  rw [← hr]
  have hy : 0 ≤ δ * Real.sqrt E2 := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  have hC20 : 0 ≤ C2 := by positivity
  have hK : 504 ≤ (C2 + 505) ^ 2 := by nlinarith
  have hK2 : C2 ≤ (C2 + 505) ^ 2 := by nlinarith
  have a := mul_le_mul_of_nonneg_right hK (sq_nonneg t)
  have b := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (δ * Real.sqrt E2))
  have c := mul_nonneg (sq_nonneg (C2 + 505)) (mul_nonneg ht hy)
  linear_combination a + b + 2 * c

/-! ### Squares and the interpolant -/

private lemma interp_mem_cell {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (n : Plane) (z : ℂ) :
    z ∈ cellQ[δ, θ, n] ↔ ⌊(z.re + θ) / δ⌋ = n.1 ∧ ⌊(z.im + θ) / δ⌋ = n.2 := by
  have key : ∀ (x : ℝ) (k : ℤ), x ∈ Set.Ico (δ * k - θ) (δ * k - θ + δ) ↔
      ⌊(x + θ) / δ⌋ = k := by
    intro x k
    rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Complex.mem_reProdIm, key, key]

private lemma interp_cell_meas (δ θ : ℝ) (n : Plane) : MeasurableSet (cellQ[δ, θ, n]) :=
  (measurableSet_Ico.preimage Complex.measurable_re).inter
    (measurableSet_Ico.preimage Complex.measurable_im)

private lemma interp_cell_disj {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    Pairwise (Function.onFun Disjoint fun n : Plane => cellQ[δ, θ, n]) := by
  intro n m h
  refine Set.disjoint_left.2 fun z hn hm => h ?_
  rw [interp_mem_cell hδ] at hn hm
  exact Prod.ext (hn.1.symm.trans hm.1) (hn.2.symm.trans hm.2)

private lemma interp_cell_cover {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ⋃ n : Plane, cellQ[δ, θ, n] = Set.univ := by
  refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.2
    ⟨(⌊(z.re + θ) / δ⌋, ⌊(z.im + θ) / δ⌋), ?_⟩
  rw [interp_mem_cell hδ]
  exact ⟨rfl, rfl⟩

private lemma interp_lintegral_cells {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (h : ℂ → ENNReal) :
    ∫⁻ z, h z = ∑' n : Plane, ∫⁻ z in cellQ[δ, θ, n], h z := by
  rw [← lintegral_iUnion (fun n => interp_cell_meas δ θ n) (interp_cell_disj hδ θ),
    interp_cell_cover hδ θ, setLIntegral_univ]

private lemma interp_integral_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) {h : ℂ → E} (hh : Integrable h) :
    HasSum (fun n : Plane => ∫ z in cellQ[δ, θ, n], h z) (∫ z, h z) := by
  have := hasSum_integral_iUnion (fun n => interp_cell_meas δ θ n) (interp_cell_disj hδ θ)
    (hh.integrableOn (s := ⋃ n : Plane, cellQ[δ, θ, n]))
  rwa [interp_cell_cover hδ θ, setIntegral_univ] at this

private lemma interp_vol (s t : Set ℝ) :
    volume (Complex.reProdIm s t) = volume s * volume t := by
  rw [show Complex.reProdIm s t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) from rfl,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

private lemma interp_cell_vol {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (n : Plane) :
    volume (cellQ[δ, θ, n]) = ENNReal.ofReal (δ ^ 2) := by
  rw [interp_vol, Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left, add_sub_cancel_left,
    sq, ENNReal.ofReal_mul hδ.le]

private lemma interp_cell_bdd (δ θ : ℝ) (n : Plane) : Bornology.IsBounded (cellQ[δ, θ, n]) :=
  (Metric.isBounded_Ico _ _).reProdIm (Metric.isBounded_Ico _ _)

private lemma interp_int_on {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} (hg : Continuous g)
    {s : Set ℂ} (hs : Bornology.IsBounded s) : IntegrableOn g s :=
  (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure

private lemma interp_formula {δ : ℝ} (f : Plane → ℂ) (n : Plane) {z : ℂ} (h1 : ⌊z.re / δ⌋ = n.1)
    (h2 : ⌊z.im / δ⌋ = n.2) :
    interp δ f z = if z.im / δ - n.2 ≤ z.re / δ - n.1 then
      f n + ((z.re / δ - n.1 : ℝ) : ℂ) * (f (n + fwd 0) - f n) +
        ((z.im / δ - n.2 : ℝ) : ℂ) * (f (n + fwd 0 + fwd 1) - f (n + fwd 0))
    else f n + ((z.im / δ - n.2 : ℝ) : ℂ) * (f (n + fwd 1) - f n) +
        ((z.re / δ - n.1 : ℝ) : ℂ) * (f (n + fwd 0 + fwd 1) - f (n + fwd 1)) := by
  have e0 : n + fwd 0 = (n.1 + 1, n.2) := by ext <;> simp [fwd]
  have e1 : n + fwd 1 = (n.1, n.2 + 1) := by ext <;> simp [fwd]
  have e01 : n + fwd 0 + fwd 1 = (n.1 + 1, n.2 + 1) := by ext <;> simp [fwd]
  rw [e01, e0, e1]
  simp only [interp, Int.fract, h1, h2, Prod.mk.eta]

/-- A value of the interpolant in a square lies in every disc which contains the corner values. -/
private lemma interp_convex {δ : ℝ} (f : Plane → ℂ) (n : Plane) {z : ℂ} (h1 : ⌊z.re / δ⌋ = n.1)
    (h2 : ⌊z.im / δ⌋ = n.2) (c : ℂ) (B : ℝ) (a0 : ‖f n - c‖ ≤ B) (a1 : ‖f (n + fwd 0) - c‖ ≤ B)
    (a2 : ‖f (n + fwd 1) - c‖ ≤ B) (a3 : ‖f (n + fwd 0 + fwd 1) - c‖ ≤ B) :
    ‖interp δ f z - c‖ ≤ B := by
  have hx0 : 0 ≤ z.re / δ - n.1 := by rw [← h1]; exact sub_nonneg.2 (Int.floor_le _)
  have hx1 : z.re / δ - n.1 ≤ 1 := by rw [← h1]; linarith [Int.lt_floor_add_one (z.re / δ)]
  have hy0 : 0 ≤ z.im / δ - n.2 := by rw [← h2]; exact sub_nonneg.2 (Int.floor_le _)
  have hy1 : z.im / δ - n.2 ≤ 1 := by rw [← h2]; linarith [Int.lt_floor_add_one (z.im / δ)]
  have comb : ∀ (l m k : ℝ), 0 ≤ l → 0 ≤ m → 0 ≤ k → l + m + k = 1 → ∀ a b d : ℂ,
      ‖a - c‖ ≤ B → ‖b - c‖ ≤ B → ‖d - c‖ ≤ B →
      ‖(l : ℂ) * a + (m : ℂ) * b + (k : ℂ) * d - c‖ ≤ B := by
    intro l m k hl hm hk hs a b d ha hb hd
    have e : (l : ℂ) * a + (m : ℂ) * b + (k : ℂ) * d - c =
        (l : ℂ) * (a - c) + (m : ℂ) * (b - c) + (k : ℂ) * (d - c) := by
      have : (l : ℂ) + m + k = 1 := by exact_mod_cast hs
      linear_combination c * this
    have hn : ∀ (r : ℝ), 0 ≤ r → ∀ w : ℂ, ‖w‖ ≤ B → ‖(r : ℂ) * w‖ ≤ r * B := by
      intro r hr w hw
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left hw hr
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add (hn l hl _ ha) (hn m hm _ hb))
      (hn k hk _ hd)).trans (le_of_eq ?_))
    linear_combination B * hs
  rw [interp_formula f n h1 h2]
  split_ifs with h
  · have := comb (1 - (z.re / δ - n.1)) ((z.re / δ - n.1) - (z.im / δ - n.2)) (z.im / δ - n.2)
      (by linarith) (by linarith) hy0 (by ring) _ _ _ a0 a1 a3
    refine le_of_eq_of_le (congrArg (‖·‖) ?_) this
    push_cast
    ring
  · have := comb (1 - (z.im / δ - n.2)) ((z.im / δ - n.2) - (z.re / δ - n.1)) (z.re / δ - n.1)
      (by linarith) (by linarith [not_le.1 h]) hx0 (by ring) _ _ _ a0 a2 a3
    refine le_of_eq_of_le (congrArg (‖·‖) ?_) this
    push_cast
    ring

private lemma interp_hasFDerivAt_affine (A u v : ℂ) (a b δ : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => A + ((w.re / δ - a : ℝ) : ℂ) * u + ((w.im / δ - b : ℝ) : ℂ) * v)
      (δ⁻¹ • (Complex.reCLM.smulRight u + Complex.imCLM.smulRight v)) z := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re / δ - a) (δ⁻¹ • Complex.reCLM) z := by
    have := ((Complex.reCLM.hasFDerivAt (x := z)).const_smul δ⁻¹).sub_const a
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [div_eq_inv_mul]
  have h2 : HasFDerivAt (fun w : ℂ => w.im / δ - b) (δ⁻¹ • Complex.imCLM) z := by
    have := ((Complex.imCLM.hasFDerivAt (x := z)).const_smul δ⁻¹).sub_const b
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [div_eq_inv_mul]
  have h := ((h1.smul_const u).const_add A).add (h2.smul_const v)
  have e : (δ⁻¹ • (Complex.reCLM.smulRight u + Complex.imCLM.smulRight v) : ℂ →L[ℝ] ℂ) =
      (δ⁻¹ • Complex.reCLM).smulRight u + (δ⁻¹ • Complex.imCLM).smulRight v := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp [mul_assoc]
  rw [e]
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [Complex.real_smul]

/-- The gradient of the interpolant inside the two triangles of a mesh square. -/
private lemma interp_hasFDerivAt {δ : ℝ} (f : Plane → ℂ) (n : Plane) {z : ℂ}
    (h1 : (n.1 : ℝ) < z.re / δ) (h2 : z.re / δ < n.1 + 1) (h3 : (n.2 : ℝ) < z.im / δ)
    (h4 : z.im / δ < n.2 + 1) :
    (z.im / δ - n.2 < z.re / δ - n.1 → HasFDerivAt (interp δ f)
      (δ⁻¹ • (Complex.reCLM.smulRight (f (n + fwd 0) - f n) +
        Complex.imCLM.smulRight (f (n + fwd 0 + fwd 1) - f (n + fwd 0)))) z) ∧
    (z.re / δ - n.1 < z.im / δ - n.2 → HasFDerivAt (interp δ f)
      (δ⁻¹ • (Complex.reCLM.smulRight (f (n + fwd 0 + fwd 1) - f (n + fwd 1)) +
        Complex.imCLM.smulRight (f (n + fwd 1) - f n))) z) := by
  have cre : Continuous fun w : ℂ => w.re / δ := Complex.continuous_re.div_const _
  have cim : Continuous fun w : ℂ => w.im / δ := Complex.continuous_im.div_const _
  have hfl : ∀ w : ℂ, (n.1 : ℝ) < w.re / δ → w.re / δ < n.1 + 1 → (n.2 : ℝ) < w.im / δ →
      w.im / δ < n.2 + 1 → ⌊w.re / δ⌋ = n.1 ∧ ⌊w.im / δ⌋ = n.2 := fun w a b c d =>
    ⟨Int.floor_eq_iff.2 ⟨a.le, b⟩, Int.floor_eq_iff.2 ⟨c.le, d⟩⟩
  have hsq : ∀ᶠ w in nhds z, (n.1 : ℝ) < w.re / δ ∧ w.re / δ < n.1 + 1 ∧
      (n.2 : ℝ) < w.im / δ ∧ w.im / δ < n.2 + 1 := by
    have o : IsOpen {w : ℂ | (n.1 : ℝ) < w.re / δ ∧ w.re / δ < n.1 + 1 ∧
        (n.2 : ℝ) < w.im / δ ∧ w.im / δ < n.2 + 1} :=
      (isOpen_lt continuous_const cre).inter ((isOpen_lt cre continuous_const).inter
        ((isOpen_lt continuous_const cim).inter (isOpen_lt cim continuous_const)))
    exact o.mem_nhds ⟨h1, h2, h3, h4⟩
  constructor
  · intro h
    have o : IsOpen {w : ℂ | w.im / δ - n.2 < w.re / δ - n.1} :=
      isOpen_lt (cim.sub continuous_const) (cre.sub continuous_const)
    refine (interp_hasFDerivAt_affine (f n) _ _ n.1 n.2 δ z).congr_of_eventuallyEq ?_
    filter_upwards [hsq, o.mem_nhds h] with w hw hw'
    obtain ⟨a, b⟩ := hfl w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    rw [interp_formula f n a b, ite_eq_left (le_of_lt hw')]
  · intro h
    have o : IsOpen {w : ℂ | w.re / δ - n.1 < w.im / δ - n.2} :=
      isOpen_lt (cre.sub continuous_const) (cim.sub continuous_const)
    refine (interp_hasFDerivAt_affine (f n) _ _ n.1 n.2 δ z).congr_of_eventuallyEq ?_
    filter_upwards [hsq, o.mem_nhds h] with w hw hw'
    obtain ⟨a, b⟩ := hfl w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    rw [interp_formula f n a b, ite_eq_right (not_le.2 hw')]
    ring

private lemma interp_ae_line (c : ℝ) : ∀ᵐ z : ℂ, z.re ≠ c ∧ z.im ≠ c ∧ z.re - z.im ≠ c := by
  have h1 : ∀ᵐ z : ℂ, z.re ≠ c := by
    rw [ae_iff]
    have e : {z : ℂ | ¬z.re ≠ c} = Complex.reProdIm {c} Set.univ := by
      ext z
      simp [Complex.mem_reProdIm]
    rw [e, interp_vol, Real.volume_singleton, zero_mul]
  have h2 : ∀ᵐ z : ℂ, z.im ≠ c := by
    rw [ae_iff]
    have e : {z : ℂ | ¬z.im ≠ c} = Complex.reProdIm Set.univ {c} := by
      ext z
      simp [Complex.mem_reProdIm]
    rw [e, interp_vol, Real.volume_singleton, mul_zero]
  have h3 : ∀ᵐ z : ℂ, z.re - z.im ≠ c := by
    rw [ae_iff]
    set s : Set (ℝ × ℝ) := {p | p.1 - p.2 = c} with hs
    have e : {z : ℂ | ¬z.re - z.im ≠ c} = Complex.measurableEquivRealProd ⁻¹' s := by
      ext z
      simp [hs, Complex.measurableEquivRealProd_apply]
    have hm : MeasurableSet s :=
      (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' s = {x - c} := by
      ext y
      simp only [hs, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    simp [this]
  filter_upwards [h1, h2, h3] with z a b d using ⟨a, b, d⟩

/-- Almost every point lies inside one of the two triangles of its mesh square. -/
private lemma interp_ae {δ : ℝ} (hδ : 0 < δ) : ∀ᵐ z : ℂ, ∀ n : Plane, ⌊z.re / δ⌋ = n.1 →
    ⌊z.im / δ⌋ = n.2 → (n.1 : ℝ) < z.re / δ ∧ z.re / δ < n.1 + 1 ∧ (n.2 : ℝ) < z.im / δ ∧
      z.im / δ < n.2 + 1 ∧ z.im / δ - n.2 ≠ z.re / δ - n.1 := by
  have h : ∀ᵐ z : ℂ, ∀ k : ℤ, z.re ≠ k * δ ∧ z.im ≠ k * δ ∧ z.re - z.im ≠ k * δ :=
    ae_all_iff.2 fun k => interp_ae_line _
  filter_upwards [h] with z hz n h1 h2
  have a := Int.floor_eq_iff.1 h1
  have b := Int.floor_eq_iff.1 h2
  refine ⟨lt_of_le_of_ne a.1 fun e => ?_, a.2, lt_of_le_of_ne b.1 fun e => ?_, b.2, fun e => ?_⟩
  · exact (hz n.1).1 (by rw [e, div_mul_cancel₀ _ hδ.ne'])
  · exact (hz n.2).2.1 (by rw [e, div_mul_cancel₀ _ hδ.ne'])
  · refine (hz (n.1 - n.2)).2.2 ?_
    have e' : (z.re - z.im) / δ = ((n.1 - n.2 : ℤ) : ℝ) := by
      rw [sub_div]
      push_cast
      linarith
    rw [← e', div_mul_cancel₀ _ hδ.ne']

/-! ### The interpolant as a sum of hat functions -/

private lemma interp_hat (δ : ℝ) (f : Plane → ℂ) (z : ℂ) :
    interp δ f z = ∑' n : Plane, ((max 0 (1 - max (max |z.re / δ - n.1| |z.im / δ - n.2|)
      |(z.re / δ - n.1) - (z.im / δ - n.2)|) : ℝ) : ℂ) * f n := by
  set x := z.re / δ with hx
  set y := z.im / δ with hy
  set m : Plane := (⌊x⌋, ⌊y⌋) with hm
  set H : Plane → ℂ := fun n => ((max 0 (1 - max (max |x - n.1| |y - n.2|)
    |(x - n.1) - (y - n.2)|) : ℝ) : ℂ) * f n with hH
  have zero : ∀ (a : ℝ) (k : ℤ), k ≠ ⌊a⌋ → k ≠ ⌊a⌋ + 1 → 1 ≤ |a - k| := by
    intro a k h1 h2
    have l := Int.floor_le a
    have u := Int.lt_floor_add_one a
    rcases lt_or_gt_of_ne h1 with h | h
    · have : (k : ℝ) + 1 ≤ ⌊a⌋ := by exact_mod_cast h
      rw [le_abs]
      left
      linarith
    · have : ⌊a⌋ + 2 ≤ k := by omega
      have : (⌊a⌋ : ℝ) + 2 ≤ k := by exact_mod_cast this
      rw [le_abs]
      right
      linarith
  have e0 : m + fwd 0 = (⌊x⌋ + 1, ⌊y⌋) := by ext <;> simp [hm, fwd]
  have e1 : m + fwd 1 = (⌊x⌋, ⌊y⌋ + 1) := by ext <;> simp [hm, fwd]
  have e01 : m + fwd 0 + fwd 1 = (⌊x⌋ + 1, ⌊y⌋ + 1) := by ext <;> simp [hm, fwd]
  set S : Finset Plane := {m, m + fwd 0, m + fwd 1, m + fwd 0 + fwd 1} with hS
  have hout : ∀ n ∉ S, H n = 0 := by
    intro n hn
    have : 1 ≤ max (max |x - n.1| |y - n.2|) |(x - n.1) - (y - n.2)| := by
      by_cases h1 : n.1 = ⌊x⌋ ∨ n.1 = ⌊x⌋ + 1
      · have h2 : n.2 ≠ ⌊y⌋ ∧ n.2 ≠ ⌊y⌋ + 1 := by
          refine ⟨fun h => hn ?_, fun h => hn ?_⟩ <;> rcases h1 with h1 | h1
          · have : n = m := Prod.ext h1 h
            simp [hS, this]
          · have : n = m + fwd 0 := by rw [e0]; exact Prod.ext h1 h
            simp [hS, this]
          · have : n = m + fwd 1 := by rw [e1]; exact Prod.ext h1 h
            simp [hS, this]
          · have : n = m + fwd 0 + fwd 1 := by rw [e01]; exact Prod.ext h1 h
            simp [hS, this]
        exact (zero y n.2 h2.1 h2.2).trans ((le_max_right _ _).trans (le_max_left _ _))
      · rw [not_or] at h1
        exact (zero x n.1 h1.1 h1.2).trans ((le_max_left _ _).trans (le_max_left _ _))
    simp only [hH]
    rw [max_eq_left (by linarith), Complex.ofReal_zero, zero_mul]
  rw [tsum_eq_sum (s := S) hout]
  have d1 : m ≠ m + fwd 0 := by rw [e0]; simp [hm, Prod.ext_iff]
  have d2 : m ≠ m + fwd 1 := by rw [e1]; simp [hm, Prod.ext_iff]
  have d3 : m ≠ m + fwd 0 + fwd 1 := by rw [e01]; simp [hm, Prod.ext_iff]
  have d4 : m + fwd 0 ≠ m + fwd 1 := by rw [e0, e1]; simp [Prod.ext_iff]
  have d5 : m + fwd 0 ≠ m + fwd 0 + fwd 1 := by rw [e01, e0]; simp [Prod.ext_iff]
  have d6 : m + fwd 1 ≠ m + fwd 0 + fwd 1 := by rw [e01, e1]; simp [Prod.ext_iff]
  rw [hS, Finset.sum_insert (by simp [d1, d2, d3]), Finset.sum_insert (by simp [d4, d5]),
    Finset.sum_insert (by simpa using d6), Finset.sum_singleton]
  have p0 : 0 ≤ x - ⌊x⌋ := sub_nonneg.2 (Int.floor_le _)
  have p1 : x - ⌊x⌋ ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have q0 : 0 ≤ y - ⌊y⌋ := sub_nonneg.2 (Int.floor_le _)
  have q1 : y - ⌊y⌋ ≤ 1 := by linarith [Int.lt_floor_add_one y]
  have v : ∀ a b : ℤ, H (a, b) = ((max 0 (1 - max (max |x - a| |y - b|)
      |(x - a) - (y - b)|) : ℝ) : ℂ) * f (a, b) := fun a b => rfl
  rw [interp_formula f m (by rw [← hx]) (by rw [← hy]), ← hx, ← hy, e01, e0, e1,
    show m = (⌊x⌋, ⌊y⌋) from hm, v, v, v, v]
  simp only [Int.cast_add, Int.cast_one]
  set p := x - ⌊x⌋ with hp
  set q := y - ⌊y⌋ with hq
  have hxp : x - ((⌊x⌋ : ℝ) + 1) = p - 1 := by rw [hp]; ring
  have hyq : y - ((⌊y⌋ : ℝ) + 1) = q - 1 := by rw [hq]; ring
  simp only [hxp, hyq]
  rw [abs_of_nonneg p0, abs_of_nonneg q0, abs_of_nonpos (by linarith : p - 1 ≤ 0),
    abs_of_nonpos (by linarith : q - 1 ≤ 0)]
  split_ifs with h
  · have a1 : max (max p q) |p - q| = p := by
      rw [max_eq_left h, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    have a2 : max (max (-(p - 1)) q) |p - 1 - q| = 1 - p + q := by
      rw [abs_of_nonpos (by linarith)]
      rw [max_eq_right (max_le (by linarith) (by linarith))]
      ring
    have a3 : max (max p (-(q - 1))) |p - (q - 1)| = p - q + 1 := by
      rw [abs_of_nonneg (by linarith), max_eq_right (max_le (by linarith) (by linarith))]
      ring
    have a4 : max (max (-(p - 1)) (-(q - 1))) |p - 1 - (q - 1)| = 1 - q := by
      rw [max_eq_right (by linarith : -(p - 1) ≤ -(q - 1)), abs_of_nonneg (by linarith),
        max_eq_left (by linarith)]
      ring
    rw [a1, a2, a3, a4, max_eq_right (by linarith : 0 ≤ 1 - p),
      max_eq_right (by linarith : 0 ≤ 1 - (1 - p + q)),
      max_eq_left (by linarith : 1 - (p - q + 1) ≤ 0),
      max_eq_right (by linarith : 0 ≤ 1 - (1 - q))]
    push_cast
    ring
  · have h' : p ≤ q := (not_le.1 h).le
    have a1 : max (max p q) |p - q| = q := by
      rw [max_eq_right h', abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    have a2 : max (max (-(p - 1)) q) |p - 1 - q| = q - p + 1 := by
      rw [abs_of_nonpos (by linarith), max_eq_right (max_le (by linarith) (by linarith))]
      ring
    have a3 : max (max p (-(q - 1))) |p - (q - 1)| = 1 - q + p := by
      rw [abs_of_nonneg (by linarith), max_eq_right (max_le (by linarith) (by linarith))]
      ring
    have a4 : max (max (-(p - 1)) (-(q - 1))) |p - 1 - (q - 1)| = 1 - p := by
      rw [max_eq_left (by linarith : -(q - 1) ≤ -(p - 1)), abs_of_nonpos (by linarith),
        max_eq_left (by linarith)]
      ring
    rw [a1, a2, a3, a4, max_eq_right (by linarith : 0 ≤ 1 - q),
      max_eq_left (by linarith : 1 - (q - p + 1) ≤ 0),
      max_eq_right (by linarith : 0 ≤ 1 - (1 - q + p)),
      max_eq_right (by linarith : 0 ≤ 1 - (1 - p))]
    push_cast
    ring

private lemma interp_lip {δ : ℝ} (hδ : 0 < δ) (f : Plane → ℂ) (hf : f.support.Finite) :
    ∃ k, LipschitzWith k (interp δ f) := by
  set S := hf.toFinset with hS
  refine ⟨(∑ n ∈ S, ‖f n‖ * (2 / δ)).toNNReal, LipschitzWith.of_dist_le' fun z w => ?_⟩
  set H : ℂ → Plane → ℝ := fun z n => max 0 (1 - max (max |z.re / δ - n.1| |z.im / δ - n.2|)
    |(z.re / δ - n.1) - (z.im / δ - n.2)|) with hH
  have hsum : ∀ z, interp δ f z = ∑ n ∈ S, (H z n : ℂ) * f n := by
    intro z
    rw [interp_hat]
    refine tsum_eq_sum (s := S) fun n hn => ?_
    have : f n = 0 := by simpa [hS] using hn
    rw [this, mul_zero]
  have hlip : ∀ n, |H z n - H w n| ≤ 2 / δ * dist z w := by
    intro n
    have max_le' : ∀ a b c d : ℝ, |max a b - max c d| ≤ max (|a - c|) (|b - d|) :=
      fun a b c d => abs_max_sub_max_le_max a b c d
    have hre : |(z.re / δ - n.1) - (w.re / δ - n.1)| ≤ dist z w / δ := by
      rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hδ, dist_eq_norm]
      gcongr
      simpa using Complex.abs_re_le_norm (z - w)
    have him : |(z.im / δ - n.2) - (w.im / δ - n.2)| ≤ dist z w / δ := by
      rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hδ, dist_eq_norm]
      gcongr
      simpa using Complex.abs_im_le_norm (z - w)
    set a := z.re / δ - n.1
    set b := z.im / δ - n.2
    set c := w.re / δ - n.1
    set d := w.im / δ - n.2
    have h1 : abs (max (max (abs a) (abs b)) (abs (a - b)) -
        max (max (abs c) (abs d)) (abs (c - d))) ≤ 2 * (dist z w / δ) := by
      have hd : 0 ≤ dist z w / δ := div_nonneg dist_nonneg hδ.le
      refine (max_le' _ _ _ _).trans (max_le ?_ ?_)
      · refine (max_le' _ _ _ _).trans (max_le ?_ ?_)
        · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by linarith)
        · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by linarith)
      · refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        have e : a - b - (c - d) = (a - c) - (b - d) := by ring
        rw [e]
        exact (abs_sub _ _).trans (by linarith)
    have h2 : |H z n - H w n| ≤ abs (max (max (abs a) (abs b)) (abs (a - b)) -
        max (max (abs c) (abs d)) (abs (c - d))) := by
      refine (max_le' 0 _ 0 _).trans (max_le (by simp) (le_of_eq ?_))
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine h2.trans (h1.trans (le_of_eq (by ring)))
  rw [dist_eq_norm, hsum, hsum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (hlip n) (norm_nonneg _)).trans (le_of_eq (by ring))

/-- The interpolant has the nodal values, is even for an even function, vanishes two meshes outside
the support, and is Lipschitz for a finitely supported function. -/
theorem interp_node {δ : ℝ} (hδ : 0 < δ) (f : Plane → ℂ) :
    (∀ n, interp δ f (latPt δ n) = f n) ∧
    ((∀ n, f (-n) = f n) → ∀ z, interp δ f (-z) = interp δ f z) ∧
    (∀ R : ℝ, (∀ n, R < δ * lenZ n → f n = 0) → ∀ z, R + 2 * δ < ‖z‖ → interp δ f z = 0) ∧
    (f.support.Finite → ∃ k, LipschitzWith k (interp δ f)) := by
  refine ⟨fun n => ?_, fun heven z => ?_, fun R hR z hz => ?_, interp_lip hδ f⟩
  · have h1 : (latPt δ n).re / δ = n.1 := by simp only [latPt]; field_simp
    have h2 : (latPt δ n).im / δ = n.2 := by simp only [latPt]; field_simp
    rw [interp_formula f n (by rw [h1, Int.floor_intCast]) (by rw [h2, Int.floor_intCast]), h1, h2]
    simp
  · rw [interp_hat, interp_hat]
    conv_rhs => rw [← (Equiv.neg Plane).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, heven]
    have e1 : (-z).re / δ - (n.1 : ℝ) = -(z.re / δ - -(n.1 : ℝ)) := by
      simp [neg_div]
      ring
    have e2 : (-z).im / δ - (n.2 : ℝ) = -(z.im / δ - -(n.2 : ℝ)) := by
      simp [neg_div]
      ring
    rw [e1, e2, neg_sub_neg, abs_neg, abs_neg, abs_sub_comm (z.im / δ - _)]
  · have far : ∀ m : Plane, |z.re - δ * m.1| ≤ δ → |z.im - δ * m.2| ≤ δ → f m = 0 := by
      intro m h1 h2
      refine hR m ?_
      have hn : ‖latPt δ m‖ = δ * lenZ m := by
        have h : ‖latPt δ m‖ ^ 2 = (δ * lenZ m) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, lenZ, Real.sq_sqrt (by positivity)]
          simp only [latPt]
          ring
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (Real.sqrt_nonneg _))).1 h
      have hd : ‖z - latPt δ m‖ ≤ 2 * δ := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have a : (z - latPt δ m).re = z.re - δ * m.1 := by simp [latPt]
        have b : (z - latPt δ m).im = z.im - δ * m.2 := by simp [latPt]
        rw [a, b]
        linarith
      have := norm_sub_norm_le z (latPt δ m)
      linarith
    set n : Plane := (⌊z.re / δ⌋, ⌊z.im / δ⌋) with hn
    have key : ∀ (x : ℝ) (k : ℤ), k = 0 ∨ k = 1 → |x - δ * ((⌊x / δ⌋ + k : ℤ) : ℝ)| ≤ δ := by
      intro x k hk
      have a := Int.floor_le (x / δ)
      have b := Int.lt_floor_add_one (x / δ)
      rw [le_div_iff₀ hδ] at a
      rw [div_lt_iff₀ hδ] at b
      rw [abs_le]
      rcases hk with rfl | rfl <;> push_cast <;> constructor <;> linarith
    have c : ∀ k l : ℤ, (k = 0 ∨ k = 1) → (l = 0 ∨ l = 1) → f (n + (k, l)) = 0 := by
      intro k l hk hl
      exact far _ (key z.re k hk) (key z.im l hl)
    have h0 : f n = 0 := by
      have := c 0 0 (Or.inl rfl) (Or.inl rfl)
      rwa [show ((0, 0) : Plane) = 0 from rfl, add_zero] at this
    have h1 : f (n + fwd 0) = 0 := c 1 0 (Or.inr rfl) (Or.inl rfl)
    have h2 : f (n + fwd 1) = 0 := c 0 1 (Or.inl rfl) (Or.inr rfl)
    have h3 : f (n + fwd 0 + fwd 1) = 0 := by
      rw [add_assoc]
      exact c 1 1 (Or.inr rfl) (Or.inr rfl)
    rw [interp_formula f n rfl rfl, h0, h1, h2, h3]
    simp

/-! ### The weight and products -/

private lemma interp_dW {s : ℤ} (hs : s = 1 ∨ s = -1) (z : ℂ) : ∃ D : ℂ →L[ℝ] ℝ,
    HasFDerivAt (fun w => planeW w ^ s) D z ∧ D 1 ^ 2 + D Complex.I ^ 2 ≤ (planeW z ^ s) ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  set h := Real.sqrt (1 + ‖z‖ ^ 2) with hh
  have h0 : 0 < h := Real.sqrt_pos.2 hpos
  have h2 : h ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt hpos.le
  have d1 := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_add 1).sqrt hpos.ne'
  have d2 := (d1.const_mul (-(s : ℝ))).exp
  have e : (fun w => planeW w ^ s) =
      fun w => Real.exp (-(s : ℝ) * Real.sqrt (1 + ‖w‖ ^ 2)) := by
    funext w
    rw [planeW, ← Real.exp_intCast_mul]
    ring_nf
  have ev : planeW z ^ s = Real.exp (-(s : ℝ) * h) := congrFun e z
  refine ⟨_, e ▸ d2, ?_⟩
  have v : ∀ w : ℂ, (Real.exp (-(s : ℝ) * h) • -(s : ℝ) • (1 / (2 * h)) •
      (2 • (innerSL ℝ) z)) w = Real.exp (-(s : ℝ) * h) * (-(s : ℝ)) * (inner ℝ z w / h) := by
    intro w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp
  rw [v, v, ev]
  have i1 : inner ℝ z 1 = z.re := by simp [Complex.inner]
  have i2 : inner ℝ z Complex.I = z.im := by simp [Complex.inner]
  rw [i1, i2]
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have key : (z.re / h) ^ 2 + (z.im / h) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity), hz, h2]
    linarith
  have := mul_le_mul_of_nonneg_left key (sq_nonneg (Real.exp (-(s : ℝ) * h)))
  linear_combination this + (Real.exp (-(s : ℝ) * h) ^ 2 * ((z.re / h) ^ 2 + (z.im / h) ^ 2)) * hs2

/-- The gradient of a product with a power of the weight. -/
private lemma interp_grad_mul {s : ℤ} (hs : s = 1 ∨ s = -1) {F : ℂ → ℂ} {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hF : HasFDerivAt F L z) :
    gradSq (fun w => (planeW w ^ s : ℝ) * F w) z ≤
      2 * ((planeW z ^ s) ^ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) +
        (planeW z ^ s) ^ 2 * ‖F z‖ ^ 2) ∧
    (planeW z ^ s) ^ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) ≤
      2 * gradSq (fun w => (planeW w ^ s : ℝ) * F w) z +
        2 * ((planeW z ^ s) ^ 2 * ‖F z‖ ^ 2) := by
  obtain ⟨D, hD, hD2⟩ := interp_dW hs z
  set W := planeW z ^ s with hW
  have hW0 : 0 ≤ W := zpow_nonneg (interp_planeW_pos z).le _
  have h := hD.smul hF
  have e : (fun w => planeW w ^ s) • F = fun w => ((planeW w ^ s : ℝ) : ℂ) * F w := by
    funext w
    exact Complex.real_smul
  rw [e] at h
  have v : ∀ w : ℂ, fderiv ℝ (fun w => ((planeW w ^ s : ℝ) : ℂ) * F w) z w =
      W • L w + D w • F z := by
    intro w
    rw [h.fderiv]
    rfl
  have n1 : ∀ w : ℂ, ‖W • L w‖ ^ 2 = W ^ 2 * ‖L w‖ ^ 2 := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hW0, mul_pow]
  have n2 : ∀ w : ℂ, ‖D w • F z‖ ^ 2 = D w ^ 2 * ‖F z‖ ^ 2 := fun w => by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hDF := mul_le_mul_of_nonneg_right hD2 (sq_nonneg ‖F z‖)
  unfold gradSq
  rw [v, v]
  constructor
  · have a := interp_sq_add (W • L 1) (D 1 • F z)
    have b := interp_sq_add (W • L Complex.I) (D Complex.I • F z)
    rw [n1, n2] at a b
    linear_combination a + b + 2 * hDF
  · have key : ∀ w : ℂ, W ^ 2 * ‖L w‖ ^ 2 ≤
        2 * ‖W • L w + D w • F z‖ ^ 2 + 2 * (D w ^ 2 * ‖F z‖ ^ 2) := by
      intro w
      have := interp_sq_sub (W • L w + D w • F z) (D w • F z)
      rwa [add_sub_cancel_right, n1, n2] at this
    linear_combination key 1 + key Complex.I + 2 * hDF

private lemma interp_cont_planeW : Continuous planeW :=
  Real.continuous_exp.comp ((continuous_const.add (continuous_norm.pow 2)).sqrt.neg)

/-! ### Comparison of the norms -/

private lemma interp_lint_le {μ : Measure ℂ} {g : ℂ → ℝ} {s : Set ℂ} {B V : ℝ}
    (hs : MeasurableSet s) (hB : 0 ≤ B) (hV : μ s = ENNReal.ofReal V)
    (hg : ∀ᵐ z ∂μ, z ∈ s → g z ≤ B) :
    ∫⁻ z in s, ENNReal.ofReal (g z) ∂μ ≤ ENNReal.ofReal (B * V) := by
  refine (setLIntegral_mono_ae' hs (g := fun _ => ENNReal.ofReal B)
    (hg.mono fun z h hz => ENNReal.ofReal_le_ofReal (h hz))).trans (le_of_eq ?_)
  rw [setLIntegral_const, hV, ENNReal.ofReal_mul hB]

private lemma interp_tsum_le {a : Plane → ENNReal} {b : Plane → ℝ} (hb : Summable b)
    (hb0 : ∀ n, 0 ≤ b n) (h : ∀ n, a n ≤ ENNReal.ofReal (b n)) :
    ∑' n, a n ≤ ENNReal.ofReal (∑' n, b n) := by
  rw [ENNReal.ofReal_tsum_of_nonneg hb0 hb]
  exact tsum_le_tsum h

private lemma interp_le_tsum {a : Plane → ENNReal} {b : Plane → ℝ} (hb : Summable b)
    (hb0 : ∀ n, 0 ≤ b n) (h : ∀ n, ENNReal.ofReal (b n) ≤ a n) :
    ENNReal.ofReal (∑' n, b n) ≤ ∑' n, a n := by
  rw [ENNReal.ofReal_tsum_of_nonneg hb0 hb]
  exact tsum_le_tsum h

/-- The open square with center `c` and half side `r`. -/
local notation "boxQ[" c ", " r "]" =>
  Complex.reProdIm (Set.Ioo (Complex.re c - r) (Complex.re c + r))
    (Set.Ioo (Complex.im c - r) (Complex.im c + r))

private lemma interp_box_meas (c : ℂ) (r : ℝ) : MeasurableSet (boxQ[c, r]) :=
  (measurableSet_Ioo.preimage Complex.measurable_re).inter
    (measurableSet_Ioo.preimage Complex.measurable_im)

private lemma interp_box_bdd (c : ℂ) (r : ℝ) : Bornology.IsBounded (boxQ[c, r]) :=
  (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)

private lemma interp_box_vol (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (boxQ[c, r]) = ENNReal.ofReal ((2 * r) ^ 2) := by
  have e : ∀ x : ℝ, x + r - (x - r) = 2 * r := fun x => by ring
  rw [interp_vol, Real.volume_Ioo, Real.volume_Ioo, e, e, sq,
    ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * r)]

/-- The value of an affine function at the center of a square is bounded by its mean square. -/
private lemma interp_box_mean {g : ℂ → ℂ} (hg : Continuous g) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (haff : ∀ z, g (2 * c - z) + g z = 2 * g c) :
    (2 * r) ^ 2 * ‖g c‖ ^ 2 ≤ ∫ z in boxQ[c, r], ‖g z‖ ^ 2 := by
  set s := boxQ[c, r] with hs
  have mp := Measure.measurePreserving_sub_left (volume : Measure ℂ) (2 * c)
  have emb : MeasurableEmbedding fun z : ℂ => 2 * c - z :=
    (MeasurableEquiv.subLeft (2 * c)).measurableEmbedding
  have pre : (fun z : ℂ => 2 * c - z) ⁻¹' s = s := by
    ext z
    have e1 : (2 * c - z).re = 2 * c.re - z.re := by simp
    have e2 : (2 * c - z).im = 2 * c.im - z.im := by simp
    simp only [hs, Set.mem_preimage, Complex.mem_reProdIm, Set.mem_Ioo, e1, e2]
    constructor <;> rintro ⟨⟨a, b⟩, c', d⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have flip : ∫ z in s, ‖g (2 * c - z)‖ ^ 2 = ∫ z in s, ‖g z‖ ^ 2 := by
    have := mp.setIntegral_preimage_emb emb (fun z => ‖g z‖ ^ 2) s
    rwa [pre] at this
  have i1 : IntegrableOn (fun z => ‖g z‖ ^ 2) s := interp_int_on (by fun_prop) (interp_box_bdd c r)
  have i2 : IntegrableOn (fun z => ‖g (2 * c - z)‖ ^ 2) s :=
    interp_int_on (g := fun z => ‖g (2 * c - z)‖ ^ 2)
      ((hg.comp (continuous_const.sub continuous_id)).norm.pow 2) (interp_box_bdd c r)
  have hfin : volume s ≠ ⊤ := by rw [hs, interp_box_vol c hr]; exact ENNReal.ofReal_ne_top
  have hpt : ∀ z, ‖g c‖ ^ 2 ≤ (‖g (2 * c - z)‖ ^ 2 + ‖g z‖ ^ 2) / 2 := by
    intro z
    have h := interp_sq_add (g (2 * c - z)) (g z)
    rw [haff, norm_mul, Complex.norm_two] at h
    linarith
  have := setIntegral_mono_on (integrableOn_const hfin) ((i2.add i1).div_const 2)
    (interp_box_meas c r) fun z _ => hpt z
  rw [setIntegral_const, integral_div] at this
  simp only [Pi.add_apply] at this
  rw [integral_add i2 i1, flip, measureReal_def, interp_box_vol c hr,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at this
  linarith

/-- The mean value bound in a square inside one mesh square, with a weight. -/
private lemma interp_box_lower {g : ℂ → ℂ} (hg : Continuous g) (c : ℂ) {r w : ℝ} (hr : 0 ≤ r)
    (haff : ∀ z, g (2 * c - z) + g z = 2 * g c) {s : Set ℂ} (hsub : boxQ[c, r] ⊆ s)
    {φ : ℂ → ℝ} (hφ : ∀ z ∈ boxQ[c, r], (w * ‖g z‖) ^ 2 ≤ φ z) :
    ENNReal.ofReal (w ^ 2 * ((2 * r) ^ 2 * ‖g c‖ ^ 2)) ≤ ∫⁻ z in s, ENNReal.ofReal (φ z) := by
  refine le_trans ?_ (lintegral_mono_set hsub)
  have i : IntegrableOn (fun z => (w * ‖g z‖) ^ 2) (boxQ[c, r]) :=
    interp_int_on (by fun_prop) (interp_box_bdd c r)
  have h1 : w ^ 2 * ((2 * r) ^ 2 * ‖g c‖ ^ 2) ≤ ∫ z in boxQ[c, r], (w * ‖g z‖) ^ 2 := by
    simp_rw [mul_pow w]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (interp_box_mean hg c hr haff) (sq_nonneg w)
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact setLIntegral_mono' (interp_box_meas c r) fun z hz => ENNReal.ofReal_le_ofReal (hφ z hz)

/-- The squares of half side `δ / 16` used inside the two triangles of the square `n`. -/
private lemma interp_box_sub {δ : ℝ} (hδ : 0 < δ) (n : Plane) (x y : ℝ) (hx0 : 1 / 16 ≤ x)
    (hx1 : x ≤ 15 / 16) (hy0 : 1 / 16 ≤ y) (hy1 : y ≤ 15 / 16) {z : ℂ}
    (hz : z ∈ boxQ[(⟨δ * (n.1 + x), δ * (n.2 + y)⟩ : ℂ), δ / 16]) :
    (n.1 : ℝ) < z.re / δ ∧ z.re / δ < n.1 + 1 ∧ (n.2 : ℝ) < z.im / δ ∧ z.im / δ < n.2 + 1 ∧
      |(z.re / δ - n.1) - x| < 1 / 16 ∧ |(z.im / δ - n.2) - y| < 1 / 16 := by
  simp only [Complex.mem_reProdIm, Set.mem_Ioo] at hz
  have key : ∀ (a u : ℝ) (k : ℤ), δ * (k + u) - δ / 16 < a → a < δ * (k + u) + δ / 16 →
      |(a / δ - k) - u| < 1 / 16 := by
    intro a u k h1 h2
    have e : a / δ - k - u = (a - δ * (k + u)) / δ := by field_simp; ring
    rw [e, abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, abs_lt]
    constructor <;> linarith
  have a := key z.re x n.1 hz.1.1 hz.1.2
  have b := key z.im y n.2 hz.2.1 hz.2.2
  have a' := abs_lt.1 a
  have b' := abs_lt.1 b
  exact ⟨by linarith, by linarith, by linarith, by linarith, a, b⟩

private lemma interp_box_cell {δ : ℝ} (hδ : 0 < δ) (n : Plane) (x y : ℝ) (hx0 : 1 / 16 ≤ x)
    (hx1 : x ≤ 15 / 16) (hy0 : 1 / 16 ≤ y) (hy1 : y ≤ 15 / 16) :
    boxQ[(⟨δ * (n.1 + x), δ * (n.2 + y)⟩ : ℂ), δ / 16] ⊆ cellQ[δ, 0, n] := by
  intro z hz
  have h := interp_box_sub hδ n x y hx0 hx1 hy0 hy1 hz
  rw [interp_mem_cell hδ, add_zero, add_zero]
  exact ⟨Int.floor_eq_iff.2 ⟨h.1.le, h.2.1⟩, Int.floor_eq_iff.2 ⟨h.2.2.1.le, h.2.2.2.1⟩⟩

private lemma interp_cell_near {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : Plane) {z : ℂ}
    (hz : z ∈ cellQ[δ, 0, n]) :
    planeW z ≤ Real.exp 6 * wgt δ n ∧ wgt δ n ≤ Real.exp 6 * planeW z := by
  simp only [Complex.mem_reProdIm, Set.mem_Ico, sub_zero] at hz
  refine interp_near hδ1 n ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith [hz.1.1, hz.1.2,
    hz.2.1, hz.2.2]

private lemma interp_cell_floor {δ : ℝ} (hδ : 0 < δ) (n : Plane) {z : ℂ}
    (hz : z ∈ cellQ[δ, 0, n]) : ⌊z.re / δ⌋ = n.1 ∧ ⌊z.im / δ⌋ = n.2 := by
  have := (interp_mem_cell hδ 0 n z).1 hz
  rwa [add_zero, add_zero] at this

/-- The sum of the four squared weighted corner values. -/
local notation "cornerSq[" δ ", " X ", " n "]" =>
  (wgt δ n * ‖X n‖) ^ 2 + (wgt δ (n + fwd 0) * ‖X (n + fwd 0)‖) ^ 2 +
    (wgt δ (n + fwd 1) * ‖X (n + fwd 1)‖) ^ 2 +
    (wgt δ (n + fwd 0 + fwd 1) * ‖X (n + fwd 0 + fwd 1)‖) ^ 2

private lemma interp_corner_sum {δ : ℝ} {X : Plane → ℂ} (hX : X.support.Finite) :
    Summable (fun n => cornerSq[δ, X, n]) ∧
      ∑' n, cornerSq[δ, X, n] = 4 * ∑' n, (wgt δ n * ‖X n‖) ^ 2 := by
  have s := interp_sqs δ hX
  have sh : ∀ m : Plane, Summable (fun n => (wgt δ (n + m) * ‖X (n + m)‖) ^ 2) ∧
      ∑' n, (wgt δ (n + m) * ‖X (n + m)‖) ^ 2 = ∑' n, (wgt δ n * ‖X n‖) ^ 2 := fun m =>
    ⟨(Equiv.addRight m).summable_iff.2 s,
      (Equiv.addRight m).tsum_eq (fun n => (wgt δ n * ‖X n‖) ^ 2)⟩
  have s3 : Summable (fun n => (wgt δ (n + fwd 0 + fwd 1) * ‖X (n + fwd 0 + fwd 1)‖) ^ 2) := by
    simpa only [add_assoc] using (sh (fwd 0 + fwd 1)).1
  have e3 : ∑' n, (wgt δ (n + fwd 0 + fwd 1) * ‖X (n + fwd 0 + fwd 1)‖) ^ 2 =
      ∑' n, (wgt δ n * ‖X n‖) ^ 2 := by
    simpa only [add_assoc] using (sh (fwd 0 + fwd 1)).2
  refine ⟨((s.add (sh (fwd 0)).1).add (sh (fwd 1)).1).add s3, ?_⟩
  rw [((s.add (sh (fwd 0)).1).add (sh (fwd 1)).1).tsum_add s3,
    (s.add (sh (fwd 0)).1).tsum_add (sh (fwd 1)).1, s.tsum_add (sh (fwd 0)).1,
    (sh (fwd 0)).2, (sh (fwd 1)).2, e3]
  ring

private lemma interp_fwd_small (j : Fin 2) : |(fwd j).1| ≤ 3 ∧ |(fwd j).2| ≤ 3 := by
  fin_cases j <;> simp [fwd]

private lemma interp_fwd2_small : |(fwd 0 + fwd 1 : Plane).1| ≤ 3 ∧
    |(fwd 0 + fwd 1 : Plane).2| ≤ 3 := by simp [fwd]

/-- The upper bound of the second norm on one mesh square. -/
private lemma interp_cell_upper {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (f : Plane → ℂ) (n : Plane) :
    ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2) ≤
      ENNReal.ofReal (Real.exp 6 ^ 4 * cornerSq[δ, f, n] * δ ^ 2) := by
  refine interp_lint_le (interp_cell_meas _ _ _) (by positivity) (interp_cell_vol hδ 0 n)
    (Filter.Eventually.of_forall fun z hz => ?_)
  obtain ⟨h1, h2⟩ := interp_cell_floor hδ n hz
  set S := ‖f n‖ ^ 2 + ‖f (n + fwd 0)‖ ^ 2 + ‖f (n + fwd 1)‖ ^ 2 +
    ‖f (n + fwd 0 + fwd 1)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have le : ∀ c : ℂ, ‖c‖ ^ 2 ≤ S → ‖c - 0‖ ≤ Real.sqrt S := fun c hc => by
    rw [sub_zero]
    exact Real.le_sqrt_of_sq_le hc
  have q0 := sq_nonneg ‖f n‖
  have q1 := sq_nonneg ‖f (n + fwd 0)‖
  have q2 := sq_nonneg ‖f (n + fwd 1)‖
  have q3 := sq_nonneg ‖f (n + fwd 0 + fwd 1)‖
  have hi : ‖interp δ f z - 0‖ ≤ Real.sqrt S :=
    interp_convex f n h1 h2 0 _ (le _ (by linarith)) (le _ (by linarith)) (le _ (by linarith))
      (le _ (by linarith))
  rw [sub_zero] at hi
  have hi2 : ‖interp δ f z‖ ^ 2 ≤ S :=
    (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (Real.sq_sqrt hS0)
  have hw := (interp_cell_near hδ hδ1 n hz).1
  have hw2 := pow_le_pow_left₀ (interp_planeW_pos z).le hw 2
  have corner : ∀ m : Plane, |m.1| ≤ 3 → |m.2| ≤ 3 → ∀ a : ℝ,
      wgt δ n ^ 2 * a ^ 2 ≤ Real.exp 6 ^ 2 * (wgt δ (n + m) * a) ^ 2 := by
    intro m m1 m2 a
    have h := pow_le_pow_left₀ (interp_wgt_pos δ n).le (interp_shift hδ hδ1 n m m1 m2).1 2
    have := mul_le_mul_of_nonneg_right h (sq_nonneg a)
    linear_combination this
  have c0 := corner 0 (by simp) (by simp) ‖f n‖
  have c1 := corner (fwd 0) (interp_fwd_small 0).1 (interp_fwd_small 0).2 ‖f (n + fwd 0)‖
  have c2 := corner (fwd 1) (interp_fwd_small 1).1 (interp_fwd_small 1).2 ‖f (n + fwd 1)‖
  have c3 := corner (fwd 0 + fwd 1) interp_fwd2_small.1 interp_fwd2_small.2
    ‖f (n + fwd 0 + fwd 1)‖
  rw [add_zero] at c0
  rw [← add_assoc] at c3
  have sumc : wgt δ n ^ 2 * S ≤ Real.exp 6 ^ 2 * cornerSq[δ, f, n] := by
    rw [hS]
    linear_combination c0 + c1 + c2 + c3
  rw [zpow_one, mul_pow]
  have h1 := mul_le_mul hw2 hi2 (sq_nonneg _) (sq_nonneg _)
  rw [mul_pow (Real.exp 6), mul_assoc] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left sumc (sq_nonneg _)).trans (le_of_eq (by ring)))

/-- The lower bound of the second norm on one mesh square. -/
private lemma interp_cell_lower {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (f : Plane → ℂ) (n : Plane) :
    ENNReal.ofReal (δ ^ 2 * (wgt δ n * ‖f n‖) ^ 2 / (768 * Real.exp 6 ^ 2)) ≤
      ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2) := by
  set a := f n
  set b := f (n + fwd 0)
  set d := f (n + fwd 0 + fwd 1)
  set g : ℂ → ℂ := fun z => a + ((z.re / δ - n.1 : ℝ) : ℂ) * (b - a) +
    ((z.im / δ - n.2 : ℝ) : ℂ) * (d - b) with hg
  have gc : Continuous g := by
    simp only [hg]
    fun_prop
  set w := wgt δ n / Real.exp 6 with hw
  have hw0 : 0 ≤ w := div_nonneg (interp_wgt_pos _ _).le (Real.exp_pos _).le
  have aff : ∀ c z : ℂ, g (2 * c - z) + g z = 2 * g c := by
    intro c z
    have e1 : (2 * c - z).re = 2 * c.re - z.re := by simp
    have e2 : (2 * c - z).im = 2 * c.im - z.im := by simp
    simp only [hg, e1, e2]
    push_cast
    ring
  have one : ∀ x y : ℝ, 1 / 16 ≤ x → x ≤ 15 / 16 → 1 / 16 ≤ y → y ≤ 15 / 16 → y + 1 / 8 ≤ x →
      ENNReal.ofReal (w ^ 2 * ((2 * (δ / 16)) ^ 2 *
        ‖a + (x : ℂ) * (b - a) + (y : ℂ) * (d - b)‖ ^ 2)) ≤
      ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2) := by
    intro x y hx0 hx1 hy0 hy1 hxy
    set c : ℂ := ⟨δ * (n.1 + x), δ * (n.2 + y)⟩ with hc
    have gv : g c = a + (x : ℂ) * (b - a) + (y : ℂ) * (d - b) := by
      have e1 : c.re / δ - n.1 = x := by simp only [hc]; field_simp; ring
      have e2 : c.im / δ - n.2 = y := by simp only [hc]; field_simp; ring
      simp only [hg, e1, e2]
    rw [← gv]
    refine interp_box_lower gc c (by positivity) (aff c)
      (interp_box_cell hδ n x y hx0 hx1 hy0 hy1) fun z hz => ?_
    have h := interp_box_sub hδ n x y hx0 hx1 hy0 hy1 hz
    have hcell := interp_box_cell hδ n x y hx0 hx1 hy0 hy1 hz
    obtain ⟨f1, f2⟩ := interp_cell_floor hδ n hcell
    have low : z.im / δ - n.2 ≤ z.re / δ - n.1 := by
      have p := abs_lt.1 h.2.2.2.2.1
      have q := abs_lt.1 h.2.2.2.2.2
      linarith
    have ei : interp δ f z = g z := by
      rw [interp_formula f n f1 f2, ite_eq_left low]
    have hwz : w ≤ planeW z := by
      rw [hw, div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact (interp_cell_near hδ hδ1 n hcell).2
    rw [zpow_one, ei]
    exact pow_le_pow_left₀ (mul_nonneg hw0 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hwz (norm_nonneg _)) 2
  have h1 := one (3 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := one (7 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := one (7 / 8) (5 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  set g1 := a + ((3 / 8 : ℝ) : ℂ) * (b - a) + ((1 / 8 : ℝ) : ℂ) * (d - b) with hg1
  set g2 := a + ((7 / 8 : ℝ) : ℂ) * (b - a) + ((1 / 8 : ℝ) : ℂ) * (d - b) with hg2
  set g3 := a + ((7 / 8 : ℝ) : ℂ) * (b - a) + ((5 / 8 : ℝ) : ℂ) * (d - b) with hg3
  have rec' : a = (7 / 4 : ℂ) * g1 - (1 / 2 : ℂ) * g2 - (1 / 4 : ℂ) * g3 := by
    simp only [hg1, hg2, hg3]
    push_cast
    ring
  have ha : ‖a‖ ^ 2 ≤ 4 * (‖g1‖ ^ 2 + ‖g2‖ ^ 2 + ‖g3‖ ^ 2) := by
    have h : ‖a‖ ≤ 7 / 4 * ‖g1‖ + 1 / 2 * ‖g2‖ + 1 / 4 * ‖g3‖ := by
      conv_lhs => rw [rec']
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
        <;> rw [norm_mul] <;> norm_num
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (7 / 4 * ‖g2‖ - 1 / 2 * ‖g1‖), sq_nonneg (7 / 4 * ‖g3‖ - 1 / 4 * ‖g1‖),
      sq_nonneg (1 / 2 * ‖g3‖ - 1 / 4 * ‖g2‖), sq_nonneg ‖g1‖, sq_nonneg ‖g2‖, sq_nonneg ‖g3‖]
  set I := ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2)
    with hI
  have hsum := add_le_add (add_le_add h1 h2) h3
  have nn : ∀ q : ℂ, 0 ≤ w ^ 2 * ((2 * (δ / 16)) ^ 2 * ‖q‖ ^ 2) := fun q => by positivity
  rw [← ENNReal.ofReal_add (nn _) (nn _), ← ENNReal.ofReal_add (add_nonneg (nn _) (nn _)) (nn _)]
    at hsum
  have h3I : I + I + I = 3 * I := by ring
  rw [h3I] at hsum
  have target : 3 * (δ ^ 2 * (wgt δ n * ‖a‖) ^ 2 / (768 * Real.exp 6 ^ 2)) ≤
      w ^ 2 * ((2 * (δ / 16)) ^ 2 * ‖g1‖ ^ 2) + w ^ 2 * ((2 * (δ / 16)) ^ 2 * ‖g2‖ ^ 2) +
        w ^ 2 * ((2 * (δ / 16)) ^ 2 * ‖g3‖ ^ 2) := by
    have e : 3 * (δ ^ 2 * (wgt δ n * ‖a‖) ^ 2 / (768 * Real.exp 6 ^ 2)) =
        w ^ 2 * δ ^ 2 / 256 * ‖a‖ ^ 2 := by
      rw [hw]
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ w ^ 2 * δ ^ 2 / 256)
    refine this.trans (le_of_eq (by ring))
  have := (ENNReal.ofReal_le_ofReal target).trans hsum
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at this
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 this

/-- The weighted squared gradient of a function on the plane. -/
local notation "wGrad[" F ", " z "]" =>
  planeW z ^ 2 * (‖fderiv ℝ F z 1‖ ^ 2 + ‖fderiv ℝ F z Complex.I‖ ^ 2)

/-- The values of the derivative of the interpolant inside a triangle. -/
private lemma interp_fderiv_val {δ : ℝ} {F : ℂ → ℂ} {z u v : ℂ}
    (h : HasFDerivAt F (δ⁻¹ • (Complex.reCLM.smulRight u + Complex.imCLM.smulRight v)) z) :
    fderiv ℝ F z 1 = δ⁻¹ • u ∧ fderiv ℝ F z Complex.I = δ⁻¹ • v := by
  rw [h.fderiv]
  constructor <;> simp

private lemma interp_norm_inv {δ : ℝ} (hδ : 0 < δ) (u : ℂ) :
    ‖δ⁻¹ • u‖ ^ 2 = ‖u‖ ^ 2 / δ ^ 2 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, mul_pow, inv_pow, inv_mul_eq_div]

/-- The upper bound of the weighted gradient on one mesh square. -/
private lemma interp_grad_upper {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (f : Plane → ℂ) (n : Plane) :
    ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal (wGrad[interp δ f, z]) ≤
      ENNReal.ofReal (Real.exp 6 ^ 2 *
        ((wgt δ n * ‖f (n + fwd 0) - f n‖) ^ 2 +
          (wgt δ n * ‖f (n + fwd 1 + fwd 0) - f (n + fwd 1)‖) ^ 2 +
          (wgt δ n * ‖f (n + fwd 1) - f n‖) ^ 2 +
          (wgt δ n * ‖f (n + fwd 0 + fwd 1) - f (n + fwd 0)‖) ^ 2)) := by
  set h1 := ‖f (n + fwd 0) - f n‖ with hh1
  set h1' := ‖f (n + fwd 1 + fwd 0) - f (n + fwd 1)‖ with hh1'
  set h2 := ‖f (n + fwd 1) - f n‖ with hh2
  set h2' := ‖f (n + fwd 0 + fwd 1) - f (n + fwd 0)‖ with hh2'
  set S := h1 ^ 2 + h1' ^ 2 + h2 ^ 2 + h2' ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have e : Real.exp 6 ^ 2 * ((wgt δ n * h1) ^ 2 + (wgt δ n * h1') ^ 2 + (wgt δ n * h2) ^ 2 +
      (wgt δ n * h2') ^ 2) = (Real.exp 6 * wgt δ n) ^ 2 * (S / δ ^ 2) * δ ^ 2 := by
    rw [hS]
    field_simp
  rw [e]
  refine interp_lint_le (interp_cell_meas _ _ _) (by positivity) (interp_cell_vol hδ 0 n) ?_
  filter_upwards [interp_ae hδ] with z hz hc
  obtain ⟨f1, f2⟩ := interp_cell_floor hδ n hc
  obtain ⟨a, b, c, d, ne⟩ := hz n f1 f2
  have hw := (interp_cell_near hδ hδ1 n hc).1
  have hw2 := pow_le_pow_left₀ (interp_planeW_pos z).le hw 2
  refine mul_le_mul hw2 ?_ (by positivity) (sq_nonneg _)
  have q1 := sq_nonneg h1
  have q2 := sq_nonneg h1'
  have q3 := sq_nonneg h2
  have q4 := sq_nonneg h2'
  have H := interp_hasFDerivAt f n a b c d
  have e10 : n + fwd 1 + fwd 0 = n + fwd 0 + fwd 1 := add_right_comm _ _ _
  rcases lt_or_gt_of_ne ne with h | h
  · obtain ⟨v1, v2⟩ := interp_fderiv_val (H.1 h)
    rw [v1, v2, interp_norm_inv hδ, interp_norm_inv hδ, ← add_div]
    gcongr
    rw [← hh1, ← hh2', hS]
    linarith
  · obtain ⟨v1, v2⟩ := interp_fderiv_val (H.2 h)
    rw [v1, v2, interp_norm_inv hδ, interp_norm_inv hδ, ← add_div, ← e10]
    gcongr
    rw [← hh1', ← hh2, hS]
    linarith

/-- The lower bound of the weighted gradient on one mesh square. -/
private lemma interp_grad_lower {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (f : Plane → ℂ) (n : Plane) :
    ENNReal.ofReal (((wgt δ n * ‖f (n + fwd 0) - f n‖) ^ 2 +
        (wgt δ n * ‖f (n + fwd 1) - f n‖) ^ 2) / (64 * Real.exp 6 ^ 2)) ≤
      2 * ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal (wGrad[interp δ f, z]) := by
  set w := wgt δ n / Real.exp 6 with hw
  have hw0 : 0 ≤ w := div_nonneg (interp_wgt_pos _ _).le (Real.exp_pos _).le
  set I := ∫⁻ z in cellQ[δ, 0, n], ENNReal.ofReal (wGrad[interp δ f, z]) with hI
  have one : ∀ (x y : ℝ), 1 / 16 ≤ x → x ≤ 15 / 16 → 1 / 16 ≤ y → y ≤ 15 / 16 → ∀ u : ℂ,
      (∀ z ∈ boxQ[(⟨δ * (n.1 + x), δ * (n.2 + y)⟩ : ℂ), δ / 16],
        ‖u‖ ^ 2 / δ ^ 2 ≤ ‖fderiv ℝ (interp δ f) z 1‖ ^ 2 +
          ‖fderiv ℝ (interp δ f) z Complex.I‖ ^ 2) →
      ENNReal.ofReal ((w / δ) ^ 2 * ((2 * (δ / 16)) ^ 2 * ‖u‖ ^ 2)) ≤ I := by
    intro x y hx0 hx1 hy0 hy1 u hu
    set c : ℂ := ⟨δ * (n.1 + x), δ * (n.2 + y)⟩ with hc
    refine interp_box_lower (g := fun _ => u) continuous_const c (by positivity)
      (fun _ => by ring) (interp_box_cell hδ n x y hx0 hx1 hy0 hy1) fun z hz => ?_
    have hcell := interp_box_cell hδ n x y hx0 hx1 hy0 hy1 hz
    have hwz : w ≤ planeW z := by
      rw [hw, div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact (interp_cell_near hδ hδ1 n hcell).2
    have e : (w / δ * ‖u‖) ^ 2 = w ^ 2 * (‖u‖ ^ 2 / δ ^ 2) := by ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ hw0 hwz 2) (hu z hz) (by positivity) (sq_nonneg _)
  have low := one (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (f (n + fwd 0) - f n) fun z hz => by
      have h := interp_box_sub hδ n (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hz
      have p := abs_lt.1 h.2.2.2.2.1
      have q := abs_lt.1 h.2.2.2.2.2
      obtain ⟨v1, -⟩ := interp_fderiv_val
        ((interp_hasFDerivAt f n h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 (by linarith))
      rw [v1, interp_norm_inv hδ]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have up := one (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (f (n + fwd 1) - f n) fun z hz => by
      have h := interp_box_sub hδ n (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hz
      have p := abs_lt.1 h.2.2.2.2.1
      have q := abs_lt.1 h.2.2.2.2.2
      obtain ⟨-, v2⟩ := interp_fderiv_val
        ((interp_hasFDerivAt f n h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 (by linarith))
      rw [v2, interp_norm_inv hδ]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hsum := add_le_add low up
  have nn : ∀ q : ℂ, 0 ≤ (w / δ) ^ 2 * ((2 * (δ / 16)) ^ 2 * ‖q‖ ^ 2) := fun q => by positivity
  rw [← ENNReal.ofReal_add (nn _) (nn _), ← two_mul] at hsum
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hsum
  rw [hw]
  field_simp
  ring

/-- The norms of a lattice function and of its interpolant are equivalent, §27.1 [sub:modes-1]. -/
theorem interp_norms : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ f : Plane → ℂ, f.support.Finite →
    ENNReal.ofReal (c * l2Sq δ 1 f) ≤ planeL2 1 (interp δ f) ∧
    planeL2 1 (interp δ f) ≤ ENNReal.ofReal (C * l2Sq δ 1 f) ∧
    ENNReal.ofReal (c * h1Sq δ 1 0 f) ≤ planeH1 1 (interp δ f) ∧
    planeH1 1 (interp δ f) ≤ ENNReal.ofReal (C * h1Sq δ 1 0 f) := by
  set W := Real.exp 6 ^ 2 with hW
  have hW0 : 0 < W := by positivity
  set cm : ℝ := 1 / (768 * W) with hcm
  set CM : ℝ := 4 * W ^ 2 with hCM
  set CD := 2 + 8 * W with hCD
  set CG : ℝ := W * (2 * CD + 2 * W * CD) with hCG
  set K : ℝ := (1 + 16 * W) / cm + 2 * (128 * W) * 2 with hK
  have hcm0 : 0 < cm := by positivity
  have hCM0 : 0 < CM := by positivity
  have hCD0 : 0 < CD := by positivity
  have hCG0 : 0 < CG := by positivity
  have hK0 : 0 < K := by positivity
  refine ⟨min cm K⁻¹, max CM (3 * CM + 2 * CG), lt_min hcm0 (inv_pos.2 hK0),
    lt_max_of_lt_left hCM0, fun δ hδ hδ1 f hf => ?_⟩
  obtain ⟨k, hk⟩ := (interp_node hδ f).2.2.2 hf
  have hIc : Continuous (interp δ f) := hk.continuous
  set Φ := ∑' n, (wgt δ n * ‖f n‖) ^ 2 with hΦ
  have hΦ0 : 0 ≤ Φ := tsum_nonneg fun _ => sq_nonneg _
  have hl2 : l2Sq δ 1 f = δ ^ 2 * Φ := by simp [l2Sq, hΦ]
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := interp_h1_nonneg δ f
  have hlE : δ ^ 2 * Φ ≤ E2 := interp_l2_le_h1 δ f
  set L := planeL2 1 (interp δ f) with hL
  have hLeq : L = ∑' n : Plane, ∫⁻ z in cellQ[δ, 0, n],
      ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2) :=
    interp_lintegral_cells hδ 0 _
  have sf := interp_sqs δ hf
  obtain ⟨scor, ecor⟩ := interp_corner_sum (δ := δ) hf
  have Lup : L ≤ ENNReal.ofReal (CM * (δ ^ 2 * Φ)) := by
    rw [hLeq]
    refine (interp_tsum_le (b := fun n => Real.exp 6 ^ 4 * cornerSq[δ, f, n] * δ ^ 2)
      ((scor.mul_left _).mul_right _) (fun n => by positivity)
      fun n => interp_cell_upper hδ hδ1 f n).trans (le_of_eq ?_)
    rw [tsum_mul_right, tsum_mul_left, ecor, ← hΦ, hCM, hW]
    ring_nf
  have Llow : ENNReal.ofReal (cm * (δ ^ 2 * Φ)) ≤ L := by
    rw [hLeq]
    have e : cm * (δ ^ 2 * Φ) = ∑' n, δ ^ 2 * (wgt δ n * ‖f n‖) ^ 2 / (768 * W) := by
      rw [tsum_div_const, tsum_mul_left, ← hΦ, hcm]
      ring
    rw [e]
    exact interp_le_tsum ((sf.mul_left _).div_const _) (fun n => by positivity)
      fun n => interp_cell_lower hδ hδ1 f n
  set J := ∫⁻ z, ENNReal.ofReal (wGrad[interp δ f, z]) with hJ
  have hdfin : ∀ a : Plane, |a.1| ≤ 3 → |a.2| ≤ 3 →
      (fun n => f (n + a) - f n).support.Finite := fun a h1 h2 =>
    interp_fin hf fun n h => by
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      simp [h0, h a h1 h2]
  have sD : ∀ j : Fin 2, Summable fun n => (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 := fun j =>
    interp_sqs δ (hdfin _ (interp_fwd_small j).1 (interp_fwd_small j).2)
  have hD : ∀ j : Fin 2, ∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤ CD * E2 := fun j =>
    interp_diff_le hδ hδ1 hf j
  have sDs : ∀ a b : Fin 2, Summable (fun n =>
      (wgt δ n * ‖f (n + fwd a + fwd b) - f (n + fwd a)‖) ^ 2) ∧
      ∑' n, (wgt δ n * ‖f (n + fwd a + fwd b) - f (n + fwd a)‖) ^ 2 ≤ W * (CD * E2) := by
    intro a b
    have h := hdfin _ (interp_fwd_small b).1 (interp_fwd_small b).2
    refine ⟨interp_sqs δ (interp_shift_fin h (fwd a)), ?_⟩
    exact (interp_sq_shift hδ hδ1 h (fwd a) (interp_fwd_small a).1
      (interp_fwd_small a).2).trans (mul_le_mul_of_nonneg_left (hD b) hW0.le)
  have Jup : J ≤ ENNReal.ofReal (CG * E2) := by
    rw [hJ, interp_lintegral_cells hδ 0]
    have s := (((sD 0).add (sDs 1 0).1).add (sD 1)).add (sDs 0 1).1
    refine (interp_tsum_le (s.mul_left W) (fun n => by positivity)
      fun n => interp_grad_upper hδ hδ1 f n).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [tsum_mul_left, (((sD 0).add (sDs 1 0).1).add (sD 1)).tsum_add (sDs 0 1).1,
      ((sD 0).add (sDs 1 0).1).tsum_add (sD 1), (sD 0).tsum_add (sDs 1 0).1, hCG,
      mul_assoc W]
    refine mul_le_mul_of_nonneg_left ?_ hW0.le
    linear_combination hD 0 + (sDs 1 0).2 + hD 1 + (sDs 0 1).2
  have Jlow : ENNReal.ofReal ((∑' n, (wgt δ n * ‖f (n + fwd 0) - f n‖) ^ 2) +
      ∑' n, (wgt δ n * ‖f (n + fwd 1) - f n‖) ^ 2) ≤ ENNReal.ofReal (128 * W) * J := by
    have s := ((sD 0).add (sD 1)).div_const (64 * W)
    have h1 : ENNReal.ofReal (∑' n, ((wgt δ n * ‖f (n + fwd 0) - f n‖) ^ 2 +
        (wgt δ n * ‖f (n + fwd 1) - f n‖) ^ 2) / (64 * W)) ≤ 2 * J := by
      rw [hJ, interp_lintegral_cells hδ 0, ← ENNReal.tsum_mul_left]
      exact interp_le_tsum s (fun n => by positivity) fun n => interp_grad_lower hδ hδ1 f n
    have h2 := mul_le_mul_right h1 (ENNReal.ofReal (64 * W))
    rw [← ENNReal.ofReal_mul (by positivity), tsum_div_const, mul_div_cancel₀ _ (by positivity),
      (sD 0).tsum_add (sD 1)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  set G := ∫⁻ z, ENNReal.ofReal (gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * interp δ f z) z)
    with hG
  have hH : planeH1 1 (interp δ f) = L + G := rfl
  have ae : ∀ᵐ z : ℂ,
      gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * interp δ f z) z ≤
        2 * (wGrad[interp δ f, z] + (planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2) ∧
      wGrad[interp δ f, z] ≤
        2 * gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * interp δ f z) z +
          2 * (planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2 := by
    filter_upwards [hk.ae_differentiableAt] with z hz
    have h := interp_grad_mul (s := 1) (Or.inl rfl) hz.hasFDerivAt
    simpa only [zpow_one, mul_pow] using h
  have mJ : Measurable fun z => ENNReal.ofReal (wGrad[interp δ f, z]) := by
    refine ENNReal.measurable_ofReal.comp ((interp_cont_planeW.measurable.pow_const 2).mul ?_)
    exact (((measurable_fderiv_apply_const ℝ _ _).norm.pow_const 2).add
      ((measurable_fderiv_apply_const ℝ _ _).norm.pow_const 2))
  have mL : Measurable fun z => ENNReal.ofReal ((planeW z ^ (1 : ℤ) * ‖interp δ f z‖) ^ 2) := by
    simp only [zpow_one]
    exact ENNReal.measurable_ofReal.comp
      ((interp_cont_planeW.mul hIc.norm).pow 2).measurable
  have mG : Measurable fun z => ENNReal.ofReal
      (gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * interp δ f z) z) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((measurable_fderiv_apply_const ℝ _ _).norm.pow_const 2).add
      ((measurable_fderiv_apply_const ℝ _ _).norm.pow_const 2))
  have nnJ : ∀ z : ℂ, 0 ≤ wGrad[interp δ f, z] := fun z => by positivity
  have nnG : ∀ z : ℂ, 0 ≤ gradSq (fun z => (planeW z ^ (1 : ℤ) : ℝ) * interp δ f z) z := fun z => by
    unfold gradSq
    positivity
  have Gup : G ≤ 2 * (J + L) := by
    rw [hG, hJ, hL, planeL2, ← lintegral_add_left mJ, ← lintegral_const_mul 2 (by exact mJ.add mL)]
    refine lintegral_mono_ae (ae.mono fun z h => ?_)
    rw [← ENNReal.ofReal_add (nnJ z) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h.1
  have Jle : J ≤ 2 * planeH1 1 (interp δ f) := by
    rw [hH, add_comm L, hG, hJ, hL, planeL2, ← lintegral_add_left mG,
      ← lintegral_const_mul 2 (by exact mG.add mL)]
    refine lintegral_mono_ae (ae.mono fun z h => ?_)
    rw [← ENNReal.ofReal_add (nnG z) (sq_nonneg _), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (h.2.trans (le_of_eq (by ring)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl2]
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg (sq_nonneg _) hΦ0))).trans Llow
  · rw [hl2]
    exact Lup.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (sq_nonneg _) hΦ0)))
  · set D := (∑' n, (wgt δ n * ‖f (n + fwd 0) - f n‖) ^ 2) +
      ∑' n, (wgt δ n * ‖f (n + fwd 1) - f n‖) ^ 2 with hDdef
    have hD0 : 0 ≤ D := add_nonneg (tsum_nonneg fun _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _)
    have hE : E2 ≤ (1 + 16 * W) * (δ ^ 2 * Φ) + 2 * D := by
      have hFfin : ∀ j : Fin 2, Summable fun n =>
          ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2 := by
        intro j
        refine summable_of_hasFiniteSupport (interp_fin hf (g := fun n =>
          ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2) fun n h => ?_)
        have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
        have h1 : f (n + fwd j) = 0 := h _ (interp_fwd_small j).1 (interp_fwd_small j).2
        simp [h0, h1]
      have hj : ∀ j : Fin 2,
          ∑' n, ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2 ≤
          2 * (∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2) + 8 * W * (δ ^ 2 * Φ) := by
        intro j
        have sW : Summable fun n => (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 :=
          (Equiv.addRight (fwd j)).summable_iff.2 sf
        have eW : ∑' n, (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 = Φ :=
          (Equiv.addRight (fwd j)).tsum_eq (fun n => (wgt δ n * ‖f n‖) ^ 2)
        have hpt : ∀ n, ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2 ≤
            2 * (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 +
              8 * W * δ ^ 2 * (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) ^ 2 := by
          intro n
          have e : (wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n =
              (wgt δ n : ℂ) * (f (n + fwd j) - f n) +
                ((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * f (n + fwd j) := by
            push_cast
            ring
          have a1 : ‖(wgt δ n : ℂ) * (f (n + fwd j) - f n)‖ =
              wgt δ n * ‖f (n + fwd j) - f n‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interp_wgt_pos _ _).le]
          have a2 : ‖((wgt δ (n + fwd j) - wgt δ n : ℝ) : ℂ) * f (n + fwd j)‖ ≤
              2 * δ * Real.exp 6 * (wgt δ (n + fwd j) * ‖f (n + fwd j)‖) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have := (interp_wdiff hδ1 n (fwd j) (interp_norm_latPt_fwd hδ.le j)).trans
              (mul_le_mul_of_nonneg_left (interp_shift hδ hδ1 n (fwd j) (interp_fwd_small j).1
                (interp_fwd_small j).2).1 (by positivity : 0 ≤ 2 * δ))
            refine (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (le_of_eq (by ring))
          rw [e]
          refine (interp_sq_add _ _).trans ?_
          have a3 := pow_le_pow_left₀ (norm_nonneg _) a2 2
          rw [a1, hW]
          linear_combination 2 * a3
        refine ((hFfin j).tsum_le_tsum hpt (((sD j).mul_left 2).add (sW.mul_left _))).trans
          (le_of_eq ?_)
        rw [((sD j).mul_left 2).tsum_add (sW.mul_left _), tsum_mul_left, tsum_mul_left, eW]
        ring
      have hsplit : E2 = δ ^ 2 * Φ + ∑ j : Fin 2,
          ∑' n, ‖(wgt δ (n + fwd j) : ℂ) * f (n + fwd j) - (wgt δ n : ℂ) * f n‖ ^ 2 := by
        rw [hE2, interp_h1_eq, Summable.tsum_finsetSum fun j _ => hFfin j]
      rw [hsplit, Fin.sum_univ_two, hDdef]
      linear_combination hj 0 + hj 1
    have h1 : ENNReal.ofReal (δ ^ 2 * Φ) ≤ ENNReal.ofReal cm⁻¹ * L := by
      have := mul_le_mul_right Llow (ENNReal.ofReal cm⁻¹)
      rwa [← ENNReal.ofReal_mul (inv_nonneg.2 hcm0.le), inv_mul_cancel_left₀ hcm0.ne'] at this
    have hLH : L ≤ planeH1 1 (interp δ f) := by rw [hH]; exact le_self_add
    have h2 : ENNReal.ofReal E2 ≤ ENNReal.ofReal K * planeH1 1 (interp δ f) := by
      have a : ENNReal.ofReal ((1 + 16 * W) * (δ ^ 2 * Φ)) ≤
          ENNReal.ofReal ((1 + 16 * W) / cm) * planeH1 1 (interp δ f) := by
        have e1 : ENNReal.ofReal ((1 + 16 * W) * (δ ^ 2 * Φ)) =
            ENNReal.ofReal (1 + 16 * W) * ENNReal.ofReal (δ ^ 2 * Φ) :=
          ENNReal.ofReal_mul (by positivity)
        have e2 : ENNReal.ofReal ((1 + 16 * W) / cm) =
            ENNReal.ofReal (1 + 16 * W) * ENNReal.ofReal cm⁻¹ := by
          rw [div_eq_mul_inv]
          exact ENNReal.ofReal_mul (by positivity)
        rw [e1, e2, mul_assoc]
        exact mul_le_mul_right (h1.trans (mul_le_mul_right hLH _)) _
      have b : ENNReal.ofReal (2 * D) ≤
          ENNReal.ofReal (2 * (128 * W) * 2) * planeH1 1 (interp δ f) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine (mul_le_mul_right (Jlow.trans (mul_le_mul_right Jle _)) _).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (128 * W)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ring
      refine (ENNReal.ofReal_le_ofReal hE).trans ?_
      rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hΦ0))
        (by positivity)]
      refine (add_le_add a b).trans (le_of_eq ?_)
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← hK]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hE0)).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hK0.le)]
    refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hK0.le), inv_mul_cancel₀ hK0.ne',
      ENNReal.ofReal_one, one_mul]
  · rw [hH]
    have h1 : L ≤ ENNReal.ofReal (CM * E2) :=
      Lup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlE hCM0.le))
    refine (add_le_add h1 (Gup.trans (mul_le_mul_right (add_le_add Jup h1) 2))).trans ?_
    have c1 : 0 ≤ CM * E2 := mul_nonneg hCM0.le hE0
    have c2 : 0 ≤ CG * E2 := mul_nonneg hCG0.le hE0
    rw [← ENNReal.ofReal_add c2 c1, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add c1 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0)

/-- The bound (27.3) [eq:P12] of all second differences. -/
theorem second_diff_le : ∃ C : ℝ, 0 < C ∧ ∀ δ α t : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ α → α ≤ 2 →
    ∀ f : Plane → ℂ, f.support.Finite → DualLe δ 1 0 (latHelm δ α f) t → ∀ i j : Fin 2,
    δ * Real.sqrt (l2Sq δ 1 fun n => ((1 / δ ^ 2 : ℝ) : ℂ) *
      (f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n)) ≤
      C * (t + δ * Real.sqrt (h1Sq δ 1 0 f)) := by
  obtain ⟨C, hC, h⟩ := interp_second
  refine ⟨C, hC, fun δ α t hδ hδ1 hα hα2 f hf hd i j => ?_⟩
  have h1 := h δ α t hδ hδ1 hα hα2 f hf hd i j
  have hr : 0 ≤ C * (t + δ * Real.sqrt (h1Sq δ 1 0 f)) :=
    mul_nonneg hC.le (add_nonneg hd.1 (mul_nonneg hδ.le (Real.sqrt_nonneg _)))
  set S := ∑' n, (wgt δ n * ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖) ^ 2
    with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => sq_nonneg _
  have e : l2Sq δ 1 (fun n => ((1 / δ ^ 2 : ℝ) : ℂ) *
      (f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n)) = S / δ ^ 2 := by
    have : ∀ n, (wgt δ n ^ (1 : ℤ) * ‖((1 / δ ^ 2 : ℝ) : ℂ) *
        (f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n)‖) ^ 2 =
        (1 / δ ^ 2) ^ 2 * (wgt δ n *
          ‖f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) + f n‖) ^ 2 := by
      intro n
      rw [zpow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    unfold l2Sq
    rw [tsum_congr this, tsum_mul_left, ← hS]
    field_simp
  rw [e, Real.sqrt_div hS0, Real.sqrt_sq hδ.le, mul_div_cancel₀ _ hδ.ne']
  calc Real.sqrt S ≤ Real.sqrt ((C * (t + δ * Real.sqrt (h1Sq δ 1 0 f))) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq hr

/-! ### Test functions -/

/-- An integral over a rectangle as an iterated integral, in both orders. -/
private lemma interp_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    (hg : Continuous g) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ z in Complex.reProdIm (Set.Ico a b) (Set.Ico c d), g z =
        ∫ x in a..b, ∫ y in c..d, g ⟨x, y⟩) ∧
    (∫ z in Complex.reProdIm (Set.Ico a b) (Set.Ico c d), g z =
        ∫ y in c..d, ∫ x in a..b, g ⟨x, y⟩) := by
  set e := Complex.measurableEquivRealProd with he
  set G : ℝ × ℝ → E := fun p => g (e.symm p) with hG
  have hGc : Continuous G := by
    have : G = fun p : ℝ × ℝ => g ⟨p.1, p.2⟩ := by
      funext p
      rfl
    rw [this]
    exact hg.comp Complex.equivRealProdCLM.symm.continuous
  have h1 : ∫ z in Complex.reProdIm (Set.Ico a b) (Set.Ico c d), g z =
      ∫ p in Set.Ico a b ×ˢ Set.Ico c d, G p := by
    have := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      e.measurableEmbedding G (Set.Ico a b ×ˢ Set.Ico c d)
    rw [← this]
    refine setIntegral_congr_fun ?_ fun z _ => ?_
    · exact (measurableSet_Ico.preimage Complex.measurable_re).inter
        (measurableSet_Ico.preimage Complex.measurable_im)
    · simp [hG, he]
  have hint : IntegrableOn G (Set.Ico a b ×ˢ Set.Ico c d) (volume.prod volume) :=
    (hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have h2 : ∫ p in Set.Ico a b ×ˢ Set.Ico c d, G p =
      ∫ x in Set.Ico a b, ∫ y in Set.Ico c d, G (x, y) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod G hint
  have conv : ∀ (k : ℝ → E) (p q : ℝ), p ≤ q → ∫ x in Set.Ico p q, k x = ∫ x in p..q, k x := by
    intro k p q h
    rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le h]
  have i1 : ∫ z in Complex.reProdIm (Set.Ico a b) (Set.Ico c d), g z =
      ∫ x in a..b, ∫ y in c..d, g ⟨x, y⟩ := by
    rw [h1, h2, conv _ a b hab]
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact conv (fun y => G (x, y)) c d hcd
  refine ⟨i1, ?_⟩
  rw [i1]
  simp_rw [intervalIntegral.integral_of_le hcd]
  refine intervalIntegral_integral_swap ?_
  have hh : Integrable (Function.uncurry fun x y => g ⟨x, y⟩)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict, Set.uIoc_of_le hab]
    exact (hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact hh

private lemma interp_mk (x y : ℝ) : (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I :=
  Complex.mk_eq_add_mul_I _ _

private lemma interp_cont_mk_left (y : ℝ) : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) := by
  simp only [interp_mk]
  fun_prop

private lemma interp_cont_mk_right (x : ℝ) : Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := by
  simp only [interp_mk]
  fun_prop

/-- The fundamental theorem of calculus along the two coordinate directions. -/
private lemma interp_ftc {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (a b c : ℝ) :
    (∫ x in a..b, fderiv ℝ v ⟨x, c⟩ 1 = v ⟨b, c⟩ - v ⟨a, c⟩) ∧
    (∫ y in a..b, fderiv ℝ v ⟨c, y⟩ Complex.I = v ⟨c, b⟩ - v ⟨c, a⟩) := by
  have hd : ∀ z, HasFDerivAt v (fderiv ℝ v z) z := fun z =>
    (hv.differentiable (by simp) z).hasFDerivAt
  have hc : ∀ e : ℂ, Continuous fun z => fderiv ℝ v z e := fun e =>
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  constructor
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => v ⟨x, c⟩) (fun x _ => ?_)
      (((hc 1).comp (interp_cont_mk_left c)).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun x : ℝ => (⟨x, c⟩ : ℂ)) 1 x := by
      simp only [interp_mk]
      simpa using ((hasDerivAt_id x).ofReal_comp).add_const ((c : ℂ) * Complex.I)
    exact (hd _).comp_hasDerivAt x h1
  · refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => v ⟨c, y⟩) (fun y _ => ?_)
      (((hc Complex.I).comp (interp_cont_mk_right c)).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun y : ℝ => (⟨c, y⟩ : ℂ)) Complex.I y := by
      simp only [interp_mk]
      simpa using (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (c : ℂ)
    exact (hd _).comp_hasDerivAt y h1

/-- Cauchy-Schwarz for integrals of nonnegative functions. -/
private lemma interp_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℝ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) :
    ∫ x, a x * b x ∂μ ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall ha0)
    (Filter.Eventually.of_forall hb0) (by simpa using ha) (by simpa using hb)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

private lemma interp_sum_cells {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) {h : ℂ → ℝ} (hh : Integrable h)
    (h0 : ∀ z, 0 ≤ h z) (S : Finset Plane) :
    ∑ n ∈ S, ∫ z in cellQ[δ, θ, n], h z ≤ ∫ z, h z :=
  sum_le_hasSum S (fun _ _ => integral_nonneg h0) (interp_integral_cells hδ θ hh)

/-- The half open square of side `3 δ` around the mesh square `n`. -/
local notation "patchQ[" δ ", " n "]" =>
  Complex.reProdIm
    (Set.Ico (δ * Int.cast (Prod.fst (n : Plane)) - δ)
      (δ * Int.cast (Prod.fst (n : Plane)) + 2 * δ))
    (Set.Ico (δ * Int.cast (Prod.snd (n : Plane)) - δ)
      (δ * Int.cast (Prod.snd (n : Plane)) + 2 * δ))

private lemma interp_patch_le {δ : ℝ} (hδ : 0 < δ) {h : ℂ → ℝ} (hh : Integrable h)
    (h0 : ∀ z, 0 ≤ h z) (S : Finset Plane) :
    ∑ n ∈ S, ∫ z in patchQ[δ, n], h z ≤ 9 * ∫ z, h z := by
  classical
  set B : Finset Plane := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1 with hB
  have one : ∀ n : Plane, ∫ z in patchQ[δ, n], h z ≤ ∑ m ∈ B, ∫ z in cellQ[δ, 0, n + m], h z := by
    intro n
    have sub : patchQ[δ, n] ⊆ ⋃ m ∈ B, cellQ[δ, 0, n + m] := by
      intro z hz
      simp only [Complex.mem_reProdIm, Set.mem_Ico] at hz
      have key : ∀ (x : ℝ) (k : ℤ), δ * k - δ ≤ x → x < δ * k + 2 * δ →
          -1 ≤ ⌊x / δ⌋ - k ∧ ⌊x / δ⌋ - k ≤ 1 := by
        intro x k a b
        have h1 : ((k - 1 : ℤ) : ℝ) ≤ x / δ := by
          rw [le_div_iff₀ hδ]
          push_cast
          linarith
        have h2 : x / δ < ((k + 2 : ℤ) : ℝ) := by
          rw [div_lt_iff₀ hδ]
          push_cast
          linarith
        have h3 := Int.le_floor.2 h1
        have h4 := Int.floor_lt.2 h2
        omega
      have a := key z.re n.1 hz.1.1 hz.1.2
      have b := key z.im n.2 hz.2.1 hz.2.2
      refine Set.mem_biUnion (x := (⌊z.re / δ⌋ - n.1, ⌊z.im / δ⌋ - n.2)) ?_ ?_
      · simp only [hB, Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
        exact ⟨a, b⟩
      · rw [interp_mem_cell hδ, add_zero, add_zero]
        constructor <;> simp
    have hunion : ∫ z in ⋃ m ∈ B, cellQ[δ, 0, n + m], h z =
        ∑ m ∈ B, ∫ z in cellQ[δ, 0, n + m], h z := by
      refine integral_biUnion_finset B (fun m _ => interp_cell_meas _ _ _) ?_
        fun m _ => hh.integrableOn
      intro a _ b _ hab
      exact interp_cell_disj hδ 0 (fun e => hab (add_left_cancel e))
    rw [← hunion]
    exact setIntegral_mono_set hh.integrableOn (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall fun x hx => sub hx)
  have hm : ∀ m : Plane, ∑ n ∈ S, ∫ z in cellQ[δ, 0, n + m], h z ≤ ∫ z, h z := by
    intro m
    have := interp_sum_cells hδ 0 hh h0 (S.map (Equiv.addRight m).toEmbedding)
    rwa [Finset.sum_map] at this
  refine (Finset.sum_le_sum fun n _ => one n).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun m _ => hm m).trans (le_of_eq ?_)
  have : B.card = 9 := by simp [hB]
  rw [Finset.sum_const, this]
  simp

/-- The mean values of a smooth test function on the centered squares and on the mesh segments,
and their differences. -/
private lemma interp_test {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    ∃ (a b₁ b₂ : Plane → ℂ) (m : Plane → ℝ), a.support.Finite ∧ (∀ n, 0 ≤ m n) ∧
      (∀ n, ∫ z in cellQ[δ, δ / 2, n], v z = (δ : ℂ) ^ 2 * a n) ∧
      (∀ n, ∫ z in cellQ[δ, 0, n], fderiv ℝ v z 1 = (δ : ℂ) * (b₁ (n + fwd 0) - b₁ n)) ∧
      (∀ n, ∫ z in cellQ[δ, 0, n], fderiv ℝ v z Complex.I =
        (δ : ℂ) * (b₂ (n + fwd 1) - b₂ n)) ∧
      (∀ n, ‖b₁ n - a n‖ ≤ m n) ∧ (∀ n, ‖b₂ n - a n‖ ≤ m n) ∧
      (∀ n j, ‖a (n + fwd j) - a n‖ ≤ m n) ∧
      (∀ n, ∫ z in cellQ[δ, 0, n], (‖fderiv ℝ v z 1‖ + ‖fderiv ℝ v z Complex.I‖) ≤ δ * m n) ∧
      (∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ 162 * Real.exp 6 ^ 2 *
        ∫ z, (planeW z)⁻¹ ^ 2 * (‖fderiv ℝ v z 1‖ ^ 2 + ‖fderiv ℝ v z Complex.I‖ ^ 2)) ∧
      (∀ S : Finset Plane, ∑ n ∈ S, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤ Real.exp 6 ^ 2 *
        ∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) := by
  set vx : ℂ → ℂ := fun z => fderiv ℝ v z 1 with hvx
  set vy : ℂ → ℂ := fun z => fderiv ℝ v z Complex.I with hvy
  have cv : Continuous v := hv.continuous
  have cvx : Continuous vx := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have cvy : Continuous vy := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have sx : HasCompactSupport vx := hc.fderiv_apply ℝ 1
  have sy : HasCompactSupport vy := hc.fderiv_apply ℝ Complex.I
  set a : Plane → ℂ := fun n => ((δ : ℂ) ^ 2)⁻¹ * ∫ z in cellQ[δ, δ / 2, n], v z with ha
  set b₁ : Plane → ℂ := fun n => (δ : ℂ)⁻¹ * ∫ y in (δ * n.2)..(δ * n.2 + δ), v ⟨δ * n.1, y⟩
    with hb1
  set b₂ : Plane → ℂ := fun n => (δ : ℂ)⁻¹ * ∫ x in (δ * n.1)..(δ * n.1 + δ), v ⟨x, δ * n.2⟩
    with hb2
  set M : Plane → ℝ := fun n => ∫ z in patchQ[δ, n], (‖vx z‖ + ‖vy z‖) with hM
  set m : Plane → ℝ := fun n => δ⁻¹ * M n with hm
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have pbdd : ∀ n : Plane, Bornology.IsBounded (patchQ[δ, n]) := fun n =>
    (Metric.isBounded_Ico _ _).reProdIm (Metric.isBounded_Ico _ _)
  have M0 : ∀ n, 0 ≤ M n := fun n => integral_nonneg fun z => by positivity
  have m0 : ∀ n, 0 ≤ m n := fun n => mul_nonneg (inv_nonneg.2 hδ.le) (M0 n)
  -- the difference of two values in a patch
  have diff : ∀ n : Plane, ∃ A B : ℝ → ℝ, Continuous A ∧ Continuous B ∧ (∀ y, 0 ≤ A y) ∧
      (∀ x, 0 ≤ B x) ∧
      (∫ y in (δ * n.2 - δ)..(δ * n.2 + 2 * δ), A y) +
        (∫ x in (δ * n.1 - δ)..(δ * n.1 + 2 * δ), B x) = M n ∧
      (∀ x x' y y' : ℝ, x ∈ Set.Icc (δ * n.1 - δ) (δ * n.1 + 2 * δ) →
        x' ∈ Set.Icc (δ * n.1 - δ) (δ * n.1 + 2 * δ) →
        y ∈ Set.Icc (δ * n.2 - δ) (δ * n.2 + 2 * δ) →
        y' ∈ Set.Icc (δ * n.2 - δ) (δ * n.2 + 2 * δ) →
        ‖v ⟨x, y⟩ - v ⟨x', y'⟩‖ ≤ A y + B x' ∧ ‖v ⟨x, y⟩ - v ⟨x', y'⟩‖ ≤ A y' + B x) := by
    intro n
    set x0 := δ * (n.1 : ℝ) - δ with hx0
    set x1 := δ * (n.1 : ℝ) + 2 * δ with hx1
    set y0 := δ * (n.2 : ℝ) - δ with hy0
    set y1 := δ * (n.2 : ℝ) + 2 * δ with hy1
    have hx : x0 ≤ x1 := by linarith
    have hy : y0 ≤ y1 := by linarith
    have c2 : Continuous (Function.uncurry fun y x => ‖vx ⟨x, y⟩‖) := by
      have : Continuous fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ) := by
        simp only [interp_mk]
        fun_prop
      exact (cvx.comp this).norm
    have c3 : Continuous (Function.uncurry fun x y => ‖vy ⟨x, y⟩‖) := by
      have : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
        simp only [interp_mk]
        fun_prop
      exact (cvy.comp this).norm
    refine ⟨fun y => ∫ x in x0..x1, ‖vx ⟨x, y⟩‖, fun x => ∫ y in y0..y1, ‖vy ⟨x, y⟩‖,
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c2 _ _,
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' c3 _ _,
      fun y => intervalIntegral.integral_nonneg hx fun _ _ => norm_nonneg _,
      fun x => intervalIntegral.integral_nonneg hy fun _ _ => norm_nonneg _, ?_, ?_⟩
    · rw [← (interp_rect (g := fun z => ‖vx z‖) cvx.norm hx hy).2,
        ← (interp_rect (g := fun z => ‖vy z‖) cvy.norm hx hy).1, ← integral_add]
      · exact interp_int_on cvx.norm (pbdd n)
      · exact interp_int_on cvy.norm (pbdd n)
    · intro x x' y y' hxm hxm' hym hym'
      have hA : ∀ (s s' w : ℝ), s ∈ Set.Icc x0 x1 → s' ∈ Set.Icc x0 x1 →
          ‖v ⟨s, w⟩ - v ⟨s', w⟩‖ ≤ ∫ r in x0..x1, ‖vx ⟨r, w⟩‖ := by
        intro s s' w h h'
        rw [← (interp_ftc hv s' s w).1]
        refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
        rw [intervalIntegral.integral_of_le hx]
        refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun r hr =>
            Set.Ioc_subset_Ioc (le_min h'.1 h.1) (max_le h'.2 h.2) hr)
        exact ((cvx.comp (interp_cont_mk_left w)).norm.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hB : ∀ (s s' w : ℝ), s ∈ Set.Icc y0 y1 → s' ∈ Set.Icc y0 y1 →
          ‖v ⟨w, s⟩ - v ⟨w, s'⟩‖ ≤ ∫ r in y0..y1, ‖vy ⟨w, r⟩‖ := by
        intro s s' w h h'
        rw [← (interp_ftc hv s' s w).2]
        refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
        rw [intervalIntegral.integral_of_le hy]
        refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun r hr =>
            Set.Ioc_subset_Ioc (le_min h'.1 h.1) (max_le h'.2 h.2) hr)
        exact ((cvy.comp (interp_cont_mk_right w)).norm.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      constructor
      · have h := norm_sub_le_norm_sub_add_norm_sub (v ⟨x, y⟩) (v ⟨x', y⟩) (v ⟨x', y'⟩)
        exact h.trans (add_le_add (hA x x' y hxm hxm') (hB y y' x' hym hym'))
      · have h := norm_sub_le_norm_sub_add_norm_sub (v ⟨x, y⟩) (v ⟨x, y'⟩) (v ⟨x', y'⟩)
        rw [add_comm (∫ r in x0..x1, ‖vx ⟨r, y'⟩‖)]
        exact h.trans (add_le_add (hB y y' x hym hym') (hA x x' y' hxm hxm'))
  have vol_c : ∀ n : Plane, ∀ k : ℂ, ∫ _ in cellQ[δ, δ / 2, n], k = (δ : ℂ) ^ 2 * k := by
    intro n k
    rw [setIntegral_const, measureReal_def, interp_cell_vol hδ,
      ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
    push_cast
    ring
  -- the bounds of the differences
  have bounds : ∀ n, ‖b₁ n - a n‖ ≤ m n ∧ ‖b₂ n - a n‖ ≤ m n ∧
      (∀ j, ‖a (n + fwd j) - a n‖ ≤ m n) := by
    intro n
    obtain ⟨A, B, cA, cB, A0, B0, hAB, hd⟩ := diff n
    set x0 := δ * (n.1 : ℝ) - δ with hx0
    set x1 := δ * (n.1 : ℝ) + 2 * δ with hx1
    set y0 := δ * (n.2 : ℝ) - δ with hy0
    set y1 := δ * (n.2 : ℝ) + 2 * δ with hy1
    set IA := ∫ y in y0..y1, A y with hIA
    set IB := ∫ x in x0..x1, B x with hIB
    have IA0 : 0 ≤ IA := intervalIntegral.integral_nonneg (by linarith) fun y _ => A0 y
    have IB0 : 0 ≤ IB := intervalIntegral.integral_nonneg (by linarith) fun x _ => B0 x
    have mono : ∀ (k : ℝ → ℝ), Continuous k → (∀ t, 0 ≤ k t) → ∀ p q r s : ℝ, r ≤ p → p ≤ q →
        q ≤ s → ∫ t in p..q, k t ≤ ∫ t in r..s, k t := fun k ck k0 p q r s h1 h2 h3 =>
      intervalIntegral.integral_mono_interval h1 h2 h3 (Filter.Eventually.of_forall k0)
        (ck.intervalIntegrable _ _)
    set c0 := δ * (n.1 : ℝ) - δ / 2 with hc0
    set d0 := δ * (n.2 : ℝ) - δ / 2 with hd0
    have hcell : ∀ (k : ℂ → ℝ), Continuous k →
        ∫ z in cellQ[δ, δ / 2, n], k z = ∫ x in c0..(c0 + δ), ∫ y in d0..(d0 + δ), k ⟨x, y⟩ :=
      fun k ck => (interp_rect ck (by linarith) (by linarith)).1
    have hcell' : ∀ (k : ℂ → ℝ), Continuous k →
        ∫ z in cellQ[δ, δ / 2, n], k z = ∫ y in d0..(d0 + δ), ∫ x in c0..(c0 + δ), k ⟨x, y⟩ :=
      fun k ck => (interp_rect ck (by linarith) (by linarith)).2
    have intB : ∫ z in cellQ[δ, δ / 2, n], B z.re ≤ δ * IB := by
      rw [hcell (fun z => B z.re) (cB.comp Complex.continuous_re)]
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mono B cB B0 _ _ _ _ (by linarith) (by linarith)
        (by linarith)) hδ.le
    have intA : ∫ z in cellQ[δ, δ / 2, n], A z.im ≤ δ * IA := by
      rw [hcell' (fun z => A z.im) (cA.comp Complex.continuous_im)]
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mono A cA A0 _ _ _ _ (by linarith) (by linarith)
        (by linarith)) hδ.le
    have memc : ∀ w ∈ cellQ[δ, δ / 2, n], w.re ∈ Set.Icc x0 x1 ∧ w.im ∈ Set.Icc y0 y1 := by
      intro w hw
      simp only [Complex.mem_reProdIm, Set.mem_Ico] at hw
      exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have ib : Bornology.IsBounded (cellQ[δ, δ / 2, n]) := interp_cell_bdd _ _ _
    have avg : ∀ z : ℂ, ∀ (k : ℂ → ℝ), Continuous k →
        (∀ w ∈ cellQ[δ, δ / 2, n], ‖v z - v w‖ ≤ k w) →
        ‖v z - a n‖ ≤ (δ ^ 2)⁻¹ * ∫ w in cellQ[δ, δ / 2, n], k w := by
      intro z k ck hk
      have e : v z - a n = ((δ : ℂ) ^ 2)⁻¹ * ∫ w in cellQ[δ, δ / 2, n], (v z - v w) := by
        have hfin : volume (cellQ[δ, δ / 2, n]) ≠ ⊤ := by
          rw [interp_cell_vol hδ]
          exact ENNReal.ofReal_ne_top
        rw [integral_sub (integrableOn_const hfin) (interp_int_on cv ib), vol_c, mul_sub,
          inv_mul_cancel_left₀ (pow_ne_zero 2 hδc)]
      rw [e, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
      exact norm_integral_le_of_norm_le (interp_int_on ck ib)
        ((ae_restrict_iff' (interp_cell_meas _ _ _)).2 (Filter.Eventually.of_forall hk))
    have P1 : ∀ x y : ℝ, x ∈ Set.Icc x0 x1 → y ∈ Set.Icc y0 y1 →
        ‖v ⟨x, y⟩ - a n‖ ≤ A y + δ⁻¹ * IB := by
      intro x y hx hy
      have h := avg ⟨x, y⟩ (fun w => A y + B w.re) (continuous_const.add
        (cB.comp Complex.continuous_re)) fun w hw =>
        (hd x w.re y w.im hx (memc w hw).1 hy (memc w hw).2).1
      have hfin : volume (cellQ[δ, δ / 2, n]) ≠ ⊤ := by
        rw [interp_cell_vol hδ]
        exact ENNReal.ofReal_ne_top
      rw [integral_add (integrableOn_const hfin)
        (interp_int_on (g := fun w => B w.re) (cB.comp Complex.continuous_re) ib),
        setIntegral_const, measureReal_def, interp_cell_vol hδ,
        ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h
      refine h.trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add_right intB _)
        (inv_nonneg.2 (sq_nonneg _))).trans (le_of_eq ?_)
      field_simp
    have P2 : ∀ x y : ℝ, x ∈ Set.Icc x0 x1 → y ∈ Set.Icc y0 y1 →
        ‖v ⟨x, y⟩ - a n‖ ≤ B x + δ⁻¹ * IA := by
      intro x y hx hy
      have h := avg ⟨x, y⟩ (fun w => A w.im + B x) ((cA.comp Complex.continuous_im).add
        continuous_const) fun w hw =>
        (hd x w.re y w.im hx (memc w hw).1 hy (memc w hw).2).2
      have hfin : volume (cellQ[δ, δ / 2, n]) ≠ ⊤ := by
        rw [interp_cell_vol hδ]
        exact ENNReal.ofReal_ne_top
      rw [integral_add
        (interp_int_on (g := fun w => A w.im) (cA.comp Complex.continuous_im) ib)
        (integrableOn_const hfin), setIntegral_const, measureReal_def, interp_cell_vol hδ,
        ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h
      refine h.trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add_left intA _)
        (inv_nonneg.2 (sq_nonneg _))).trans (le_of_eq ?_)
      field_simp
      ring
    have mn : m n = δ⁻¹ * IA + δ⁻¹ * IB := by
      simp only [hm]
      rw [← hAB]
      ring
    have seg : ∀ (k : ℝ → ℂ), Continuous k → ∀ (K : ℝ → ℝ), Continuous K → (∀ t, 0 ≤ K t) →
        ∀ p r s c : ℝ, r ≤ p → p + δ ≤ s → 0 ≤ c → (∀ t ∈ Set.Icc p (p + δ),
          ‖k t - a n‖ ≤ K t + δ⁻¹ * c) →
        ‖(δ : ℂ)⁻¹ * (∫ t in p..(p + δ), k t) - a n‖ ≤
          δ⁻¹ * (∫ t in r..s, K t) + δ⁻¹ * c := by
      intro k ck K cK K0 p r s c h1 h2 hc0 hk
      have e : (δ : ℂ)⁻¹ * (∫ t in p..(p + δ), k t) - a n =
          (δ : ℂ)⁻¹ * ∫ t in p..(p + δ), (k t - a n) := by
        rw [intervalIntegral.integral_sub (ck.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, mul_sub,
          inv_mul_cancel_left₀ hδc]
      have h3 : ‖∫ t in p..(p + δ), (k t - a n)‖ ≤ ∫ t in p..(p + δ), (K t + δ⁻¹ * c) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Filter.Eventually.of_forall fun t ht => hk t (Set.Ioc_subset_Icc_self ht))
          ((cK.add continuous_const).intervalIntegrable _ _)
      rw [intervalIntegral.integral_add (cK.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
        mul_inv_cancel_left₀ hδ.ne'] at h3
      have h4 := mono K cK K0 p (p + δ) r s h1 (by linarith) h2
      rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h4 _)) (inv_nonneg.2 hδ.le)
    refine ⟨?_, ?_, fun j => ?_⟩
    · rw [mn]
      refine seg (fun y => v ⟨δ * n.1, y⟩) (cv.comp (interp_cont_mk_right _)) A cA A0
        (δ * n.2) y0 y1 IB (by linarith) (by linarith) IB0 fun y hy => ?_
      exact P1 _ _ ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [mn, add_comm]
      refine seg (fun x => v ⟨x, δ * n.2⟩) (cv.comp (interp_cont_mk_left _)) B cB B0
        (δ * n.1) x0 x1 IA (by linarith) (by linarith) IA0 fun x hx => ?_
      exact P2 _ _ ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩
    · have hfin : ∀ k : Plane, volume (cellQ[δ, δ / 2, k]) ≠ ⊤ := fun k => by
        rw [interp_cell_vol hδ]
        exact ENNReal.ofReal_ne_top
      have e : a (n + fwd j) - a n =
          ((δ : ℂ) ^ 2)⁻¹ * ∫ z in cellQ[δ, δ / 2, n + fwd j], (v z - a n) := by
        rw [integral_sub (interp_int_on cv (interp_cell_bdd _ _ _))
          (integrableOn_const (hfin _)), vol_c, mul_sub,
          inv_mul_cancel_left₀ (pow_ne_zero 2 hδc)]
      have hj : (0 ≤ (fwd j).1 ∧ (fwd j).1 ≤ 1) ∧ 0 ≤ (fwd j).2 ∧ (fwd j).2 ≤ 1 := by
        fin_cases j <;> simp [fwd]
      set c1 := δ * (((n + fwd j).1 : ℤ) : ℝ) - δ / 2 with hc1
      set d1 := δ * (((n + fwd j).2 : ℤ) : ℝ) - δ / 2 with hd1
      have r1 : c0 ≤ c1 ∧ c1 ≤ c0 + δ := by
        have h1 : (0 : ℝ) ≤ ((fwd j).1 : ℝ) := by exact_mod_cast hj.1.1
        have h2 : ((fwd j).1 : ℝ) ≤ 1 := by exact_mod_cast hj.1.2
        have e1 : c1 = c0 + δ * ((fwd j).1 : ℝ) := by
          simp only [hc1, hc0, Prod.fst_add, Int.cast_add]
          ring
        constructor <;> nlinarith
      have r2 : d0 ≤ d1 ∧ d1 ≤ d0 + δ := by
        have h1 : (0 : ℝ) ≤ ((fwd j).2 : ℝ) := by exact_mod_cast hj.2.1
        have h2 : ((fwd j).2 : ℝ) ≤ 1 := by exact_mod_cast hj.2.2
        have e1 : d1 = d0 + δ * ((fwd j).2 : ℝ) := by
          simp only [hd1, hd0, Prod.snd_add, Int.cast_add]
          ring
        constructor <;> nlinarith
      have mem1 : ∀ z ∈ cellQ[δ, δ / 2, n + fwd j],
          z.re ∈ Set.Icc x0 x1 ∧ z.im ∈ Set.Icc y0 y1 := by
        intro z hz
        simp only [Complex.mem_reProdIm, Set.mem_Ico, ← hc1, ← hd1] at hz
        exact ⟨⟨by linarith [hz.1.1, r1.1], by linarith [hz.1.2, r1.2]⟩,
          by linarith [hz.2.1, r2.1], by linarith [hz.2.2, r2.2]⟩
      have h : ‖∫ z in cellQ[δ, δ / 2, n + fwd j], (v z - a n)‖ ≤
          ∫ z in cellQ[δ, δ / 2, n + fwd j], (A z.im + δ⁻¹ * IB) := by
        refine norm_integral_le_of_norm_le (interp_int_on (g := fun z => A z.im + δ⁻¹ * IB)
          ((cA.comp Complex.continuous_im).add continuous_const) (interp_cell_bdd _ _ _))
          ((ae_restrict_iff' (interp_cell_meas _ _ _)).2
            (Filter.Eventually.of_forall fun z hz => ?_))
        exact P1 z.re z.im (mem1 z hz).1 (mem1 z hz).2
      have h2 : ∫ z in cellQ[δ, δ / 2, n + fwd j], A z.im ≤ δ * IA := by
        rw [(interp_rect (g := fun z => A z.im) (a := c1) (b := c1 + δ) (c := d1) (d := d1 + δ)
          (cA.comp Complex.continuous_im) (by linarith) (by linarith)).2]
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mono A cA A0 _ _ _ _ (by linarith [r2.1])
          (by linarith) (by linarith [r2.2])) hδ.le
      rw [integral_add (interp_int_on (g := fun z => A z.im) (cA.comp Complex.continuous_im)
        (interp_cell_bdd _ _ _)) (integrableOn_const (hfin _)), setIntegral_const,
        measureReal_def, interp_cell_vol hδ, ENNReal.toReal_ofReal (sq_nonneg _),
        smul_eq_mul] at h
      rw [e, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le, mn]
      refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add_left h2 _))
        (inv_nonneg.2 (sq_nonneg _))).trans (le_of_eq ?_)
      field_simp
  have afin : a.support.Finite := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    set N : ℤ := ⌈(R + 2) / δ⌉ with hN
    refine ((Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet).subset fun n hn => ?_
    by_contra h
    refine hn ?_
    have : ∀ z ∈ cellQ[δ, δ / 2, n], v z = 0 := by
      intro z hz
      by_contra hz0
      have hzR : ‖z‖ ≤ R := by simpa using hR (subset_tsupport v hz0)
      simp only [Complex.mem_reProdIm, Set.mem_Ico] at hz
      have key : ∀ (x : ℝ) (k : ℤ), |x| ≤ R → δ * k - δ / 2 ≤ x → x < δ * k - δ / 2 + δ →
          -N ≤ k ∧ k ≤ N := by
        intro x k hx h1 h2
        have h3 := abs_le.1 hx
        have hk : |(k : ℝ)| ≤ (R + 2) / δ := by
          rw [le_div_iff₀ hδ, ← abs_of_pos hδ, ← abs_mul, abs_le]
          constructor <;> nlinarith
        have h4 : |(k : ℝ)| ≤ (N : ℝ) := hk.trans (Int.le_ceil _)
        have h5 : |k| ≤ N := by exact_mod_cast h4
        exact abs_le.1 h5
      have k1 := key z.re n.1 ((Complex.abs_re_le_norm z).trans hzR) hz.1.1 hz.1.2
      have k2 := key z.im n.2 ((Complex.abs_im_le_norm z).trans hzR) hz.2.1 hz.2.2
      refine h ?_
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
      exact ⟨k1, k2⟩
    simp only [ha]
    rw [setIntegral_eq_zero_of_forall_eq_zero this, mul_zero]
  have hA : ∀ n, ∫ z in cellQ[δ, δ / 2, n], v z = (δ : ℂ) ^ 2 * a n := by
    intro n
    simp only [ha]
    rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hδc)]
  have bx : ∀ n : Plane, ∫ z in cellQ[δ, 0, n], vx z = (δ : ℂ) * (b₁ (n + fwd 0) - b₁ n) := by
    intro n
    have h1 := (interp_rect cvx (a := δ * n.1 - 0) (b := δ * n.1 - 0 + δ) (c := δ * n.2 - 0)
      (d := δ * n.2 - 0 + δ) (by linarith) (by linarith)).2
    rw [h1]
    simp only [sub_zero, hvx]
    simp only [(interp_ftc hv _ _ _).1]
    have i : ∀ x : ℝ, IntervalIntegrable (fun y => v ⟨x, y⟩) volume (δ * n.2) (δ * n.2 + δ) :=
      fun x => (cv.comp (interp_cont_mk_right x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (i _) (i _), mul_sub]
    have e1 : δ * (((n + fwd 0).1 : ℤ) : ℝ) = δ * n.1 + δ := by
      simp only [fwd, Matrix.cons_val_zero, Prod.fst_add, Int.cast_add, Int.cast_one]
      ring
    have e2 : ((n + fwd 0).2 : ℤ) = n.2 := by simp [fwd]
    simp only [hb1, e1, e2]
    rw [mul_inv_cancel_left₀ hδc, mul_inv_cancel_left₀ hδc]
  have by' : ∀ n : Plane, ∫ z in cellQ[δ, 0, n], vy z = (δ : ℂ) * (b₂ (n + fwd 1) - b₂ n) := by
    intro n
    have h1 := (interp_rect cvy (a := δ * n.1 - 0) (b := δ * n.1 - 0 + δ) (c := δ * n.2 - 0)
      (d := δ * n.2 - 0 + δ) (by linarith) (by linarith)).1
    rw [h1]
    simp only [sub_zero, hvy]
    simp only [(interp_ftc hv _ _ _).2]
    have i : ∀ y : ℝ, IntervalIntegrable (fun x => v ⟨x, y⟩) volume (δ * n.1) (δ * n.1 + δ) :=
      fun y => (cv.comp (interp_cont_mk_left y)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (i _) (i _), mul_sub]
    have e1 : δ * (((n + fwd 1).2 : ℤ) : ℝ) = δ * n.2 + δ := by
      simp only [fwd, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.snd_add, Int.cast_add,
        Int.cast_one]
      ring
    have e2 : ((n + fwd 1).1 : ℤ) = n.1 := by simp [fwd]
    simp only [hb2, e1, e2]
    rw [mul_inv_cancel_left₀ hδc, mul_inv_cancel_left₀ hδc]
  have cellle : ∀ n, ∫ z in cellQ[δ, 0, n], (‖vx z‖ + ‖vy z‖) ≤ δ * m n := by
    intro n
    simp only [hm]
    rw [mul_inv_cancel_left₀ hδ.ne']
    have sub : cellQ[δ, 0, n] ⊆ patchQ[δ, n] := by
      intro z hz
      simp only [Complex.mem_reProdIm, Set.mem_Ico, sub_zero] at hz ⊢
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1],
        by linarith [hz.2.2]⟩
    exact setIntegral_mono_set (interp_int_on (g := fun z => ‖vx z‖ + ‖vy z‖)
      (cvx.norm.add cvy.norm) (pbdd n))
      (Filter.Eventually.of_forall fun z => by positivity)
      (Filter.Eventually.of_forall fun x hx => sub hx)
  -- the weighted sums
  have cwi : Continuous fun z => (planeW z)⁻¹ :=
    interp_cont_planeW.inv₀ fun z => (interp_planeW_pos z).ne'
  set h1 : ℂ → ℝ := fun z => (planeW z)⁻¹ ^ 2 * (‖vx z‖ ^ 2 + ‖vy z‖ ^ 2) with hh1
  have h1i : Integrable h1 := by
    refine Continuous.integrable_of_hasCompactSupport
      ((cwi.pow 2).mul ((cvx.norm.pow 2).add (cvy.norm.pow 2))) ?_
    refine HasCompactSupport.intro (K := tsupport vx ∪ tsupport vy)
      (sx.isCompact.union sy.isCompact) fun z hz => ?_
    rw [Set.mem_union, not_or] at hz
    simp [hh1, image_eq_zero_of_notMem_tsupport hz.1, image_eq_zero_of_notMem_tsupport hz.2]
  set h0 : ℂ → ℝ := fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2 with hh0
  have h0i : Integrable h0 := by
    refine Continuous.integrable_of_hasCompactSupport ((cwi.mul cv.norm).pow 2) ?_
    refine HasCompactSupport.intro hc.isCompact fun z hz => ?_
    simp [hh0, image_eq_zero_of_notMem_tsupport hz]
  have sqint : ∀ (s : Set ℂ) (V : ℝ), 0 ≤ V → volume s = ENNReal.ofReal V →
      Bornology.IsBounded s → ∀ k : ℂ → ℝ, Continuous k → (∀ z, 0 ≤ k z) →
      (∫ z in s, k z) ^ 2 ≤ V * ∫ z in s, k z ^ 2 := by
    intro s V hV hs hb k ck k0
    have hfin : IsFiniteMeasure (volume.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ, hs]; exact ENNReal.ofReal_lt_top⟩
    have i2 : IntegrableOn (fun z => k z ^ 2) s := interp_int_on (ck.pow 2) hb
    have mk : MemLp k 2 (volume.restrict s) :=
      (memLp_two_iff_integrable_sq ck.aestronglyMeasurable).2 i2
    have h := interp_cs (μ := volume.restrict s) mk (memLp_const (1 : ℝ)) k0
      fun _ => zero_le_one
    simp only [mul_one, one_pow, integral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply_univ, hs, ENNReal.toReal_ofReal hV] at h
    have := pow_le_pow_left₀ (integral_nonneg k0) h 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg (k z)),
      Real.sq_sqrt hV, mul_comm] at this
    exact this
  have pvol : ∀ n : Plane, volume (patchQ[δ, n]) = ENNReal.ofReal (9 * δ ^ 2) := by
    intro n
    have e : ∀ x : ℝ, x + 2 * δ - (x - δ) = 3 * δ := fun x => by ring
    rw [interp_vol, Real.volume_Ico, Real.volume_Ico, e, e,
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have pnear : ∀ n : Plane, ∀ z ∈ patchQ[δ, n], planeW z ≤ Real.exp 6 * wgt δ n := by
    intro n z hz
    simp only [Complex.mem_reProdIm, Set.mem_Ico] at hz
    refine (interp_near hδ1 n ?_ ?_).1 <;> rw [abs_le] <;> constructor <;>
      linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have msum : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤
      162 * Real.exp 6 ^ 2 * ∫ z, h1 z := by
    intro S
    have one : ∀ n, (m n / wgt δ n) ^ 2 ≤ 18 * Real.exp 6 ^ 2 * ∫ z in patchQ[δ, n], h1 z := by
      intro n
      have hw := interp_wgt_pos δ n
      have s1 := sqint (patchQ[δ, n]) (9 * δ ^ 2) (by positivity) (pvol n) (pbdd n)
        (fun z => ‖vx z‖ + ‖vy z‖) (cvx.norm.add cvy.norm) (fun z => by positivity)
      have s2 : ∫ z in patchQ[δ, n], (‖vx z‖ + ‖vy z‖) ^ 2 ≤
          ∫ z in patchQ[δ, n], 2 * (Real.exp 6 * wgt δ n) ^ 2 * h1 z := by
        refine setIntegral_mono_on (interp_int_on ((cvx.norm.add cvy.norm).pow 2) (pbdd n))
          (h1i.integrableOn.const_mul _) ((measurableSet_Ico.preimage Complex.measurable_re).inter
            (measurableSet_Ico.preimage Complex.measurable_im)) fun z hz => ?_
        have hp := interp_planeW_pos z
        have h2 : 1 ≤ (Real.exp 6 * wgt δ n) ^ 2 * (planeW z)⁻¹ ^ 2 := by
          rw [← mul_pow]
          refine one_le_pow₀ ?_
          rw [← div_eq_mul_inv, one_le_div hp]
          exact pnear n z hz
        have h3 : (‖vx z‖ + ‖vy z‖) ^ 2 ≤ 2 * (‖vx z‖ ^ 2 + ‖vy z‖ ^ 2) := by
          nlinarith [sq_nonneg (‖vx z‖ - ‖vy z‖)]
        refine h3.trans ?_
        have h4 := mul_le_mul_of_nonneg_right h2
          (by positivity : 0 ≤ 2 * (‖vx z‖ ^ 2 + ‖vy z‖ ^ 2))
        rw [one_mul] at h4
        refine h4.trans (le_of_eq ?_)
        simp only [hh1]
        ring
      rw [integral_const_mul] at s2
      have s3 := s1.trans (mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 9 * δ ^ 2))
      have e : (m n / wgt δ n) ^ 2 = M n ^ 2 / (δ ^ 2 * wgt δ n ^ 2) := by
        simp only [hm]
        ring
      rw [e, div_le_iff₀ (by positivity)]
      refine s3.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun n _ => one n).trans ?_
    rw [← Finset.mul_sum]
    have h := interp_patch_le hδ h1i (fun z => by positivity) S
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    ring
  have asum : ∀ S : Finset Plane, ∑ n ∈ S, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤
      Real.exp 6 ^ 2 * ∫ z, h0 z := by
    intro S
    have one : ∀ n, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤
        Real.exp 6 ^ 2 * ∫ z in cellQ[δ, δ / 2, n], h0 z := by
      intro n
      have hw := interp_wgt_pos δ n
      have ib : Bornology.IsBounded (cellQ[δ, δ / 2, n]) := interp_cell_bdd _ _ _
      have s1 := sqint (cellQ[δ, δ / 2, n]) (δ ^ 2) (by positivity) (interp_cell_vol hδ _ n) ib
        (fun z => ‖v z‖) cv.norm (fun z => norm_nonneg _)
      have s2 : ∫ z in cellQ[δ, δ / 2, n], ‖v z‖ ^ 2 ≤
          ∫ z in cellQ[δ, δ / 2, n], (Real.exp 6 * wgt δ n) ^ 2 * h0 z := by
        refine setIntegral_mono_on (interp_int_on (cv.norm.pow 2) ib)
          (h0i.integrableOn.const_mul _) (interp_cell_meas _ _ _) fun z hz => ?_
        have hp := interp_planeW_pos z
        have hz' : planeW z ≤ Real.exp 6 * wgt δ n := by
          simp only [Complex.mem_reProdIm, Set.mem_Ico] at hz
          refine (interp_near hδ1 n ?_ ?_).1 <;> rw [abs_le] <;> constructor <;>
            linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
        have h2 : 1 ≤ (Real.exp 6 * wgt δ n) ^ 2 * (planeW z)⁻¹ ^ 2 := by
          rw [← mul_pow]
          refine one_le_pow₀ ?_
          rw [← div_eq_mul_inv, one_le_div hp]
          exact hz'
        have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v z‖)
        rw [one_mul] at h4
        refine h4.trans (le_of_eq ?_)
        simp only [hh0]
        ring
      rw [integral_const_mul] at s2
      have s3 := s1.trans (mul_le_mul_of_nonneg_left s2 (sq_nonneg δ))
      have na : δ ^ 2 * ‖a n‖ ≤ ∫ z in cellQ[δ, δ / 2, n], ‖v z‖ := by
        have h := congrArg (‖·‖) (hA n)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
        rw [← h]
        exact norm_integral_le_integral_norm _
      have s4 := (pow_le_pow_left₀ (mul_nonneg (sq_nonneg δ) (norm_nonneg _)) na 2).trans s3
      have e : δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 = (δ ^ 2 * ‖a n‖) ^ 2 / (δ ^ 2 * wgt δ n ^ 2) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      refine s4.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum fun n _ => one n).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (interp_sum_cells hδ _ h0i (fun z => sq_nonneg _) S)
      (sq_nonneg _)
  exact ⟨a, b₁, b₂, m, afin, m0, hA, bx, by', fun n => (bounds n).1, fun n => (bounds n).2.1,
    fun n => (bounds n).2.2, cellle, msum, asum⟩

/-- The two integrals of a test function against its weighted norm. -/
private lemma interp_test_norm {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Integrable (fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2) ∧
    (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) ≤ (planeH1 (-1) v).toReal ∧
    (∫ z, (planeW z)⁻¹ ^ 2 * (‖fderiv ℝ v z 1‖ ^ 2 + ‖fderiv ℝ v z Complex.I‖ ^ 2)) ≤
      2 * (planeH1 (-1) v).toReal := by
  have cv : Continuous v := hv.continuous
  have cvd : ∀ e : ℂ, Continuous fun z => fderiv ℝ v z e := fun e =>
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have cwi : Continuous fun z => (planeW z)⁻¹ :=
    interp_cont_planeW.inv₀ fun z => (interp_planeW_pos z).ne'
  have zp : ∀ z, planeW z ^ (-1 : ℤ) = (planeW z)⁻¹ := fun z => zpow_neg_one _
  set F : ℂ → ℂ := fun z => (planeW z ^ (-1 : ℤ) : ℝ) * v z with hF
  have hFd : ContDiff ℝ 1 F := by
    have e : F = fun z => ((Real.exp (Real.sqrt (1 + ‖z‖ ^ 2)) : ℝ) : ℂ) * v z := by
      funext z
      simp only [hF, planeW, Real.exp_neg, zpow_neg_one, inv_inv]
    rw [e]
    have h1 : ContDiff ℝ 1 fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2) :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity
    have h2 : ContDiff ℝ 1 fun z : ℂ => ((Real.exp (Real.sqrt (1 + ‖z‖ ^ 2)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp h1.exp
    exact h2.mul (hv.of_le (by exact_mod_cast le_top))
  have Fc : HasCompactSupport F := by
    refine HasCompactSupport.intro hc.isCompact fun z hz => ?_
    simp [hF, image_eq_zero_of_notMem_tsupport hz]
  have cG : Continuous (gradSq F) := by
    have h : ∀ e : ℂ, Continuous fun z => fderiv ℝ F z e := fun e =>
      (hFd.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((h 1).norm.pow 2).add ((h Complex.I).norm.pow 2)
  have Gc : HasCompactSupport (gradSq F) := by
    refine HasCompactSupport.intro (Fc.fderiv ℝ).isCompact fun z hz => ?_
    simp [gradSq, image_eq_zero_of_notMem_tsupport hz]
  have iG : Integrable (gradSq F) := cG.integrable_of_hasCompactSupport Gc
  have i0 : Integrable (fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport ((cwi.mul cv.norm).pow 2) ?_
    refine HasCompactSupport.intro hc.isCompact fun z hz => ?_
    simp [image_eq_zero_of_notMem_tsupport hz]
  have G0 : ∀ z, 0 ≤ gradSq F z := fun z => by
    unfold gradSq
    positivity
  have e : (planeH1 (-1) v).toReal = (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) + ∫ z, gradSq F z := by
    have a : planeL2 (-1) v = ENNReal.ofReal (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal i0
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      simp only [planeL2, zp]
    have b : (∫⁻ z, ENNReal.ofReal (gradSq F z)) = ENNReal.ofReal (∫ z, gradSq F z) :=
      (ofReal_integral_eq_lintegral_ofReal iG (Filter.Eventually.of_forall G0)).symm
    rw [planeH1, ← hF, a, b, ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg G0), ENNReal.toReal_ofReal (add_nonneg
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg G0))]
  refine ⟨i0, ?_, ?_⟩
  · rw [e]
    exact le_add_of_nonneg_right (integral_nonneg G0)
  · have pt : ∀ z, (planeW z)⁻¹ ^ 2 * (‖fderiv ℝ v z 1‖ ^ 2 + ‖fderiv ℝ v z Complex.I‖ ^ 2) ≤
        2 * gradSq F z + 2 * ((planeW z)⁻¹ * ‖v z‖) ^ 2 := by
      intro z
      have h := (interp_grad_mul (s := -1) (Or.inr rfl)
        (hv.differentiable (by simp) z).hasFDerivAt).2
      rw [mul_pow, ← zp]
      exact h
    have i1 : Integrable fun z => (planeW z)⁻¹ ^ 2 *
        (‖fderiv ℝ v z 1‖ ^ 2 + ‖fderiv ℝ v z Complex.I‖ ^ 2) := by
      refine Continuous.integrable_of_hasCompactSupport
        ((cwi.pow 2).mul (((cvd 1).norm.pow 2).add ((cvd Complex.I).norm.pow 2))) ?_
      refine HasCompactSupport.intro (hc.fderiv ℝ).isCompact fun z hz => ?_
      simp [image_eq_zero_of_notMem_tsupport hz]
    have := integral_mono i1 ((iG.const_mul 2).add (i0.const_mul 2)) pt
    rw [e]
    refine this.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (iG.const_mul 2) (i0.const_mul 2), integral_const_mul, integral_const_mul]
    ring

/-- The first norm on the lattice of the mean values of a test function. -/
private lemma interp_h1_test {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a : Plane → ℂ} {m : Plane → ℝ}
    {V0 V1 : ℝ} (hm : ∀ n j, ‖a (n + fwd j) - a n‖ ≤ m n)
    (h1 : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ V1)
    (h0 : ∀ S : Finset Plane, ∑ n ∈ S, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤ V0) :
    h1Sq δ (-1) 0 a ≤ 4 * V1 + 17 * V0 := by
  have nw : ∀ n : Plane, wgt δ n ^ (- -1 : ℤ) = wgt δ n := fun n => by simp
  have zp : ∀ n : Plane, wgt δ n ^ (-1 : ℤ) = (wgt δ n)⁻¹ := fun n => zpow_neg_one _
  have hl : l2Sq δ (-1) a ≤ V0 := by
    unfold l2Sq
    rw [← tsum_mul_left]
    refine Real.tsum_le_of_sum_le (fun n => by positivity) fun S => ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) (h0 S)
    rw [zp, inv_mul_eq_div]
  have hd : ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * a (n + fwd j) -
      (wgt δ n ^ (-1 : ℤ) : ℝ) * a n‖ ^ 2 ≤ 4 * V1 + 16 * V0 := by
    refine Real.tsum_le_of_sum_le (fun n => Finset.sum_nonneg fun j _ => sq_nonneg _) fun S => ?_
    rw [Finset.sum_comm]
    have one : ∀ j : Fin 2, ∑ n ∈ S, ‖(wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * a (n + fwd j) -
        (wgt δ n ^ (-1 : ℤ) : ℝ) * a n‖ ^ 2 ≤ 2 * V1 + 8 * V0 := by
      intro j
      have pt : ∀ n, ‖(wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * a (n + fwd j) -
          (wgt δ n ^ (-1 : ℤ) : ℝ) * a n‖ ^ 2 ≤
          2 * (m n / wgt δ n) ^ 2 +
            8 * (δ ^ 2 * (‖a (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2) := by
        intro n
        have w0 := interp_wgt_pos δ n
        have w1 := interp_wgt_pos δ (n + fwd j)
        have e : ((wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) : ℂ) * a (n + fwd j) -
            ((wgt δ n ^ (-1 : ℤ) : ℝ) : ℂ) * a n =
            (((wgt δ n)⁻¹ : ℝ) : ℂ) * (a (n + fwd j) - a n) +
              (((wgt δ (n + fwd j))⁻¹ - (wgt δ n)⁻¹ : ℝ) : ℂ) * a (n + fwd j) := by
          simp only [zp]
          push_cast
          ring
        have b1 : ‖(((wgt δ n)⁻¹ : ℝ) : ℂ) * (a (n + fwd j) - a n)‖ ≤ m n / wgt δ n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 w0.le),
            inv_mul_eq_div]
          exact (div_le_div_iff_of_pos_right w0).2 (hm n j)
        have b2 : ‖(((wgt δ (n + fwd j))⁻¹ - (wgt δ n)⁻¹ : ℝ) : ℂ) * a (n + fwd j)‖ ≤
            2 * δ * (‖a (n + fwd j)‖ / wgt δ (n + fwd j)) := by
          have hb : |(wgt δ (n + fwd j))⁻¹ - (wgt δ n)⁻¹| ≤ 2 * δ / wgt δ (n + fwd j) := by
            have h := interp_wdiff hδ1 n (fwd j) (interp_norm_latPt_fwd hδ.le j)
            rw [inv_sub_inv w1.ne' w0.ne', abs_div, abs_of_pos (mul_pos w1 w0), abs_sub_comm,
              div_le_iff₀ (mul_pos w1 w0)]
            refine h.trans (le_of_eq ?_)
            field_simp
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (le_of_eq (by ring))
        rw [e]
        refine (interp_sq_add _ _).trans ?_
        have c1 := pow_le_pow_left₀ (norm_nonneg _) b1 2
        have c2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
        linear_combination 2 * c1 + 2 * c2
      refine (Finset.sum_le_sum fun n _ => pt n).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h2 := h0 (S.map (Equiv.addRight (fwd j)).toEmbedding)
      rw [Finset.sum_map] at h2
      have h3 := h1 S
      exact add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))
    refine (Finset.sum_le_sum fun j _ => one j).trans (le_of_eq ?_)
    rw [Fin.sum_univ_two]
    ring
  unfold h1Sq
  rw [show (1 + (0 : ℝ) ^ 2) = 1 by norm_num, one_mul]
  linarith

/-! ### The two functionals -/

private lemma interp_floor_half {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ⌊(x + δ / 2) / δ⌋ = ⌊x / δ⌋ ∨ ⌊(x + δ / 2) / δ⌋ = ⌊x / δ⌋ + 1 := by
  have e : (x + δ / 2) / δ = x / δ + 1 / 2 := by field_simp
  have l : ⌊x / δ⌋ ≤ ⌊x / δ + 1 / 2⌋ := Int.floor_le_floor (by linarith)
  have u : ⌊x / δ + 1 / 2⌋ ≤ ⌊x / δ + 1⌋ := Int.floor_le_floor (by linarith)
  rw [Int.floor_add_one] at u
  rw [e]
  omega

/-- The pairing of a lattice function with the mean values of a test function. -/
private lemma interp_dual_test {δ t P : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g a : Plane → ℂ}
    (hd : DualLe δ 1 0 g t) {m : Plane → ℝ} (afin : a.support.Finite)
    (ham : ∀ n j, ‖a (n + fwd j) - a n‖ ≤ m n)
    (msum : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ 162 * Real.exp 6 ^ 2 * 2 * P)
    (asum : ∀ S : Finset Plane, ∑ n ∈ S, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤ Real.exp 6 ^ 2 * P) :
    ‖(δ : ℂ) ^ 2 * ∑' n, g n * a n‖ ≤
      t * Real.sqrt ((4 * (162 * Real.exp 6 ^ 2 * 2) + 17 * Real.exp 6 ^ 2) * P) := by
  set φ : Plane → ℂ := fun n => star (a n) with hφ
  have φfin : φ.support.Finite := afin.subset fun n hn h => hn (by simp [hφ, h])
  have h := hd.2 φ φfin
  have en : ‖(δ : ℂ) ^ 2 * ∑' n, star (g n) * φ n‖ = ‖(δ : ℂ) ^ 2 * ∑' n, g n * a n‖ := by
    have e : ∑' n, star (g n) * φ n = star (∑' n, g n * a n) := by
      rw [tsum_star]
      exact tsum_congr fun n => by rw [hφ, star_mul']
    rw [e, norm_mul, norm_mul, norm_star]
  have hh : h1Sq δ (-1) 0 φ ≤
      (4 * (162 * Real.exp 6 ^ 2 * 2) + 17 * Real.exp 6 ^ 2) * P := by
    have h := interp_h1_test hδ hδ1 (a := φ) (m := m) (V0 := Real.exp 6 ^ 2 * P)
      (V1 := 162 * Real.exp 6 ^ 2 * 2 * P)
      (fun n j => by
        simp only [hφ]
        rw [← star_sub, norm_star]
        exact ham n j) msum (fun S => by simpa only [hφ, norm_star] using asum S)
    refine h.trans (le_of_eq ?_)
    ring
  rw [← en]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) hd.1)

/-- Cauchy-Schwarz on the lattice with the weight and its reciprocal. -/
private lemma interp_wcs {δ : ℝ} {X : Plane → ℂ} (hX : X.support.Finite) {m : Plane → ℝ}
    {B : ℝ} (hB : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ B) :
    Summable (fun n => ‖X n‖ * m n) ∧
    ∑' n, ‖X n‖ * m n ≤ Real.sqrt (∑' n, (wgt δ n * ‖X n‖) ^ 2) * Real.sqrt B := by
  set S := hX.toFinset with hS
  have out : ∀ n ∉ S, X n = 0 := fun n hn => by simpa [hS] using hn
  have s : Summable (fun n => ‖X n‖ * m n) :=
    summable_of_ne_finset_zero (s := S) fun n hn => by simp [out n hn]
  refine ⟨s, ?_⟩
  rw [tsum_eq_sum (s := S) fun n hn => by simp [out n hn],
    tsum_eq_sum (s := S) fun n hn => by simp [out n hn]]
  have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => wgt δ n * ‖X n‖) (fun n => m n / wgt δ n)
  refine (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)).trans
    (h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB S)) (Real.sqrt_nonneg _)))
  have := (interp_wgt_pos δ n).ne'
  field_simp

/-- The integral of a test function against a function constant on the centered squares. -/
private lemma interp_E0 {δ : ℝ} (hδ : 0 < δ) {F : Plane → ℂ} (hF : F.support.Finite)
    {v : ℂ → ℂ} (hv : Continuous v) (hc : HasCompactSupport v) {a : Plane → ℂ}
    (ha : ∀ n, ∫ z in cellQ[δ, δ / 2, n], v z = (δ : ℂ) ^ 2 * a n) :
    Integrable (fun z => F (⌊(z.re + δ / 2) / δ⌋, ⌊(z.im + δ / 2) / δ⌋) * v z) ∧
    ∫ z, F (⌊(z.re + δ / 2) / δ⌋, ⌊(z.im + δ / 2) / δ⌋) * v z =
      ∑' n, F n * ((δ : ℂ) ^ 2 * a n) := by
  set g : ℂ → ℂ := fun z => F (⌊(z.re + δ / 2) / δ⌋, ⌊(z.im + δ / 2) / δ⌋) with hg
  have gm : Measurable g := by
    refine (measurable_of_countable F).comp (Measurable.prodMk ?_ ?_)
    · exact Int.measurable_floor.comp ((Complex.measurable_re.add_const _).div_const _)
    · exact Int.measurable_floor.comp ((Complex.measurable_im.add_const _).div_const _)
  have gb : ∀ z, ‖g z‖ ≤ ∑ n ∈ hF.toFinset, ‖F n‖ := by
    intro z
    by_cases h : g z = 0
    · rw [h, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · exact Finset.single_le_sum (f := fun n => ‖F n‖) (fun _ _ => norm_nonneg _)
        (hF.mem_toFinset.2 h)
  have i : Integrable (fun z => g z * v z) :=
    (hv.integrable_of_hasCompactSupport hc).bdd_mul gm.aestronglyMeasurable
      (Filter.Eventually.of_forall gb)
  refine ⟨i, ?_⟩
  rw [← (interp_integral_cells hδ (δ / 2) i).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : Set.EqOn (fun z => g z * v z) (fun z => F n * v z) (cellQ[δ, δ / 2, n]) := by
    intro z hz
    obtain ⟨h1, h2⟩ := (interp_mem_cell hδ _ n z).1 hz
    simp only [hg, h1, h2, Prod.mk.eta]
  rw [setIntegral_congr_fun (interp_cell_meas _ _ _) e, integral_const_mul, ha]

/-- The pairing of two functions on the plane in the weight and its reciprocal. -/
private lemma interp_pair {w v : ℂ → ℂ} (hwm : AEStronglyMeasurable w)
    (hw : Integrable (fun z => (planeW z * ‖w z‖) ^ 2)) (hv : Continuous v)
    (hi : Integrable (fun z => ((planeW z)⁻¹ * ‖v z‖) ^ 2)) :
    ‖∫ z, w z * v z‖ ≤ Real.sqrt (∫ z, (planeW z * ‖w z‖) ^ 2) *
      Real.sqrt (∫ z, ((planeW z)⁻¹ * ‖v z‖) ^ 2) := by
  have m1 : AEStronglyMeasurable (fun z => planeW z * ‖w z‖) :=
    interp_cont_planeW.aestronglyMeasurable.mul hwm.norm
  have m2 : Continuous (fun z => (planeW z)⁻¹ * ‖v z‖) :=
    (interp_cont_planeW.inv₀ fun z => (interp_planeW_pos z).ne').mul hv.norm
  have h := interp_cs ((memLp_two_iff_integrable_sq m1).2 hw)
    ((memLp_two_iff_integrable_sq m2.aestronglyMeasurable).2 hi)
    (fun z => mul_nonneg (interp_planeW_pos z).le (norm_nonneg _))
    (fun z => mul_nonneg (inv_nonneg.2 (interp_planeW_pos z).le) (norm_nonneg _))
  refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ h)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have := (interp_planeW_pos z).ne'
  dsimp only
  rw [norm_mul]
  field_simp

/-- A function which is small on each mesh square has a small weighted second norm. -/
private lemma interp_cells_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {w : ℂ → ℂ}
    (hwm : AEStronglyMeasurable w) {B : Plane → ℝ}
    (sB : Summable fun n => (wgt δ n * B n) ^ 2)
    (hb : ∀ᵐ z : ℂ, ∀ n, z ∈ cellQ[δ, 0, n] → ‖w z‖ ≤ B n) :
    Integrable (fun z => (planeW z * ‖w z‖) ^ 2) ∧
    ∫ z, (planeW z * ‖w z‖) ^ 2 ≤ Real.exp 6 ^ 2 * δ ^ 2 * ∑' n, (wgt δ n * B n) ^ 2 := by
  have m1 : AEStronglyMeasurable (fun z => (planeW z * ‖w z‖) ^ 2) :=
    (interp_cont_planeW.aestronglyMeasurable.mul hwm.norm).pow 2
  set K := Real.exp 6 ^ 2 * δ ^ 2 * ∑' n, (wgt δ n * B n) ^ 2 with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)
  have h : ∫⁻ z, ENNReal.ofReal ((planeW z * ‖w z‖) ^ 2) ≤ ENNReal.ofReal K := by
    rw [interp_lintegral_cells hδ 0]
    have e : K = ∑' n, (Real.exp 6 * wgt δ n * B n) ^ 2 * δ ^ 2 := by
      rw [hK, ← tsum_mul_left]
      exact tsum_congr fun n => by ring
    have s : Summable fun n => (Real.exp 6 * wgt δ n * B n) ^ 2 * δ ^ 2 := by
      refine ((sB.mul_left (Real.exp 6 ^ 2)).mul_right (δ ^ 2)).congr fun n => by ring
    rw [e]
    refine interp_tsum_le s (fun n => by positivity) fun n => ?_
    refine interp_lint_le (interp_cell_meas _ _ _) (sq_nonneg _) (interp_cell_vol hδ 0 n) ?_
    filter_upwards [hb] with z hz hc
    refine pow_le_pow_left₀ (mul_nonneg (interp_planeW_pos z).le (norm_nonneg _)) ?_ 2
    exact mul_le_mul (interp_cell_near hδ hδ1 n hc).1 (hz n hc) (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (interp_wgt_pos _ _).le)
  have i : Integrable (fun z => (planeW z * ‖w z‖) ^ 2) := by
    refine ⟨m1, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    at h
  exact (ENNReal.ofReal_le_ofReal_iff hK0).1 h

/-- The integrability of the pairings of the gradient and of the values of the interpolant. -/
private lemma interp_integrable {δ : ℝ} (hδ : 0 < δ) {f : Plane → ℂ} (hf : f.support.Finite)
    {g : ℂ → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) (e : ℂ) :
    Integrable (fun z => fderiv ℝ (interp δ f) z e * g z) ∧
    Integrable (fun z => interp δ f z * g z) := by
  obtain ⟨k, hk⟩ := (interp_node hδ f).2.2.2 hf
  have gi : Integrable g := hg.integrable_of_hasCompactSupport hc
  refine ⟨?_, (hk.continuous.mul hg).integrable_of_hasCompactSupport hc.mul_left⟩
  refine gi.bdd_mul (c := k * ‖e‖) (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hk) (norm_nonneg _))

/-- The stiffness form of the interpolant against a test function, square by square. -/
private lemma interp_stiff {δ : ℝ} (hδ : 0 < δ) {f : Plane → ℂ} (hf : f.support.Finite)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    HasSum (fun n : Plane => ((δ⁻¹ : ℝ) : ℂ) *
      ((f (n + fwd 0) - f n) * (∫ z in cellQ[δ, 0, n], fderiv ℝ v z 1) +
        (f (n + fwd 1) - f n) * (∫ z in cellQ[δ, 0, n], fderiv ℝ v z Complex.I) +
        (f (n + fwd 0 + fwd 1) - f (n + fwd 0) - f (n + fwd 1) + f n) *
          ((∫ z in cellQ[δ, 0, n],
              {w : ℂ | Int.fract (w.im / δ) ≤ Int.fract (w.re / δ)}ᶜ.indicator
                (fun w => fderiv ℝ v w 1) z) +
            ∫ z in cellQ[δ, 0, n],
              {w : ℂ | Int.fract (w.im / δ) ≤ Int.fract (w.re / δ)}.indicator
                (fun w => fderiv ℝ v w Complex.I) z)))
      (∫ z, (fderiv ℝ (interp δ f) z 1 * fderiv ℝ v z 1 +
        fderiv ℝ (interp δ f) z Complex.I * fderiv ℝ v z Complex.I)) := by
  set vx : ℂ → ℂ := fun z => fderiv ℝ v z 1 with hvx
  set vy : ℂ → ℂ := fun z => fderiv ℝ v z Complex.I with hvy
  have cvx : Continuous vx := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have cvy : Continuous vy := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 := (interp_integrable hδ hf cvx (hc.fderiv_apply ℝ 1) 1).1
  have i2 := (interp_integrable hδ hf cvy (hc.fderiv_apply ℝ Complex.I) Complex.I).1
  have i : Integrable (fun z => fderiv ℝ (interp δ f) z 1 * vx z +
      fderiv ℝ (interp δ f) z Complex.I * vy z) := i1.add i2
  set L : Set ℂ := {w : ℂ | Int.fract (w.im / δ) ≤ Int.fract (w.re / δ)} with hL
  have Lm : MeasurableSet L :=
    measurableSet_le (measurable_fract.comp (Complex.measurable_im.div_const _))
      (measurable_fract.comp (Complex.measurable_re.div_const _))
  refine (interp_integral_cells hδ 0 i).congr_fun fun n => ?_
  set h1 := f (n + fwd 0) - f n with hh1
  set h2 := f (n + fwd 1) - f n with hh2
  set d := f (n + fwd 0 + fwd 1) - f (n + fwd 0) - f (n + fwd 1) + f n with hd
  have ix : IntegrableOn vx (cellQ[δ, 0, n]) := interp_int_on cvx (interp_cell_bdd _ _ _)
  have iy : IntegrableOn vy (cellQ[δ, 0, n]) := interp_int_on cvy (interp_cell_bdd _ _ _)
  have ae : ∀ᵐ z : ℂ, z ∈ cellQ[δ, 0, n] →
      fderiv ℝ (interp δ f) z 1 * vx z + fderiv ℝ (interp δ f) z Complex.I * vy z =
        ((δ⁻¹ : ℝ) : ℂ) * (h1 * vx z + h2 * vy z +
          d * (Lᶜ.indicator vx z + L.indicator vy z)) := by
    filter_upwards [interp_ae hδ] with z hz hcell
    obtain ⟨f1, f2⟩ := interp_cell_floor hδ n hcell
    obtain ⟨a, b, c, e, ne⟩ := hz n f1 f2
    have H := interp_hasFDerivAt f n a b c e
    have hmem : z ∈ L ↔ z.im / δ - n.2 ≤ z.re / δ - n.1 := by
      simp only [hL, Set.mem_ofPred_eq, Int.fract, f1, f2]
    rcases lt_or_gt_of_ne ne with h | h
    · obtain ⟨v1, v2⟩ := interp_fderiv_val (H.1 h)
      have m1 : z ∈ L := hmem.2 h.le
      rw [v1, v2, Set.indicator_of_notMem (by simpa using m1), Set.indicator_of_mem m1]
      simp only [Complex.real_smul, hh1, hh2, hd]
      ring
    · obtain ⟨v1, v2⟩ := interp_fderiv_val (H.2 h)
      have m1 : z ∉ L := fun m => absurd (hmem.1 m) (not_le.2 h)
      rw [v1, v2, Set.indicator_of_mem (Set.mem_compl m1), Set.indicator_of_notMem m1]
      simp only [Complex.real_smul, hh1, hh2, hd]
      ring
  rw [setIntegral_congr_ae (interp_cell_meas _ _ _) ae, integral_const_mul]
  congr 1
  have j1 : IntegrableOn (fun z => h1 * vx z) (cellQ[δ, 0, n]) := ix.const_mul _
  have j2 : IntegrableOn (fun z => h2 * vy z) (cellQ[δ, 0, n]) := iy.const_mul _
  have k1 : IntegrableOn (Lᶜ.indicator vx) (cellQ[δ, 0, n]) := ix.indicator Lm.compl
  have k2 : IntegrableOn (L.indicator vy) (cellQ[δ, 0, n]) := iy.indicator Lm
  have j3 : IntegrableOn (fun z => d * (Lᶜ.indicator vx z + L.indicator vy z))
      (cellQ[δ, 0, n]) := (k1.add k2).const_mul _
  have j12 : IntegrableOn (fun z => h1 * vx z + h2 * vy z) (cellQ[δ, 0, n]) := j1.add j2
  rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add k1 k2]

/-- The first line of (27.2) [eq:P11]. -/
theorem interp_helm : ∃ C : ℝ, 0 < C ∧ ∀ δ α t : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ α → α ≤ 2 →
    ∀ f : Plane → ℂ, f.support.Finite → DualLe δ 1 0 (latHelm δ α f) t →
    PlaneDualLe 1 (helmPair α (interp δ f)) (C * (t + δ * Real.sqrt (h1Sq δ 1 0 f))) := by
  obtain ⟨C2, hC2, hsec⟩ := interp_second
  set W := Real.exp 6 ^ 2 with hW
  have hW0 : 0 < W := by positivity
  set CD := 2 + 8 * W with hCD
  have hCD0 : 0 < CD := by positivity
  set K1 := 162 * W * 2 with hK1
  set K3 := 4 * (162 * W * 2) + 17 * W with hK3
  set K4 := 16 * W ^ 2 * CD with hK4
  have hK10 : 0 < K1 := by positivity
  have hK30 : 0 < K3 := by positivity
  have hK40 : 0 ≤ K4 := by positivity
  set C := 3 * (Real.exp 6 * C2 * Real.sqrt K1) + Real.sqrt K3 + 4 * Real.sqrt K4 with hC
  have hC0 : 0 < C := by
    have : 0 < Real.sqrt K3 := Real.sqrt_pos.2 hK30
    positivity
  refine ⟨C, hC0, fun δ α t hδ hδ1 hα hα2 f hf hd => ?_⟩
  have ht := hd.1
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := interp_h1_nonneg δ f
  set E := δ * Real.sqrt E2 with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  have hE2' : E ^ 2 = δ ^ 2 * E2 := by rw [hE, mul_pow, Real.sq_sqrt hE0]
  refine ⟨mul_nonneg hC0.le (add_nonneg ht hEn), fun v hv hc => ?_⟩
  set P := (planeH1 (- 1) v).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  obtain ⟨i0, hV0, hV1⟩ := interp_test_norm hv hc
  rw [← hP] at hV0 hV1
  obtain ⟨a, b₁, b₂, m, afin, m0, hA, bx, by', hb1, hb2, ham, hcell, msum, asum⟩ :=
    interp_test hδ hδ1 hv hc
  set vx : ℂ → ℂ := fun z => fderiv ℝ v z 1 with hvx
  set vy : ℂ → ℂ := fun z => fderiv ℝ v z Complex.I with hvy
  have cv : Continuous v := hv.continuous
  have cvx : Continuous vx := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have cvy : Continuous vy := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfw := interp_fwd_small
  have msum' : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ K1 * P := by
    intro S
    refine (msum S).trans ?_
    rw [hK1, ← hW]
    have := mul_le_mul_of_nonneg_left hV1 (by positivity : 0 ≤ 162 * W)
    linear_combination this
  have asum' : ∀ S : Finset Plane, ∑ n ∈ S, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤ W * P := by
    intro S
    exact (asum S).trans (mul_le_mul_of_nonneg_left hV0 hW0.le)
  -- the differences of `f`
  set h₁ : Plane → ℂ := fun n => f (n + fwd 0) - f n with hh1
  set h₂ : Plane → ℂ := fun n => f (n + fwd 1) - f n with hh2
  set d : Plane → ℂ := fun n => f (n + fwd 0 + fwd 1) - f (n + fwd 0) - f (n + fwd 1) + f n
    with hdd
  set X : Fin 2 → Plane → ℂ := fun j n =>
    f (n - fwd j + fwd j + fwd j) - f (n - fwd j + fwd j) - f (n - fwd j + fwd j) +
      f (n - fwd j) with hX
  have hfin1 : ∀ j : Fin 2, (fun n => f (n + fwd j) - f n).support.Finite := fun j =>
    interp_fin hf fun n h => by
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      simp [h0, h _ (hfw j).1 (hfw j).2]
  have h1fin : h₁.support.Finite := hfin1 0
  have h2fin : h₂.support.Finite := hfin1 1
  have dfin : d.support.Finite := by
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h3 : f (n + fwd 0 + fwd 1) = 0 := by
      rw [add_assoc]
      exact h _ interp_fwd2_small.1 interp_fwd2_small.2
    simp [hdd, h0, h3, h _ (hfw 0).1 (hfw 0).2, h _ (hfw 1).1 (hfw 1).2]
  set Y : Fin 2 → Plane → ℂ := fun j n =>
    f (n + fwd j + fwd j) - f (n + fwd j) - f (n + fwd j) + f n with hY
  have Yfin : ∀ j, (Y j).support.Finite := fun j => by
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h3 : f (n + fwd j + fwd j) = 0 := by
      rw [add_assoc]
      refine h _ ?_ ?_ <;> fin_cases j <;> simp [fwd]
    simp [hY, h0, h3, h _ (hfw j).1 (hfw j).2]
  have neg_small : ∀ j : Fin 2, |(-fwd j).1| ≤ 3 ∧ |(-fwd j).2| ≤ 3 := fun j => by
    fin_cases j <;> simp [fwd]
  have XY : ∀ j n, X j n = Y j (n + -fwd j) := by
    intro j n
    simp only [hX, hY, ← sub_eq_add_neg]
  have Xfin : ∀ j, (X j).support.Finite := fun j => by
    have e : X j = fun n => Y j (n + -fwd j) := funext (XY j)
    rw [e]
    exact interp_shift_fin (Yfin j) _
  set B := C2 * (t + E) with hB
  have hB0 : 0 ≤ B := mul_nonneg hC2.le (add_nonneg ht hEn)
  have SY : ∀ j : Fin 2, ∑' n, (wgt δ n * ‖Y j n‖) ^ 2 ≤ B ^ 2 := fun j =>
    hsec δ α t hδ hδ1 hα hα2 f hf hd j j
  have SX : ∀ j : Fin 2, ∑' n, (wgt δ n * ‖X j n‖) ^ 2 ≤ (Real.exp 6 * B) ^ 2 := by
    intro j
    have h := interp_sq_shift hδ hδ1 (Yfin j) (-fwd j) (neg_small j).1 (neg_small j).2
    simp only [← XY] at h
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_left (SY j) (sq_nonneg _))
  have Sd : ∑' n, (wgt δ n * ‖d n‖) ^ 2 ≤ (Real.exp 6 * B) ^ 2 := by
    have h := hsec δ α t hδ hδ1 hα hα2 f hf hd 0 1
    have h1 : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
    exact h.trans (pow_le_pow_left₀ hB0 (le_mul_of_one_le_left hB0 h1) 2)
  have wcs : ∀ Z : Plane → ℂ, Z.support.Finite →
      ∑' n, (wgt δ n * ‖Z n‖) ^ 2 ≤ (Real.exp 6 * B) ^ 2 →
      Summable (fun n => ‖Z n‖ * m n) ∧
        ∑' n, ‖Z n‖ * m n ≤ Real.exp 6 * B * Real.sqrt (K1 * P) := by
    intro Z hZ hS
    obtain ⟨s, h⟩ := interp_wcs hZ msum'
    refine ⟨s, h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    exact (Real.sqrt_le_sqrt hS).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hB0))
  -- the stiffness form
  have stiff := interp_stiff hδ hf hv hc
  set L : Set ℂ := {w : ℂ | Int.fract (w.im / δ) ≤ Int.fract (w.re / δ)} with hL
  set R : Plane → ℂ := fun n => ((δ⁻¹ : ℝ) : ℂ) *
    (d n * ((∫ z in cellQ[δ, 0, n], Lᶜ.indicator vx z) +
      ∫ z in cellQ[δ, 0, n], L.indicator vy z)) with hR
  have Lm : MeasurableSet L :=
    measurableSet_le (measurable_fract.comp (Complex.measurable_im.div_const _))
      (measurable_fract.comp (Complex.measurable_re.div_const _))
  have hRle : ∀ n, ‖R n‖ ≤ ‖d n‖ * m n := by
    intro n
    have ix : IntegrableOn vx (cellQ[δ, 0, n]) := interp_int_on cvx (interp_cell_bdd _ _ _)
    have iy : IntegrableOn vy (cellQ[δ, 0, n]) := interp_int_on cvy (interp_cell_bdd _ _ _)
    have h1 : ‖∫ z in cellQ[δ, 0, n], Lᶜ.indicator vx z‖ ≤ ∫ z in cellQ[δ, 0, n], ‖vx z‖ :=
      norm_integral_le_of_norm_le ix.norm
        (Filter.Eventually.of_forall fun z => norm_indicator_le_norm_self _ _)
    have h2 : ‖∫ z in cellQ[δ, 0, n], L.indicator vy z‖ ≤ ∫ z in cellQ[δ, 0, n], ‖vy z‖ :=
      norm_integral_le_of_norm_le iy.norm
        (Filter.Eventually.of_forall fun z => norm_indicator_le_norm_self _ _)
    have h3 : ‖(∫ z in cellQ[δ, 0, n], Lᶜ.indicator vx z) +
        ∫ z in cellQ[δ, 0, n], L.indicator vy z‖ ≤ δ * m n := by
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← integral_add ix.norm iy.norm]
      exact hcell n
    simp only [hR]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hδ.le)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      (inv_nonneg.2 hδ.le)).trans (le_of_eq ?_)
    field_simp
  have Sdm := wcs d dfin Sd
  have Rsum : Summable fun n => ‖R n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hRle Sdm.1
  have Rbound : ‖∑' n, R n‖ ≤ Real.exp 6 * B * Real.sqrt (K1 * P) :=
    (norm_tsum_le_tsum_norm Rsum).trans ((Rsum.tsum_le_tsum hRle Sdm.1).trans Sdm.2)
  -- summation by parts
  have sm : ∀ (u w : Plane → ℂ), u.support.Finite → Summable fun n => u n * w n := fun u w hu =>
    summable_of_hasFiniteSupport (hu.subset fun n hn h => hn (by simp [h]))
  have XYeq : ∀ (j : Fin 2) (n : Plane), (f (n + fwd j) - f n) -
      (f (n - fwd j + fwd j) - f (n - fwd j)) = X j n := by
    intro j n
    simp only [hX, sub_add_cancel]
    ring
  have part : ∀ (j : Fin 2) (b : Plane → ℂ), (∀ n, ‖b n - a n‖ ≤ m n) →
      ∃ T : ℂ, ‖T‖ ≤ Real.exp 6 * B * Real.sqrt (K1 * P) ∧
        ∑' n, (f (n + fwd j) - f n) * (b (n + fwd j) - b n) =
          (∑' n, (f (n + fwd j) - f n) * (a (n + fwd j) - a n)) - T := by
    intro j b hb
    refine ⟨∑' n, X j n * (b n - a n), ?_, ?_⟩
    · have s := wcs (X j) (Xfin j) (SX j)
      have le : ∀ n, ‖X j n * (b n - a n)‖ ≤ ‖X j n‖ * m n := fun n => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)
      have sn : Summable fun n => ‖X j n * (b n - a n)‖ :=
        Summable.of_nonneg_of_le (fun n => norm_nonneg _) le s.1
      exact (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum le s.1).trans s.2)
    · have h := interp_sbp (hfin1 j) (fun n => b n - a n) (fwd j)
      simp only [XYeq] at h
      have e : ∀ n, (f (n + fwd j) - f n) * (b (n + fwd j) - b n) =
          (f (n + fwd j) - f n) * (a (n + fwd j) - a n) +
          (f (n + fwd j) - f n) * ((b (n + fwd j) - a (n + fwd j)) - (b n - a n)) := by
        intro n
        ring
      rw [tsum_congr e, (sm _ _ (hfin1 j)).tsum_add (sm _ _ (hfin1 j)), h, sub_eq_add_neg]
  obtain ⟨T1, hT1, e1⟩ := part 0 b₁ hb1
  obtain ⟨T2, hT2, e2⟩ := part 1 b₂ hb2
  set g := latHelm δ α f with hg
  have gfin : g.support.Finite := by
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : ∀ k : Fin 4, f (n + unitStep k) = 0 := by
      intro k
      refine h _ ?_ ?_ <;> fin_cases k <;> simp [unitStep]
    simp [hg, latHelm, h0, h1]
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  set Ga := ∑' n, g n * a n with hGa
  set Fa := ∑' n, f n * a n with hFa
  have lap : (∑' n, h₁ n * (a (n + fwd 0) - a n)) + (∑' n, h₂ n * (a (n + fwd 1) - a n)) =
      (δ : ℂ) ^ 2 * Ga - (α : ℂ) ^ 2 * ((δ : ℂ) ^ 2 * Fa) := by
    rw [interp_sbp h1fin a (fwd 0), interp_sbp h2fin a (fwd 1)]
    have s1 : Summable fun n => (h₁ n - h₁ (n - fwd 0)) * a n := by
      refine sm _ _ (interp_fin hf fun n h => ?_)
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      have hp : f (n + fwd 0) = 0 := h _ (hfw 0).1 (hfw 0).2
      have hm' : f (n - fwd 0) = 0 := by
        rw [sub_eq_add_neg]
        exact h _ (neg_small 0).1 (neg_small 0).2
      simp [hh1, h0, hp, hm']
    have s2 : Summable fun n => (h₂ n - h₂ (n - fwd 1)) * a n := by
      refine sm _ _ (interp_fin hf fun n h => ?_)
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      have hp : f (n + fwd 1) = 0 := h _ (hfw 1).1 (hfw 1).2
      have hm' : f (n - fwd 1) = 0 := by
        rw [sub_eq_add_neg]
        exact h _ (neg_small 1).1 (neg_small 1).2
      simp [hh2, h0, hp, hm']
    have sg : Summable fun n => g n * a n := sm _ _ gfin
    have sf : Summable fun n => f n * a n := sm _ _ hf
    rw [← neg_add, ← s1.tsum_add s2, hGa, hFa, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left,
      ← (sg.mul_left _).tsum_sub (sf.mul_left _), ← tsum_neg]
    refine tsum_congr fun n => ?_
    have u1 : n + unitStep 0 = n + fwd 0 := by simp [unitStep, fwd]
    have u2 : n + unitStep 1 = n - fwd 0 := by
      rw [sub_eq_add_neg]
      congr 1
    have u3 : n + unitStep 2 = n + fwd 1 := by simp [unitStep, fwd]
    have u4 : n + unitStep 3 = n - fwd 1 := by
      rw [sub_eq_add_neg]
      congr 1
    simp only [hh1, hh2, hg, latHelm, Fin.sum_univ_four, u1, u2, u3, u4, sub_add_cancel]
    push_cast
    field_simp
    ring
  -- the value of the functional
  obtain ⟨Ei, Ee⟩ := interp_E0 hδ hf cv hc hA
  set E0f : ℂ → ℂ := fun z => f (⌊(z.re + δ / 2) / δ⌋, ⌊(z.im + δ / 2) / δ⌋) with hE0f
  have Ee' : ∫ z, E0f z * v z = (δ : ℂ) ^ 2 * Fa := by
    rw [Ee, hFa, ← tsum_mul_left]
    exact tsum_congr fun n => by ring
  set I := interp δ f with hI
  have Iv := (interp_integrable hδ hf cv hc 1).2
  have i1 := (interp_integrable hδ hf cvx (hc.fderiv_apply ℝ 1) 1).1
  have i2 := (interp_integrable hδ hf cvy (hc.fderiv_apply ℝ Complex.I) Complex.I).1
  set D := ∫ z, (I z - E0f z) * v z with hD
  have helm : helmPair α I v = (∑' n, R n) - T1 - T2 + (δ : ℂ) ^ 2 * Ga + (α : ℂ) ^ 2 * D := by
    have hs : helmPair α I v =
        (∫ z, (fderiv ℝ I z 1 * vx z + fderiv ℝ I z Complex.I * vy z)) +
          (α : ℂ) ^ 2 * ∫ z, I z * v z := by
      have j : Integrable fun z => fderiv ℝ I z 1 * vx z + fderiv ℝ I z Complex.I * vy z :=
        i1.add i2
      rw [← integral_const_mul, ← integral_add j (Iv.const_mul _)]
      unfold helmPair
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hvx, hvy]
      ring
    have hDe : ∫ z, I z * v z = D + (δ : ℂ) ^ 2 * Fa := by
      rw [← Ee', hD, ← integral_add]
      · exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
      · refine (Iv.sub Ei).congr (Filter.Eventually.of_forall fun z => ?_)
        simp only [Pi.sub_apply]
        ring
      · exact Ei
    have s1 : Summable fun n => h₁ n * (b₁ (n + fwd 0) - b₁ n) := sm _ _ h1fin
    have s2 : Summable fun n => h₂ n * (b₂ (n + fwd 1) - b₂ n) := sm _ _ h2fin
    have s3 : Summable R := Rsum.of_norm
    have hst : (∫ z, (fderiv ℝ I z 1 * vx z + fderiv ℝ I z Complex.I * vy z)) =
        (∑' n, h₁ n * (b₁ (n + fwd 0) - b₁ n)) + (∑' n, h₂ n * (b₂ (n + fwd 1) - b₂ n)) +
          ∑' n, R n := by
      rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3]
      refine (stiff.tsum_eq.symm).trans (tsum_congr fun n => ?_)
      rw [bx n, by' n]
      simp only [hh1, hh2, hdd, hR]
      push_cast
      field_simp
      ring
    rw [hs, hst, hDe]
    simp only [hh1, hh2] at lap ⊢
    rw [e1, e2]
    linear_combination lap
  -- the three bounds
  have boundG : ‖(δ : ℂ) ^ 2 * Ga‖ ≤ t * Real.sqrt (K3 * P) :=
    interp_dual_test hδ hδ1 hd afin ham msum' asum'
  have boundD : ‖D‖ ≤ Real.sqrt K4 * E * Real.sqrt P := by
    set Bn : Plane → ℝ := fun n => ‖f (n + fwd 0) - f n‖ + ‖f (n + fwd 0 + fwd 1) - f (n + fwd 1)‖ +
      ‖f (n + fwd 1) - f n‖ + ‖f (n + fwd 0 + fwd 1) - f (n + fwd 0)‖ with hBn
    obtain ⟨k, hk⟩ := (interp_node hδ f).2.2.2 hf
    have wm : AEStronglyMeasurable (fun z => I z - E0f z) := by
      refine hk.continuous.aestronglyMeasurable.sub
        ((measurable_of_countable f).comp (Measurable.prodMk ?_ ?_)).aestronglyMeasurable
      · exact Int.measurable_floor.comp ((Complex.measurable_re.add_const _).div_const _)
      · exact Int.measurable_floor.comp ((Complex.measurable_im.add_const _).div_const _)
    have sdiff : ∀ a b : Fin 2, Summable (fun n =>
        (wgt δ n * ‖f (n + fwd a + fwd b) - f (n + fwd a)‖) ^ 2) ∧
        ∑' n, (wgt δ n * ‖f (n + fwd a + fwd b) - f (n + fwd a)‖) ^ 2 ≤ W * (CD * E2) := by
      intro a' b'
      refine ⟨interp_sqs δ (interp_shift_fin (hfin1 b') (fwd a')), ?_⟩
      exact (interp_sq_shift hδ hδ1 (hfin1 b') (fwd a') (hfw a').1 (hfw a').2).trans
        (mul_le_mul_of_nonneg_left (interp_diff_le hδ hδ1 hf b') hW0.le)
    have sdir : ∀ j : Fin 2, Summable (fun n => (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2) ∧
        ∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤ W * (CD * E2) := by
      intro j
      refine ⟨interp_sqs δ (hfin1 j), (interp_diff_le hδ hδ1 hf j).trans ?_⟩
      have h1 : (1 : ℝ) ≤ W := by
        rw [hW]
        exact one_le_pow₀ (Real.one_le_exp (by norm_num))
      exact le_mul_of_one_le_left (mul_nonneg hCD0.le hE0) h1
    have e10 : ∀ n : Plane, n + fwd 0 + fwd 1 = n + fwd 1 + fwd 0 := fun n => add_right_comm _ _ _
    have s4 := (((sdir 0).1.add (sdiff 1 0).1).add (sdir 1).1).add (sdiff 0 1).1
    have Bsq : ∀ n, (wgt δ n * Bn n) ^ 2 ≤ 4 * ((wgt δ n * ‖f (n + fwd 0) - f n‖) ^ 2 +
        (wgt δ n * ‖f (n + fwd 1 + fwd 0) - f (n + fwd 1)‖) ^ 2 +
        (wgt δ n * ‖f (n + fwd 1) - f n‖) ^ 2 +
        (wgt δ n * ‖f (n + fwd 0 + fwd 1) - f (n + fwd 0)‖) ^ 2) := by
      intro n
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![‖f (n + fwd 0) - f n‖,
        ‖f (n + fwd 0 + fwd 1) - f (n + fwd 1)‖, ‖f (n + fwd 1) - f n‖,
        ‖f (n + fwd 0 + fwd 1) - f (n + fwd 0)‖])
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
        Finset.card_univ, Fintype.card_fin] at h
      have := mul_le_mul_of_nonneg_left h (sq_nonneg (wgt δ n))
      simp only [hBn, ← e10]
      linear_combination this
    have sB : Summable fun n => (wgt δ n * Bn n) ^ 2 :=
      Summable.of_nonneg_of_le (fun n => sq_nonneg _) Bsq (s4.mul_left 4)
    have SB : ∑' n, (wgt δ n * Bn n) ^ 2 ≤ 16 * (W * (CD * E2)) := by
      refine (sB.tsum_le_tsum Bsq (s4.mul_left 4)).trans ?_
      rw [tsum_mul_left, (((sdir 0).1.add (sdiff 1 0).1).add (sdir 1).1).tsum_add (sdiff 0 1).1,
        ((sdir 0).1.add (sdiff 1 0).1).tsum_add (sdir 1).1, (sdir 0).1.tsum_add (sdiff 1 0).1]
      linear_combination 4 * (sdir 0).2 + 4 * (sdiff 1 0).2 + 4 * (sdir 1).2 + 4 * (sdiff 0 1).2
    have hb : ∀ᵐ z : ℂ, ∀ n, z ∈ cellQ[δ, 0, n] → ‖I z - E0f z‖ ≤ Bn n := by
      refine Filter.Eventually.of_forall fun z n hz => ?_
      obtain ⟨g1, g2⟩ := interp_cell_floor hδ n hz
      have key := interp_floor_half hδ
      have p1 := norm_nonneg (f (n + fwd 0) - f n)
      have p2 := norm_nonneg (f (n + fwd 0 + fwd 1) - f (n + fwd 1))
      have p3 := norm_nonneg (f (n + fwd 1) - f n)
      have p4 := norm_nonneg (f (n + fwd 0 + fwd 1) - f (n + fwd 0))
      have tri : ∀ x y w : ℂ, ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := fun x y w =>
        norm_sub_le_norm_sub_add_norm_sub x y w
      have rv : ∀ x y : ℂ, ‖x - y‖ = ‖y - x‖ := fun x y => norm_sub_rev x y
      have corners : ∀ c : ℂ, (c = f n ∨ c = f (n + fwd 0) ∨ c = f (n + fwd 1) ∨
          c = f (n + fwd 0 + fwd 1)) → ‖I z - c‖ ≤ Bn n := by
        intro c hc
        refine interp_convex f n g1 g2 c (Bn n) ?_ ?_ ?_ ?_ <;>
          rcases hc with rfl | rfl | rfl | rfl <;> simp only [hBn]
        · rw [sub_self, norm_zero]; linarith
        · rw [rv]; linarith
        · rw [rv]; linarith
        · have := tri (f n) (f (n + fwd 0)) (f (n + fwd 0 + fwd 1))
          rw [rv (f n) (f (n + fwd 0)), rv (f (n + fwd 0)) (f (n + fwd 0 + fwd 1))] at this
          linarith
        · linarith
        · rw [sub_self, norm_zero]; linarith
        · have := tri (f (n + fwd 0)) (f n) (f (n + fwd 1))
          rw [rv (f n) (f (n + fwd 1))] at this
          linarith
        · rw [rv]; linarith
        · linarith
        · have := tri (f (n + fwd 1)) (f n) (f (n + fwd 0))
          rw [rv (f n) (f (n + fwd 0))] at this
          linarith
        · rw [sub_self, norm_zero]; linarith
        · rw [rv]; linarith
        · have := tri (f (n + fwd 0 + fwd 1)) (f (n + fwd 0)) (f n)
          linarith
        · linarith
        · linarith
        · rw [sub_self, norm_zero]; linarith
      refine corners _ ?_
      have e0 : n + fwd 0 = (n.1 + 1, n.2) := by ext <;> simp [fwd]
      have e1' : n + fwd 1 = (n.1, n.2 + 1) := by ext <;> simp [fwd]
      have e01 : n + fwd 0 + fwd 1 = (n.1 + 1, n.2 + 1) := by ext <;> simp [fwd]
      simp only [hE0f]
      rw [e01, e0, e1']
      rcases key z.re with h | h <;> rcases key z.im with h' | h' <;> rw [h, h', g1, g2]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    obtain ⟨wi, wle⟩ := interp_cells_bound hδ hδ1 wm sB hb
    have h := interp_pair wm wi cv i0
    refine h.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt hV0) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hEn))
    have h2 : ∫ z, (planeW z * ‖I z - E0f z‖) ^ 2 ≤ K4 * E ^ 2 := by
      refine wle.trans ?_
      rw [← hW, hE2', hK4]
      have := mul_le_mul_of_nonneg_left SB (mul_nonneg hW0.le (sq_nonneg δ))
      refine this.trans (le_of_eq (by ring))
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul hK40, Real.sqrt_sq hEn]
  -- the sum
  have hsqP : Real.sqrt (K1 * P) = Real.sqrt K1 * Real.sqrt P := Real.sqrt_mul hK10.le _
  have hsqP3 : Real.sqrt (K3 * P) = Real.sqrt K3 * Real.sqrt P := Real.sqrt_mul hK30.le _
  have hα4 : ‖(α : ℂ) ^ 2 * D‖ ≤ 4 * (Real.sqrt K4 * E * Real.sqrt P) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα]
    have h4 : α ^ 2 ≤ 4 := by nlinarith
    exact mul_le_mul h4 boundD (norm_nonneg _) (by norm_num)
  have total : ‖helmPair α I v‖ ≤ 3 * (Real.exp 6 * B * Real.sqrt (K1 * P)) +
      t * Real.sqrt (K3 * P) + 4 * (Real.sqrt K4 * E * Real.sqrt P) := by
    rw [helm]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans ?_) boundG)) hα4)
    have := (norm_sub_le (∑' n, R n) T1).trans (add_le_add Rbound hT1)
    linarith
  refine total.trans ?_
  rw [hsqP, hsqP3, hC, hB]
  have q0 := Real.sqrt_nonneg P
  have q3 := Real.sqrt_nonneg K3
  have q4 := Real.sqrt_nonneg K4
  have r1 : 0 ≤ Real.sqrt K3 * Real.sqrt P * E := mul_nonneg (mul_nonneg q3 q0) hEn
  have r2 : 0 ≤ Real.sqrt K4 * Real.sqrt P * t := mul_nonneg (mul_nonneg q4 q0) ht
  linear_combination r1 + 4 * r2

/-- A difference of two values in the box of side three is bounded by the first differences. -/
private lemma interp_path (u : Plane → ℂ) (n : Plane) {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) :
    ‖u (n + (a, b)) - u n‖ ≤ ∑ l ∈ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1,
      (‖u (n + l + fwd 0) - u (n + l)‖ + ‖u (n + l + fwd 1) - u (n + l)‖) := by
  have mem : ∀ x y : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      ((x, y) : Plane) ∈ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 := fun x y a b c d =>
    Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨a, b⟩, Finset.mem_Icc.2 ⟨c, d⟩⟩
  have h1 : ‖u (n + (a, 0)) - u n‖ ≤
      ‖u (n + (min a 0, 0) + fwd 0) - u (n + (min a 0, 0))‖ := by
    obtain rfl | rfl | rfl : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    · have e : n + (min (-1) 0, (0 : ℤ)) + fwd 0 = n := by ext <;> simp [fwd]
      have e' : n + (min (-1) 0, (0 : ℤ)) = n + (-1, 0) := by norm_num
      rw [e, e', norm_sub_rev]
    · have e : n + ((0 : ℤ), (0 : ℤ)) = n := by ext <;> simp
      rw [e, sub_self, norm_zero]
      exact norm_nonneg _
    · have e : n + (min 1 0, (0 : ℤ)) = n := by ext <;> simp
      have e' : n + ((1 : ℤ), (0 : ℤ)) = n + fwd 0 := by ext <;> simp [fwd]
      rw [e, e']
  have h2 : ‖u (n + (a, b)) - u (n + (a, 0))‖ ≤
      ‖u (n + (a, min b 0) + fwd 1) - u (n + (a, min b 0))‖ := by
    obtain rfl | rfl | rfl : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    · have e : n + (a, min (-1) 0) + fwd 1 = n + (a, 0) := by
        ext <;> simp [fwd]
      have e' : n + (a, min (-1 : ℤ) 0) = n + (a, -1) := by norm_num
      rw [e, e', norm_sub_rev]
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
    · have e : n + (a, min (1 : ℤ) 0) = n + (a, 0) := by norm_num
      have e' : n + (a, (1 : ℤ)) = n + (a, 0) + fwd 1 := by
        ext <;> simp [fwd]
      rw [e, e']
  have s1 := Finset.single_le_sum (f := fun l => ‖u (n + l + fwd 0) - u (n + l)‖)
    (fun _ _ => norm_nonneg _)
    (mem (min a 0) 0 (by omega) (by omega) (by norm_num) (by norm_num))
  have s2 := Finset.single_le_sum (f := fun l => ‖u (n + l + fwd 1) - u (n + l)‖)
    (fun _ _ => norm_nonneg _) (mem a (min b 0) ha.1 ha.2 (by omega) (by omega))
  rw [Finset.sum_add_distrib]
  have tri := norm_sub_le_norm_sub_add_norm_sub (u (n + (a, b))) (u (n + (a, 0))) (u n)
  linarith

/-- The second line of (27.2) [eq:P11]. -/
theorem interp_deriv : ∃ C : ℝ, 0 < C ∧ ∀ δ α t t' : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ α → α ≤ 2 →
    ∀ e : ℂ, ‖e‖ = 1 → ∀ f : Plane → ℂ, f.support.Finite →
    DualLe δ 1 0 (latHelm δ α f) t → DualLe δ 1 0 (latDeriv δ e f) t' →
    PlaneDualLe 1 (derivPair e (interp δ f)) (C * (t' + t + δ * Real.sqrt (h1Sq δ 1 0 f))) := by
  obtain ⟨C2, hC2, hsec⟩ := interp_second
  set W := Real.exp 6 ^ 2 with hW
  have hW0 : 0 < W := by positivity
  set K3 := 4 * (162 * W * 2) + 17 * W with hK3
  have hK30 : 0 < K3 := by positivity
  set C := 108 * W * C2 + Real.sqrt K3 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun δ α t t' hδ hδ1 hα hα2 e he f hf hd hd' => ?_⟩
  have ht := hd.1
  have ht' := hd'.1
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := interp_h1_nonneg δ f
  set E := δ * Real.sqrt E2 with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  refine ⟨mul_nonneg hC0.le (add_nonneg (add_nonneg ht' ht) hEn), fun v hv hc => ?_⟩
  set P := (planeH1 (- 1) v).toReal with hP
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  obtain ⟨i0, hV0, hV1⟩ := interp_test_norm hv hc
  rw [← hP] at hV0 hV1
  obtain ⟨a, b₁, b₂, m, afin, -, hA, -, -, -, -, ham, -, msum, asum⟩ :=
    interp_test hδ hδ1 hv hc
  have cv : Continuous v := hv.continuous
  have msum' : ∀ S : Finset Plane, ∑ n ∈ S, (m n / wgt δ n) ^ 2 ≤ 162 * W * 2 * P := by
    intro S
    refine (msum S).trans ?_
    rw [← hW]
    have := mul_le_mul_of_nonneg_left hV1 (by positivity : 0 ≤ 162 * W)
    linear_combination this
  have asum' : ∀ S : Finset Plane, ∑ n ∈ S, δ ^ 2 * (‖a n‖ / wgt δ n) ^ 2 ≤ W * P := fun S =>
    (asum S).trans (mul_le_mul_of_nonneg_left hV0 hW0.le)
  have hfw := interp_fwd_small
  have neg_small : ∀ j : Fin 2, |(-fwd j).1| ≤ 3 ∧ |(-fwd j).2| ≤ 3 := fun j => by
    fin_cases j <;> simp [fwd]
  set Df := latDeriv δ e f with hDf
  have Dfin : Df.support.Finite := by
    refine interp_fin hf fun n h => ?_
    have h1 : f (n + (1, 0)) = 0 := h _ (by simp) (by simp)
    have h2 : f (n - (1, 0)) = 0 := by
      rw [sub_eq_add_neg]
      exact h _ (by simp) (by simp)
    have h3 : f (n + (0, 1)) = 0 := h _ (by simp) (by simp)
    have h4 : f (n - (0, 1)) = 0 := by
      rw [sub_eq_add_neg]
      exact h _ (by simp) (by simp)
    simp [hDf, latDeriv, h1, h2, h3, h4]
  obtain ⟨Ei, Ee⟩ := interp_E0 hδ Dfin cv hc hA
  have boundG : ‖(δ : ℂ) ^ 2 * ∑' n, Df n * a n‖ ≤ t' * Real.sqrt (K3 * P) :=
    interp_dual_test hδ hδ1 hd' afin ham msum' asum'
  set h₁ : Plane → ℂ := fun n => f (n + fwd 0) - f n with hh1
  set h₂ : Plane → ℂ := fun n => f (n + fwd 1) - f n with hh2
  set d11 : Plane → ℂ := fun n => f (n + fwd 0 + fwd 0) - f (n + fwd 0) - f (n + fwd 0) + f n
    with hd11
  set d12 : Plane → ℂ := fun n => f (n + fwd 0 + fwd 1) - f (n + fwd 0) - f (n + fwd 1) + f n
    with hd12
  set d22 : Plane → ℂ := fun n => f (n + fwd 1 + fwd 1) - f (n + fwd 1) - f (n + fwd 1) + f n
    with hd22
  set G : Plane → ℝ := fun n => ‖d11 n‖ + ‖d12 n‖ + ‖d22 n‖ with hG
  set L : Finset Plane := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1 with hL
  set W2 : Plane → ℝ := fun n => ∑ l ∈ L, G (n + l) with hW2
  have G0 : ∀ n, 0 ≤ G n := fun n => by positivity
  have W20 : ∀ n, 0 ≤ W2 n := fun n => Finset.sum_nonneg fun l _ => G0 _
  have P1 : ∀ (n : Plane) (x y : ℤ), (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ y ∧ y ≤ 1) →
      ‖h₁ (n + (x, y)) - h₁ n‖ ≤ W2 n := by
    intro n x y hx hy
    refine (interp_path h₁ n hx hy).trans (Finset.sum_le_sum fun l _ => ?_)
    have e1 : h₁ (n + l + fwd 0) - h₁ (n + l) = d11 (n + l) := by
      simp only [hh1, hd11]
      ring
    have e2 : h₁ (n + l + fwd 1) - h₁ (n + l) = d12 (n + l) := by
      simp only [hh1, hd12]
      rw [add_right_comm (n + l) (fwd 1)]
      ring
    rw [e1, e2]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have P2 : ∀ (n : Plane) (x y : ℤ), (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ y ∧ y ≤ 1) →
      ‖h₂ (n + (x, y)) - h₂ n‖ ≤ W2 n := by
    intro n x y hx hy
    refine (interp_path h₂ n hx hy).trans (Finset.sum_le_sum fun l _ => ?_)
    have e1 : h₂ (n + l + fwd 0) - h₂ (n + l) = d12 (n + l) := by
      simp only [hh2, hd12]
      ring
    have e2 : h₂ (n + l + fwd 1) - h₂ (n + l) = d22 (n + l) := by
      simp only [hh2, hd22]
      ring
    rw [e1, e2]
    simp only [hG]
    linarith [norm_nonneg (d11 (n + l))]
  have four : ∀ u : Plane → ℂ, (∀ (n : Plane) (x y : ℤ), (-1 ≤ x ∧ x ≤ 1) →
      (-1 ≤ y ∧ y ≤ 1) → ‖u (n + (x, y)) - u n‖ ≤ W2 n) → ∀ (n : Plane) (x1 y1 x2 y2 x3 y3 : ℤ),
      (-1 ≤ x1 ∧ x1 ≤ 1) → (-1 ≤ y1 ∧ y1 ≤ 1) → (-1 ≤ x2 ∧ x2 ≤ 1) → (-1 ≤ y2 ∧ y2 ≤ 1) →
      (-1 ≤ x3 ∧ x3 ≤ 1) → (-1 ≤ y3 ∧ y3 ≤ 1) →
      ‖2 * u (n + (x1, y1)) - u (n + (x2, y2)) - u (n + (x3, y3))‖ ≤ 4 * W2 n := by
    intro u hu n x1 y1 x2 y2 x3 y3 a1 b1 a2 b2 a3 b3
    have e : 2 * u (n + (x1, y1)) - u (n + (x2, y2)) - u (n + (x3, y3)) =
        2 * (u (n + (x1, y1)) - u n) - (u (n + (x2, y2)) - u n) -
          (u (n + (x3, y3)) - u n) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, Complex.norm_two]
    linarith [hu n x1 y1 a1 b1, hu n x2 y2 a2 b2, hu n x3 y3 a3 b3]
  set Bn : Plane → ℝ := fun n => 4 * W2 n / δ with hBn
  set I := interp δ f with hI
  set E0D : ℂ → ℂ := fun z => Df (⌊(z.re + δ / 2) / δ⌋, ⌊(z.im + δ / 2) / δ⌋) with hE0D
  have ee : e = e.re • (1 : ℂ) + e.im • Complex.I := by
    apply Complex.ext <;> simp
  have hb : ∀ᵐ z : ℂ, ∀ n, z ∈ cellQ[δ, 0, n] → ‖fderiv ℝ I z e - E0D z‖ ≤ Bn n := by
    filter_upwards [interp_ae hδ] with z hz n hcell
    obtain ⟨f1, f2⟩ := interp_cell_floor hδ n hcell
    obtain ⟨c1, c2, c3, c4, ne⟩ := hz n f1 f2
    have H := interp_hasFDerivAt f n c1 c2 c3 c4
    have app : ∀ u w : ℂ,
        (δ⁻¹ • (Complex.reCLM.smulRight u + Complex.imCLM.smulRight w) : ℂ →L[ℝ] ℂ) e =
          ((δ⁻¹ : ℝ) : ℂ) * ((e.re : ℂ) * u + (e.im : ℂ) * w) := by
      intro u w
      simp [Complex.real_smul]
      ring
    have dv : ∃ p q : ℤ, (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) ∧ fderiv ℝ I z e =
        ((δ⁻¹ : ℝ) : ℂ) * ((e.re : ℂ) * h₁ (n + (0, p)) + (e.im : ℂ) * h₂ (n + (q, 0))) := by
      have z0 : n + ((0 : ℤ), (0 : ℤ)) = n := by ext <;> simp
      have z1 : n + ((0 : ℤ), (1 : ℤ)) = n + fwd 1 := by ext <;> simp [fwd]
      have z2 : n + ((1 : ℤ), (0 : ℤ)) = n + fwd 0 := by ext <;> simp [fwd]
      rcases lt_or_gt_of_ne ne with h | h
      · refine ⟨0, 1, Or.inl rfl, Or.inr rfl, ?_⟩
        rw [(H.1 h).fderiv, app, z0, z2]
      · refine ⟨1, 0, Or.inr rfl, Or.inl rfl, ?_⟩
        rw [(H.2 h).fderiv, app, z0, z1]
        simp only [hh1, hh2]
        rw [add_right_comm n (fwd 1)]
    obtain ⟨p, q, hp, hq, dv⟩ := dv
    have key := interp_floor_half hδ
    obtain ⟨k1, hk1, e1⟩ : ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ ⌊(z.re + δ / 2) / δ⌋ = n.1 + k := by
      rcases key z.re with h | h
      · exact ⟨0, Or.inl rfl, by rw [h, f1, add_zero]⟩
      · exact ⟨1, Or.inr rfl, by rw [h, f1]⟩
    obtain ⟨k2, hk2, e2⟩ : ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ ⌊(z.im + δ / 2) / δ⌋ = n.2 + k := by
      rcases key z.im with h | h
      · exact ⟨0, Or.inl rfl, by rw [h, f2, add_zero]⟩
      · exact ⟨1, Or.inr rfl, by rw [h, f2]⟩
    have ev : E0D z = Df (n + (k1, k2)) := by
      simp only [hE0D, e1, e2]
      rfl
    have Dfv : ∀ j : Plane, Df j = ((1 / (2 * δ) : ℝ) : ℂ) *
        ((e.re : ℂ) * (h₁ j + h₁ (j - fwd 0)) + (e.im : ℂ) * (h₂ j + h₂ (j - fwd 1))) := by
      intro j
      have u0 : ((1, 0) : Plane) = fwd 0 := rfl
      have u1 : ((0, 1) : Plane) = fwd 1 := rfl
      simp only [hDf, latDeriv, hh1, hh2, sub_add_cancel, u0, u1]
      ring
    have s1 : n + (k1, k2) - fwd 0 = n + (k1 - 1, k2) := by
      ext
      · simp [fwd]
        ring
      · simp [fwd]
    have s2 : n + (k1, k2) - fwd 1 = n + (k1, k2 - 1) := by
      ext
      · simp [fwd]
      · simp [fwd]
        ring
    have diff : fderiv ℝ I z e - E0D z = ((1 / (2 * δ) : ℝ) : ℂ) *
        ((e.re : ℂ) * (2 * h₁ (n + (0, p)) - h₁ (n + (k1, k2)) - h₁ (n + (k1 - 1, k2))) +
          (e.im : ℂ) * (2 * h₂ (n + (q, 0)) - h₂ (n + (k1, k2)) - h₂ (n + (k1, k2 - 1)))) := by
      rw [dv, ev, Dfv, s1, s2]
      push_cast
      ring
    have q1 := four h₁ P1 n 0 p k1 k2 (k1 - 1) k2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have q2 := four h₂ P2 n q 0 k1 k2 k1 (k2 - 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have er : ‖(e.re : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← he]
      exact Complex.abs_re_le_norm e
    have ei : ‖(e.im : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← he]
      exact Complex.abs_im_le_norm e
    rw [diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have t1 := mul_le_mul er q1 (norm_nonneg _) zero_le_one
    have t2 := mul_le_mul ei q2 (norm_nonneg _) zero_le_one
    rw [← norm_mul, one_mul] at t1 t2
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add t1 t2))
      (by positivity)).trans (le_of_eq ?_)
    simp only [hBn]
    field_simp
    ring
  set B := C2 * (t + E) with hB
  have hB0 : 0 ≤ B := mul_nonneg hC2.le (add_nonneg ht hEn)
  have dfin : ∀ i j : Fin 2, (fun n => f (n + fwd i + fwd j) - f (n + fwd i) - f (n + fwd j) +
      f n).support.Finite := by
    intro i j
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h3 : f (n + fwd i + fwd j) = 0 := by
      rw [add_assoc]
      refine h _ ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp [fwd]
    simp [h0, h3, h _ (hfw i).1 (hfw i).2, h _ (hfw j).1 (hfw j).2]
  have s11 : Summable fun n => (wgt δ n * ‖d11 n‖) ^ 2 := interp_sqs δ (dfin 0 0)
  have s12 : Summable fun n => (wgt δ n * ‖d12 n‖) ^ 2 := interp_sqs δ (dfin 0 1)
  have s22 : Summable fun n => (wgt δ n * ‖d22 n‖) ^ 2 := interp_sqs δ (dfin 1 1)
  have Gpt : ∀ n, (wgt δ n * G n) ^ 2 ≤ 3 * ((wgt δ n * ‖d11 n‖) ^ 2 +
      (wgt δ n * ‖d12 n‖) ^ 2 + (wgt δ n * ‖d22 n‖) ^ 2) := by
    intro n
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := ![‖d11 n‖, ‖d12 n‖, ‖d22 n‖])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.card_univ,
      Fintype.card_fin] at h
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (wgt δ n))
    simp only [hG]
    linear_combination this
  have sG : Summable fun n => (wgt δ n * G n) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) Gpt (((s11.add s12).add s22).mul_left 3)
  have SG : ∑' n, (wgt δ n * G n) ^ 2 ≤ 9 * B ^ 2 := by
    refine (sG.tsum_le_tsum Gpt (((s11.add s12).add s22).mul_left 3)).trans ?_
    rw [tsum_mul_left, (s11.add s12).tsum_add s22, s11.tsum_add s12]
    have a1 : ∑' n, (wgt δ n * ‖d11 n‖) ^ 2 ≤ B ^ 2 := hsec δ α t hδ hδ1 hα hα2 f hf hd 0 0
    have a2 : ∑' n, (wgt δ n * ‖d12 n‖) ^ 2 ≤ B ^ 2 := hsec δ α t hδ hδ1 hα hα2 f hf hd 0 1
    have a3 : ∑' n, (wgt δ n * ‖d22 n‖) ^ 2 ≤ B ^ 2 := hsec δ α t hδ hδ1 hα hα2 f hf hd 1 1
    linear_combination 3 * a1 + 3 * a2 + 3 * a3
  have Lsmall : ∀ l ∈ L, |l.1| ≤ 3 ∧ |l.2| ≤ 3 := by
    intro l hl
    simp only [hL, Finset.mem_product, Finset.mem_Icc] at hl
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
  have Lcard : L.card = 9 := by simp [hL]
  set X : Plane → ℂ := fun n => (G n : ℂ) with hX
  have Xn : ∀ n, ‖X n‖ = G n := fun n => by
    rw [hX, Complex.norm_real, Real.norm_of_nonneg (G0 n)]
  have Xfin : X.support.Finite := by
    refine interp_fin hf fun n h => ?_
    have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
    have h1 : ∀ i : Fin 2, f (n + fwd i) = 0 := fun i => h _ (hfw i).1 (hfw i).2
    have h2 : ∀ i j : Fin 2, f (n + fwd i + fwd j) = 0 := fun i j => by
      rw [add_assoc]
      refine h _ ?_ ?_ <;> fin_cases i <;> fin_cases j <;> simp [fwd]
    simp [hX, hG, hd11, hd12, hd22, h0, h1, h2]
  have sl : ∀ l : Plane, Summable (fun n => (wgt δ n * G (n + l)) ^ 2) := by
    intro l
    have := interp_sqs δ (interp_shift_fin Xfin l)
    simpa only [Xn] using this
  have Sl : ∀ l ∈ L, ∑' n, (wgt δ n * G (n + l)) ^ 2 ≤ W * (9 * B ^ 2) := by
    intro l hl
    have h := interp_sq_shift hδ hδ1 Xfin l (Lsmall l hl).1 (Lsmall l hl).2
    simp only [Xn] at h
    exact h.trans (mul_le_mul_of_nonneg_left SG hW0.le)
  have Wpt : ∀ n, (wgt δ n * W2 n) ^ 2 ≤ 9 * ∑ l ∈ L, (wgt δ n * G (n + l)) ^ 2 := by
    intro n
    have h := sq_sum_le_card_mul_sum_sq (s := L) (f := fun l => wgt δ n * G (n + l))
    rw [Lcard, ← Finset.mul_sum] at h
    exact_mod_cast h
  have sR : Summable fun n => 9 * ∑ l ∈ L, (wgt δ n * G (n + l)) ^ 2 :=
    (summable_sum fun l _ => sl l).mul_left 9
  have sW : Summable fun n => (wgt δ n * W2 n) ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) Wpt sR
  have SW : ∑' n, (wgt δ n * W2 n) ^ 2 ≤ 729 * W * B ^ 2 := by
    refine (sW.tsum_le_tsum Wpt sR).trans ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum fun l _ => sl l]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum Sl) (by norm_num)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Lcard]
    simp
    ring
  have eB : ∀ n, (wgt δ n * Bn n) ^ 2 = 16 / δ ^ 2 * (wgt δ n * W2 n) ^ 2 := fun n => by
    simp only [hBn]
    ring
  have sB : Summable fun n => (wgt δ n * Bn n) ^ 2 :=
    (sW.mul_left (16 / δ ^ 2)).congr fun n => (eB n).symm
  have SB : ∑' n, (wgt δ n * Bn n) ^ 2 ≤ 16 / δ ^ 2 * (729 * W * B ^ 2) := by
    rw [tsum_congr eB, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left SW (by positivity)
  have E0m : Measurable E0D := by
    refine (measurable_of_countable Df).comp (Measurable.prodMk ?_ ?_)
    · exact Int.measurable_floor.comp ((Complex.measurable_re.add_const _).div_const _)
    · exact Int.measurable_floor.comp ((Complex.measurable_im.add_const _).div_const _)
  have wm : AEStronglyMeasurable (fun z => fderiv ℝ I z e - E0D z) :=
    (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable.sub E0m.aestronglyMeasurable
  obtain ⟨wi, wle⟩ := interp_cells_bound hδ hδ1 wm sB hb
  have rest : ‖∫ z, (fderiv ℝ I z e - E0D z) * v z‖ ≤ 108 * W * B * Real.sqrt P := by
    have h := interp_pair wm wi cv i0
    refine h.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt hV0) (Real.sqrt_nonneg _)
      (by positivity))
    have h2 : ∫ z, (planeW z * ‖fderiv ℝ I z e - E0D z‖) ^ 2 ≤ (108 * W * B) ^ 2 := by
      refine wle.trans ?_
      rw [← hW]
      refine (mul_le_mul_of_nonneg_left SB (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))
  have split : derivPair e I v = (∫ z, (fderiv ℝ I z e - E0D z) * v z) +
      (δ : ℂ) ^ 2 * ∑' n, Df n * a n := by
    have i1 := (interp_integrable hδ hf cv hc e).1
    have E0v : ∫ z, E0D z * v z = (δ : ℂ) ^ 2 * ∑' n, Df n * a n := by
      rw [Ee, ← tsum_mul_left]
      exact tsum_congr fun n => by ring
    rw [← E0v, ← integral_add]
    · unfold derivPair
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    · refine (i1.sub Ei).congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]
      ring
    · exact Ei
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add rest boundG).trans ?_)
  rw [Real.sqrt_mul hK30.le, hC, hB]
  have q0 := Real.sqrt_nonneg P
  have q3 := Real.sqrt_nonneg K3
  have r1 : 0 ≤ W * C2 * t' * Real.sqrt P :=
    mul_nonneg (mul_nonneg (mul_nonneg hW0.le hC2.le) ht') q0
  have r2 : 0 ≤ Real.sqrt K3 * Real.sqrt P * (t + E) :=
    mul_nonneg (mul_nonneg q3 q0) (add_nonneg ht hEn)
  linear_combination 108 * r1 + r2

/-! ### The exact blocks -/

/-- Cauchy-Schwarz for the pairing of two finitely supported lattice functions. -/
private lemma interp_wcs2 (δ : ℝ) {X Y : Plane → ℂ} (hX : X.support.Finite)
    (hY : Y.support.Finite) :
    ‖∑' n, star (X n) * Y n‖ ≤ Real.sqrt (∑' n, (wgt δ n * ‖X n‖) ^ 2) *
      Real.sqrt (∑' n, (‖Y n‖ / wgt δ n) ^ 2) := by
  have sY : Summable fun n => (‖Y n‖ / wgt δ n) ^ 2 :=
    summable_of_hasFiniteSupport (hY.subset fun n hn h => hn (by simp [h]))
  obtain ⟨s, h⟩ := interp_wcs (δ := δ) hX (m := fun n => ‖Y n‖)
    (B := ∑' n, (‖Y n‖ / wgt δ n) ^ 2) fun S => sY.sum_le_tsum S fun _ _ => sq_nonneg _
  have e : ∀ n, ‖star (X n) * Y n‖ = ‖X n‖ * ‖Y n‖ := fun n => by rw [norm_mul, norm_star]
  exact (norm_tsum_le_tsum_norm (s.congr fun n => (e n).symm)).trans
    ((tsum_congr e).trans_le h)

/-- A dual bound in the weight with squared mass `1 + α²`, `α ≤ 2`, gives one with mass `1`. -/
private lemma interp_dualLe_zero {δ α t : ℝ} {g : Plane → ℂ} (hα : 0 ≤ α) (hα2 : α ≤ 2)
    (h : DualLe δ 1 α g t) : DualLe δ 1 0 g (Real.sqrt 5 * t) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h.1, fun φ hφ => (h.2 φ hφ).trans ?_⟩
  have hh : h1Sq δ (-1) α φ ≤ 5 * h1Sq δ (-1) 0 φ := by
    have a : 0 ≤ l2Sq δ (-1) φ := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
    have b : 0 ≤ ∑' n, ∑ j, ‖(wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * φ (n + fwd j) -
        (wgt δ n ^ (-1 : ℤ) : ℝ) * φ n‖ ^ 2 :=
      tsum_nonneg fun n => Finset.sum_nonneg fun j _ => sq_nonneg _
    have c : α ^ 2 ≤ 4 := by nlinarith
    have d := mul_le_mul_of_nonneg_right c a
    unfold h1Sq
    linear_combination d + 4 * b
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) h.1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
  ring

private lemma interp_dualLe_add {δ α t s : ℝ} {g R g' : Plane → ℂ} (h : DualLe δ 1 α g t)
    (hR : DualLe δ 1 α R s) (e : ∀ n, g' n = g n + R n) : DualLe δ 1 α g' (t + s) := by
  refine ⟨add_nonneg h.1 hR.1, fun φ hφ => ?_⟩
  have sm : ∀ w : Plane → ℂ, Summable fun n => star (w n) * φ n := fun w =>
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have es : ∑' n, star (g' n) * φ n =
      (∑' n, star (g n) * φ n) + ∑' n, star (R n) * φ n := by
    rw [← (sm g).tsum_add (sm R)]
    exact tsum_congr fun n => by rw [e, star_add, add_mul]
  rw [es, mul_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 φ hφ) (hR.2 φ hφ))

private lemma interp_dualLe_smul {δ α t : ℝ} {g : Plane → ℂ} (h : DualLe δ 1 α g t) (c : ℂ) :
    DualLe δ 1 α (fun n => c * g n) (‖c‖ * t) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun φ hφ => ?_⟩
  have es : ∑' n, star (c * g n) * φ n = star c * ∑' n, star (g n) * φ n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [star_mul', mul_assoc]
  rw [es, mul_left_comm, norm_mul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 φ hφ) (norm_nonneg _)

/-- The two lattice norms of a test function which bound its mass and its differences. -/
private lemma interp_test_lat {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {φ : Plane → ℂ}
    (hφ : φ.support.Finite) :
    δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2 ≤ h1Sq δ (-1) 0 φ ∧
    ∀ j : Fin 2, ∑' n, (‖φ (n + fwd j) - φ n‖ / wgt δ n) ^ 2 ≤ 8 * h1Sq δ (-1) 0 φ := by
  set D : Fin 2 → Plane → ℂ := fun j n =>
    (wgt δ (n + fwd j) ^ (-1 : ℤ) : ℝ) * φ (n + fwd j) - (wgt δ n ^ (-1 : ℤ) : ℝ) * φ n with hD
  have zp : ∀ n : Plane, wgt δ n ^ (-1 : ℤ) = (wgt δ n)⁻¹ := fun n => zpow_neg_one _
  have hfin : ∀ j : Fin 2, Summable fun n => ‖D j n‖ ^ 2 := by
    intro j
    refine summable_of_hasFiniteSupport ((hφ.union (interp_shift_fin hφ (fwd j))).subset
      fun n hn => ?_)
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by simp [hD, h.1, h.2])
  have sq : Summable fun n => (‖φ n‖ / wgt δ n) ^ 2 :=
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have eq : h1Sq δ (-1) 0 φ = δ ^ 2 * (∑' n, (‖φ n‖ / wgt δ n) ^ 2) +
      ∑ j : Fin 2, ∑' n, ‖D j n‖ ^ 2 := by
    have e : l2Sq δ (-1) φ = δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2 := by
      unfold l2Sq
      congr 1
      exact tsum_congr fun n => by rw [zp, inv_mul_eq_div]
    unfold h1Sq
    rw [show (1 + (0 : ℝ) ^ 2) = 1 by norm_num, one_mul, e,
      Summable.tsum_finsetSum fun j _ => hfin j]
  have D0 : ∀ j : Fin 2, 0 ≤ ∑' n, ‖D j n‖ ^ 2 := fun j => tsum_nonneg fun _ => sq_nonneg _
  have q0 : 0 ≤ δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2 :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  refine ⟨?_, fun j => ?_⟩
  · rw [eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => D0 j)
  have sq' : Summable fun n => (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2 :=
    (Equiv.addRight (fwd j)).summable_iff.2 sq
  have eq' : ∑' n, (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2 = ∑' n, (‖φ n‖ / wgt δ n) ^ 2 :=
    (Equiv.addRight (fwd j)).tsum_eq (fun n => (‖φ n‖ / wgt δ n) ^ 2)
  have pt : ∀ n, (‖φ (n + fwd j) - φ n‖ / wgt δ n) ^ 2 ≤
      2 * ‖D j n‖ ^ 2 + 8 * δ ^ 2 * (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) ^ 2 := by
    intro n
    have w0 := interp_wgt_pos δ n
    have w1 := interp_wgt_pos δ (n + fwd j)
    have e : (((wgt δ n)⁻¹ : ℝ) : ℂ) * (φ (n + fwd j) - φ n) =
        D j n + (((wgt δ n)⁻¹ - (wgt δ (n + fwd j))⁻¹ : ℝ) : ℂ) * φ (n + fwd j) := by
      simp only [hD, zp]
      push_cast
      ring
    have e1 : ‖φ (n + fwd j) - φ n‖ / wgt δ n =
        ‖(((wgt δ n)⁻¹ : ℝ) : ℂ) * (φ (n + fwd j) - φ n)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 w0.le), inv_mul_eq_div]
    have b2 : ‖(((wgt δ n)⁻¹ - (wgt δ (n + fwd j))⁻¹ : ℝ) : ℂ) * φ (n + fwd j)‖ ≤
        2 * δ * (‖φ (n + fwd j)‖ / wgt δ (n + fwd j)) := by
      have hb : |(wgt δ n)⁻¹ - (wgt δ (n + fwd j))⁻¹| ≤ 2 * δ / wgt δ (n + fwd j) := by
        have h := interp_wdiff hδ1 n (fwd j) (interp_norm_latPt_fwd hδ.le j)
        rw [inv_sub_inv w0.ne' w1.ne', abs_div, abs_of_pos (mul_pos w0 w1),
          div_le_iff₀ (mul_pos w0 w1)]
        refine h.trans (le_of_eq ?_)
        field_simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (le_of_eq (by ring))
    rw [e1, e]
    refine (interp_sq_add _ _).trans ?_
    have c2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
    linear_combination 2 * c2
  have sl : Summable fun n => (‖φ (n + fwd j) - φ n‖ / wgt δ n) ^ 2 := by
    refine summable_of_hasFiniteSupport ((hφ.union (interp_shift_fin hφ (fwd j))).subset
      fun n hn => ?_)
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hn (by simp [h.1, h.2])
  refine (sl.tsum_le_tsum pt (((hfin j).mul_left 2).add (sq'.mul_left _))).trans ?_
  rw [((hfin j).mul_left 2).tsum_add (sq'.mul_left _), tsum_mul_left, tsum_mul_left, eq', eq]
  have h1 := Finset.single_le_sum (f := fun j => ∑' n, ‖D j n‖ ^ 2) (fun j _ => D0 j)
    (Finset.mem_univ j)
  have h2 : 0 ≤ ∑ j : Fin 2, ∑' n, ‖D j n‖ ^ 2 := Finset.sum_nonneg fun j _ => D0 j
  linear_combination 2 * h1 + 6 * h2

/-- The difference of the model operator and the block `B` has a small dual norm. -/
private lemma interp_rest_B {δ c1 c2 d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : |c1| ≤ 2)
    (h2 : |c2| ≤ 2) (hd : |d| ≤ 4 * δ ^ 2) {f : Plane → ℂ} (hf : f.support.Finite) :
    DualLe δ 1 0 (fun n => (c1 : ℂ) * (2 * f n - f (n + fwd 0) - f (n - fwd 0)) +
        (c2 : ℂ) * (2 * f n - f (n + fwd 1) - f (n - fwd 1)) + (d : ℂ) * f n)
      ((4 * Real.sqrt (2 + 8 * Real.exp 6 ^ 2) * Real.sqrt 8 + 4) *
        (δ * Real.sqrt (h1Sq δ 1 0 f))) := by
  set CD := 2 + 8 * Real.exp 6 ^ 2 with hCD
  have hCD0 : 0 < CD := by positivity
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := interp_h1_nonneg δ f
  set E := δ * Real.sqrt E2 with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  refine ⟨mul_nonneg (by positivity) hEn, fun φ hφ => ?_⟩
  set H := h1Sq δ (-1) 0 φ with hH
  obtain ⟨hmass, hdiff⟩ := interp_test_lat hδ hδ1 hφ
  rw [← hH] at hmass hdiff
  have sm : ∀ w : Plane → ℂ, Summable fun n => star (w n) * φ n := fun w =>
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have dfin : ∀ j : Fin 2, (fun n => f (n + fwd j) - f n).support.Finite := fun j =>
    interp_fin hf fun n h => by
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      simp [h0, h _ (interp_fwd_small j).1 (interp_fwd_small j).2]
  set Δ : Fin 2 → Plane → ℂ := fun j n => 2 * f n - f (n + fwd j) - f (n - fwd j) with hΔ
  have bΔ : ∀ j : Fin 2, δ ^ 2 * ‖∑' n, star (Δ j n) * φ n‖ ≤
      E * Real.sqrt CD * Real.sqrt 8 * Real.sqrt H := by
    intro j
    set u : Plane → ℂ := fun n => star (f (n + fwd j) - f n) with hu
    have ufin : u.support.Finite := (dfin j).subset fun n hn h => hn (by
      simp only [hu, h, star_zero])
    have sbp : ∑' n, star (Δ j n) * φ n =
        ∑' n, star (f (n + fwd j) - f n) * (φ (n + fwd j) - φ n) := by
      rw [interp_sbp ufin φ (fwd j), ← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [← neg_mul]
      congr 1
      simp only [hu, hΔ, sub_add_cancel, ← star_sub, ← star_neg]
      congr 1
      ring
    have gfin : (fun n => φ (n + fwd j) - φ n).support.Finite := by
      refine ((interp_shift_fin hφ (fwd j)).union hφ).subset fun n hn => ?_
      by_contra h
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
      exact hn (by simp [h.1, h.2])
    rw [sbp]
    have cs := interp_wcs2 δ (dfin j) gfin
    have a1 : ∑' n, (wgt δ n * ‖f (n + fwd j) - f n‖) ^ 2 ≤ CD * E2 :=
      interp_diff_le hδ hδ1 hf j
    have a2 := hdiff j
    refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul (Real.sqrt_le_sqrt a1)
      (Real.sqrt_le_sqrt a2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (sq_nonneg _)).trans ?_
    rw [Real.sqrt_mul hCD0.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have q : 0 ≤ E * Real.sqrt CD * Real.sqrt 8 * Real.sqrt H :=
      mul_nonneg (mul_nonneg (mul_nonneg hEn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_right hδ1 q
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (one_mul _)))
    simp only [hE]
    ring
  have bm : δ ^ 2 * ‖∑' n, star (f n) * φ n‖ ≤ Real.sqrt E2 * Real.sqrt H := by
    have cs := interp_wcs2 δ hf hφ
    have a1 : Real.sqrt (δ ^ 2 * ∑' n, (wgt δ n * ‖f n‖) ^ 2) ≤ Real.sqrt E2 :=
      Real.sqrt_le_sqrt (interp_l2_le_h1 δ f)
    have a2 : Real.sqrt (δ ^ 2 * ∑' n, (‖φ n‖ / wgt δ n) ^ 2) ≤ Real.sqrt H :=
      Real.sqrt_le_sqrt hmass
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le] at a1 a2
    refine (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul a1 a2 (mul_nonneg hδ.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    ring
  have es : ∑' n, star ((c1 : ℂ) * (2 * f n - f (n + fwd 0) - f (n - fwd 0)) +
        (c2 : ℂ) * (2 * f n - f (n + fwd 1) - f (n - fwd 1)) + (d : ℂ) * f n) * φ n =
      (c1 : ℂ) * (∑' n, star (Δ 0 n) * φ n) + (c2 : ℂ) * (∑' n, star (Δ 1 n) * φ n) +
        (d : ℂ) * ∑' n, star (f n) * φ n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((sm (Δ 0)).mul_left _).tsum_add ((sm (Δ 1)).mul_left _),
      ← (((sm (Δ 0)).mul_left _).add ((sm (Δ 1)).mul_left _)).tsum_add ((sm f).mul_left _)]
    refine tsum_congr fun n => ?_
    have sr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
    simp only [hΔ, star_add, star_mul', sr]
    ring
  have nr : ∀ (r : ℝ) (w : ℂ), ‖(r : ℂ) * w‖ = |r| * ‖w‖ := fun r w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [es, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  set x1 := ‖∑' n, star (Δ 0 n) * φ n‖ with hx1
  set x2 := ‖∑' n, star (Δ 1 n) * φ n‖ with hx2
  set x3 := ‖∑' n, star (f n) * φ n‖ with hx3
  have tri : ‖(c1 : ℂ) * (∑' n, star (Δ 0 n) * φ n) + (c2 : ℂ) * (∑' n, star (Δ 1 n) * φ n) +
      (d : ℂ) * ∑' n, star (f n) * φ n‖ ≤ 2 * x1 + 2 * x2 + 4 * δ ^ 2 * x3 := by
    refine norm_add₃_le.trans ?_
    rw [nr, nr, nr]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left tri (sq_nonneg _)).trans ?_
  have b0 := bΔ 0
  have b1 := bΔ 1
  have b3 : δ ^ 2 * (δ ^ 2 * x3) ≤ E * Real.sqrt H := by
    have a := mul_le_mul_of_nonneg_left bm (sq_nonneg δ)
    have q : 0 ≤ E * Real.sqrt H := mul_nonneg hEn (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_right hδ1 q
    refine a.trans (le_trans (le_of_eq ?_) (this.trans (le_of_eq (one_mul _))))
    simp only [hE]
    ring
  linear_combination 2 * b0 + 2 * b1 + 4 * b3

/-- The difference of the centered difference and the block `C` has a small dual norm. -/
private lemma interp_rest_C {δ k1 k2 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : |k1| ≤ 1 / 2)
    (h2 : |k2| ≤ 1 / 2) {f : Plane → ℂ} (hf : f.support.Finite) :
    DualLe δ 1 0 (fun n => (k1 : ℂ) * (f (n + fwd 0) - f (n - fwd 0)) +
        (k2 : ℂ) * (f (n + fwd 1) - f (n - fwd 1)))
      (Real.sqrt ((2 + 2 * Real.exp 6 ^ 2) * (2 + 8 * Real.exp 6 ^ 2)) *
        (δ * Real.sqrt (h1Sq δ 1 0 f))) := by
  set CD := 2 + 8 * Real.exp 6 ^ 2 with hCD
  have hCD0 : 0 < CD := by positivity
  set W := Real.exp 6 ^ 2 with hW
  have hW0 : 0 < W := by positivity
  set E2 := h1Sq δ 1 0 f with hE2
  have hE0 : 0 ≤ E2 := interp_h1_nonneg δ f
  set E := δ * Real.sqrt E2 with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  set K := Real.sqrt ((2 + 2 * W) * CD) with hK
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hEn, fun φ hφ => ?_⟩
  set H := h1Sq δ (-1) 0 φ with hH
  obtain ⟨hmass, -⟩ := interp_test_lat hδ hδ1 hφ
  rw [← hH] at hmass
  have sm : ∀ w : Plane → ℂ, Summable fun n => star (w n) * φ n := fun w =>
    summable_of_hasFiniteSupport (hφ.subset fun n hn h => hn (by simp [h]))
  have dfin : ∀ j : Fin 2, (fun n => f (n + fwd j) - f n).support.Finite := fun j =>
    interp_fin hf fun n h => by
      have h0 : f n = 0 := by simpa using h 0 (by simp) (by simp)
      simp [h0, h _ (interp_fwd_small j).1 (interp_fwd_small j).2]
  have neg_small : ∀ j : Fin 2, |(-fwd j).1| ≤ 3 ∧ |(-fwd j).2| ≤ 3 := fun j => by
    fin_cases j <;> simp [fwd]
  set Δ : Fin 2 → Plane → ℂ := fun j n => f (n + fwd j) - f (n - fwd j) with hΔ
  have bΔ : ∀ j : Fin 2, δ ^ 2 * ‖∑' n, star (Δ j n) * φ n‖ ≤ K * E * Real.sqrt H := by
    intro j
    set u : Plane → ℂ := fun n => f (n + fwd j) - f n with hu
    have e : ∀ n, Δ j n = u n + u (n + -fwd j) := by
      intro n
      simp only [hΔ, hu, ← sub_eq_add_neg, sub_add_cancel]
      ring
    have ufin : u.support.Finite := dfin j
    have vfin := interp_shift_fin ufin (-fwd j)
    have Δfin : (Δ j).support.Finite := by
      refine (ufin.union vfin).subset fun n hn => ?_
      by_contra h
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
      exact hn (by rw [e, h.1, h.2, add_zero])
    have su := interp_sqs δ ufin
    have sv := interp_sqs δ vfin
    have a1 : ∑' n, (wgt δ n * ‖u n‖) ^ 2 ≤ CD * E2 := interp_diff_le hδ hδ1 hf j
    have a2 : ∑' n, (wgt δ n * ‖u (n + -fwd j)‖) ^ 2 ≤ W * (CD * E2) :=
      (interp_sq_shift hδ hδ1 ufin (-fwd j) (neg_small j).1 (neg_small j).2).trans
        (mul_le_mul_of_nonneg_left a1 hW0.le)
    have a3 : ∑' n, (wgt δ n * ‖Δ j n‖) ^ 2 ≤ (2 + 2 * W) * CD * E2 := by
      have pt : ∀ n, (wgt δ n * ‖Δ j n‖) ^ 2 ≤
          2 * (wgt δ n * ‖u n‖) ^ 2 + 2 * (wgt δ n * ‖u (n + -fwd j)‖) ^ 2 := by
        intro n
        have h := interp_sq_add (u n) (u (n + -fwd j))
        rw [← e] at h
        have := mul_le_mul_of_nonneg_left h (sq_nonneg (wgt δ n))
        linear_combination this
      refine ((interp_sqs δ Δfin).tsum_le_tsum pt ((su.mul_left 2).add (sv.mul_left 2))).trans ?_
      rw [(su.mul_left 2).tsum_add (sv.mul_left 2), tsum_mul_left, tsum_mul_left]
      linear_combination 2 * a1 + 2 * a2
    have cs := interp_wcs2 δ Δfin hφ
    have c1 := cs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt a3) (Real.sqrt_nonneg _))
    rw [Real.sqrt_mul (by positivity : 0 ≤ (2 + 2 * W) * CD), ← hK] at c1
    have c2 : δ * Real.sqrt (∑' n, (‖φ n‖ / wgt δ n) ^ 2) ≤ Real.sqrt H := by
      have h := Real.sqrt_le_sqrt hmass
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le] at h
    refine (mul_le_mul_of_nonneg_left c1 (sq_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_left c2 (mul_nonneg (Real.sqrt_nonneg
      ((2 + 2 * W) * CD)) hEn)
    refine le_trans (le_of_eq ?_) this
    simp only [hE, hK]
    ring
  have es : ∑' n, star ((k1 : ℂ) * (f (n + fwd 0) - f (n - fwd 0)) +
        (k2 : ℂ) * (f (n + fwd 1) - f (n - fwd 1))) * φ n =
      (k1 : ℂ) * (∑' n, star (Δ 0 n) * φ n) + (k2 : ℂ) * ∑' n, star (Δ 1 n) * φ n := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((sm (Δ 0)).mul_left _).tsum_add ((sm (Δ 1)).mul_left _)]
    refine tsum_congr fun n => ?_
    have sr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
    simp only [hΔ, star_add, star_mul', sr]
    ring
  have nr : ∀ (r : ℝ) (w : ℂ), ‖(r : ℂ) * w‖ = |r| * ‖w‖ := fun r w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [es, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  set x1 := ‖∑' n, star (Δ 0 n) * φ n‖ with hx1
  set x2 := ‖∑' n, star (Δ 1 n) * φ n‖ with hx2
  have tri : ‖(k1 : ℂ) * (∑' n, star (Δ 0 n) * φ n) + (k2 : ℂ) * ∑' n, star (Δ 1 n) * φ n‖ ≤
      1 / 2 * x1 + 1 / 2 * x2 := by
    refine (norm_add_le _ _).trans ?_
    rw [nr, nr]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left tri (sq_nonneg _)).trans ?_
  have b0 := bΔ 0
  have b1 := bΔ 1
  linear_combination (1 / 2 : ℝ) * b0 + (1 / 2 : ℝ) * b1

private lemma interp_dual_mono {s : ℤ} {Λ : (ℂ → ℂ) → ℂ} {t t' : ℝ} (h : PlaneDualLe s Λ t)
    (htt : t ≤ t') : PlaneDualLe s Λ t' :=
  ⟨h.1.trans htt, fun v hv hc =>
    (h.2 v hv hc).trans (mul_le_mul_of_nonneg_right htt (Real.sqrt_nonneg _))⟩

/-- The exact blocks replace the model operators in (27.2) [eq:P11] for `α = |a| ≤ 2`, end of
§27.1 [sub:modes-1]. -/
theorem interp_block : ∃ C : ℝ, 0 < C ∧ ∀ (δ t t' : ℝ) (a : ℝ × ℝ), 0 < δ → δ ≤ 1 / 2 →
    lenR a ≤ 2 → ∀ f : Plane → ℂ, f.support.Finite → DualLe δ 1 (lenR a) (blkB δ a f) t →
    PlaneDualLe 1 (helmPair (lenR a) (interp δ f))
      (C * (t + δ * Real.sqrt (h1Sq δ 1 (lenR a) f))) ∧
    (a ≠ 0 → DualLe δ 1 (lenR a) (blkC δ a f) t' →
      PlaneDualLe 1 (derivPair ⟨a.1 / lenR a, a.2 / lenR a⟩ (interp δ f))
        (C * (t + t' / lenR a + δ * Real.sqrt (h1Sq δ 1 (lenR a) f)))) := by
  obtain ⟨Ch, hCh, helm⟩ := interp_helm
  obtain ⟨Cd, hCd, deriv⟩ := interp_deriv
  set KR := 4 * Real.sqrt (2 + 8 * Real.exp 6 ^ 2) * Real.sqrt 8 + 4 with hKR
  set KC := Real.sqrt ((2 + 2 * Real.exp 6 ^ 2) * (2 + 8 * Real.exp 6 ^ 2)) with hKC
  have hKR0 : 0 ≤ KR := by positivity
  have hKC0 : 0 ≤ KC := Real.sqrt_nonneg _
  refine ⟨(Ch + Cd) * (3 + KR + KC), by positivity,
    fun δ t t' a hδ hδ2 ha f hf hB => ?_⟩
  have hδ1 : δ ≤ 1 := by linarith
  set α := lenR a with hα
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hαsq : α ^ 2 = a.1 ^ 2 + a.2 ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : |a.1| ≤ α := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have ha2 : |a.2| ≤ α := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hx : ∀ b : ℝ, |b| ≤ α → |δ * b| ≤ 1 := by
    intro b hb
    rw [abs_mul, abs_of_pos hδ]
    have := mul_le_mul hδ2 (hb.trans ha) (abs_nonneg _) (by norm_num)
    linarith
  set E2 := h1Sq δ 1 0 f with hE2
  set Eα := δ * Real.sqrt (h1Sq δ 1 α f) with hEα
  set E := δ * Real.sqrt E2 with hE
  have hEn : 0 ≤ E := mul_nonneg hδ.le (Real.sqrt_nonneg _)
  have hEle : E ≤ Eα := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hδ.le
    have a0 : 0 ≤ l2Sq δ 1 f := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
    have := mul_nonneg (sq_nonneg α) a0
    simp only [hE2, h1Sq]
    linear_combination this
  have hEαn : 0 ≤ Eα := hEn.trans hEle
  have ht := hB.1
  -- the block `B`
  set c : ℝ → ℝ := fun b => (1 - Real.cos (δ * b)) / δ ^ 2 with hc
  set d : ℝ → ℝ := fun b => b ^ 2 - 2 * c b with hd
  have cb : ∀ b : ℝ, |b| ≤ α → |c b| ≤ 2 ∧ |d b| ≤ 2 * δ ^ 2 := by
    intro b hb
    have hb2 : |b| ≤ 2 := hb.trans ha
    have hbs : b ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg b) hb2 2
      rw [sq_abs] at this
      linarith
    have c0 : 0 ≤ c b := div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)
    have c1 : c b ≤ 2 := by
      have h := Real.one_sub_sq_div_two_le_cos (x := δ * b)
      simp only [hc]
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hbs (sq_nonneg δ)
      nlinarith
    refine ⟨by rw [abs_of_nonneg c0]; exact c1, ?_⟩
    have h := Real.cos_bound (hx b hb)
    have e : d b = 2 / δ ^ 2 * (Real.cos (δ * b) - (1 - (δ * b) ^ 2 / 2)) := by
      simp only [hd, hc]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / δ ^ 2)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have h4 : |δ * b| ^ 4 ≤ 16 * δ ^ 4 := by
      rw [abs_mul, abs_of_pos hδ, mul_pow]
      have := pow_le_pow_left₀ (abs_nonneg b) hb2 4
      have := mul_le_mul_of_nonneg_left this (pow_nonneg hδ.le 4)
      linear_combination this
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4
      (by norm_num : (0 : ℝ) ≤ 5 / 96)) (by positivity : (0 : ℝ) ≤ 2 / δ ^ 2)
    refine this.trans ?_
    have e' : 2 / δ ^ 2 * (16 * δ ^ 4 * (5 / 96)) = 5 / 3 * δ ^ 2 := by
      field_simp
      ring
    rw [e']
    nlinarith [sq_nonneg δ]
  have B0 := interp_dualLe_zero hα0 ha hB
  have RB := interp_rest_B (c1 := c a.1) (c2 := c a.2) (d := d a.1 + d a.2) hδ hδ1
    (cb _ ha1).1 (cb _ ha2).1
    ((abs_add_le _ _).trans (by linarith [(cb _ ha1).2, (cb _ ha2).2])) hf
  rw [← hKR, ← hE2, ← hE] at RB
  have eB : ∀ n, latHelm δ α f n = blkB δ a f n +
      ((c a.1 : ℂ) * (2 * f n - f (n + fwd 0) - f (n - fwd 0)) +
        (c a.2 : ℂ) * (2 * f n - f (n + fwd 1) - f (n - fwd 1)) +
        ((d a.1 + d a.2 : ℝ) : ℂ) * f n) := by
    intro n
    have h1 : n + unitStep 0 = n + fwd 0 := by simp [unitStep, fwd]
    have h2 : n + unitStep 1 = n - fwd 0 := by
      rw [sub_eq_add_neg]
      congr 1
    have h3 : n + unitStep 2 = n + fwd 1 := by simp [unitStep, fwd]
    have h4 : n + unitStep 3 = n - fwd 1 := by
      rw [sub_eq_add_neg]
      congr 1
    have u0 : ((1, 0) : Plane) = fwd 0 := rfl
    have u1 : ((0, 1) : Plane) = fwd 1 := rfl
    have hα2 : (α : ℂ) ^ 2 = (a.1 : ℂ) ^ 2 + (a.2 : ℂ) ^ 2 := by exact_mod_cast hαsq
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [latHelm, blkB, Fin.sum_univ_four, h1, h2, h3, h4, u0, u1, hα2, hd, hc]
    push_cast
    field_simp
    ring
  have HB := interp_dualLe_add B0 RB eB
  have h5 : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hs5 := mul_le_mul_of_nonneg_right h5 ht
  have hKRE := mul_le_mul_of_nonneg_left hEle hKR0
  have q1 : 0 ≤ KR * t := mul_nonneg hKR0 ht
  have q2 : 0 ≤ KC * t := mul_nonneg hKC0 ht
  have q3 : 0 ≤ KC * Eα := mul_nonneg hKC0 hEαn
  refine ⟨interp_dual_mono (helm δ α _ hδ hδ1 hα0 ha f hf HB) ?_, fun ha0 hC => ?_⟩
  · rw [← hE2, ← hE]
    have h1 : Real.sqrt 5 * t + KR * E + E ≤ (3 + KR + KC) * (t + Eα) := by
      linear_combination hs5 + hKRE + hEle + q1 + q2 + q3 + 2 * hEαn
    refine (mul_le_mul_of_nonneg_left h1 hCh.le).trans ?_
    have := mul_nonneg hCd.le (mul_nonneg (by positivity : 0 ≤ 3 + KR + KC)
      (add_nonneg ht hEαn))
    linear_combination this
  -- the block `C`
  have hαpos : 0 < α := by
    refine lt_of_le_of_ne hα0 fun h => ha0 ?_
    have h1 : |a.1| ≤ 0 := h ▸ ha1
    have h2 : |a.2| ≤ 0 := h ▸ ha2
    exact Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2)
  have ht' := hC.1
  set e : ℂ := ⟨a.1 / α, a.2 / α⟩ with he
  have hen : ‖e‖ = 1 := by
    have h : ‖e‖ ^ 2 = 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [he]
      field_simp
      linear_combination -hαsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h
  set k : ℝ → ℝ := fun b => (δ * b - Real.sin (δ * b)) / (2 * α * δ ^ 2) with hk
  have kb : ∀ b : ℝ, |b| ≤ α → |k b| ≤ 1 / 2 := by
    intro b hb
    have h1 := hx b hb
    have hs : |δ * b - Real.sin (δ * b)| ≤ |δ * b| ^ 3 / 4 := by
      have h := Real.sin_bound h1
      set x := δ * b with hxd
      have h3 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h5' : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) h1 (by norm_num)
      have e1 : x - Real.sin x = x ^ 3 / 6 - (Real.sin x - (x - x ^ 3 / 6)) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [h3]
      have := pow_nonneg (abs_nonneg x) 3
      linarith
    have h3 : |δ * b| ^ 3 ≤ δ ^ 3 * (4 * α) := by
      rw [abs_mul, abs_of_pos hδ, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ.le 3)
      have h4 : |b| ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg b) (hb.trans ha) 2
        linarith
      rw [pow_succ]
      exact mul_le_mul h4 hb (abs_nonneg _) (by norm_num)
    have hden : (0 : ℝ) < 2 * α * δ ^ 2 := by positivity
    simp only [hk]
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have h6 := hs.trans (div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 4))
    have h7 : δ ^ 3 * (4 * α) / 4 ≤ 1 / 2 * (2 * α * δ ^ 2) := by
      have := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hαpos.le (sq_nonneg δ))
      linear_combination this
    exact h6.trans h7
  have C0 := interp_dualLe_zero hα0 ha hC
  have C1 := interp_dualLe_smul C0 (Complex.I / (α : ℂ))
  have RC := interp_rest_C (k1 := k a.1) (k2 := k a.2) hδ hδ1 (kb _ ha1) (kb _ ha2) hf
  rw [← hKC, ← hE2, ← hE] at RC
  have eC : ∀ n, latDeriv δ e f n = Complex.I / (α : ℂ) * blkC δ a f n +
      ((k a.1 : ℂ) * (f (n + fwd 0) - f (n - fwd 0)) +
        (k a.2 : ℂ) * (f (n + fwd 1) - f (n - fwd 1))) := by
    intro n
    have u0 : ((1, 0) : Plane) = fwd 0 := rfl
    have u1 : ((0, 1) : Plane) = fwd 1 := rfl
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hαpos.ne'
    simp only [latDeriv, blkC, u0, u1, hk, he]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  have HC := interp_dualLe_add C1 RC eC
  have nI : ‖Complex.I / (α : ℂ)‖ = α⁻¹ := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hα0, one_div]
  refine interp_dual_mono (deriv δ α _ _ hδ hδ1 hα0 ha e hen f hf HB HC) ?_
  rw [← hE2, ← hE, nI]
  have htα : 0 ≤ t' / α := div_nonneg ht' hαpos.le
  have h1 : α⁻¹ * (Real.sqrt 5 * t') + KC * E + (Real.sqrt 5 * t + KR * E) + E ≤
      (3 + KR + KC) * (t + t' / α + Eα) := by
    have e1 : α⁻¹ * (Real.sqrt 5 * t') = Real.sqrt 5 * (t' / α) := by ring
    have a1 := mul_le_mul_of_nonneg_right h5 htα
    have a2 := mul_le_mul_of_nonneg_left hEle hKC0
    have q4 : 0 ≤ KR * (t' / α) := mul_nonneg hKR0 htα
    have q5 : 0 ≤ KC * (t' / α) := mul_nonneg hKC0 htα
    have q6 : 0 ≤ KR * Eα := mul_nonneg hKR0 hEαn
    rw [e1]
    linear_combination a1 + a2 + hs5 + hKRE + hEle + q1 + q2 + q4 + q5 + 2 * hEαn
  refine (mul_le_mul_of_nonneg_left h1 hCd.le).trans ?_
  have := mul_nonneg hCh.le (mul_nonneg (by positivity : 0 ≤ 3 + KR + KC)
    (add_nonneg (add_nonneg ht htα) hEαn))
  linear_combination this

end AndersonEdge.Chart
