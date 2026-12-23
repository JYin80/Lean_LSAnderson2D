module

public import Anderson2D.Flow.RootField
public import Anderson2D.Flow.Response
public import Anderson2D.Grid.Space

/-!
# Reference objects of the evolution from the free matrix

The data of §13 in its units, the counting projection off constants, the reference flow (13.1)
and its scalar bounds, and the norms used in Proposition 7.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The data of (11.1) in the units of §13: `K = 𝔪/Y`, `β = Y²e^{−s}/𝔪`,
`G = (Y(H − E) − β[ν/Y])⁻¹ = Y⁻¹(H − E − γe^{−s}[ν])⁻¹` and the field `ν/Y`, for a root `ν` of
(4.2) at `β = γe^{−s}`. -/
def clData (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) : RespData l :=
  ⟨1 / (γ * Y), Y ^ 2 * remVar γ p.2,
    ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p.1) E (remVar γ p.2) ν)⁻¹, fun x => ν x / (Y : ℂ)⟩

/-- The counting projection onto constants. -/
def constProj : Matrix (Site l) (Site l) ℝ := of fun _ _ => (Fintype.card (Site l) : ℝ)⁻¹

/-- The counting projection `Π₀` off constants of §13.1. -/
def offConst : Matrix (Site l) (Site l) ℝ := 1 - constProj

/-- The inverse on the range of `Π₀`, extended by zero on constants. -/
def offConstInv (X : Matrix (Site l) (Site l) ℝ) : Matrix (Site l) (Site l) ℝ :=
  (X + constProj)⁻¹ - constProj

/-- `U_s = 𝓛₀⁻¹ + (c₀°)⁻¹(e^s − 1)Π₀` of (13.1). -/
def refU (L₀ : Matrix (Site l) (Site l) ℝ) (c₀ s : ℝ) : Matrix (Site l) (Site l) ℝ :=
  offConstInv L₀ + (c₀⁻¹ * (Real.exp s - 1)) • offConst

/-- `𝓛̄_s = U_s⁻¹` of (13.1). -/
def refL (L₀ : Matrix (Site l) (Site l) ℝ) (c₀ s : ℝ) : Matrix (Site l) (Site l) ℝ :=
  offConstInv (refU L₀ c₀ s)

/-- `Q̄_s = e^{−s}Q₀(I − (1 − e^{−s})Q₀)⁻¹` of (13.1). -/
def refQ (Q₀ : Matrix (Site l) (Site l) ℂ) (s : ℝ) : Matrix (Site l) (Site l) ℂ :=
  ((Real.exp (-s) : ℝ) : ℂ) • Q₀ * (1 - ((1 - Real.exp (-s) : ℝ) : ℂ) • Q₀)⁻¹

/-- Quadratic form order `A ≼ B` between real matrices. -/
def LoewnerLe (A B : Matrix (Site l) (Site l) ℝ) : Prop :=
  ∀ f : Site l → ℝ, f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f)

/-- The Hilbert operator norm in counting coordinates. -/
def opNorm (M : Matrix (Site l) (Site l) ℂ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ OpNormLe M t}

/-- The supremum norm of a field. -/
def supNorm (v : Site l → ℂ) : ℝ := ⨆ x, ‖v x‖

/-- `b = √ε + ‖𝒱‖ + ‖v‖_∞` of Proposition 7, `ε = J₀/K`. -/
def bQty (d : RespData l) : ℝ := Real.sqrt (d.J 0 / d.m) + opNorm d.Vc + supNorm d.v

/-- `b₊(s) = B_*/K + 4Y⁻⁴e^{−(s − s₁)/4}` of (13.4). -/
def envPlus (Bs K Y s₁ s : ℝ) : ℝ := Bs / K + 4 * Y ^ (-4 : ℝ) * Real.exp (-(s - s₁) / 4)

/-- `‖M‖_{4/3,c → 4,c} ≤ t`, the mixed norm of §13 in the counting convention. -/
def MixLe (c : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (t : ℝ) : Prop :=
  ∀ x : Site l → ℂ, wNorm 4 c (M *ᵥ x) ≤ t * wNorm (4 / 3) c x

/-- The reference multipliers of (13.1) under the free bounds `|q| ≤ 1`,
`Re(1 − q) ≥ c` with `c ≤ 1`: for `t = 1 − e^{−s}`, `|e^{−s}q/(1 − tq)| ≤ e^{−s}/c` and
`|(1 − e^{−s}q/(1 − tq))⁻¹| ≤ 2/c`. -/
theorem refQ_scalar (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (q : ℂ) (hq : ‖q‖ ≤ 1)
    (hre : c ≤ 1 - q.re) (s : ℝ) (hs : 0 ≤ s) :
    1 - ((1 - Real.exp (-s) : ℝ) : ℂ) * q ≠ 0 ∧
      1 - ((Real.exp (-s) : ℝ) : ℂ) * q / (1 - ((1 - Real.exp (-s) : ℝ) : ℂ) * q) ≠ 0 ∧
      ‖((Real.exp (-s) : ℝ) : ℂ) * q / (1 - ((1 - Real.exp (-s) : ℝ) : ℂ) * q)‖ ≤
        Real.exp (-s) / c ∧
      ‖(1 - ((Real.exp (-s) : ℝ) : ℂ) * q / (1 - ((1 - Real.exp (-s) : ℝ) : ℂ) * q))⁻¹‖ ≤
        2 / c := by
  set e : ℝ := Real.exp (-s) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set t : ℝ := 1 - e with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hte : (t : ℂ) = 1 - (e : ℂ) := by simp [ht]
  set w : ℂ := 1 - (t : ℂ) * q with hw
  have hwre : c ≤ w.re := by
    rw [hw, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left (show q.re ≤ 1 - c by linarith) ht0]
  have hwn : c ≤ ‖w‖ := hwre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hwn
    linarith
  have hq1 : 1 - q ≠ 0 := by
    intro h
    have : q = 1 := by linear_combination -h
    rw [this] at hre
    simp at hre
    linarith
  have hqn : c ≤ ‖1 - q‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm (1 - q)))
    rw [Complex.sub_re, Complex.one_re]
    exact hre
  have heq : 1 - (e : ℂ) * q / w = (1 - q) / w := by
    rw [eq_div_iff hw0, sub_mul, div_mul_cancel₀ _ hw0, hw, hte]
    ring
  refine ⟨hw0, ?_, ?_, ?_⟩
  · rw [heq]
    exact div_ne_zero hq1 hw0
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he0]
    calc e * ‖q‖ / ‖w‖ ≤ e * 1 / ‖w‖ := by gcongr
      _ ≤ e * 1 / c := by gcongr
      _ = e / c := by rw [mul_one]
  · rw [heq, inv_div, norm_div]
    have hwle : ‖w‖ ≤ 2 := by
      have h1 : ‖(t : ℂ) * q‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        nlinarith [norm_nonneg q]
      calc ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * q‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    calc ‖w‖ / ‖1 - q‖ ≤ 2 / ‖1 - q‖ := by gcongr
      _ ≤ 2 / c := by gcongr

/-- The product rule for the entrywise derivative of a product of matrix functions. -/
private theorem matrix_hasDerivAt_mul {n : Type*} [Fintype n] {F G : ℝ → Matrix n n ℂ}
    {F' G' : Matrix n n ℂ} {s : ℝ} (hF : ∀ i j, HasDerivAt (fun r => F r i j) (F' i j) s)
    (hG : ∀ i j, HasDerivAt (fun r => G r i j) (G' i j) s) (i j : n) :
    HasDerivAt (fun r => (F r * G r) i j) ((F' * G s + F s * G') i j) s := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hF i k).mul (hG k j)
  simpa [Finset.sum_add_distrib] using h

/-- The determinant of a matrix function with differentiable entries is differentiable. -/
private theorem differentiableAt_det {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℂ} {s : ℝ} (hF : ∀ i j, DifferentiableAt ℝ (fun r => F r i j) s) :
    DifferentiableAt ℝ (fun r => (F r).det) s := by
  simp only [Matrix.det_apply']
  fun_prop

/-- The entries of the inverse of a matrix function with differentiable entries and invertible
determinant at `s` are differentiable at `s`. -/
private theorem differentiableAt_inv_entry {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℂ} {s : ℝ} (hF : ∀ i j, DifferentiableAt ℝ (fun r => F r i j) s)
    (hdet : IsUnit (F s).det) (i j : n) : DifferentiableAt ℝ (fun r => (F r)⁻¹ i j) s := by
  have hd : (F s).det ≠ 0 := hdet.ne_zero
  have hadj : ∀ i j, DifferentiableAt ℝ (fun r => (F r).adjugate i j) s := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine differentiableAt_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiableAt_const _
    · exact hF a b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((differentiableAt_det hF).inv hd).mul (hadj i j)

/-- Algebraic core of (13.12): if `A` and `M` both have the entrywise derivative `−A(s)` at `s`
and `M(s)` is invertible, then `X = AM⁻¹` has the entrywise derivative `−X + X²` at `s`. -/
private theorem matrix_hasDerivAt_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A M : ℝ → Matrix n n ℂ} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun r => A r i j) (-A s i j) s)
    (hM : ∀ i j, HasDerivAt (fun r => M r i j) (-A s i j) s)
    (hdet : IsUnit (M s).det) (i j : n) :
    HasDerivAt (fun r => (A r * (M r)⁻¹) i j)
      ((-(A s * (M s)⁻¹) + (A s * (M s)⁻¹) * (A s * (M s)⁻¹)) i j) s := by
  have hMd : ∀ i j, DifferentiableAt ℝ (fun r => M r i j) s := fun i j => (hM i j).differentiableAt
  have hN : ∀ i j, HasDerivAt (fun r => (M r)⁻¹ i j) (deriv (fun r => (M r)⁻¹ i j) s) s :=
    fun i j => (differentiableAt_inv_entry hMd hdet i j).hasDerivAt
  obtain ⟨Xd, hXd⟩ : ∃ Xd : Matrix n n ℂ,
      ∀ i j, HasDerivAt (fun r => (A r * (M r)⁻¹) i j) (Xd i j) s :=
    ⟨_, matrix_hasDerivAt_mul (G' := of fun i j => deriv (fun r => (M r)⁻¹ i j) s)
      (hA : ∀ i j, HasDerivAt (fun r => A r i j) ((-A s) i j) s) hN⟩
  have hXM := matrix_hasDerivAt_mul hXd (hM : ∀ i j, HasDerivAt (fun r => M r i j) ((-A s) i j) s)
  have hev : ∀ᶠ r in nhds s, (M r).det ≠ 0 :=
    (differentiableAt_det hMd).continuousAt.eventually_ne hdet.ne_zero
  have hXM2 : ∀ i j, HasDerivAt (fun r => A r i j)
      ((Xd * M s + (A s * (M s)⁻¹) * (-A s)) i j) s := by
    intro i j
    refine (hXM i j).congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr), Matrix.mul_one]
  have heq : Xd * M s + (A s * (M s)⁻¹) * (-A s) = -A s :=
    Matrix.ext fun i j => (hXM2 i j).unique (hA i j)
  have key : ∀ Xd Mx X A : Matrix n n ℂ, Xd * Mx + X * (-A) = -A → Xd * Mx = -A + X * A :=
    fun Xd Mx X A h => by
      rw [Matrix.mul_neg] at h
      calc Xd * Mx = (Xd * Mx + -(X * A)) + X * A := by abel
        _ = -A + X * A := by rw [h]
  have h2 : Xd = Xd * M s * (M s)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hXdeq : Xd = -(A s * (M s)⁻¹) + (A s * (M s)⁻¹) * (A s * (M s)⁻¹) := by
    rw [h2, key _ _ _ _ heq]
    simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
  rw [hXdeq] at hXd
  exact hXd i j

/-- The deterministic part of (13.12): `Q̄_s` solves `Ẋ = −X + X²`. -/
theorem refQ_hasDerivAt (Q₀ : Matrix (Site l) (Site l) ℂ) (s : ℝ)
    (hQ : IsUnit (1 - ((1 - Real.exp (-s) : ℝ) : ℂ) • Q₀).det) (a b : Site l) :
    HasDerivAt (fun r => refQ Q₀ r a b) ((-refQ Q₀ s + refQ Q₀ s * refQ Q₀ s) a b) s := by
  have hE : HasDerivAt (fun r : ℝ => ((Real.exp (-r) : ℝ) : ℂ))
      (-((Real.exp (-s) : ℝ) : ℂ)) s := by
    have h : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    simpa using h.ofReal_comp
  refine matrix_hasDerivAt_mul_inv
    (A := fun r => ((Real.exp (-r) : ℝ) : ℂ) • Q₀)
    (M := fun r => 1 - ((1 - Real.exp (-r) : ℝ) : ℂ) • Q₀) ?_ ?_ hQ a b
  · intro i j
    simpa using hE.mul_const (Q₀ i j)
  · intro i j
    have h := (hasDerivAt_const s ((1 : Matrix (Site l) (Site l) ℂ) i j)).sub
      (((hasDerivAt_const s (1 : ℂ)).sub hE).mul_const (Q₀ i j))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    · simp
    · simp

end Anderson2D.Evol
