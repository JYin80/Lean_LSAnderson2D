module

public import Anderson2D.Evol.ComparisonClaim
public import Anderson2D.Evol.ComparisonNode
public import Anderson2D.Evol.Inverse
public import Anderson2D.Grid.Scalar
public import Anderson2D.Free.Central
public import Anderson2D.Free.Plane
public import Anderson2D.Free.Moments

/-!
# The barrier of the high ratio

The smooth barrier of §13.3 and its facts, the bound on `b` at a branch without gap, the scales of
the high ratio and the start of §13.3 at the free data.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The smooth corner `φ(t) = 2/(e^{−10t} + e^{3t/5})` of the barrier of §13.3. -/
def hiPhi (t : ℝ) : ℝ := 2 / (Real.exp (-10 * t) + Real.exp (3 * t / 5))

/-- The barrier of §13.3 with its corner at `s_{**}` smoothed:
`B(s) = B_* + 4KΛ^{−7/2}φ(s − s_{**})`. -/
def hiBarrier (Bs K Λ sss s : ℝ) : ℝ := Bs + 4 * K * Λ ^ (-(7 / 2 : ℝ)) * hiPhi (s - sss)

/-! ### Calculus of the corner `φ` -/

/-- The denominator `e^{−10t} + e^{3t/5}` of `φ` is positive. -/
private theorem hb_den_pos (t : ℝ) : 0 < Real.exp (-10 * t) + Real.exp (3 * t / 5) := by
  positivity

/-- `t ↦ c₁e^{−10t} + c₂e^{3t/5}` has derivative `−10c₁e^{−10t} + (3/5)c₂e^{3t/5}`. -/
private theorem hb_comb_deriv (c₁ c₂ t : ℝ) :
    HasDerivAt (fun t => c₁ * Real.exp (-10 * t) + c₂ * Real.exp (3 * t / 5))
      (-10 * c₁ * Real.exp (-10 * t) + 3 / 5 * c₂ * Real.exp (3 * t / 5)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -10 * t) (-10) t := by
    simpa using (hasDerivAt_id t).const_mul (-10 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => 3 * t / 5) (3 / 5) t := by
    simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const 5
  have h := ((h1.exp).const_mul c₁).add ((h2.exp).const_mul c₂)
  convert h using 1
  ring

/-- The ratio `r(t) = (c₁e^{−10t} + c₂e^{3t/5})/(e^{−10t} + e^{3t/5})` has derivative
`r_{(−10c₁, 3c₂/5)} − r·r_{(−10, 3/5)}`. -/
private theorem hb_ratio_deriv (c₁ c₂ t : ℝ) :
    HasDerivAt (fun t => (c₁ * Real.exp (-10 * t) + c₂ * Real.exp (3 * t / 5)) /
        (Real.exp (-10 * t) + Real.exp (3 * t / 5)))
      ((-10 * c₁ * Real.exp (-10 * t) + 3 / 5 * c₂ * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)) -
        (c₁ * Real.exp (-10 * t) + c₂ * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)) *
        ((-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)))) t := by
  have hg := hb_comb_deriv 1 1 t
  simp only [one_mul, mul_one] at hg
  have h := (hb_comb_deriv c₁ c₂ t).div hg (hb_den_pos t).ne'
  convert h using 1
  have := (hb_den_pos t).ne'
  field_simp

/-- `φ' = −φ·r₁` with `r₁ = (−10e^{−10t} + (3/5)e^{3t/5})/(e^{−10t} + e^{3t/5})`. -/
private theorem hb_phi_deriv (t : ℝ) :
    HasDerivAt hiPhi (-(hiPhi t * ((-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
      (Real.exp (-10 * t) + Real.exp (3 * t / 5))))) t := by
  have hg := hb_comb_deriv 1 1 t
  simp only [one_mul, mul_one] at hg
  have h := (hasDerivAt_const t (2 : ℝ)).div hg (hb_den_pos t).ne'
  change HasDerivAt (fun t => 2 / (Real.exp (-10 * t) + Real.exp (3 * t / 5))) _ t
  convert h using 1
  have := (hb_den_pos t).ne'
  simp only [hiPhi]
  field_simp
  ring

/-- A ratio with coefficients of size at most `M` is at most `M` in absolute value. -/
private theorem hb_ratio_abs {c₁ c₂ M : ℝ} (h₁ : |c₁| ≤ M) (h₂ : |c₂| ≤ M) (t : ℝ) :
    |(c₁ * Real.exp (-10 * t) + c₂ * Real.exp (3 * t / 5)) /
      (Real.exp (-10 * t) + Real.exp (3 * t / 5))| ≤ M := by
  have ha := Real.exp_pos (-10 * t)
  have hb := Real.exp_pos (3 * t / 5)
  rw [abs_div, abs_of_pos (hb_den_pos t), div_le_iff₀ (hb_den_pos t)]
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
  rw [abs_le]
  constructor <;> nlinarith

/-- The polynomials in `r₁, r₂, r₃` of the first three derivatives of `φ` are at most
`13000` when `|r_k| ≤ 10^k`. -/
private theorem hb_poly_bounds {x y w : ℝ} (hx : |x| ≤ 10) (hy : |y| ≤ 100) (hw : |w| ≤ 1000) :
    |-x| ≤ 13000 ∧ |2 * x ^ 2 - y| ≤ 13000 ∧ |-6 * x ^ 3 + 6 * x * y - w| ≤ 13000 := by
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hx2 : |x| ^ 2 ≤ 100 := by nlinarith
  have hx3 : |x| ^ 3 ≤ 1000 := by nlinarith
  have hxy : |x| * |y| ≤ 1000 := by nlinarith
  refine ⟨by rw [abs_neg]; linarith, ?_, ?_⟩
  · calc |2 * x ^ 2 - y| ≤ |2 * x ^ 2| + |y| := abs_sub _ _
      _ = 2 * |x| ^ 2 + |y| := by rw [abs_mul, abs_pow]; norm_num
      _ ≤ 13000 := by linarith
  · calc |-6 * x ^ 3 + 6 * x * y - w| ≤ |-6 * x ^ 3 + 6 * x * y| + |w| := abs_sub _ _
      _ ≤ |-6 * x ^ 3| + |6 * x * y| + |w| := by gcongr; exact abs_add_le _ _
      _ = 6 * |x| ^ 3 + 6 * (|x| * |y|) + |w| := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow]
          norm_num
          ring
      _ ≤ 13000 := by linarith

/-- The first three derivatives of a shifted and scaled function `s ↦ a + Aφ(s − s₀)` from a
chain `φ' = −φr₁`, `r₁' = r₂ − r₁²`, `r₂' = r₃ − r₂r₁`. -/
private theorem hb_chain {φ r₁ r₂ r₃ : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (-(φ t * r₁ t)) t)
    (h₁ : ∀ t, HasDerivAt r₁ (r₂ t - r₁ t * r₁ t) t)
    (h₂ : ∀ t, HasDerivAt r₂ (r₃ t - r₂ t * r₁ t) t) (a A s₀ : ℝ) :
    deriv (fun s => a + A * φ (s - s₀)) = (fun s => A * (φ (s - s₀) * -r₁ (s - s₀))) ∧
      iteratedDeriv 2 (fun s => a + A * φ (s - s₀)) =
        (fun s => A * (φ (s - s₀) * (2 * r₁ (s - s₀) ^ 2 - r₂ (s - s₀)))) ∧
      iteratedDeriv 3 (fun s => a + A * φ (s - s₀)) =
        (fun s => A * (φ (s - s₀) * (-6 * r₁ (s - s₀) ^ 3 + 6 * r₁ (s - s₀) * r₂ (s - s₀) -
          r₃ (s - s₀)))) := by
  have d1 : deriv (fun s => a + A * φ (s - s₀)) = fun s => A * (φ (s - s₀) * -r₁ (s - s₀)) := by
    funext s
    have h := ((hφ (s - s₀)).comp_sub_const s s₀).const_mul A |>.const_add a
    rw [h.deriv]
    ring
  have d2 : deriv (fun s => A * (φ (s - s₀) * -r₁ (s - s₀))) =
      fun s => A * (φ (s - s₀) * (2 * r₁ (s - s₀) ^ 2 - r₂ (s - s₀))) := by
    funext s
    have hp := (hφ (s - s₀)).comp_sub_const s s₀
    have hr := (h₁ (s - s₀)).comp_sub_const s s₀
    have h : HasDerivAt (fun s => A * (φ (s - s₀) * -r₁ (s - s₀))) _ s :=
      (hp.mul hr.neg).const_mul A
    rw [h.deriv]
    simp only [Pi.neg_apply]
    ring
  have d3 : deriv (fun s => A * (φ (s - s₀) * (2 * r₁ (s - s₀) ^ 2 - r₂ (s - s₀)))) =
      fun s => A * (φ (s - s₀) * (-6 * r₁ (s - s₀) ^ 3 + 6 * r₁ (s - s₀) * r₂ (s - s₀) -
        r₃ (s - s₀))) := by
    funext s
    have hp := (hφ (s - s₀)).comp_sub_const s s₀
    have hr := (h₁ (s - s₀)).comp_sub_const s s₀
    have hr2 := (h₂ (s - s₀)).comp_sub_const s s₀
    have h : HasDerivAt (fun s => A * (φ (s - s₀) * (2 * r₁ (s - s₀) ^ 2 - r₂ (s - s₀)))) _ s :=
      (hp.mul (((hr.pow 2).const_mul 2).sub hr2)).const_mul A
    rw [h.deriv]
    simp only [Pi.sub_apply, Pi.pow_apply]
    push_cast
    ring
  refine ⟨d1, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, d1, d2]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]

/-- The facts of the barrier of §13.3 used by the drift: `B` is `C³` and `B ≥ B_*`;
`min(e^{10t}, e^{−3t/5}) ≤ φ(t) ≤ 2min(e^{10t}, e^{−3t/5})`; `1 + B'/B ≥ 2/5` everywhere;
`B' ≥ 9.99(B − B_*)` for `s ≤ s_{**} − 1`; `|B^{(j)}| ≤ CB` for `j = 1, 2, 3`. -/
theorem hiBarrier_facts : ∃ C : ℝ, 0 < C ∧ ∀ Bs K Λ sss : ℝ, 0 < Bs → 0 < K → 0 < Λ →
    let B := hiBarrier Bs K Λ sss
    ContDiff ℝ 3 B ∧ (∀ s, Bs ≤ B s) ∧
      (∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
        hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5)))) ∧
      (∀ s, 2 / 5 ≤ 1 + deriv B s / B s) ∧
      (∀ s, s ≤ sss - 1 → 9.99 * (B s - Bs) ≤ deriv B s) ∧
      ∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ C * B s := by
  refine ⟨13000, by norm_num, fun Bs K Λ sss hBs hK hΛ => ?_⟩
  intro B
  set A : ℝ := 4 * K * Λ ^ (-(7 / 2 : ℝ)) with hAdef
  have hA : 0 < A := by positivity
  have hBdef : B = fun s => Bs + A * hiPhi (s - sss) := rfl
  clear_value B
  subst hBdef
  have hφpos : ∀ t, 0 < hiPhi t := fun t => div_pos two_pos (hb_den_pos t)
  -- the chain of derivatives of `φ`
  have hr₁ : ∀ t, HasDerivAt
      (fun t => (-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
        (Real.exp (-10 * t) + Real.exp (3 * t / 5)))
      ((100 * Real.exp (-10 * t) + 9 / 25 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)) -
        (-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)) *
        ((-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)))) t :=
    fun t => (hb_ratio_deriv (-10) (3 / 5) t).congr_deriv (by ring)
  have hr₂ : ∀ t, HasDerivAt
      (fun t => (100 * Real.exp (-10 * t) + 9 / 25 * Real.exp (3 * t / 5)) /
        (Real.exp (-10 * t) + Real.exp (3 * t / 5)))
      ((-1000 * Real.exp (-10 * t) + 27 / 125 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)) -
        (100 * Real.exp (-10 * t) + 9 / 25 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)) *
        ((-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
          (Real.exp (-10 * t) + Real.exp (3 * t / 5)))) t :=
    fun t => (hb_ratio_deriv 100 (9 / 25) t).congr_deriv (by ring)
  obtain ⟨d1, d2, d3⟩ := hb_chain hb_phi_deriv hr₁ hr₂ Bs A sss
  have hb₁ := hb_ratio_abs (c₁ := -10) (c₂ := 3 / 5) (M := 10) (by norm_num [abs_le])
    (by norm_num [abs_le])
  have hb₂ := hb_ratio_abs (c₁ := 100) (c₂ := 9 / 25) (M := 100) (by norm_num [abs_le])
    (by norm_num [abs_le])
  have hb₃ := hb_ratio_abs (c₁ := -1000) (c₂ := 27 / 125) (M := 1000) (by norm_num [abs_le])
    (by norm_num [abs_le])
  refine ⟨?_, fun s => ?_, fun t => ?_, fun s => ?_, fun s hs => ?_, fun s j hj => ?_⟩
  · -- `C³`
    have hφ : ContDiff ℝ 3 hiPhi :=
      contDiff_const.div (by fun_prop) fun t => (hb_den_pos t).ne'
    exact contDiff_const.add (contDiff_const.mul (hφ.comp (contDiff_id.sub contDiff_const)))
  · -- `B ≥ B_*`
    have := mul_pos hA (hφpos (s - sss))
    simp only
    linarith
  · -- the two-sided bound of `φ`
    have ha : Real.exp (-10 * t) = (Real.exp (10 * t))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    have hb : Real.exp (3 * t / 5) = (Real.exp (-(3 * t / 5)))⁻¹ := by
      rw [← Real.exp_neg, neg_neg]
    have hp := Real.exp_pos (10 * t)
    have hq := Real.exp_pos (-(3 * t / 5))
    set p := Real.exp (10 * t)
    set q := Real.exp (-(3 * t / 5))
    have hφpq : hiPhi t = 2 * p * q / (p + q) := by
      simp only [hiPhi]
      rw [ha, hb]
      field_simp
      ring
    rw [hφpq]
    rcases le_total p q with h | h
    · rw [min_eq_left h, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> nlinarith
    · rw [min_eq_right h, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> nlinarith
  · -- `1 + B'/B ≥ 2/5`
    rw [d1]
    simp only
    set t := s - sss
    have hr : (-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
        (Real.exp (-10 * t) + Real.exp (3 * t / 5)) ≤ 3 / 5 := by
      rw [div_le_iff₀ (hb_den_pos t)]
      nlinarith [Real.exp_pos (-10 * t)]
    set r := (-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
        (Real.exp (-10 * t) + Real.exp (3 * t / 5))
    have hx : 0 < A * hiPhi t := mul_pos hA (hφpos t)
    have hden : 0 < Bs + A * hiPhi t := by linarith
    have key : -(3 / 5) ≤ A * (hiPhi t * -r) / (Bs + A * hiPhi t) := by
      rw [le_div_iff₀ hden]
      nlinarith [mul_nonneg hx.le (show 0 ≤ 3 / 5 - r by linarith)]
    linarith
  · -- `B' ≥ 9.99(B − B_*)` before the corner
    rw [d1]
    simp only
    set t := s - sss
    have ht : t ≤ -1 := by simp only [t]; linarith
    have hexp : Real.exp (-10 * t) = Real.exp (3 * t / 5) * Real.exp (-(53 * t / 5)) := by
      rw [← Real.exp_add]
      ring_nf
    have h10 : (1059 : ℝ) ≤ Real.exp (-(53 * t / 5)) := by
      have h1 := Real.pow_div_factorial_le_exp (x := 10) (by norm_num) 6
      have h2 : Real.exp 10 ≤ Real.exp (-(53 * t / 5)) := Real.exp_le_exp.mpr (by linarith)
      norm_num [Nat.factorial] at h1
      linarith
    have hr : (-10 * Real.exp (-10 * t) + 3 / 5 * Real.exp (3 * t / 5)) /
        (Real.exp (-10 * t) + Real.exp (3 * t / 5)) ≤ -9.99 := by
      rw [div_le_iff₀ (hb_den_pos t), hexp]
      have := Real.exp_pos (3 * t / 5)
      nlinarith
    have hx : 0 < A * hiPhi t := mul_pos hA (hφpos t)
    nlinarith
  · -- `|B^{(j)}| ≤ CB`
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.mp hj
    set t := s - sss
    obtain ⟨p₁, p₂, p₃⟩ := hb_poly_bounds (hb₁ t) (hb₂ t) (hb₃ t)
    have hx : 0 < A * hiPhi t := mul_pos hA (hφpos t)
    have fin : ∀ P : ℝ, |P| ≤ 13000 → |A * (hiPhi t * P)| ≤ 13000 * (Bs + A * hiPhi t) :=
      fun P hP => by
        rw [abs_mul A, abs_mul (hiPhi t) P, abs_of_pos hA, abs_of_pos (hφpos t)]
        nlinarith [abs_nonneg P]
    interval_cases j
    · rw [iteratedDeriv_one, d1]
      exact fin _ p₁
    · rw [d2]
      exact fin _ p₂
    · rw [d3]
      exact fin _ p₃

/-! ### The bound on `b` at a branch without gap -/

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem hb_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a branch, the data of §13 are those of a positive root of `YH` at `YE`. -/
private theorem hb_root {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    ((Y : ℂ) • respHam p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
        (branchCl E γ Y ν p').ν ∧
      (branchCl E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E)
        (branchCl E γ Y ν p').β (branchCl E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p' hp'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν = (Y : ℂ) • fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p') :=
    hb_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν)⁻¹ = (branchCl E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The Ward identity (5.11) for the columns of `C` at a positive root:
`∑_y |C_yx|² = 𝔪c_x`. -/
private theorem hb_ward_col {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E : ℝ}
    (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (x : Site l) :
    ∑ y, ‖d.C y x‖ ^ 2 = d.m * d.mass x := by
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have hW := Ward.weighted_column hHs hGK x
  have hGx : (d.G x x).im = d.y x := by
    rw [hG, ← hν.2.1 x]
    rfl
  simp only [Complex.im_ofReal_mul] at hW
  rw [hGx] at hW
  have hterm : ∀ y, ‖d.C y x‖ ^ 2 = d.β * d.y x * (d.β * d.y y * ‖d.G y x‖ ^ 2) := fun y => by
    simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hy y).le, Real.sq_sqrt (hy x).le]
    ring
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum]
  change d.β * d.y x * ∑ y, d.β * d.y y * ‖d.G y x‖ ^ 2 = d.m * (d.β / d.m * d.y x ^ 2)
  have : (∑ y, d.β * d.y y * ‖d.G y x‖ ^ 2) = d.y x := by
    rw [hW]
    rfl
  rw [this]
  field_simp

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem hb_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- The triangle inequality of the counting `ℓ²` norm. -/
private theorem hb_l2_add (x y : Site l → ℂ) :
    Real.sqrt (∑ a, ‖x a + y a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖x a‖ ^ 2) + Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq] using h

/-- `‖diag(v) + B‖ ≤ S + T` when `|v| ≤ S` and `‖B‖ ≤ T`. -/
private theorem hb_op_add {v : Site l → ℂ} {B : Matrix (Site l) (Site l) ℂ} {S T : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hv : ∀ x, ‖v x‖ ≤ S) (hB : OpNormLe B T) :
    OpNormLe (diagonal v + B) (S + T) := by
  intro x
  set N := ∑ a, ‖x a‖ ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hu : ∑ a, ‖(diagonal v *ᵥ x) a‖ ^ 2 ≤ S ^ 2 * N := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)
  have hsu : Real.sqrt (∑ a, ‖(diagonal v *ᵥ x) a‖ ^ 2) ≤ S * Real.sqrt N := by
    rw [← Real.sqrt_sq hS, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hu
  have hsw : Real.sqrt (∑ a, ‖(B *ᵥ x) a‖ ^ 2) ≤ T * Real.sqrt N := by
    rw [← Real.sqrt_sq hT, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hB x)
  have htri := hb_l2_add (diagonal v *ᵥ x) (B *ᵥ x)
  have hsum : Real.sqrt (∑ a, ‖((diagonal v + B) *ᵥ x) a‖ ^ 2) ≤ (S + T) * Real.sqrt N := by
    rw [add_mulVec]
    simp only [Pi.add_apply]
    linarith
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), Real.sq_sqrt hN] at h2
  exact h2

/-- (13.4) as a bound on `b` at a state of a branch without gap, from (13.9):
`b = √ε + ‖𝒱‖ + ‖v‖_∞ ≤ C(1 + log 𝔟)√ε`. -/
theorem bQty_le (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ),
    BranchState E γ Y a C₀ 𝔟 ν U p →
    bQty (branchCl E γ Y ν p) ≤ C * (1 + Real.log 𝔟) *
      Real.sqrt ((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) := by
  obtain ⟨CW, hCW, hW⟩ := warm_inverse C₀ a hC₀ ha
  refine ⟨1 + 3 * CW, by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst
  obtain ⟨hγ, hY, h𝔟, hν, hp, hinv, hsize⟩ := hst
  obtain ⟨hH, hHr, hroot, hG⟩ := hb_root hY hν hp
  set d := branchCl E γ Y ν p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have W := hW l ((Y : ℂ) • respHam p.1) (Y * E) 𝔟 d hH hHr hβ hm h𝔟 hroot hG hinv hsize
  set e := Real.sqrt (d.J 0 / d.m) with he
  set L := 1 + Real.log 𝔟 with hL
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hL1 : 1 ≤ L := by
    have := Real.log_pos h𝔟
    linarith
  -- `‖v‖_∞ ≤ C(1 + log 𝔟)√ε`
  have hv : ∀ x, ‖d.v x‖ ≤ CW * L * e := W.2.2.2.2.2.1
  have hsup : supNorm d.v ≤ CW * L * e := ciSup_le hv
  have hvs : ∀ x, ‖d.v x‖ ≤ supNorm d.v := fun x =>
    le_ciSup (f := fun x => ‖d.v x‖) (Set.finite_range _).bddAbove x
  have hsup0 : 0 ≤ supNorm d.v := (norm_nonneg _).trans (hvs 0)
  -- `‖B‖ ≤ C√ε` from the weighted clause at `w ≡ 1`, `p = 2`
  have hcol : ∀ x, ∑ y, ‖(((fun _ : Site l => (1 : ℝ)) y / (fun _ : Site l => (1 : ℝ)) x : ℝ) :
      ℂ) * d.C y x‖ ^ 2 ≤ 1 ^ 2 * (d.m * d.mass x) := fun x => by
    simp only [div_one, Complex.ofReal_one, one_mul, one_pow]
    exact le_of_eq (hb_ward_col hH d hm hβ hroot hG x)
  have hBop : OpNormLe d.B (CW * e) := by
    intro f
    have h := W.2.2.2.2.2.2 (fun _ => 1) 1 2 (fun _ => one_pos) le_rfl one_le_two hcol hcol f
    simp only [Complex.ofReal_one, one_mul, div_one, mul_one, hb_w2] at h
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at h2
    exact h2
  -- `‖𝒱‖ ≤ ‖v‖_∞ + C√ε`
  have hop : opNorm d.Vc ≤ supNorm d.v + CW * e :=
    csInf_le ⟨0, fun t ht => ht.1⟩ ⟨by positivity,
      hb_op_add hsup0 (by positivity) hvs hBop⟩
  have hb : bQty d = e + opNorm d.Vc + supNorm d.v := rfl
  rw [hb]
  nlinarith [mul_le_mul_of_nonneg_left hL1 he0, mul_le_mul_of_nonneg_left hL1
    (mul_nonneg hCW.le he0)]

/-! ### The high ratio at the free data -/

/-- The scales of the high ratio `(log 𝔪)² < |E|/η` from Lemma 2: for large `𝔪`,
`c_Y log 𝔪 ≤ Y ≤ log 𝔪` with `c_Y = min(a_E, 1)/(4π)`, and `𝓡 = (|α| + η)/η ≥ (log 𝔪)²/2`. -/
theorem hiRatio_scales (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    Real.log 𝔪 ^ 2 < |E| / z.im →
    min aE 1 / (4 * Real.pi) * Real.log 𝔪 ≤ m.im ∧ m.im ≤ Real.log 𝔪 ∧
      Real.log 𝔪 ^ 2 / 2 ≤ kernelRatio z := by
  obtain ⟨𝔪c, hcen⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  have ha'E : a' ≤ aE := min_le_left _ _
  have ha'1 : a' ≤ 1 := min_le_right _ _
  refine ⟨max 𝔪c (Real.exp (5 + 2 * Real.pi / a')), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z hhi
  have hpi := Real.pi_gt_three
  have hpa : 0 < 2 * Real.pi / a' := by positivity
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪e : Real.exp (5 + 2 * Real.pi / a') ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪e
  have h𝔪1 : 1 ≤ 𝔪 := by
    have := Real.add_one_le_exp (5 + 2 * Real.pi / a')
    linarith
  have hΛ : 5 + 2 * Real.pi / a' ≤ Real.log 𝔪 := by
    rw [← Real.log_exp (5 + 2 * Real.pi / a')]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  obtain ⟨-, hY2, hre, -⟩ := (hcen 𝔪 h𝔪c l hl E hE).2 m hm
  set Λ := Real.log 𝔪 with hΛdef
  set h := freeHeight E (1 / 𝔪) with hh
  have hEγ : 0 < |E| + 1 / 𝔪 := by positivity
  -- `a'Λ ≤ h_E ≤ log 16 + Λ`
  have hh_up : h ≤ Real.log 16 + Λ := by
    have h2 : 16 / (|E| + 1 / 𝔪) ≤ 16 * 𝔪 := by
      rw [div_le_iff₀ hEγ]
      have : 1 ≤ 𝔪 * (|E| + 1 / 𝔪) := by
        rw [mul_add, mul_one_div_cancel h𝔪pos.ne']
        nlinarith [abs_nonneg E]
      nlinarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) h𝔪pos.ne'] at h3
    exact h3
  have hh_low : a' * Λ ≤ h := by
    have h1 : |E| ≤ 𝔪 ^ (-a') :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith))
    have h2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    have hp1 : 𝔪 ^ a' * 𝔪 ^ (-a') = 1 := by
      rw [← Real.rpow_add h𝔪pos]
      simp
    have hp2 : 0 < 𝔪 ^ a' := Real.rpow_pos_of_pos h𝔪pos a'
    have h3 : 𝔪 ^ a' ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hEγ]
      nlinarith
    have h4 := Real.log_le_log hp2 h3
    rw [Real.log_rpow h𝔪pos] at h4
    exact h4
  have h16 : Real.log 16 ≤ 15 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)
    linarith
  obtain ⟨hYl, hYu⟩ := abs_le.mp hY2
  -- the two bounds on `Y`
  have hYlow : a' / (4 * Real.pi) * Λ ≤ m.im := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hYup : m.im ≤ Λ := by nlinarith
  refine ⟨hYlow, hYup, ?_⟩
  -- the ratio
  have haΛ : 2 * Real.pi ≤ a' * Λ := by
    have := mul_le_mul_of_nonneg_left hΛ ha'0.le
    rw [mul_add, mul_div_cancel₀ _ ha'0.ne'] at this
    nlinarith
  have hY12 : 1 / 2 ≤ m.im := by
    have : a' / (4 * Real.pi) * Λ = a' * Λ / (4 * Real.pi) := by ring
    rw [this] at hYlow
    have h' : 1 / 2 ≤ a' * Λ / (4 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hz : z.im = 1 / 𝔪 * m.im := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
  have hη : 0 < z.im := by
    rw [hz]
    positivity
  have hhi' : Λ ^ 2 * z.im < |E| := (lt_div_iff₀ hη).mp hhi
  have habs : |E| - 1 / 𝔪 / 2 ≤ |z.re| := by
    have := abs_sub_abs_le_abs_sub E z.re
    rw [abs_sub_comm] at this
    linarith
  have hγη : 1 / 𝔪 / 2 ≤ z.im := by
    rw [hz]
    have : 0 < 1 / 𝔪 := by positivity
    nlinarith
  rw [kernelRatio, le_div_iff₀ hη]
  nlinarith [sq_nonneg Λ, hη]

/-- `(1 + log r)/r` is nonincreasing on `r ≥ 1`. -/
private theorem hb_logratio_anti {r₁ r₂ : ℝ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    (1 + Real.log r₂) / r₂ ≤ (1 + Real.log r₁) / r₁ := by
  have hr₁ : 0 < r₁ := by linarith
  have hr₂ : 0 < r₂ := by linarith
  rw [div_le_div_iff₀ hr₂ hr₁]
  have hlog : Real.log r₂ - Real.log r₁ ≤ r₂ / r₁ - 1 := by
    rw [← Real.log_div hr₂.ne' hr₁.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hr₂ hr₁)
  have h2 : r₁ * (Real.log r₂ - Real.log r₁) ≤ r₂ - r₁ := by
    have e : r₁ * (r₂ / r₁ - 1) = r₂ - r₁ := by field_simp
    have := mul_le_mul_of_nonneg_left hlog hr₁.le
    rwa [e] at this
  have h0 : 0 ≤ Real.log r₁ := Real.log_nonneg h1
  nlinarith

/-- The start of §13.3 from (12.4): in the high ratio, the data of §13 at node `0`
(the free root, `G = F/Y`) have `ε(0) = J₀/K ≤ C(1 + log log 𝔪)/(log 𝔪)⁴`. -/
theorem hiNode0 (aE : ℝ) (haE : 0 < aE) : ∃ C 𝔪₀ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    Real.log 𝔪 ^ 2 < |E| / z.im →
    let d0 := clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    d0.J 0 / d0.m ≤ C * (1 + Real.log (Real.log 𝔪)) / Real.log 𝔪 ^ 4 := by
  obtain ⟨𝔪r, hsc⟩ := hiRatio_scales aE haE
  obtain ⟨CF, 𝔪f, hCF, hmom⟩ := freeKernel_moments aE haE
  set c := min aE 1 / (4 * Real.pi) with hc
  have hc0 : 0 < c := by
    have : 0 < min aE 1 := lt_min haE one_pos
    positivity
  refine ⟨4 * CF / c ^ 2, max (max 𝔪r 𝔪f) (Real.exp 2), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm z hhi d0
  have h𝔪r : 𝔪r ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪f : 𝔪f ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪e : Real.exp 2 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪e
  have hΛ2 : 2 ≤ Real.log 𝔪 := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  obtain ⟨hYlow, -, hR⟩ := hsc 𝔪 h𝔪r l hl E hE m hm hhi
  have hmo := hmom 𝔪 h𝔪f l hl E hE m hm
  set Λ := Real.log 𝔪 with hΛdef
  set Y := m.im with hYdef
  set γ := 1 / 𝔪 with hγdef
  have hγ : 0 < γ := by positivity
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hYlow
  have hz : z.im = γ * Y := by
    simp only [z, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, γ, Y]
  have hzne : z.im ≠ 0 := by
    rw [hz]
    positivity
  -- the resolvent at node `0` is the free kernel
  have hrem : remVar γ (0 : ℝ) = γ := by simp [remVar]
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ (0 : ℝ)) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hrem]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [fieldPencil, respHam, z, γ]
      ring
    · simp [fieldPencil, respHam, hab]
  have hFinv := hopping_sub_smul_mul_freeKernel (L := l) z hzne
  rw [← hpen] at hFinv
  have hGF : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ (0 : ℝ)) (fun _ => m))⁻¹ =
      freeKernel l z := Matrix.inv_eq_right_inv hFinv
  have hsymm : ∀ a b, freeKernel l z b a = freeKernel l z a b := fun a b => by
    rw [← hGF]
    exact root_resolvent_symm (gen_herm _) (gen_real _)
      (Matrix.isUnit_det_of_right_inverse hFinv) a b
  -- the data of §13 at node `0`
  have hy : ∀ x, d0.y x = 1 := fun x => by
    change (m / (Y : ℂ)).im = 1
    rw [Complex.div_ofReal_im]
    exact div_self hY.ne'
  have hm0 : d0.m = 1 / (γ * Y) := rfl
  have hβ0 : d0.β = Y ^ 2 * γ := by
    change Y ^ 2 * remVar γ (0 : ℝ) = Y ^ 2 * γ
    rw [hrem]
  have hmass : ∀ x, d0.mass x = γ ^ 2 * Y ^ 3 := fun x => by
    simp only [RespData.mass, RespData.h, hy, hβ0, hm0]
    field_simp
  have hC : ∀ a b, ‖d0.C a b‖ = γ * Y * ‖freeKernel l z a b‖ := fun a b => by
    have hG : d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel l z a b := by
      change (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ (0 : ℝ))
        (fun _ => m))⁻¹) a b = _
      rw [hGF, Matrix.smul_apply, smul_eq_mul]
    have e2 : |Y⁻¹| = Y⁻¹ := abs_of_pos (inv_pos.mpr hY)
    simp only [RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one, mul_one, hG, hβ0,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos hY,
      abs_of_pos hγ, e2]
    field_simp
  have hterm : ∀ a b, d0.mass b * d0.rho a b ^ (2 * 0) * d0.D a b ^ 2 =
      (Y ^ 3)⁻¹ * ‖freeKernel l z b a‖ ^ 4 := fun a b => by
    rw [RespData.D, hC, hmass, hmass, hm0, hsymm a b, mul_zero, pow_zero, mul_one]
    field_simp
  -- the bound of (12.4) and the scales
  set R := kernelRatio z with hRdef
  have hR2 : 2 ≤ R := by nlinarith
  have hlogR : (1 + Real.log R) / R ≤ 4 * (1 + Real.log Λ) / Λ ^ 2 := by
    have hΛpos : 0 < Λ := by linarith
    have h1 := hb_logratio_anti (r₁ := Λ ^ 2 / 2) (r₂ := R) (by nlinarith) hR
    have h2 : Real.log (Λ ^ 2 / 2) ≤ 2 * Real.log Λ := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      push_cast
      linarith
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hl0 : 0 ≤ Real.log Λ := Real.log_nonneg (by linarith)
    nlinarith
  have hrow : ∀ a, (∑ b, d0.mass b * d0.rho a b ^ (2 * 0) * d0.D a b ^ 2) ≤
      4 * CF / c ^ 2 * (1 + Real.log Λ) / Λ ^ 4 * d0.m := fun a => by
    obtain ⟨-, -, -, h4⟩ := hmo a
    rw [Finset.sum_congr rfl fun b _ => hterm a b, ← Finset.mul_sum, hm0]
    have hΛpos : 0 < Λ := by linarith
    have hl0 : 0 ≤ 1 + Real.log Λ := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ Λ by linarith)
      linarith
    have hS0 : 0 ≤ ∑ b, ‖freeKernel l z b a‖ ^ 4 := Finset.sum_nonneg fun b _ => by positivity
    have hRY : (1 + Real.log R) / (R * Y ^ 2) ≤ 4 * (1 + Real.log Λ) / Λ ^ 2 / (c * Λ) ^ 2 := by
      rw [show (1 + Real.log R) / (R * Y ^ 2) = (1 + Real.log R) / R / Y ^ 2 by
        rw [div_div]]
      have hcY : (c * Λ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hYlow 2
      have hq0 : 0 ≤ 4 * (1 + Real.log Λ) / Λ ^ 2 := by positivity
      calc (1 + Real.log R) / R / Y ^ 2 ≤ 4 * (1 + Real.log Λ) / Λ ^ 2 / Y ^ 2 := by
            gcongr
        _ ≤ 4 * (1 + Real.log Λ) / Λ ^ 2 / (c * Λ) ^ 2 := by
            gcongr
    have hfin : (Y ^ 3)⁻¹ * (z.im * ∑ b, ‖freeKernel l z b a‖ ^ 4) ≤
        4 * CF / c ^ 2 * (1 + Real.log Λ) / Λ ^ 4 := by
      refine h4.trans ?_
      have := mul_le_mul_of_nonneg_left hRY hCF.le
      calc CF * (1 + Real.log R) / (R * Y ^ 2) = CF * ((1 + Real.log R) / (R * Y ^ 2)) := by
            ring
        _ ≤ CF * (4 * (1 + Real.log Λ) / Λ ^ 2 / (c * Λ) ^ 2) := this
        _ = 4 * CF / c ^ 2 * (1 + Real.log Λ) / Λ ^ 4 := by
            field_simp
    rw [hz] at hfin
    have hγY : 0 < γ * Y := by positivity
    rw [mul_one_div, le_div_iff₀ hγY]
    calc (Y ^ 3)⁻¹ * (∑ b, ‖freeKernel l z b a‖ ^ 4) * (γ * Y) =
        (Y ^ 3)⁻¹ * (γ * Y * ∑ b, ‖freeKernel l z b a‖ ^ 4) := by ring
      _ ≤ _ := hfin
  have hm0pos : 0 < d0.m := by
    rw [hm0]
    positivity
  rw [div_le_iff₀ hm0pos]
  exact ciSup_le hrow

end Anderson2D.Evol
