module

public import Anderson2D.Evol.HighRatio
public import Anderson2D.Evol.Smooth
public import Anderson2D.Grid.Dilation
public import Anderson2D.Grid.Scalar
public import Anderson2D.Free.Central

/-!
# The late barrier, the scales and the node stop of §13.9

The late barrier with its early corner smoothed and its facts, the scales of the window in both
ratios, the successful history of §13.8 and the statement the low ratio supplies to §13.9, and
the node conditions of §13.9 with their first failure as a stopping index.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-- The late barrier of §13.9 with its early corner smoothed:
`B₃(s) = Kb₊(s)(1 + e^{4(s₁ − 2 − s)})`, `b₊ = B_*/K + 4Y⁻⁴e^{−(s − s₁)/4}` of (13.4). -/
def lateBarrier (Bs K Y s₁ s : ℝ) : ℝ :=
  K * envPlus Bs K Y s₁ s * (1 + Real.exp (4 * (s₁ - 2 - s)))

/-! ### The late barrier as a sum of four exponentials -/

/-- The sum `a₀ + a₁e^{−s/4} + a₂e^{−4s} + a₃e^{−17s/4}`, the form of the late barrier of §13.9
as a function of `s`. -/
def lateBarrier_four (a₀ a₁ a₂ a₃ : ℝ) (s : ℝ) : ℝ :=
  a₀ + a₁ * Real.exp (-(1 / 4) * s) + a₂ * Real.exp (-4 * s) + a₃ * Real.exp (-(17 / 4) * s)

/-- The derivative of the sum of four exponentials. -/
private theorem lb_four_deriv (a₀ a₁ a₂ a₃ : ℝ) :
    deriv (lateBarrier_four a₀ a₁ a₂ a₃) =
      lateBarrier_four 0 (a₁ * (-(1 / 4))) (a₂ * (-4)) (a₃ * (-(17 / 4))) := by
  funext s
  have h : HasDerivAt (lateBarrier_four a₀ a₁ a₂ a₃)
      (lateBarrier_four 0 (a₁ * (-(1 / 4))) (a₂ * (-4)) (a₃ * (-(17 / 4))) s) s := by
    have e : ∀ c : ℝ, HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * s) * c) s :=
      fun c => by
        have := ((hasDerivAt_id s).const_mul c).exp
        simpa using this
    have h1 := (e (-(1 / 4))).const_mul a₁
    have h2 := (e (-4)).const_mul a₂
    have h3 := (e (-(17 / 4))).const_mul a₃
    have h := (((hasDerivAt_const s a₀).add h1).add h2).add h3
    unfold lateBarrier_four
    convert h using 1
    ring
  exact h.deriv

/-- The iterated derivatives of the sum of four exponentials. -/
private theorem lb_four_iter (a₀ a₁ a₂ a₃ : ℝ) (j : ℕ) :
    iteratedDeriv j (lateBarrier_four a₀ a₁ a₂ a₃) =
      lateBarrier_four (a₀ * 0 ^ j) (a₁ * (-(1 / 4)) ^ j) (a₂ * (-4) ^ j)
        (a₃ * (-(17 / 4)) ^ j) := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, lb_four_deriv]
    simp only [pow_succ, mul_zero]
    congr 1 <;> ring

/-- The late barrier is the sum of four exponentials with coefficients `B_*`, `c`, `B_*d`, `cd`,
where `c = 4KY⁻⁴e^{s₁/4}` and `d = e^{4(s₁ − 2)}`. -/
private theorem lb_eq (Bs K Y s₁ : ℝ) (hK : 0 < K) :
    lateBarrier Bs K Y s₁ =
      lateBarrier_four Bs (4 * K * Y ^ (-4 : ℝ) * Real.exp (s₁ / 4))
        (Bs * Real.exp (4 * (s₁ - 2)))
        (4 * K * Y ^ (-4 : ℝ) * Real.exp (s₁ / 4) * Real.exp (4 * (s₁ - 2))) := by
  funext s
  have e1 : Real.exp (-(s - s₁) / 4) = Real.exp (s₁ / 4) * Real.exp (-(1 / 4) * s) := by
    rw [← Real.exp_add]
    ring_nf
  have e2 : Real.exp (4 * (s₁ - 2 - s)) = Real.exp (4 * (s₁ - 2)) * Real.exp (-4 * s) := by
    rw [← Real.exp_add]
    ring_nf
  have e3 : Real.exp (-(17 / 4) * s) = Real.exp (-(1 / 4) * s) * Real.exp (-4 * s) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [lateBarrier, envPlus, lateBarrier_four, e1, e2, e3]
  field_simp
  ring

/-- `e⁴ ≥ 47`. -/
private theorem lb_exp_four : (47 : ℝ) ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [e]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h.le 4]

/-- The facts of the late barrier used by the drift of (13.17) after `s₁`: `B₃` is
`C³`, `B₃ ≥ B_*`, `B₃ ≥ Kb₊`, `B₃ ≥ Kb₊e^{4(s₁ − 2 − s)}`, `B₃ ≤ 2Kb₊` for `s ≥ s₁ − 2`,
`1 + B₃'/B₃ ≥ 2/3` for `s ≥ s₁ − 1`, and `|B₃^{(j)}| ≤ 77B₃` for `j = 1, 2, 3`. -/
theorem lateBarrier_facts : ∀ Bs K Y s₁ : ℝ, 0 < Bs → 0 < K → 0 < Y →
    let B := lateBarrier Bs K Y s₁
    ContDiff ℝ 3 B ∧ (∀ s, Bs ≤ B s) ∧ (∀ s, K * envPlus Bs K Y s₁ s ≤ B s) ∧
      (∀ s, K * envPlus Bs K Y s₁ s * Real.exp (4 * (s₁ - 2 - s)) ≤ B s) ∧
      (∀ s, s₁ - 2 ≤ s → B s ≤ 2 * (K * envPlus Bs K Y s₁ s)) ∧
      (∀ s, s₁ - 1 ≤ s → 2 / 3 ≤ 1 + deriv B s / B s) ∧
      ∀ s, ∀ j ∈ Finset.Icc 1 3, |iteratedDeriv j B s| ≤ 77 * B s := by
  intro Bs K Y s₁ hBs hK hY B
  -- `Kb₊ = B_* + x` with `x ≥ 0`
  have hP : ∀ s, Bs ≤ K * envPlus Bs K Y s₁ s := fun s => by
    have hx : 0 ≤ K * (4 * Y ^ (-4 : ℝ) * Real.exp (-(s - s₁) / 4)) := by positivity
    have e : K * envPlus Bs K Y s₁ s = Bs + K * (4 * Y ^ (-4 : ℝ) * Real.exp (-(s - s₁) / 4)) := by
      simp only [envPlus]
      field_simp
    linarith
  have hB : ∀ s, B s = K * envPlus Bs K Y s₁ s * (1 + Real.exp (4 * (s₁ - 2 - s))) :=
    fun s => rfl
  set c := 4 * K * Y ^ (-4 : ℝ) * Real.exp (s₁ / 4) with hc
  set d := Real.exp (4 * (s₁ - 2)) with hd
  have hc0 : 0 ≤ c := by positivity
  have hd0 : 0 < d := Real.exp_pos _
  have hBf : B = lateBarrier_four Bs c (Bs * d) (c * d) := lb_eq Bs K Y s₁ hK
  have hBpos : ∀ s, 0 < B s := fun s => by
    rw [hB]
    have := hP s
    have := Real.exp_pos (4 * (s₁ - 2 - s))
    have : 0 < K * envPlus Bs K Y s₁ s := by linarith
    positivity
  refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s j hj => ?_⟩
  · -- `C³`
    rw [hBf]
    unfold lateBarrier_four
    fun_prop
  · -- `B₃ ≥ B_*`
    rw [hB]
    have h1 := hP s
    have h2 := Real.exp_pos (4 * (s₁ - 2 - s))
    nlinarith
  · -- `B₃ ≥ Kb₊`
    rw [hB]
    have h1 := hP s
    have h2 := Real.exp_pos (4 * (s₁ - 2 - s))
    nlinarith
  · -- `B₃ ≥ Kb₊e^{4(s₁ − 2 − s)}`
    rw [hB]
    have h1 := hP s
    nlinarith
  · -- `B₃ ≤ 2Kb₊` after `s₁ − 2`
    rw [hB]
    have h1 := hP s
    have h2 : Real.exp (4 * (s₁ - 2 - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  · -- `1 + B₃'/B₃ ≥ 2/3` after `s₁ − 1`
    have hBs : 0 < B s := hBpos s
    have hd' : deriv B s =
        lateBarrier_four 0 (c * (-(1 / 4))) (Bs * d * (-4)) (c * d * (-(17 / 4))) s := by
      rw [hBf, lb_four_deriv]
    have hu : d * Real.exp (-4 * s) ≤ 1 / 47 := by
      have e : d * Real.exp (-4 * s) = Real.exp (4 * (s₁ - 2 - s)) := by
        rw [hd, ← Real.exp_add]
        ring_nf
      rw [e]
      have h1 : Real.exp (4 * (s₁ - 2 - s)) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-4) * Real.exp 4 = 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [lb_exp_four, Real.exp_pos (-4)]
    have e3 : Real.exp (-(17 / 4) * s) = Real.exp (-(1 / 4) * s) * Real.exp (-4 * s) := by
      rw [← Real.exp_add]
      ring_nf
    have key : -(1 / 3) * B s ≤ deriv B s := by
      rw [hd', hBf]
      simp only [lateBarrier_four, e3]
      set x := c * Real.exp (-(1 / 4) * s)
      set u := d * Real.exp (-4 * s)
      have hx : 0 ≤ x := by positivity
      have hu0 : 0 ≤ u := by positivity
      have ex : c * Real.exp (-(1 / 4) * s) = x := rfl
      have eu : d * Real.exp (-4 * s) = u := rfl
      have r1 : Bs * d * Real.exp (-4 * s) = Bs * u := by rw [← eu]; ring
      have r2 : c * d * (Real.exp (-(1 / 4) * s) * Real.exp (-4 * s)) = x * u := by
        rw [← ex, ← eu]; ring
      have r3 : Bs * d * -4 * Real.exp (-4 * s) = -4 * (Bs * u) := by rw [← eu]; ring
      have r4 : c * d * -(17 / 4) * (Real.exp (-(1 / 4) * s) * Real.exp (-4 * s)) =
          -(17 / 4) * (x * u) := by rw [← ex, ← eu]; ring
      have r5 : c * -(1 / 4) * Real.exp (-(1 / 4) * s) = -(1 / 4) * x := by rw [← ex]; ring
      rw [r1, r2, r3, r4, r5]
      nlinarith [mul_nonneg hx hu0, mul_nonneg hBs.le hu0]
    have : -(1 / 3) ≤ deriv B s / B s := by
      rw [le_div_iff₀ hBs]
      linarith
    linarith
  · -- `|B₃^{(j)}| ≤ 77B₃`
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.mp hj
    have hBs : 0 < B s := hBpos s
    have hit : iteratedDeriv j B s = lateBarrier_four (Bs * 0 ^ j) (c * (-(1 / 4)) ^ j)
        (Bs * d * (-4) ^ j) (c * d * (-(17 / 4)) ^ j) s := by
      rw [hBf, lb_four_iter]
    have hBe : B s = lateBarrier_four Bs c (Bs * d) (c * d) s := by rw [hBf]
    rw [hit, hBe]
    simp only [lateBarrier_four]
    have h0 : (0 : ℝ) ^ j = 0 := zero_pow (by omega)
    rw [h0, mul_zero, zero_add]
    have E1 := Real.exp_pos (-(1 / 4) * s)
    have E2 := Real.exp_pos (-4 * s)
    have E3 := Real.exp_pos (-(17 / 4) * s)
    have hBd : 0 ≤ Bs * d := by positivity
    have hcd : 0 ≤ c * d := by positivity
    -- `|λ|^j ≤ 77` for the three rates and `j ≤ 3`
    have p1 : |(-(1 / 4) : ℝ) ^ j| ≤ 77 := by
      rw [abs_pow]
      calc |(-(1 / 4) : ℝ)| ^ j ≤ 1 := pow_le_one₀ (by norm_num [abs_le]) (by norm_num [abs_le])
        _ ≤ 77 := by norm_num
    have p2 : |(-4 : ℝ) ^ j| ≤ 77 := by
      rw [abs_pow]
      interval_cases j <;> norm_num
    have p3 : |(-(17 / 4) : ℝ) ^ j| ≤ 77 := by
      rw [abs_pow]
      interval_cases j <;> norm_num
    have t : ∀ (a e r : ℝ), 0 ≤ a → 0 < e → |r| ≤ 77 → |a * r * e| ≤ 77 * (a * e) :=
      fun a e r ha he hr => by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos he]
        nlinarith [mul_nonneg ha he.le]
    have q1 := t c _ _ hc0 E1 p1
    have q2 := t (Bs * d) _ _ hBd E2 p2
    have q3 := t (c * d) _ _ hcd E3 p3
    calc |c * (-(1 / 4)) ^ j * Real.exp (-(1 / 4) * s) +
          Bs * d * (-4) ^ j * Real.exp (-4 * s) +
          c * d * (-(17 / 4)) ^ j * Real.exp (-(17 / 4) * s)|
        ≤ |c * (-(1 / 4)) ^ j * Real.exp (-(1 / 4) * s)| +
          |Bs * d * (-4) ^ j * Real.exp (-4 * s)| +
          |c * d * (-(17 / 4)) ^ j * Real.exp (-(17 / 4) * s)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 77 * (Bs + c * Real.exp (-(1 / 4) * s) + Bs * d * Real.exp (-4 * s) +
          c * d * Real.exp (-(17 / 4) * s)) := by nlinarith

/-- The scales of the window from Lemma 2 in both ratios: for large `𝔪`,
`c_Y log 𝔪 ≤ Y ≤ log 𝔪` with `c_Y = min(a_E, 1)/(4π)`. -/
theorem late_scales (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) →
    ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    min aE 1 / (4 * Real.pi) * Real.log 𝔪 ≤ m.im ∧ m.im ≤ Real.log 𝔪 := by
  obtain ⟨𝔪c, hcen⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  have ha'E : a' ≤ aE := min_le_left _ _
  refine ⟨max 𝔪c (Real.exp 5), ?_⟩
  intro 𝔪 h𝔪 l _ hl E hE m hm
  have hpi := Real.pi_gt_three
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪e : Real.exp 5 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪pos : 0 < 𝔪 := lt_of_lt_of_le (Real.exp_pos _) h𝔪e
  have h𝔪1 : 1 ≤ 𝔪 := by
    have := Real.add_one_le_exp 5
    linarith
  have hΛ : 5 ≤ Real.log 𝔪 := by
    rw [← Real.log_exp 5]
    exact Real.log_le_log (Real.exp_pos _) h𝔪e
  obtain ⟨-, hY2, -, -⟩ := (hcen 𝔪 h𝔪c l hl E hE).2 m hm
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
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith [min_le_right aE 1])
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
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · nlinarith

section Interface

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The successful history of §13.8 in the low ratio up to `s₁ = 3 log Y`: at every node with
`s_k ≤ s₁` the positive solution continues, (13.3) holds with error `C_*Δ` and
`‖(I − Q)⁻¹‖ ≤ C_a`, both sums of (13.7) stay within `d_M`, `b_M`, and (13.4)
holds in the form `ε ≤ C_εe^{−s}/Y²`, `b ≤ C_*Y^{−1/2}(1 + log Y)⁶e^{−.02s}`. -/
def LoGood (E 𝔪 ρ Ca Cs Δ dM bM Ce : ℝ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ k : ℕ, k ≤ n → gridTime g k ≤ 3 * Real.log m.im →
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let s := gridTime g k
    let Q := analyticQ d.G d.β
    let Y := m.im
    let ε := d.J 0 / d.m
    (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
      supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
        opNorm (Q - refQ (analyticQ d0.G d0.β) s) ≤ Cs * Δ ∧
      IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca ∧
      LoewnerLe ((1 - Cs * Δ) • refL d0.Lap c₀ s) d.Lap ∧
      LoewnerLe d.Lap ((1 + Cs * Δ) • refL d0.Lap c₀ s) ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dM ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bM ∧
      ε ≤ Ce * Real.exp (-s) / Y ^ 2 ∧
      bQty d ≤ Cs * Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s)}

end Interface

/-- The statement of §13.8 that the low ratio supplies to §13.9, the barriers (13.34)
to (13.39) with (13.4) to `s₁`: for the window
exponent and the free gap constants there are `C_a`, `C_ε`; for every `C_L ≥ 4`, `D_* > 0`,
`0 < C_T ≤ 7`, `a_ρ ≥ 19` there are `C_*`, `A_g`, `𝔪₀` such that, in the low ratio
`|E|/η ≤ (log 𝔪)²`, on every grid with final time at most `C_T log 𝔪` and mesh `≤ V^{−A_g}`,
the successful history of §13.8 with the comparison stops `d_M = Y^{−.45}`, `b_M = Y^{−1.3}`
fails with probability at most `𝔪^{−D_*}`. -/
def LowRatioOut (aE cg Cg : ℝ) : Prop :=
  ∃ Ca Ce : ℝ, 0 < Ca ∧ 0 < Ce ∧
  ∀ CL DS CT aρ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
  ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
  ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
  ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
  |E| / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im ≤ Real.log 𝔪 ^ 2 →
  ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
  g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
  let Y := m.im
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let dM := Y ^ (-(0.45 : ℝ))
  let bM := Y ^ (-(1.3 : ℝ))
  let Δ := dM + Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
  (gridMeasure P).real (LoGood (l := l) (Ωs := Ωs) E 𝔪 ρ Ca Cs Δ dM bM Ce m g)ᶜ ≤ 𝔪 ^ (-DS)

/-! ### Borel measurability of the node conditions -/

/-- Complex matrix inversion is Borel. -/
private theorem lb_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

omit [NeZero l] in
/-- The entries of a measurable matrix are measurable. -/
private theorem lb_meas_entry {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) (a b : Site l) :
    Measurable fun q => M q a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h)

omit [NeZero l] in
/-- A matrix with measurable entries is measurable. -/
private theorem lb_meas_of {α : Type*} [MeasurableSpace α] {f : α → Site l → Site l → ℂ}
    (h : ∀ a b, Measurable fun q => f q a b) : Measurable fun q => (of (f q) : Matrix _ _ ℂ) :=
  measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => h a b

/-- Differences of measurable matrices are measurable. -/
private theorem lb_meas_sub {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun q => A q - B q := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  exact continuous_sub.measurable2 hA hB

/-- The field, `Q = βG∘G`, `J₀` and `𝓛` of the data of §13 are Borel functions of the state and
the field. -/
private theorem lb_clData_meas (E γ Y : ℝ) :
    Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).ν) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        analyticQ (clData E γ Y q.1 q.2).G (clData E γ Y q.1 q.2).β) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).J 0) ∧
      Measurable (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).Lap) := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  set d := fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => clData E γ Y q.1 q.2 with hd
  change Measurable (fun q => (d q).ν) ∧ Measurable (fun q => analyticQ (d q).G (d q).β) ∧
    Measurable (fun q => (d q).J 0) ∧ Measurable (fun q => (d q).Lap)
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hG : Measurable fun q => (d q).G := by
    simp only [hd, clData]
    exact (continuous_const_smul ((Y⁻¹ : ℝ) : ℂ)).measurable.comp (lb_meas_inv hP.measurable)
  have hβ : Measurable fun q => (d q).β := by
    simp only [hd, clData, remVar]
    fun_prop
  have hm : ∀ q, (d q).m = 1 / (γ * Y) := fun q => rfl
  have hνv : Measurable fun q => (d q).ν := by
    simp only [hd, clData]
    fun_prop
  have hν : ∀ a, Measurable fun q => (d q).ν a := fun a => (measurable_pi_apply a).comp hνv
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a => by
    simp only [RespData.y]
    exact Complex.measurable_im.comp (hν a)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, hm]
    exact ((hβ.div_const _)).mul ((hy a).pow_const 2)
  have hC : ∀ a b, Measurable fun q => (d q).C a b := fun a b => by
    simp only [RespData.C, of_apply]
    have := lb_meas_entry hG a b
    have h1 := (Real.continuous_sqrt.measurable.comp (hy a))
    have h2 := (Real.continuous_sqrt.measurable.comp (hy b))
    fun_prop
  have hD : ∀ a b, Measurable fun q => (d q).D a b := fun a b => by
    simp only [RespData.D, hm]
    have := hC a b
    have := hmass a
    have := hmass b
    fun_prop
  have hrho : ∀ a b, Measurable fun q => (d q).rho a b := fun a b => by
    simp only [RespData.rho, RespData.h, hm]
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp (hβ.div_const _))
  have hJ : Measurable fun q => (d q).J 0 := by
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    exact ((hmass b).mul ((hrho a b).pow_const _)).mul ((hD a b).pow_const 2)
  have hQ : Measurable fun q => analyticQ (d q).G (d q).β := by
    refine lb_meas_of fun a b => ?_
    have := lb_meas_entry hG a b
    have := hβ
    fun_prop
  have hLap : Measurable fun q => (d q).Lap := by
    simp only [RespData.Lap]
    have h1 : Measurable fun q => (diagonal (d q).mass : Matrix (Site l) (Site l) ℝ) :=
      (continuous_id.matrix_diagonal).measurable.comp (measurable_pi_iff.mpr hmass)
    have h2 : Measurable fun q => (of ((d q).T0) : Matrix (Site l) (Site l) ℝ) := by
      refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
      simp only [of_apply, RespData.T0, hm]
      have := hC a b
      fun_prop
    have : SecondCountableTopology (Matrix (Site l) (Site l) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Site l → Site l → ℝ))
    exact continuous_sub.measurable2 h1 h2
  clear_value d
  exact ⟨hνv, hQ, hJ, hLap⟩

/-- `{M : ‖M‖ ≤ t}` in the Hilbert operator norm is closed. -/
private theorem lb_opNormLe_closed (t : ℝ) :
    IsClosed {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := by
  have e : {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} =
      ⋂ x : Site l → ℂ, {M | ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
    ext M
    simp [OpNormLe]
  rw [e]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  have : Continuous fun M : Matrix (Site l) (Site l) ℂ => M *ᵥ x :=
    Continuous.matrix_mulVec continuous_id continuous_const
  fun_prop

/-- The Hilbert operator norm is Borel. -/
private theorem lb_opNorm_meas : Measurable (opNorm : Matrix (Site l) (Site l) ℂ → ℝ) := by
  refine measurable_of_Iic fun t => ?_
  by_cases ht : 0 ≤ t
  · have e : opNorm ⁻¹' Set.Iic t = {M : Matrix (Site l) (Site l) ℂ | OpNormLe M t} := by
      ext M
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      constructor
      · intro h x
        have h0 : 0 ≤ opNorm M := Real.sInf_nonneg fun s hs => hs.1
        refine (opNormLe_opNorm M x).trans (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun a _ => sq_nonneg _))
        exact pow_le_pow_left₀ h0 h 2
      · intro h
        exact csInf_le ⟨0, fun s hs => hs.1⟩ ⟨ht, h⟩
    rw [e]
    exact (lb_opNormLe_closed t).measurableSet
  · have e : opNorm ⁻¹' Set.Iic t = (∅ : Set (Matrix (Site l) (Site l) ℂ)) := by
      ext M
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp ht) (Real.sInf_nonneg fun s hs => hs.1)
    rw [e]
    exact MeasurableSet.empty

/-- `{L : A ≼ L}` and `{L : L ≼ A}` are closed. -/
private theorem lb_loewner_closed (A : Matrix (Site l) (Site l) ℝ) :
    IsClosed {L : Matrix (Site l) (Site l) ℝ | LoewnerLe A L} ∧
      IsClosed {L : Matrix (Site l) (Site l) ℝ | LoewnerLe L A} := by
  have hc : ∀ f : Site l → ℝ, Continuous fun L : Matrix (Site l) (Site l) ℝ => f ⬝ᵥ (L *ᵥ f) :=
    fun f => continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)
  have e1 : {L : Matrix (Site l) (Site l) ℝ | LoewnerLe A L} =
      ⋂ f : Site l → ℝ, {L | f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (L *ᵥ f)} := by
    ext L; simp [LoewnerLe]
  have e2 : {L : Matrix (Site l) (Site l) ℝ | LoewnerLe L A} =
      ⋂ f : Site l → ℝ, {L | f ⬝ᵥ (L *ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f)} := by
    ext L; simp [LoewnerLe]
  rw [e1, e2]
  exact ⟨isClosed_iInter fun f => isClosed_le continuous_const (hc f),
    isClosed_iInter fun f => isClosed_le (hc f) continuous_const⟩

/-- The node conditions of §13.9 other than the continuation, at the time `s`, form a Borel set
of states and fields. -/
private theorem lb_clause_meas (E 𝔪 Δ Bs : ℝ) (m : ℂ) (s : ℝ) :
    MeasurableSet {r : ((Site l → ℝ) × ℝ) × (Site l → ℂ) |
      let d := clData E (1 / 𝔪) m.im r.1 r.2
      let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
      let c₀ := d0.β / d0.m
      supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
          opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) s) ≤ Δ ∧
        LoewnerLe ((1 - Δ) • refL d0.Lap c₀ s) d.Lap ∧
        LoewnerLe d.Lap ((1 + Δ) • refL d0.Lap c₀ s) ∧
        (3 * Real.log m.im ≤ s → d.J 0 / d.m ≤ envPlus Bs d.m m.im (3 * Real.log m.im) s)} := by
  have : SecondCountableTopology (Matrix (Site l) (Site l) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Site l → Site l → ℂ))
  obtain ⟨hν, hQ, hJ, hLap⟩ := lb_clData_meas (l := l) E (1 / 𝔪) m.im
  set d0 := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
  have hm : ∀ r : ((Site l → ℝ) × ℝ) × (Site l → ℂ),
      (clData E (1 / 𝔪) m.im r.1 r.2).m = 1 / (1 / 𝔪 * m.im) := fun r => rfl
  have h1 : Measurable fun r : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      supNorm (fun x => (clData E (1 / 𝔪) m.im r.1 r.2).ν x - m / (m.im : ℂ)) +
        opNorm (analyticQ (clData E (1 / 𝔪) m.im r.1 r.2).G (clData E (1 / 𝔪) m.im r.1 r.2).β -
          refQ (analyticQ d0.G d0.β) s) := by
    refine Measurable.add ?_ (lb_opNorm_meas.comp (lb_meas_sub hQ measurable_const))
    simp only [supNorm]
    exact Measurable.iSup fun x => (((measurable_pi_apply x).comp hν).sub_const _).norm
  have h4 := hLap (lb_loewner_closed ((1 - Δ) • refL d0.Lap (d0.β / d0.m) s)).1.measurableSet
  have h5 := hLap (lb_loewner_closed ((1 + Δ) • refL d0.Lap (d0.β / d0.m) s)).2.measurableSet
  have hε : Measurable fun r : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E (1 / 𝔪) m.im r.1 r.2).J 0 / (clData E (1 / 𝔪) m.im r.1 r.2).m := by
    simp only [hm]
    exact hJ.div_const _
  have h9 : MeasurableSet {r : ((Site l → ℝ) × ℝ) × (Site l → ℂ) |
      3 * Real.log m.im ≤ s → (clData E (1 / 𝔪) m.im r.1 r.2).J 0 /
        (clData E (1 / 𝔪) m.im r.1 r.2).m ≤
          envPlus Bs (clData E (1 / 𝔪) m.im r.1 r.2).m m.im (3 * Real.log m.im) s} := by
    simp only [hm]
    by_cases hs : 3 * Real.log m.im ≤ s
    · simp only [hs, true_implies]
      exact measurableSet_le (hJ.div_const _) measurable_const
    · simp only [hs, false_implies, Set.ofPred_true, MeasurableSet.univ]
  exact (measurableSet_le h1 measurable_const).inter (h4.inter (h5.inter h9))

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The node conditions of §13.9 at node `k` of the grid path `ω`, with `γ = 1/𝔪`,
`s₁ = 3 log Y`: the positive solution continues to `k`, (13.3) holds with
error `Δ` (`‖ν/Y − m/Y‖_∞ + ‖Q − Q̄_s‖ ≤ Δ`, `(1 − Δ)𝓛̄_s ≼ 𝓛 ≼ (1 + Δ)𝓛̄_s`), and `ε ≤ b₊(s)` of
(13.4) once `s ≥ s₁`. -/
def LateNode (E 𝔪 ρ Δ Bs : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : Prop :=
  let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
  let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d0.β / d0.m
  let s := gridTime g k
  (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) s) ≤ Δ ∧
    LoewnerLe ((1 - Δ) • refL d0.Lap c₀ s) d.Lap ∧
    LoewnerLe d.Lap ((1 + Δ) • refL d0.Lap c₀ s) ∧
    (3 * Real.log m.im ≤ s → d.J 0 / d.m ≤ envPlus Bs d.m m.im (3 * Real.log m.im) s)

/-- The first node `k ≤ n` at which the node conditions of §13.9 fail, and `n + 1` if they hold
at every node. -/
def lateNodeStop (E 𝔪 ρ Δ Bs : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) :
    ℕ := by
  classical
  exact ((Finset.range (n + 2)).filter fun k => ∀ i : ℕ, i < k → LateNode E 𝔪 ρ Δ Bs m g ω i).sup id

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem lb_gridX_meas (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

/-- The node conditions of §13.9 at node `k` form an event of the past at `k`. -/
private theorem lb_node_meas (E 𝔪 ρ Δ Bs : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ) :
    MeasurableSet[gridPast k]
      {ω : GridSpace (Site l) n Ωs | LateNode E 𝔪 ρ Δ Bs m g ω k} := by
  obtain ⟨hS, hV⟩ := rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g k
  have hq : Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs =>
      (((gridX g (1 / 𝔪) k ω, gridTime g k), (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) :
        ((Site l → ℝ) × ℝ) × (Site l → ℂ))) :=
    ((lb_gridX_meas g (1 / 𝔪) le_rfl).prodMk measurable_const).prodMk hV
  have hA : MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
      (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true} :=
    hS (measurableSet_singleton true)
  have hB := hq (lb_clause_meas (l := l) E 𝔪 Δ Bs m (gridTime g k))
  have e : {ω : GridSpace (Site l) n Ωs | LateNode E 𝔪 ρ Δ Bs m g ω k} =
      {ω : GridSpace (Site l) n Ωs | (rootPath E (1 / 𝔪) ρ m g ω k).isSome = true} ∩
        ((fun ω : GridSpace (Site l) n Ωs =>
          (((gridX g (1 / 𝔪) k ω, gridTime g k), (rootPath E (1 / 𝔪) ρ m g ω k).getD 0) :
            ((Site l → ℝ) × ℝ) × (Site l → ℂ))) ⁻¹' {r : ((Site l → ℝ) × ℝ) × (Site l → ℂ) |
          let d := clData E (1 / 𝔪) m.im r.1 r.2
          let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
          let c₀ := d0.β / d0.m
          supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
              opNorm (analyticQ d.G d.β - refQ (analyticQ d0.G d0.β) (gridTime g k)) ≤ Δ ∧
            LoewnerLe ((1 - Δ) • refL d0.Lap c₀ (gridTime g k)) d.Lap ∧
            LoewnerLe d.Lap ((1 + Δ) • refL d0.Lap c₀ (gridTime g k)) ∧
            (3 * Real.log m.im ≤ gridTime g k →
              d.J 0 / d.m ≤ envPlus Bs d.m m.im (3 * Real.log m.im) (gridTime g k))}) := by
    ext ω
    simp only [LateNode, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  rw [e]
  exact hA.inter hB

/-- The first failure of the node conditions of §13.9 is a stopping index from node `0`; the
node conditions hold at every node before it; it is `n + 1` when they hold at every node. -/
theorem lateNodeStop_isStopIdx (E 𝔪 ρ Δ Bs : ℝ) (m : ℂ) (g : GridNodes n) :
    IsStopIdx (ι := Site l) 0 (lateNodeStop (Ωs := Ωs) E 𝔪 ρ Δ Bs m g) ∧
      ∀ ω : GridSpace (Site l) n Ωs,
        (∀ k : ℕ, k < lateNodeStop E 𝔪 ρ Δ Bs m g ω → LateNode E 𝔪 ρ Δ Bs m g ω k) ∧
        ((∀ k : ℕ, k ≤ n → LateNode E 𝔪 ρ Δ Bs m g ω k) → lateNodeStop E 𝔪 ρ Δ Bs m g ω = n + 1) := by
  classical
  -- `τ ≤ j` exactly when `j ≥ n + 1` or the conditions fail at some node `i ≤ j`
  have hle : ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ), lateNodeStop E 𝔪 ρ Δ Bs m g ω ≤ j ↔
      (n + 1 ≤ j ∨ ∃ i, i ≤ j ∧ ¬ LateNode E 𝔪 ρ Δ Bs m g ω i) := fun ω j => by
    unfold lateNodeStop
    rw [Finset.sup_le_iff]
    constructor
    · intro h
      by_cases hn : n + 1 ≤ j
      · exact Or.inl hn
      · refine Or.inr ?_
        by_contra hall
        push Not at hall
        have hmem := h (j + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          fun i hi => hall i (by omega)⟩)
        simp only [id] at hmem
        omega
    · intro h k hk
      obtain ⟨hkr, hkP⟩ := Finset.mem_filter.1 hk
      have hkn := Finset.mem_range.1 hkr
      simp only [id]
      rcases h with hn | ⟨i, hij, hi⟩
      · omega
      · by_contra hkj
        exact hi (hkP i (by omega))
  -- the stop is attained
  have hmax : ∀ ω : GridSpace (Site l) n Ωs,
      lateNodeStop E 𝔪 ρ Δ Bs m g ω ∈ (Finset.range (n + 2)).filter
        fun k => ∀ i : ℕ, i < k → LateNode E 𝔪 ρ Δ Bs m g ω i := fun ω => by
    have h0 : 0 ∈ (Finset.range (n + 2)).filter
        fun k => ∀ i : ℕ, i < k → LateNode E 𝔪 ρ Δ Bs m g ω i :=
      Finset.mem_filter.2 ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
    have hst : lateNodeStop E 𝔪 ρ Δ Bs m g ω = k₁ := by
      unfold lateNodeStop
      exact he
    rw [hst]
    exact hk₁
  refine ⟨fun j => ?_, fun ω => ⟨fun k hk => (Finset.mem_filter.1 (hmax ω)).2 k hk,
    fun hall => ?_⟩⟩
  · rw [Nat.zero_add]
    have e : {ω : GridSpace (Site l) n Ωs | lateNodeStop E 𝔪 ρ Δ Bs m g ω ≤ j} =
        {_ω | n + 1 ≤ j} ∪ ⋃ i ∈ Finset.range (j + 1),
          {ω : GridSpace (Site l) n Ωs | LateNode E 𝔪 ρ Δ Bs m g ω i}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
        Set.mem_compl_iff, exists_prop, hle]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
    rw [e]
    refine (MeasurableSet.const _).union (Finset.measurableSet_biUnion _ fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (gridPast_mono hij _ (lb_node_meas E 𝔪 ρ Δ Bs m g i)).compl
  · have h1 : n + 1 ≤ lateNodeStop E 𝔪 ρ Δ Bs m g ω := by
      unfold lateNodeStop
      exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        fun i hi => hall i (by omega)⟩)
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 (hmax ω)).1
    omega

end Node

end Anderson2D.Evol
