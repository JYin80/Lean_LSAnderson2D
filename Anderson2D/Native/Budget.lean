module

public import Anderson2D.Native.BudgetMean
public import Anderson2D.Native.BoxVariance
public import Anderson2D.Native.ExposedWindow
public import Anderson2D.Sampling.AuxSampling
public import Anderson2D.Comparison.SplitCell

/-!
# The transmission budget from the native output

Proposition 26 [ct:budget]: the native output `CtNativeOut` gives the budget `CtBudgetOut` with
the mean clause and the box clause.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Complex
open scoped ENNReal
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Warm
open Anderson2D.Sampling Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sharp
open Anderson2D.Boundary Anderson2D.Native Anderson2D.Comparison

noncomputable section

namespace Anderson2D.Native

section Energies

variable {N : ℕ} [NeZero N]

/-- The chord vanishes on the diagonal: `r²_{xx} = 0` (Section 37.2). -/
private theorem budget_chordSq_self (x : Site N) : chordSq N x x = 0 := by
  simp [chordSq]

/-- The transmission energy is the sum of the column energies,
`Σ_{ij} |(S − 1)_{ij}|² r²_{ij} = Σ_x Σ_y r²_{xy} |S_{yx}|²` (Section 37.2). -/
private theorem budget_transEnergy (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ x, ctColEnergy S x := by
  unfold transEnergy ctColEnergy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y = x
  · simp [h, budget_chordSq_self]
  · rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero, budgetMean_chordSq_comm y x]
    ring

/-- For a symmetric `S` the site energy `d_x = Σ_j |(S − 1)_{xj}|² r²_{xj}` is the column
energy at `x` (Section 37.2.1). -/
private theorem budget_siteEnergy (S : Matrix (Site N) (Site N) ℂ) (hS : Sᵀ = S) (x : Site N) :
    siteEnergy S x = ctColEnergy S x := by
  unfold siteEnergy scatW ctColEnergy
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · simp [h, budget_chordSq_self]
  · have e : S x y = S y x := congrFun (congrFun hS y) x
    rw [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero, e]
    ring

/-- Each site lies in at most `l²` squares of side `l`, so the sum over corners of the box
averages of a nonnegative function is at most its sum (Section 40.5). -/
private theorem budget_box_sum (l : ℕ) (hl : 0 < l) (g : Site N → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ z, boxAvg N l g z ≤ ∑ x, g x := by
  unfold boxAvg boxSq
  have h1 : ∀ z : Site N, ∑ x ∈ (Finset.range l ×ˢ Finset.range l).image
      (fun p : ℕ × ℕ => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N))), g x ≤
      ∑ p ∈ Finset.range l ×ˢ Finset.range l, g (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) :=
    fun z => Finset.sum_image_le_of_nonneg fun x _ => hg x
  have h2 : ∀ p : ℕ × ℕ,
      ∑ z : Site N, g (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) = ∑ x, g x :=
    fun p => Fintype.sum_equiv (Equiv.addRight ((p.1 : ZMod N), (p.2 : ZMod N))) _ _
      (fun z => rfl)
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 hl
  calc ∑ z : Site N, ((l : ℝ) ^ 2)⁻¹ * ∑ x ∈ (Finset.range l ×ˢ Finset.range l).image
        (fun p : ℕ × ℕ => (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N))), g x
      ≤ ∑ z : Site N, ((l : ℝ) ^ 2)⁻¹ * ∑ p ∈ Finset.range l ×ˢ Finset.range l,
          g (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h1 z) (by positivity)
    _ = ((l : ℝ) ^ 2)⁻¹ * ∑ p ∈ Finset.range l ×ˢ Finset.range l,
          ∑ z : Site N, g (z.1 + (p.1 : ZMod N), z.2 + (p.2 : ZMod N)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = ((l : ℝ) ^ 2)⁻¹ * ∑ p ∈ Finset.range l ×ˢ Finset.range l, ∑ x, g x := by
        rw [Finset.sum_congr rfl fun p _ => h2 p]
    _ = ∑ x, g x := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

end Energies

/-! ### The parameter rows -/

/-- `L_* < M⁴e^{64P} + P_*` and `e^{C_N K} ≤ N < e^{C_N K} + P_*` for the sides of (37.1)
[ph:scales] and (37.2) [ph:clock]. -/
private theorem budget_sides {M : ℝ} (hP : 0 < candPeriod M) (CN K : ℝ) :
    (auxSide M : ℝ) < M ^ (4 : ℝ) * Real.exp (64 * transP M) + candPeriod M ∧
      Real.exp (CN * K) ≤ refSide M CN K ∧
      (refSide M CN K : ℝ) < Real.exp (CN * K) + candPeriod M := by
  have hP' : (0 : ℝ) < candPeriod M := Nat.cast_pos.2 hP
  have key : ∀ X : ℝ, 0 ≤ X → X ≤ (candPeriod M : ℝ) * ⌈X / candPeriod M⌉₊ ∧
      (candPeriod M : ℝ) * ⌈X / candPeriod M⌉₊ < X + candPeriod M := by
    intro X hX
    have h1 := Nat.le_ceil (X / candPeriod M)
    have h2 := Nat.ceil_lt_add_one (div_nonneg hX hP'.le)
    constructor
    · calc X = candPeriod M * (X / candPeriod M) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hP'.le
    · calc (candPeriod M : ℝ) * ⌈X / candPeriod M⌉₊ < candPeriod M * (X / candPeriod M + 1) :=
            mul_lt_mul_of_pos_left h2 hP'
        _ = X + candPeriod M := by field_simp
  have hX : 0 ≤ M ^ (4 : ℝ) * Real.exp (64 * transP M) := by
    by_cases hM : 0 ≤ M
    · exact mul_nonneg (Real.rpow_nonneg hM _) (Real.exp_pos _).le
    · have : M ^ (4 : ℝ) = M ^ (4 : ℕ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [this]
      positivity
  obtain ⟨-, ha⟩ := key _ hX
  obtain ⟨hb1, hb2⟩ := key _ (Real.exp_pos (CN * K)).le
  refine ⟨?_, ?_, ?_⟩
  · unfold auxSide; push_cast; exact ha
  · unfold refSide; push_cast; exact hb1
  · unfold refSide; push_cast; exact hb2

/-- Row B9–B10 arithmetic: if `P ≥ 1000`, `C'K ≥ 200P`, `A₀(log M)⁴ ≤ P` and `L_* ≤ 2e^{68P}`,
then `8r₀²L_*e^{-C'K} + η_f^{1/24} ≤ e^{-A₀(log M)⁴}` with `r₀ = η_f^{-1/12}` (Section 40.5). -/
private theorem budget_row_box {M P K Cb' A₀ : ℝ} (hP : P = transP M) (hP1000 : 1000 ≤ P)
    (hK : 200 * P ≤ Cb' * K) (hΛ : A₀ * Real.log M ^ 4 ≤ P)
    (hL : (auxSide M : ℝ) ≤ 2 * Real.exp (68 * P)) :
    8 * (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 * auxSide M / Real.exp (Cb' * K) +
      etaF M ^ (1 / 24 : ℝ) ≤ Real.exp (-(A₀ * Real.log M ^ 4)) := by
  have hr0 : (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 = Real.exp (64 / 3 * P) := by
    rw [etaF, ← hP, ← Real.exp_mul, sq, ← Real.exp_add]; ring_nf
  have hη : etaF M ^ (1 / 24 : ℝ) = Real.exp (-(16 / 3 * P)) := by
    rw [etaF, ← hP, ← Real.exp_mul]; ring_nf
  have ht : Real.exp (-P) ≤ 1 / 1001 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp P])
  have ht0 : 0 < Real.exp (-P) := Real.exp_pos _
  have hfirst : 8 * (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 * auxSide M / Real.exp (Cb' * K) ≤
      16 * (Real.exp (-P) * Real.exp (-P)) := by
    rw [hr0, div_le_iff₀ (Real.exp_pos _)]
    have e3 : Real.exp (-P) * Real.exp (-P) * Real.exp (200 * P) =
        Real.exp (64 / 3 * P) * Real.exp (68 * P) * Real.exp (332 / 3 * P - 2 * P) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have e4 : 1 ≤ Real.exp (332 / 3 * P - 2 * P) := Real.one_le_exp (by linarith)
    have e5 : Real.exp (200 * P) ≤ Real.exp (Cb' * K) := Real.exp_le_exp.2 hK
    have hA1 : 0 < Real.exp (64 / 3 * P) := Real.exp_pos _
    have hA2 : 0 < Real.exp (68 * P) := Real.exp_pos _
    calc 8 * Real.exp (64 / 3 * P) * auxSide M
        ≤ 8 * Real.exp (64 / 3 * P) * (2 * Real.exp (68 * P)) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 16 * (Real.exp (64 / 3 * P) * Real.exp (68 * P)) := by ring
      _ ≤ 16 * (Real.exp (64 / 3 * P) * Real.exp (68 * P) *
            Real.exp (332 / 3 * P - 2 * P)) := by
          have := mul_le_mul_of_nonneg_left e4 (mul_pos hA1 hA2).le
          linarith
      _ = 16 * (Real.exp (-P) * Real.exp (-P)) * Real.exp (200 * P) := by rw [← e3]; ring
      _ ≤ 16 * (Real.exp (-P) * Real.exp (-P)) * Real.exp (Cb' * K) :=
          mul_le_mul_of_nonneg_left e5 (by positivity)
  have hsecond : etaF M ^ (1 / 24 : ℝ) ≤ Real.exp (-P) * Real.exp (-P) := by
    rw [hη, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hlast : Real.exp (-P) ≤ Real.exp (-(A₀ * Real.log M ^ 4)) :=
    Real.exp_le_exp.2 (by linarith)
  have h17 := mul_le_mul_of_nonneg_left ht ht0.le
  calc _ ≤ 16 * (Real.exp (-P) * Real.exp (-P)) + Real.exp (-P) * Real.exp (-P) :=
        add_le_add hfirst hsecond
    _ = 17 * (Real.exp (-P) * Real.exp (-P)) := by ring
    _ ≤ 17 * (Real.exp (-P) * (1 / 1001)) := mul_le_mul_of_nonneg_left h17 (by norm_num)
    _ = 17 / 1001 * Real.exp (-P) := by ring
    _ ≤ Real.exp (-P) := mul_le_of_le_one_left ht0.le (by norm_num)
    _ ≤ _ := hlast

/-- The scales of (37.1) [ph:scales] for `M ≥ 6` and `log M ≤ P`: `L_c ≥ 1`, `P_* ≤ 200M`,
`M ≤ e^P` and `L_* ≤ 2e^{68P}`. -/
private theorem budget_row_scales {M P : ℝ} (hP : P = transP M) (hM6 : 6 ≤ M)
    (hlogP : Real.log M ≤ P) :
    0 < cellSide M ∧ (candPeriod M : ℝ) ≤ 200 * M ∧ M ≤ Real.exp P ∧
      (auxSide M : ℝ) ≤ 2 * Real.exp (68 * P) := by
  have hM0 : 0 < M := by linarith
  have hcs : 0 < cellSide M := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hM0 _)
  have hPst : 0 < candPeriod M := by unfold candPeriod; omega
  have hLup := (budget_sides hPst 0 0).1
  have hMP : M ≤ Real.exp P := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hM0).symm
      _ ≤ Real.exp P := Real.exp_le_exp.2 hlogP
  have hcsM : (cellSide M : ℝ) ≤ 2 * M := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hM0.le (1 / 5 : ℝ))
    have h' : M ^ (1 / 5 : ℝ) ≤ M ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h'
    unfold cellSide
    linarith
  have hPM : (candPeriod M : ℝ) ≤ 200 * M := by
    unfold candPeriod; push_cast; linarith
  have hM4 : M ^ (4 : ℝ) = M ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hM3 : 200 * M ≤ M ^ 4 := by
    have h36 : 36 ≤ M * M := by nlinarith
    have h216 : 216 ≤ M * M * M := by nlinarith
    have : M ^ 4 = M * (M * M * M) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h216 hM0.le
    linarith
  have hM4P : M ^ 4 ≤ Real.exp (4 * P) := by
    have : Real.exp (4 * P) = Real.exp P ^ 4 := by
      rw [show 4 * P = P + P + P + P by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [this]
    exact pow_le_pow_left₀ hM0.le hMP 4
  have he64 : 1 ≤ Real.exp (64 * P) := Real.one_le_exp (by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ M); linarith)
  refine ⟨hcs, hPM, hMP, ?_⟩
  rw [hM4, ← hP] at hLup
  have : Real.exp (68 * P) = Real.exp (4 * P) * Real.exp (64 * P) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  have hA : M ^ 4 ≤ M ^ 4 * Real.exp (64 * P) := le_mul_of_one_le_right (by positivity) he64
  have hB := mul_le_mul_of_nonneg_right hM4P (Real.exp_pos (64 * P)).le
  linarith

/-- For all large `M` and `c_κ ≤ Y ≤ C_κ log M`: `K = 𝔪/Y ≥ A P`, `A₀(log M)⁴ ≤ P`,
`P ≥ log M ≥ 1000`, `K ≥ 9P`, `𝔪 ≤ M` (Section 36 [bulk:upper]). -/
private theorem budget_row_KP {cκ Cκ A A₀ : ℝ} (hcκ : 0 < cκ) (hCκ : cκ ≤ Cκ) (hA : 0 < A)
    (hA₀ : 0 < A₀) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      A * transP M ≤ trialMass M / Y ∧ A₀ * Real.log M ^ 4 ≤ transP M ∧
      1000 ≤ Real.log M ∧ Real.log M ≤ transP M ∧ 9 * transP M ≤ trialMass M / Y ∧
      trialMass M ≤ M := by
  have hCκ0 : 0 < Cκ := hcκ.trans_le hCκ
  have hq0 : 0 < 1 / (A₀ + 1) := by positivity
  have hq1 : 1 / (A₀ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hA₀q : A₀ * (1 / (A₀ + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hε : (0 : ℝ) < 5 / 10 ^ 9 := by norm_num
  have hr : (0 : ℝ) < (1 - 5 / 10 ^ 9) / 4 := by norm_num
  have e1 := (isLittleO_log_rpow_atTop hε).def (c := 1 / (2 * A * Cκ)) (by positivity)
  have e2 := (isLittleO_log_rpow_atTop hr).def (c := 1 / (A₀ + 1)) hq0
  have hev := (gate_parameters_eventually hcκ hCκ0).and (e1.and (e2.and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (1000 : ℝ)).and
      (Filter.eventually_gt_atTop (0 : ℝ)))))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₀, fun M hM Y hcY hYC => ?_⟩
  obtain ⟨hg, h1, h2, hlog, hM0⟩ := hM₀ M hM
  obtain ⟨hm1, hm2, hlogP, hK9, -, -⟩ := hg Y hcY hYC
  clear hM₀ hev e1 e2 hg
  have hY : 0 < Y := hcκ.trans_le hcY
  have hPr : transP M = M ^ (1 - 5 / 10 ^ 9 : ℝ) := transP_eq_rpow hM0
  have hlog0 : 0 ≤ Real.log M := by linarith
  have hpos' : 0 < M ^ (5 / 10 ^ 9 : ℝ) := Real.rpow_pos_of_pos hM0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos', abs_of_nonneg hlog0] at h1
  have hsplit : M ^ (1 - 5 / 10 ^ 9 : ℝ) * M ^ (5 / 10 ^ 9 : ℝ) = M := by
    rw [← Real.rpow_add hM0]; norm_num
  have hP0 : 0 ≤ transP M := by rw [hPr]; exact (Real.rpow_pos_of_pos hM0 _).le
  have hKA : A * transP M ≤ trialMass M / Y := by
    rw [le_div_iff₀ hY]
    calc A * transP M * Y ≤ A * transP M * (Cκ * Real.log M) :=
          mul_le_mul_of_nonneg_left hYC (by positivity)
      _ ≤ A * transP M * (Cκ * (1 / (2 * A * Cκ) * M ^ (5 / 10 ^ 9 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCκ0.le) (by positivity)
      _ = transP M * M ^ (5 / 10 ^ 9 : ℝ) / 2 := by field_simp
      _ = M / 2 := by rw [hPr, hsplit]
      _ ≤ trialMass M := hm1
  have hposr : 0 < M ^ ((1 - 5 / 10 ^ 9) / 4 : ℝ) := Real.rpow_pos_of_pos hM0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hposr, abs_of_nonneg hlog0] at h2
  have hΛ4 : A₀ * Real.log M ^ 4 ≤ transP M := by
    have hp4 : (M ^ ((1 - 5 / 10 ^ 9) / 4 : ℝ)) ^ 4 = transP M := by
      rw [hPr, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    have hq4 : (1 / (A₀ + 1)) ^ 4 ≤ 1 / (A₀ + 1) := pow_le_of_le_one hq0.le hq1 (by norm_num)
    have hl4 : Real.log M ^ 4 ≤ (1 / (A₀ + 1)) ^ 4 * transP M := by
      rw [← hp4, ← mul_pow]; exact pow_le_pow_left₀ hlog0 h2 4
    calc A₀ * Real.log M ^ 4 ≤ A₀ * ((1 / (A₀ + 1)) ^ 4 * transP M) :=
          mul_le_mul_of_nonneg_left hl4 hA₀.le
      _ ≤ A₀ * (1 / (A₀ + 1) * transP M) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq4 hP0) hA₀.le
      _ = (A₀ * (1 / (A₀ + 1))) * transP M := by ring
      _ ≤ 1 * transP M := mul_le_mul_of_nonneg_right hA₀q hP0
      _ = transP M := one_mul _
  exact ⟨hKA, hΛ4, hlog, hlogP, hK9, hm2⟩

/-- Rows B4, B7–B12 of the proof of Proposition 26 [ct:budget] for all large `M`: with
`c_κ ≤ Y ≤ C_κ log M`, `K = 𝔪/Y`, `N = P_*⌈e^{C_N K}/P_*⌉`, `l₀ = ⌈e^{C'K}⌉` and
`r₀ = η_f^{-1/12}`: `L_* ≥ 1000 L_c`, `P_* ∣ L_*`, `K ≥ 2`, `2L_* ≤ e^{C_N K} ≤ N`,
`3P_* ≤ e^{C'K}`, `log N ≤ M²` and `8r₀²L_*e^{-C'K} + η_f^{1/24} ≤ e^{-A₀(log M)⁴}`. -/
private theorem budget_rows {cκ Cκ CN Cb' A₀ : ℝ} (hcκ : 0 < cκ) (hCκ : cκ ≤ Cκ)
    (hCb' : 0 < Cb') (hCbN : Cb' < CN) (hA₀ : 0 < A₀) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ Y : ℝ, cκ ≤ Y → Y ≤ Cκ * Real.log M →
      0 < cellSide M ∧ 1000 * cellSide M ≤ auxSide M ∧ candPeriod M ∣ auxSide M ∧
      0 < transP M ∧ 2 ≤ trialMass M / Y ∧
      2 * (auxSide M : ℝ) ≤ Real.exp (CN * (trialMass M / Y)) ∧
      Real.exp (CN * (trialMass M / Y)) ≤ refSide M CN (trialMass M / Y) ∧
      3 * (candPeriod M : ℝ) ≤ Real.exp (Cb' * (trialMass M / Y)) ∧
      Real.log (refSide M CN (trialMass M / Y)) ≤ M ^ (2 : ℝ) ∧
      8 * (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 * auxSide M / Real.exp (Cb' * (trialMass M / Y)) +
          etaF M ^ (1 / 24 : ℝ) ≤ Real.exp (-(A₀ * Real.log M ^ 4)) := by
  have hCN : 0 < CN := hCb'.trans hCbN
  obtain ⟨M₁, hM₁⟩ := scales_eventually 1 one_pos (1 / 10) (by norm_num) le_rfl
  obtain ⟨M₂, hM₂⟩ := budget_row_KP hcκ hCκ (by positivity : (0 : ℝ) < 200 / Cb') hA₀
  refine ⟨max (max M₁ M₂) (max 6 (1 + CN / cκ)), fun M hM Y hcY hYC => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : M₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM6 : 6 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMc : 1 + CN / cκ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  obtain ⟨-, -, -, -, h1000, hdvd, -⟩ := hM₁ M hM1
  obtain ⟨hKA, hΛ4, hlog, hlogP, hK9, hm2⟩ := hM₂ M hM2 Y hcY hYC
  clear hM₁ hM₂
  have hM0 : 0 < M := by linarith
  have hY : 0 < Y := hcκ.trans_le hcY
  obtain ⟨hcs, hPM, hMP, hLe⟩ := budget_row_scales rfl hM6 hlogP
  have hPst : 0 < candPeriod M := by unfold candPeriod; omega
  obtain ⟨-, hNlo, hNup⟩ := budget_sides hPst CN (trialMass M / Y)
  have hP1000 : 1000 ≤ transP M := by linarith
  have hexpP := Real.add_one_le_exp (transP M)
  have hK200 : 200 * transP M ≤ Cb' * (trialMass M / Y) := by
    have : Cb' * (200 / Cb' * transP M) = 200 * transP M := by field_simp
    have h := mul_le_mul_of_nonneg_left hKA hCb'.le
    linarith
  have hK0 : 0 ≤ trialMass M / Y := by
    have : 0 ≤ 200 / Cb' * transP M := by positivity
    linarith
  have hKN : Cb' * (trialMass M / Y) ≤ CN * (trialMass M / Y) :=
    mul_le_mul_of_nonneg_right hCbN.le hK0
  have hK2 : 2 ≤ trialMass M / Y := by linarith
  have h2L : 2 * (auxSide M : ℝ) ≤ Real.exp (CN * (trialMass M / Y)) := by
    have h4 : 4 ≤ Real.exp (transP M) := by linarith
    have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (68 * transP M)).le
    calc 2 * (auxSide M : ℝ) ≤ Real.exp (transP M) * Real.exp (68 * transP M) := by linarith
      _ = Real.exp (69 * transP M) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (CN * (trialMass M / Y)) := Real.exp_le_exp.2 (by linarith)
  have h3P : 3 * (candPeriod M : ℝ) ≤ Real.exp (Cb' * (trialMass M / Y)) := by
    have h600 : 600 ≤ Real.exp (transP M) := by linarith
    have := mul_le_mul h600 hMP hM0.le (Real.exp_pos (transP M)).le
    calc 3 * (candPeriod M : ℝ) ≤ Real.exp (transP M) * Real.exp (transP M) := by linarith
      _ = Real.exp (2 * transP M) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Cb' * (trialMass M / Y)) := Real.exp_le_exp.2 (by linarith)
  have hNpos : (0 : ℝ) < refSide M CN (trialMass M / Y) := lt_of_lt_of_le (Real.exp_pos _) hNlo
  have hlogN : Real.log (refSide M CN (trialMass M / Y)) ≤ M ^ (2 : ℝ) := by
    have hPN : (candPeriod M : ℝ) ≤ Real.exp (CN * (trialMass M / Y)) := by
      have := Real.exp_le_exp.2 hKN
      have : (0 : ℝ) ≤ candPeriod M := Nat.cast_nonneg _
      linarith
    have hN2 : (refSide M CN (trialMass M / Y) : ℝ) ≤ 2 * Real.exp (CN * (trialMass M / Y)) := by
      linarith
    have hl := Real.log_le_log hNpos hN2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
    have hKM : trialMass M / Y ≤ M / cκ := div_le_div₀ hM0.le hm2 hcκ hcY
    have hCK : CN * (trialMass M / Y) ≤ CN * (M / cκ) := mul_le_mul_of_nonneg_left hKM hCN.le
    have hsq : M * (1 + CN / cκ) ≤ M * M := mul_le_mul_of_nonneg_left hMc hM0.le
    have hl2 := Real.log_two_lt_d9
    rw [Real.rpow_two]
    have : M * (1 + CN / cκ) = M + CN * (M / cκ) := by ring
    nlinarith
  exact ⟨hcs, h1000, hdvd, by linarith, hK2, h2L, hNlo, h3P, hlogN,
    budget_row_box rfl hP1000 hK200 hΛ4 hLe⟩

/-- Proposition 26 [ct:budget] from the native output: `CtNativeOut → CtBudgetOut`. -/
theorem ctBudget_of_native {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (cκ Cκ : ℝ) (hcκ : 0 < cκ) (hCκ : cκ ≤ Cκ)
    (h7 : CtNativeOut κ C₀ C c cκ Cκ) :
    CtBudgetOut χ κ C₀ C c D₁ D₂ Db cκ Cκ := by
  obtain ⟨Cs, hCs, n, M₀', hNat⟩ := h7
  refine ⟨Real.pi ^ 2 * (Cs + 1), 2 * Real.pi ^ 2 * (Cs + 1), by positivity, by positivity,
    fun CN Cb' A₀ hCb' hCbN hA₀ => ?_⟩
  obtain ⟨MA, hMA⟩ := ct_aux_compare hχ κ C₀ C c D₁ D₂ Db hκ.1 hC₀ hC hc hD₁ hD₂ hDb Cs hCs
  obtain ⟨MB, hMB⟩ := ct_budget_mean hχ κ C₀ C c D₁ D₂ Db hκ.1 hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨MC, hMC⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ.1 hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨MD, hMD⟩ := budget_rows hcκ hCκ hCb' hCbN hA₀
  refine ⟨max (max M₀' MA) (max MB (max MC MD)), fun M hM cc hcc => ?_⟩
  have hM₀' : M₀' ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMA' : MA ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMB' : MB ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMC' : MC ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMD' : MD ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨Y, hY1, hY2, hY3, hY4, hblk⟩ := hNat M hM₀' cc hcc
  refine ⟨Y, hY1, hY2, hY3, hY4, fun N _ hN c₀ => ?_⟩
  obtain ⟨hcs, h1000, hPL, hP0, hK2, h2L, hNlo, h3P, hlogN, hbox⟩ := hMD M hMD' Y hY1 hY2
  clear hNat hMD
  have hL0 : NeZero (auxSide M) := ⟨by omega⟩
  have hPc : candPeriod M = 100 * cellSide M := rfl
  -- (AUX) on the auxiliary torus
  have hAux := (hMA M hMA' cc hcc (Cs * (trialMass M / Y)) n (auxSide M) rfl 0
    (hblk (auxSide M) rfl 0)).2
  -- the reference side
  have hPN : candPeriod M ∣ N := by rw [hN]; exact Nat.dvd_mul_right _ _
  have hNR : (refSide M CN (trialMass M / Y) : ℝ) = N := by rw [hN]
  have h2LN : 2 * auxSide M ≤ N := by
    have : ((2 * auxSide M : ℕ) : ℝ) ≤ N := by push_cast; rw [← hNR]; linarith
    exact_mod_cast this
  have hlogN' : Real.log N ≤ M ^ (2 : ℝ) := by rw [← hNR]; exact hlogN
  obtain ⟨hM0, hM1, hM2, hM3⟩ := hMB M hMB' cc hcc (auxSide M) rfl N hPN h2LN hlogN' c₀
  -- the law
  have hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := hMC M hMC' cc hcc
  set μ := stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ)) with hμ
  have hμp : IsProbabilityMeasure μ :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  have hσ1 : markProb M ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hunit := budgetMean_exposed_unit χ M D₁ D₂ Db cc c₀ hσ1
  -- the column energies and the copied columns
  set K := trialMass M / Y with hK
  set R := auxSide M / 4 with hR
  set B : ℝ := 8 * (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 with hB
  set F := ctCopyCol (auxSide M) N R ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E (Real.sqrt (etaF M))
    with hF
  set d : Site N → (Site N → ℝ) × (Site N → ℝ) → ℝ :=
    fun x w => ctColEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) x with hd
  set e : Site N → (Site N → ℝ) × (Site N → ℝ) → ℝ :=
    fun x w => F (ctResid (candPeriod M) c₀ x) (ctWindow N R x w) with he
  have hF_meas : ∀ ρ, Measurable (F ρ) := fun ρ => (hM3 ρ).1
  have he_meas : ∀ x, Measurable (e x) := fun x => (hF_meas _).comp (ctWindow_measurable N R x)
  have he_bd : ∀ᵐ w ∂μ, ∀ x, 0 ≤ e x w ∧ e x w ≤ B :=
    hunit.mono fun w hw x => (hM3 _).2 _ fun v => (hw _).1
  have he_int : ∀ x, Integrable (e x) μ := fun x =>
    budgetMean_integrable μ (he_meas x) B (he_bd.mono fun w hw => hw x)
  have he0 : ∀ x w, 0 ≤ e x w := fun x w => budgetMean_copyCol_nonneg _ _ _ _ _ _ _ _
  have hd_int : ∀ x, Integrable (d x) μ := hM0
  have hg_int : ∀ x, Integrable (fun w => |d x w - e x w|) μ := fun x =>
    ((hd_int x).sub (he_int x)).abs
  have hM1' : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, |d x w - e x w| ∂μ ≤ etaF M ^ (1 / 24 : ℝ) := hM1
  -- (M2) with (AUX)
  have hmean_e : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ ≤ Real.pi ^ 2 * (Cs * K + 1) := by
    have hpi : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ ≤ _ := hM2
      _ ≤ Real.pi ^ 2 / 2 * ((2 * (Cs * K) + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hAux]) hpi
      _ = Real.pi ^ 2 * (Cs * K + 1) := by ring
  have hsum_d : ∑ x, ∫ w, d x w ∂μ ≤
      ∑ x, ∫ w, e x w ∂μ + ∑ x, ∫ w, |d x w - e x w| ∂μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← integral_add (he_int x) (hg_int x)]
    exact integral_mono (hd_int x) ((he_int x).add (hg_int x))
      fun w => sub_le_iff_le_add'.1 (le_abs_self _)
  have hη1 : etaF M ^ (1 / 24 : ℝ) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) (by norm_num)
  have hpi9 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hS_symm : ∀ w : (Site N → ℝ) × (Site N → ℝ),
      (scatMatrix (torusHam N w.1) w.2 cc.E 0)ᵀ = scatMatrix (torusHam N w.1) w.2 cc.E 0 :=
    fun w => scatMatrix_transpose (budgetMean_ham_symm w.1) _ _ _
  simp only [BudgetHyp]
  refine ⟨?_, ?_⟩
  · -- the mean clause
    have h1 : ∫ w, transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) ∂μ =
        ∑ x, ∫ w, d x w ∂μ := by
      rw [← integral_finsetSum _ fun x _ => hd_int x]
      exact integral_congr_ae (ae_of_all _ fun w => budget_transEnergy _)
    rw [h1]
    have hK1 : Real.pi ^ 2 * 2 ≤ Real.pi ^ 2 * K := mul_le_mul_of_nonneg_left hK2 (by positivity)
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, d x w ∂μ
        ≤ ((N : ℝ) ^ 2)⁻¹ * (∑ x, ∫ w, e x w ∂μ + ∑ x, ∫ w, |d x w - e x w| ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_d (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ +
          ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, |d x w - e x w| ∂μ := by ring
      _ ≤ Real.pi ^ 2 * (Cs * K + 1) + etaF M ^ (1 / 24 : ℝ) := add_le_add hmean_e hM1'
      _ ≤ Real.pi ^ 2 * (Cs + 1) * K := by linarith
  · -- the box clause
    set l₀ := ⌈Real.exp (Cb' * K)⌉₊ with hl₀
    have hl₀e : Real.exp (Cb' * K) ≤ l₀ := Nat.le_ceil _
    have hPl : candPeriod M ≤ l₀ := by
      have : (candPeriod M : ℝ) ≤ l₀ := by
        linarith [Nat.cast_nonneg (α := ℝ) (candPeriod M)]
      exact_mod_cast this
    have hK0 : 0 ≤ K := by linarith
    have hlN : l₀ ≤ N := by
      rw [hl₀]
      apply Nat.ceil_le.2
      rw [← hNR]
      exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCbN.le hK0)).trans hNlo
    have hl₀pos : 0 < l₀ := lt_of_lt_of_le (by omega) hPl
    have hl0r : (0 : ℝ) < l₀ := Nat.cast_pos.2 hl₀pos
    have hRN : 2 * R + 2 * candPeriod M ≤ N := by rw [hR]; omega
    -- independence beyond `2R + 2P_*` (W2)
    have hind : ∀ x y, 2 * R + 2 * candPeriod M < torusDist x y → IndepFun (e x) (e y) μ :=
      fun x y hxy => (ct_window_indep χ M D₁ D₂ Db cc hcell (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        N hPN c₀ R x y hxy).comp (hF_meas _) (hF_meas _)
    -- the mean of a box average of the copied columns (W3)
    have hc_ge : ∀ z, ∫ w, boxAvg N l₀ (fun x => e x w) z ∂μ ≤
        2 * Real.pi ^ 2 * (Cs + 1) * K := by
      intro z
      have hW := (ct_window_average χ M D₁ D₂ Db cc hcell (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        N N hPN hPN c₀ c₀ R hRN hRN (fun ρ u => ENNReal.ofReal (F ρ u))
        (fun ρ => ENNReal.measurable_ofReal.comp (hF_meas ρ))).2 l₀ hPl hlN z
      have hfin : ∀ x, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ ≠ ⊤ := fun x =>
        (he_int x).lintegral_lt_top.ne
      have hint_eq : ∀ x, ∫ w, e x w ∂μ = (∫⁻ w, ENNReal.ofReal (e x w) ∂μ).toReal := fun x =>
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (he0 x)) (he_meas x).aestronglyMeasurable
      have hL : ∫ w, boxAvg N l₀ (fun x => e x w) z ∂μ = (((l₀ : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ x ∈ boxSq N l₀ z, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ).toReal := by
        unfold boxAvg
        rw [integral_const_mul, integral_finsetSum _ fun x _ => he_int x, ENNReal.toReal_mul,
          ENNReal.toReal_sum fun x _ => hfin x, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_natCast]
        congr 1
        exact Finset.sum_congr rfl fun x _ => hint_eq x
      have hX : ((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ =
          ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ) := by
        rw [budgetMean_avg_toReal μ e he_meas he0 hfin, ENNReal.ofReal_toReal]
        exact ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.2 (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne N))))
          (ENNReal.sum_ne_top.2 fun x _ => hfin x)
      have hfac : (1 + (candPeriod M : ℝ≥0∞) / l₀) ^ 2 ≤ ENNReal.ofReal 2 := by
        have h13 : (candPeriod M : ℝ) / l₀ ≤ 1 / 3 := by
          rw [div_le_iff₀ hl0r]; linarith
        have h0 : 0 ≤ (candPeriod M : ℝ) / l₀ := by positivity
        have e1 : (candPeriod M : ℝ≥0∞) / l₀ = ENNReal.ofReal ((candPeriod M : ℝ) / l₀) := by
          rw [ENNReal.ofReal_div_of_pos hl0r, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        rw [e1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h0,
          ← ENNReal.ofReal_pow (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith
      have hW' : ((l₀ : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l₀ z, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ ≤
          ENNReal.ofReal (2 * (Real.pi ^ 2 * (Cs * K + 1))) := by
        calc ((l₀ : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l₀ z, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ
            ≤ (1 + (candPeriod M : ℝ≥0∞) / l₀) ^ 2 *
              (((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ) := hW
          _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.pi ^ 2 * (Cs * K + 1)) := by
              rw [hX]; exact mul_le_mul' hfac (ENNReal.ofReal_le_ofReal hmean_e)
          _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
      rw [hL]
      have hK1 : Real.pi ^ 2 * 1 ≤ Real.pi ^ 2 * K :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ 2 * (Real.pi ^ 2 * (Cs * K + 1)) :=
            ENNReal.toReal_le_of_le_ofReal (by positivity) hW'
        _ ≤ 2 * Real.pi ^ 2 * (Cs + 1) * K := by linarith
    -- E.6 for the copied columns
    have hvar : ∀ z, ∫ w, max (boxAvg N l₀ (fun x => e x w) z -
        2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ ≤
        B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) / (2 * (l₀ : ℝ)) := fun z =>
      (ct_box_variance μ l₀ (2 * R + 2 * candPeriod M) hlN B e he_meas
        (fun x => he_bd.mono fun w hw => hw x) hind z).2 _ (hc_ge z)
    -- the comparison term
    have hbox_int : ∀ z, Integrable (fun w => boxAvg N l₀ (fun x => |d x w - e x w|) z) μ :=
      fun z => by
        unfold boxAvg
        exact (integrable_finsetSum _ fun x _ => hg_int x).const_mul _
    have he_box_int : ∀ z, Integrable (fun w => max (boxAvg N l₀ (fun x => e x w) z -
        2 * Real.pi ^ 2 * (Cs + 1) * K) 0) μ := fun z => by
      unfold boxAvg
      exact (((integrable_finsetSum _ fun x _ => he_int x).const_mul _).sub
        (integrable_const _)).pos_part
    have hz : ∀ z, ∫ w, max (boxAvg N l₀ (siteEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) z -
        2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ ≤
        ∫ w, max (boxAvg N l₀ (fun x => e x w) z - 2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ +
          ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ := by
      intro z
      rw [← integral_add (he_box_int z) (hbox_int z)]
      refine integral_mono_of_nonneg (ae_of_all _ fun w => le_max_right _ _)
        ((he_box_int z).add (hbox_int z)) (ae_of_all _ fun w => ?_)
      dsimp only
      rw [show siteEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) = fun x => d x w from
        funext fun x => budget_siteEnergy _ (hS_symm w) x]
      have hb : boxAvg N l₀ (fun x => d x w) z ≤
          boxAvg N l₀ (fun x => e x w) z + boxAvg N l₀ (fun x => |d x w - e x w|) z := by
        unfold boxAvg
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => sub_le_iff_le_add'.1 (le_abs_self _)) (by positivity)
      have hb0 : 0 ≤ boxAvg N l₀ (fun x => |d x w - e x w|) z :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => abs_nonneg _)
      have hm := le_max_left (boxAvg N l₀ (fun x => e x w) z - 2 * Real.pi ^ 2 * (Cs + 1) * K) 0
      have hm' := le_max_right (boxAvg N l₀ (fun x => e x w) z - 2 * Real.pi ^ 2 * (Cs + 1) * K) 0
      exact max_le (by linarith) (by linarith)
    have hsum2 : ∑ z, ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ ≤
        ∑ x, ∫ w, |d x w - e x w| ∂μ := by
      rw [← integral_finsetSum _ fun z _ => hbox_int z,
        ← integral_finsetSum _ fun x _ => hg_int x]
      exact integral_mono (integrable_finsetSum _ fun z _ => hbox_int z)
        (integrable_finsetSum _ fun x _ => hg_int x)
        fun w => budget_box_sum l₀ hl₀pos _ fun x => abs_nonneg _
    have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
      simp [Site, ZMod.card, sq]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hconst : ∀ t : ℝ, ((N : ℝ) ^ 2)⁻¹ * ∑ _z : Site N, t = t := fun t => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp
    have hBD : B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) / (2 * (l₀ : ℝ)) ≤
        B * auxSide M / Real.exp (Cb' * K) := by
      have hB0 : 0 ≤ B := by positivity
      have hDn : 2 * (2 * R + 2 * candPeriod M) + 1 ≤ 2 * auxSide M := by rw [hR]; omega
      have hDr : 2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1 ≤ 2 * (auxSide M : ℝ) := by
        exact_mod_cast hDn
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_left hDr hB0
      calc B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) * Real.exp (Cb' * K)
          ≤ B * (2 * (auxSide M : ℝ)) * Real.exp (Cb' * K) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ B * (2 * (auxSide M : ℝ)) * l₀ := mul_le_mul_of_nonneg_left hl₀e (by positivity)
        _ = B * auxSide M * (2 * l₀) := by ring
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ z, ∫ w, max (boxAvg N l₀
          (siteEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) z -
          2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ z, (B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) /
            (2 * (l₀ : ℝ)) + ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            (hz z).trans (add_le_add_left (hvar z) _)) (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * (∑ _z : Site N, B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) /
            (2 * (l₀ : ℝ))) +
          ((N : ℝ) ^ 2)⁻¹ * ∑ z, ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ B * auxSide M / Real.exp (Cb' * K) + etaF M ^ (1 / 24 : ℝ) := by
          rw [hconst]
          exact add_le_add hBD ((mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans hM1')
      _ ≤ Real.exp (-(A₀ * Real.log M ^ 4)) := hbox

/-! ### Proposition 26 with the height fixed before the root strengths

Proposition 26 [ct:budget] with `Y = Y(M, E)` of (23.3) [sharp:times]: `CtNativeOut → CtBudgetOut'`.
The height `Y` is taken from the native output at a reference choice `cc₀`; it serves every
admissible `cc` with `cc.E = cc₀.E`, because the native output reads the cell choice only through
its energy. -/

/-- Proposition 26 with `Y = Y(M, E)` before the root strengths. -/
theorem ctBudget_of_native' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (κ C₀ C c D₁ D₂ Db : ℝ)
    (hκ : 0 < κ ∧ κ < 4) (hC₀ : 0 ≤ C₀) (hC : 0 < C) (hc : 0 < c) (hD₁ : C₀ + 5 < D₁)
    (hD₂ : 2 * C₀ + 5 ≤ D₂) (hDb : 4 ≤ Db) (cκ Cκ : ℝ) (hcκ : 0 < cκ) (hCκ : cκ ≤ Cκ)
    (h7 : CtNativeOut κ C₀ C c cκ Cκ) :
    Comparison.CtBudgetOut' χ κ C₀ C c D₁ D₂ Db cκ Cκ := by
  obtain ⟨Cs, hCs, n, M₀', hNat⟩ := h7
  refine ⟨Real.pi ^ 2 * (Cs + 1), 2 * Real.pi ^ 2 * (Cs + 1), by positivity, by positivity,
    fun CN Cb' A₀ hCb' hCbN hA₀ => ?_⟩
  obtain ⟨MA, hMA⟩ := ct_aux_compare hχ κ C₀ C c D₁ D₂ Db hκ.1 hC₀ hC hc hD₁ hD₂ hDb Cs hCs
  obtain ⟨MB, hMB⟩ := ct_budget_mean hχ κ C₀ C c D₁ D₂ Db hκ.1 hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨MC, hMC⟩ := stdCellLaw_isProb hχ κ C₀ C c D₁ D₂ Db hκ.1 hC₀ hC hc hD₁ hD₂ hDb
  obtain ⟨MD, hMD⟩ := budget_rows hcκ hCκ hCb' hCbN hA₀
  refine ⟨max (max M₀' MA) (max MB (max MC MD)), fun M hM cc₀ hcc₀ => ?_⟩
  have hM₀' : M₀' ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hMA' : MA ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMB' : MB ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMC' : MC ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMD' : MD ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  obtain ⟨Y, hY1, hY2, hY3, hY4, hblk⟩ := hNat M hM₀' cc₀ hcc₀
  obtain ⟨hcs, h1000, hPL, hP0, hK2, h2L, hNlo, h3P, hlogN, hbox⟩ := hMD M hMD' Y hY1 hY2
  clear hNat hMD
  refine ⟨Y, hY1, hY2, hY3, hY4, fun cc hE hcc N _ hN c₀ => ?_⟩
  rw [← hE] at hblk
  clear hY3 hY4 hE hcc₀
  have hL0 : NeZero (auxSide M) := ⟨by omega⟩
  have hPc : candPeriod M = 100 * cellSide M := rfl
  -- (AUX) on the auxiliary torus
  have hAux := (hMA M hMA' cc hcc (Cs * (trialMass M / Y)) n (auxSide M) rfl 0
    (hblk (auxSide M) rfl 0)).2
  -- the reference side
  have hPN : candPeriod M ∣ N := by rw [hN]; exact Nat.dvd_mul_right _ _
  have hNR : (refSide M CN (trialMass M / Y) : ℝ) = N := by rw [hN]
  have h2LN : 2 * auxSide M ≤ N := by
    have : ((2 * auxSide M : ℕ) : ℝ) ≤ N := by push_cast; rw [← hNR]; linarith
    exact_mod_cast this
  have hlogN' : Real.log N ≤ M ^ (2 : ℝ) := by rw [← hNR]; exact hlogN
  obtain ⟨hM0, hM1, hM2, hM3⟩ := hMB M hMB' cc hcc (auxSide M) rfl N hPN h2LN hlogN' c₀
  -- the law
  have hcell : IsProbabilityMeasure (stdCellLaw χ M D₁ D₂ Db cc) := hMC M hMC' cc hcc
  set μ := stdExposed χ M D₁ D₂ Db cc N c₀ fun _ => Measure.dirac ((1 : ℝ), (0 : ℝ)) with hμ
  have hμp : IsProbabilityMeasure μ :=
    exposedLaw_isProbability _ _ _ _ _ _ _ _ fun _ => inferInstance
  have hσ1 : markProb M ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hunit := budgetMean_exposed_unit χ M D₁ D₂ Db cc c₀ hσ1
  -- the column energies and the copied columns
  set K := trialMass M / Y with hK
  set R := auxSide M / 4 with hR
  set B : ℝ := 8 * (etaF M ^ (-(1 / 12 : ℝ))) ^ 2 with hB
  set F := ctCopyCol (auxSide M) N R ⌊etaF M ^ (-(1 / 12 : ℝ))⌋₊ cc.E (Real.sqrt (etaF M))
    with hF
  set d : Site N → (Site N → ℝ) × (Site N → ℝ) → ℝ :=
    fun x w => ctColEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) x with hd
  set e : Site N → (Site N → ℝ) × (Site N → ℝ) → ℝ :=
    fun x w => F (ctResid (candPeriod M) c₀ x) (ctWindow N R x w) with he
  have hF_meas : ∀ ρ, Measurable (F ρ) := fun ρ => (hM3 ρ).1
  have he_meas : ∀ x, Measurable (e x) := fun x => (hF_meas _).comp (ctWindow_measurable N R x)
  have he_bd : ∀ᵐ w ∂μ, ∀ x, 0 ≤ e x w ∧ e x w ≤ B :=
    hunit.mono fun w hw x => (hM3 _).2 _ fun v => (hw _).1
  have he_int : ∀ x, Integrable (e x) μ := fun x =>
    budgetMean_integrable μ (he_meas x) B (he_bd.mono fun w hw => hw x)
  have he0 : ∀ x w, 0 ≤ e x w := fun x w => budgetMean_copyCol_nonneg _ _ _ _ _ _ _ _
  have hd_int : ∀ x, Integrable (d x) μ := hM0
  have hg_int : ∀ x, Integrable (fun w => |d x w - e x w|) μ := fun x =>
    ((hd_int x).sub (he_int x)).abs
  have hM1' : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, |d x w - e x w| ∂μ ≤ etaF M ^ (1 / 24 : ℝ) := hM1
  -- (M2) with (AUX)
  have hmean_e : ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ ≤ Real.pi ^ 2 * (Cs * K + 1) := by
    have hpi : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ ≤ _ := hM2
      _ ≤ Real.pi ^ 2 / 2 * ((2 * (Cs * K) + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hAux]) hpi
      _ = Real.pi ^ 2 * (Cs * K + 1) := by ring
  have hsum_d : ∑ x, ∫ w, d x w ∂μ ≤
      ∑ x, ∫ w, e x w ∂μ + ∑ x, ∫ w, |d x w - e x w| ∂μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← integral_add (he_int x) (hg_int x)]
    exact integral_mono (hd_int x) ((he_int x).add (hg_int x))
      fun w => sub_le_iff_le_add'.1 (le_abs_self _)
  have hη1 : etaF M ^ (1 / 24 : ℝ) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) (by norm_num)
  have hpi9 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hS_symm : ∀ w : (Site N → ℝ) × (Site N → ℝ),
      (scatMatrix (torusHam N w.1) w.2 cc.E 0)ᵀ = scatMatrix (torusHam N w.1) w.2 cc.E 0 :=
    fun w => scatMatrix_transpose (budgetMean_ham_symm w.1) _ _ _
  simp only [BudgetHyp]
  refine ⟨?_, ?_⟩
  · -- the mean clause
    have h1 : ∫ w, transEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) ∂μ =
        ∑ x, ∫ w, d x w ∂μ := by
      rw [← integral_finsetSum _ fun x _ => hd_int x]
      exact integral_congr_ae (ae_of_all _ fun w => budget_transEnergy _)
    rw [h1]
    have hK1 : Real.pi ^ 2 * 2 ≤ Real.pi ^ 2 * K := mul_le_mul_of_nonneg_left hK2 (by positivity)
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, d x w ∂μ
        ≤ ((N : ℝ) ^ 2)⁻¹ * (∑ x, ∫ w, e x w ∂μ + ∑ x, ∫ w, |d x w - e x w| ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_d (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ +
          ((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, |d x w - e x w| ∂μ := by ring
      _ ≤ Real.pi ^ 2 * (Cs * K + 1) + etaF M ^ (1 / 24 : ℝ) := add_le_add hmean_e hM1'
      _ ≤ Real.pi ^ 2 * (Cs + 1) * K := by linarith
  · -- the box clause
    set l₀ := ⌈Real.exp (Cb' * K)⌉₊ with hl₀
    have hl₀e : Real.exp (Cb' * K) ≤ l₀ := Nat.le_ceil _
    have hPl : candPeriod M ≤ l₀ := by
      have : (candPeriod M : ℝ) ≤ l₀ := by
        linarith [Nat.cast_nonneg (α := ℝ) (candPeriod M)]
      exact_mod_cast this
    have hK0 : 0 ≤ K := by linarith
    have hlN : l₀ ≤ N := by
      rw [hl₀]
      apply Nat.ceil_le.2
      rw [← hNR]
      exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCbN.le hK0)).trans hNlo
    have hl₀pos : 0 < l₀ := lt_of_lt_of_le (by omega) hPl
    have hl0r : (0 : ℝ) < l₀ := Nat.cast_pos.2 hl₀pos
    have hRN : 2 * R + 2 * candPeriod M ≤ N := by rw [hR]; omega
    -- independence beyond `2R + 2P_*` (W2)
    have hind : ∀ x y, 2 * R + 2 * candPeriod M < torusDist x y → IndepFun (e x) (e y) μ :=
      fun x y hxy => (ct_window_indep χ M D₁ D₂ Db cc hcell (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        N hPN c₀ R x y hxy).comp (hF_meas _) (hF_meas _)
    -- the mean of a box average of the copied columns (W3)
    have hc_ge : ∀ z, ∫ w, boxAvg N l₀ (fun x => e x w) z ∂μ ≤
        2 * Real.pi ^ 2 * (Cs + 1) * K := by
      intro z
      have hW := (ct_window_average χ M D₁ D₂ Db cc hcell (Measure.dirac ((1 : ℝ), (0 : ℝ)))
        N N hPN hPN c₀ c₀ R hRN hRN (fun ρ u => ENNReal.ofReal (F ρ u))
        (fun ρ => ENNReal.measurable_ofReal.comp (hF_meas ρ))).2 l₀ hPl hlN z
      have hfin : ∀ x, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ ≠ ⊤ := fun x =>
        (he_int x).lintegral_lt_top.ne
      have hint_eq : ∀ x, ∫ w, e x w ∂μ = (∫⁻ w, ENNReal.ofReal (e x w) ∂μ).toReal := fun x =>
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (he0 x)) (he_meas x).aestronglyMeasurable
      have hL : ∫ w, boxAvg N l₀ (fun x => e x w) z ∂μ = (((l₀ : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ x ∈ boxSq N l₀ z, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ).toReal := by
        unfold boxAvg
        rw [integral_const_mul, integral_finsetSum _ fun x _ => he_int x, ENNReal.toReal_mul,
          ENNReal.toReal_sum fun x _ => hfin x, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_natCast]
        congr 1
        exact Finset.sum_congr rfl fun x _ => hint_eq x
      have hX : ((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ =
          ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ * ∑ x, ∫ w, e x w ∂μ) := by
        rw [budgetMean_avg_toReal μ e he_meas he0 hfin, ENNReal.ofReal_toReal]
        exact ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.2 (pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne N))))
          (ENNReal.sum_ne_top.2 fun x _ => hfin x)
      have hfac : (1 + (candPeriod M : ℝ≥0∞) / l₀) ^ 2 ≤ ENNReal.ofReal 2 := by
        have h13 : (candPeriod M : ℝ) / l₀ ≤ 1 / 3 := by
          rw [div_le_iff₀ hl0r]; linarith
        have h0 : 0 ≤ (candPeriod M : ℝ) / l₀ := by positivity
        have e1 : (candPeriod M : ℝ≥0∞) / l₀ = ENNReal.ofReal ((candPeriod M : ℝ) / l₀) := by
          rw [ENNReal.ofReal_div_of_pos hl0r, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
        rw [e1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h0,
          ← ENNReal.ofReal_pow (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith
      have hW' : ((l₀ : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l₀ z, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ ≤
          ENNReal.ofReal (2 * (Real.pi ^ 2 * (Cs * K + 1))) := by
        calc ((l₀ : ℝ≥0∞) ^ 2)⁻¹ * ∑ x ∈ boxSq N l₀ z, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ
            ≤ (1 + (candPeriod M : ℝ≥0∞) / l₀) ^ 2 *
              (((N : ℝ≥0∞) ^ 2)⁻¹ * ∑ x, ∫⁻ w, ENNReal.ofReal (e x w) ∂μ) := hW
          _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.pi ^ 2 * (Cs * K + 1)) := by
              rw [hX]; exact mul_le_mul' hfac (ENNReal.ofReal_le_ofReal hmean_e)
          _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
      rw [hL]
      have hK1 : Real.pi ^ 2 * 1 ≤ Real.pi ^ 2 * K :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc _ ≤ 2 * (Real.pi ^ 2 * (Cs * K + 1)) :=
            ENNReal.toReal_le_of_le_ofReal (by positivity) hW'
        _ ≤ 2 * Real.pi ^ 2 * (Cs + 1) * K := by linarith
    -- E.6 for the copied columns
    have hvar : ∀ z, ∫ w, max (boxAvg N l₀ (fun x => e x w) z -
        2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ ≤
        B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) / (2 * (l₀ : ℝ)) := fun z =>
      (ct_box_variance μ l₀ (2 * R + 2 * candPeriod M) hlN B e he_meas
        (fun x => he_bd.mono fun w hw => hw x) hind z).2 _ (hc_ge z)
    -- the comparison term
    have hbox_int : ∀ z, Integrable (fun w => boxAvg N l₀ (fun x => |d x w - e x w|) z) μ :=
      fun z => by
        unfold boxAvg
        exact (integrable_finsetSum _ fun x _ => hg_int x).const_mul _
    have he_box_int : ∀ z, Integrable (fun w => max (boxAvg N l₀ (fun x => e x w) z -
        2 * Real.pi ^ 2 * (Cs + 1) * K) 0) μ := fun z => by
      unfold boxAvg
      exact (((integrable_finsetSum _ fun x _ => he_int x).const_mul _).sub
        (integrable_const _)).pos_part
    have hz : ∀ z, ∫ w, max (boxAvg N l₀ (siteEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) z -
        2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ ≤
        ∫ w, max (boxAvg N l₀ (fun x => e x w) z - 2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ +
          ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ := by
      intro z
      rw [← integral_add (he_box_int z) (hbox_int z)]
      refine integral_mono_of_nonneg (ae_of_all _ fun w => le_max_right _ _)
        ((he_box_int z).add (hbox_int z)) (ae_of_all _ fun w => ?_)
      dsimp only
      rw [show siteEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0) = fun x => d x w from
        funext fun x => budget_siteEnergy _ (hS_symm w) x]
      have hb : boxAvg N l₀ (fun x => d x w) z ≤
          boxAvg N l₀ (fun x => e x w) z + boxAvg N l₀ (fun x => |d x w - e x w|) z := by
        unfold boxAvg
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ => sub_le_iff_le_add'.1 (le_abs_self _)) (by positivity)
      have hb0 : 0 ≤ boxAvg N l₀ (fun x => |d x w - e x w|) z :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => abs_nonneg _)
      have hm := le_max_left (boxAvg N l₀ (fun x => e x w) z - 2 * Real.pi ^ 2 * (Cs + 1) * K) 0
      have hm' := le_max_right (boxAvg N l₀ (fun x => e x w) z - 2 * Real.pi ^ 2 * (Cs + 1) * K) 0
      exact max_le (by linarith) (by linarith)
    have hsum2 : ∑ z, ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ ≤
        ∑ x, ∫ w, |d x w - e x w| ∂μ := by
      rw [← integral_finsetSum _ fun z _ => hbox_int z,
        ← integral_finsetSum _ fun x _ => hg_int x]
      exact integral_mono (integrable_finsetSum _ fun z _ => hbox_int z)
        (integrable_finsetSum _ fun x _ => hg_int x)
        fun w => budget_box_sum l₀ hl₀pos _ fun x => abs_nonneg _
    have hcard : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
      simp [Site, ZMod.card, sq]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have hconst : ∀ t : ℝ, ((N : ℝ) ^ 2)⁻¹ * ∑ _z : Site N, t = t := fun t => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp
    have hBD : B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) / (2 * (l₀ : ℝ)) ≤
        B * auxSide M / Real.exp (Cb' * K) := by
      have hB0 : 0 ≤ B := by positivity
      have hDn : 2 * (2 * R + 2 * candPeriod M) + 1 ≤ 2 * auxSide M := by rw [hR]; omega
      have hDr : 2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1 ≤ 2 * (auxSide M : ℝ) := by
        exact_mod_cast hDn
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_left hDr hB0
      calc B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) * Real.exp (Cb' * K)
          ≤ B * (2 * (auxSide M : ℝ)) * Real.exp (Cb' * K) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ ≤ B * (2 * (auxSide M : ℝ)) * l₀ := mul_le_mul_of_nonneg_left hl₀e (by positivity)
        _ = B * auxSide M * (2 * l₀) := by ring
    calc ((N : ℝ) ^ 2)⁻¹ * ∑ z, ∫ w, max (boxAvg N l₀
          (siteEnergy (scatMatrix (torusHam N w.1) w.2 cc.E 0)) z -
          2 * Real.pi ^ 2 * (Cs + 1) * K) 0 ∂μ
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ z, (B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) /
            (2 * (l₀ : ℝ)) + ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            (hz z).trans (add_le_add_left (hvar z) _)) (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ * (∑ _z : Site N, B * (2 * ((2 * R + 2 * candPeriod M : ℕ) : ℝ) + 1) /
            (2 * (l₀ : ℝ))) +
          ((N : ℝ) ^ 2)⁻¹ * ∑ z, ∫ w, boxAvg N l₀ (fun x => |d x w - e x w|) z ∂μ := by
          rw [Finset.sum_add_distrib, mul_add]
      _ ≤ B * auxSide M / Real.exp (Cb' * K) + etaF M ^ (1 / 24 : ℝ) := by
          rw [hconst]
          exact add_le_add hBD ((mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans hM1')
      _ ≤ Real.exp (-(A₀ * Real.log M ^ 4)) := hbox

end Anderson2D.Native
