module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.PathWarm.ZeroRoot
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central
public import Anderson2D.Free.Moments

/-!
# The initial fourth moment near zero energy

(19.9) [ts:initial] near zero: `J(0) ≤ C(1 + log 𝔪)²/|E|` at every trial size, with the pointwise
kernel bound (12.3) [fr:point] extended to `|α| ≤ 2e₀`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol

noncomputable section

namespace Anderson2D.PathWarm

/-! ### The fourth moment of the free data -/

/-- The free kernel is translation invariant: the fourth power sum of row `a` equals that of
column `a`. -/
private lemma zf_row_eq_col (L : ℕ) [NeZero L] (z : ℂ) (a : Site L) :
    ∑ b : Site L, ‖freeKernel L z a b‖ ^ 4 = ∑ x : Site L, ‖freeKernel L z x a‖ ^ 4 := by
  refine Fintype.sum_equiv (Equiv.subLeft (a + a)) _ _ fun b => ?_
  simp only [freeKernel, Matrix.of_apply, Equiv.subLeft_apply]
  rw [show a + a - b - a = a - b by abel]

/-- (19.6) [ts:convert] for the free data: `J(0) = Y⁻³ sup_a Σ_b|F_{ab}|⁴`, `F = (A − z)⁻¹`,
`z = E + m/𝔪'`, so a bound `B` on every row sum gives `J(0) ≤ B/Y³`. -/
private lemma zf_freeJ0_le (L : ℕ) [NeZero L] {q E : ℝ} {m : ℂ} (hq : 0 < q) (hY : 0 < m.im)
    {B : ℝ} (hB : ∀ a : Site L, ∑ b : Site L, ‖freeKernel L (freeZ q E m) a b‖ ^ 4 ≤ B) :
    freeJ0 L q E m ≤ B / m.im ^ 3 := by
  have hγ : 0 < 1 / q := by positivity
  set Y := m.im with hYdef
  set z := freeZ q E m with hz
  have hzim : z.im = Y / q := Defs_freeZ_im q E m
  have hzim0 : z.im ≠ 0 := by rw [hzim]; positivity
  set d0 := clData (l := L) E (1 / q) Y (0, 0) (fun _ => m) with hd0
  have hpen : Flow.fieldPencil (Flow.respHam ((0, 0) : (Site L → ℝ) × ℝ).1) E
      (Grid.remVar (1 / q) (0, 0).2) (fun _ => m) =
        hopping L - z • (1 : Matrix (Site L) (Site L) ℂ) := by
    simp only [Flow.fieldPencil, Flow.respHam, Grid.remVar, Real.exp_neg, Real.exp_zero, inv_one,
      mul_one]
    ext a b
    by_cases h : a = b
    · subst h; simp [hz, freeZ]; ring
    · simp [h]
  have hinv : (Flow.fieldPencil (Flow.respHam ((0, 0) : (Site L → ℝ) × ℝ).1) E
      (Grid.remVar (1 / q) (0, 0).2) (fun _ => m))⁻¹ = freeKernel L z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv (hopping_sub_smul_mul_freeKernel z hzim0)
  have hβ : d0.β = Y ^ 2 * (1 / q) := by
    simp only [d0, clData, Grid.remVar, neg_zero, Real.exp_zero, mul_one]
  have hdm : d0.m = 1 / (1 / q * Y) := rfl
  have hy : ∀ x, d0.y x = 1 := fun x => by
    simp only [d0, clData, Flow.RespData.y]
    rw [Complex.div_ofReal_im, ← hYdef, div_self hY.ne']
  have hG : ∀ a b, d0.G a b = ((Y⁻¹ : ℝ) : ℂ) * freeKernel L z a b := fun a b => by
    simp only [d0, clData]
    rw [hinv]
    rfl
  have hmass : ∀ x, d0.mass x = (1 / q) ^ 2 * Y ^ 3 := fun x => by
    simp only [Flow.RespData.mass, Flow.RespData.h, hy, one_pow, mul_one, hβ, hdm]
    field_simp
  have hC : ∀ a b, ‖d0.C a b‖ ^ 2 = (1 / q) ^ 2 * Y ^ 2 * ‖freeKernel L z a b‖ ^ 2 := by
    intro a b
    simp only [Flow.RespData.C, of_apply, hy, Real.sqrt_one, Complex.ofReal_one, mul_one, hG, hβ]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp
  have hterm : ∀ a b, d0.mass b * d0.rho a b ^ (2 * 0) * d0.D a b ^ 2 =
      ‖freeKernel L z a b‖ ^ 4 / Y ^ 3 := by
    intro a b
    simp only [Flow.RespData.D, hC, hmass, hdm, mul_zero, pow_zero, mul_one]
    field_simp
  unfold freeJ0
  rw [← hd0]
  refine ciSup_le fun a => ?_
  rw [Finset.sum_congr rfl fun b _ => hterm a b, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hB a) (by positivity)

/-! ### The theorem -/

/-- (19.9) [ts:initial] near zero, with (12.3) [fr:point] extended to `|α| ≤ 2e₀`:
`J(0) ≤ C(1 + log 𝔪)²/|E|` at every size `𝔪^{1/3} ≤ 𝔪' ≤ 𝔪`, `C` depending on `C_L`. -/
theorem zero_fourth : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ CL : ℝ, 7 ≤ CL → ∃ C 𝔪₀ : ℝ, 0 < C ∧
    ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, 𝔪 ^ (-(0.003 : ℝ)) / 4 ≤ |E| → |E| ≤ e₀ →
      ∀ m : ℂ, FreeRoot L E (1 / 𝔪') m → freeJ0 L 𝔪' E m ≤ C * (1 + Real.log 𝔪) ^ 2 / |E| := by
  obtain ⟨e₁, c₁, C₁, 𝔪₁, he₁, -, -, hroot⟩ := zero_root
  obtain ⟨r₀, CM, hr₀, hCM, hmom⟩ := freeKernel_moments_le
  have hpi : 0 < Real.pi := Real.pi_pos
  set r : ℝ := min r₀ 1 with hr_def
  have hr0 : 0 < r := lt_min hr₀ one_pos
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hr1 : r ≤ 1 := min_le_right _ _
  set e₀ : ℝ := min (min e₁ (r / 2)) (16 * Real.exp (-(4 * Real.pi))) with he₀_def
  have he₀ : 0 < e₀ := by positivity
  refine ⟨e₀, he₀, fun CL _ => ?_⟩
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop, 1 ≤ 𝔪 ∧
      𝔪 ^ (-(1 / 3 - 0.003 : ℝ)) ≤ min (1 / 8) (r / 130) :=
    (Filter.eventually_ge_atTop 1).and
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3 - 0.003)).eventually
        (Iic_mem_nhds (by positivity)))
  obtain ⟨𝔪₂, h𝔪₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨2 * CM, max 𝔪₁ 𝔪₂, by positivity, ?_⟩
  intro 𝔪 h𝔪 𝔪' h𝔪'1 h𝔪'2 L _ hLe hL7 _ E hE1 hE2 m hm
  obtain ⟨h1, hδ⟩ := h𝔪₂ 𝔪 (le_of_max_le_right h𝔪)
  have hE₁ : |E| ≤ e₁ := hE2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hEr : |E| ≤ r / 2 := hE2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hEexp : |E| ≤ 16 * Real.exp (-(4 * Real.pi)) := hE2.trans (min_le_right _ _)
  obtain ⟨-, hall⟩ := hroot 𝔪 (le_of_max_le_left h𝔪) 𝔪' h𝔪'1 h𝔪'2 L hLe hL7 E hE1 hE₁
  obtain ⟨-, hα, hlow, hup⟩ := hall m hm
  -- sizes
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h13 : 0 < 𝔪 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have h𝔪'0 : 0 < 𝔪' := lt_of_lt_of_le h13 h𝔪'1
  have hp0 : 0 < 𝔪 ^ (0.003 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hE1' : 1 ≤ 4 * |E| * 𝔪 ^ (0.003 : ℝ) := by
    have hinv : 𝔪 ^ (-(0.003 : ℝ)) * 𝔪 ^ (0.003 : ℝ) = 1 := by
      rw [← Real.rpow_add h𝔪0]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hE1 hp0.le]
  have hE0 : 0 < |E| := by
    rcases (abs_nonneg E).lt_or_eq with h | h
    · exact h
    · rw [← h] at hE1'; norm_num at hE1'
  set δ : ℝ := 𝔪 ^ (-(1 / 3 - 0.003 : ℝ)) with hδ_def
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg h𝔪0.le _
  have hδ8 : δ ≤ 1 / 8 := hδ.trans (min_le_left _ _)
  have hδr : δ ≤ r / 130 := hδ.trans (min_le_right _ _)
  have hγ13 : 1 / 𝔪' ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg h𝔪0.le, one_div]
    exact inv_anti₀ h13 h𝔪'1
  have hsplit : 𝔪 ^ (-(1 / 3 : ℝ)) * 𝔪 ^ (0.003 : ℝ) = δ := by
    rw [← Real.rpow_add h𝔪0, hδ_def]; norm_num
  have hγ0 : 0 < 1 / 𝔪' := by positivity
  -- `1/𝔪' ≤ δ` and `1/𝔪' ≤ |E|/2`
  have hp1 : 1 ≤ 𝔪 ^ (0.003 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hγδ : 1 / 𝔪' ≤ δ := by
    calc 1 / 𝔪' ≤ 𝔪 ^ (-(1 / 3 : ℝ)) := hγ13
      _ ≤ 𝔪 ^ (-(1 / 3 : ℝ)) * 𝔪 ^ (0.003 : ℝ) :=
          le_mul_of_one_le_right (Real.rpow_nonneg h𝔪0.le _) hp1
      _ = δ := hsplit
  have hγE : 1 / 𝔪' ≤ |E| / 2 := by
    have h4 : 𝔪 ^ (-(1 / 3 : ℝ)) * 1 ≤ 𝔪 ^ (-(1 / 3 : ℝ)) * (4 * |E| * 𝔪 ^ (0.003 : ℝ)) :=
      mul_le_mul_of_nonneg_left hE1' (Real.rpow_nonneg h𝔪0.le _)
    have h5 : 𝔪 ^ (-(1 / 3 : ℝ)) * (4 * |E| * 𝔪 ^ (0.003 : ℝ)) = 4 * |E| * δ := by
      rw [← hsplit]; ring
    nlinarith
  -- `Y`
  set Y := m.im with hYdef
  have h4π : 4 * Real.pi ≤ Real.log (16 / |E|) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hE0]
    calc Real.exp (4 * Real.pi) * |E| ≤ Real.exp (4 * Real.pi) * (16 * Real.exp (-(4 * Real.pi)))
          := by gcongr
      _ = 16 := by rw [Real.exp_neg]; field_simp
  have hY1 : 1 ≤ Y := by
    refine le_trans ?_ hlow
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hY0 : 0 < Y := by linarith
  have hYup : Y ≤ 64 * 𝔪 ^ (0.003 : ℝ) := by
    have hl0 : 0 ≤ Real.log (16 / |E|) := by linarith
    calc Y ≤ Real.log (16 / |E|) / Real.pi := hup
      _ ≤ Real.log (16 / |E|) / 1 := div_le_div_of_nonneg_left hl0 one_pos
          (by linarith [Real.pi_gt_three])
      _ = Real.log (16 / |E|) := div_one _
      _ ≤ 16 / |E| := Real.log_le_self (by positivity)
      _ ≤ 64 * 𝔪 ^ (0.003 : ℝ) := by rw [div_le_iff₀ hE0]; nlinarith
  -- the point `z = α + iη`
  set z := freeZ 𝔪' E m with hz
  have hzim : z.im = Y / 𝔪' := Defs_freeZ_im 𝔪' E m
  have hη0 : 0 < z.im := by rw [hzim]; positivity
  have hηup : z.im ≤ 64 * δ := by
    rw [hzim, div_eq_mul_one_div]
    calc Y * (1 / 𝔪') ≤ (64 * 𝔪 ^ (0.003 : ℝ)) * 𝔪 ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul hYup hγ13 hγ0.le (by positivity)
      _ = 64 * δ := by rw [← hsplit]; ring
  have hηlow : 1 / 𝔪 ≤ z.im := by
    rw [hzim]
    calc 1 / 𝔪 ≤ 1 / 𝔪' := one_div_le_one_div_of_le h𝔪'0 h𝔪'2
      _ ≤ Y / 𝔪' := div_le_div_of_nonneg_right hY1 h𝔪'0.le
  have hαE := abs_le.mp hα
  have hαup : |z.re| ≤ |E| + 1 / 𝔪' := by
    have := abs_sub_abs_le_abs_sub z.re E
    linarith
  have hαlow : |E| / 2 ≤ |z.re| := by
    have : |E| - |z.re| ≤ |z.re - E| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub E _
    linarith
  -- (12.3) [fr:point] applies at `z`
  have hR2 : |z.re| + z.im ≤ r := by linarith
  have hR2' : |z.re| + z.im ≤ r₀ := hR2.trans hrr₀
  have hη1 : z.im ≤ 1 := by linarith [abs_nonneg z.re]
  have hR3 : 1 ≤ z.im ^ 2 * L := by
    have h7 : 1 ≤ 𝔪 ^ 5 := one_le_pow₀ h1
    calc (1 : ℝ) ≤ 𝔪 ^ 5 := h7
      _ = (1 / 𝔪) ^ 2 * 𝔪 ^ 7 := by field_simp
      _ ≤ z.im ^ 2 * L := by gcongr
  -- the logarithms
  have hlog𝔪 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h1
  have hlogη : |Real.log z.im| ≤ Real.log 𝔪 := by
    rw [abs_of_nonpos (Real.log_nonpos hη0.le hη1), neg_le]
    calc -Real.log 𝔪 = Real.log (1 / 𝔪) := by rw [one_div, Real.log_inv]
      _ ≤ Real.log z.im := Real.log_le_log (by positivity) hηlow
  have hRdef : kernelRatio z = (|z.re| + z.im) / z.im := rfl
  have hR1 : 1 ≤ kernelRatio z := by
    rw [hRdef, one_le_div hη0]; linarith [abs_nonneg z.re]
  have hR0 : 0 < kernelRatio z := one_pos.trans_le hR1
  have hRm : kernelRatio z ≤ 𝔪 := by
    rw [hRdef, div_le_iff₀ hη0]
    calc |z.re| + z.im ≤ 1 := hR2.trans hr1
      _ = 𝔪 * (1 / 𝔪) := by field_simp
      _ ≤ 𝔪 * z.im := by gcongr
  have hlogR : Real.log (kernelRatio z) ≤ Real.log 𝔪 := Real.log_le_log hR0 hRm
  have hlogR0 : 0 ≤ Real.log (kernelRatio z) := Real.log_nonneg hR1
  -- every row sum of `|F|⁴`
  have hrow : ∀ a : Site L, ∑ b : Site L, ‖freeKernel L z a b‖ ^ 4 ≤
      2 * CM * (1 + Real.log 𝔪) ^ 2 / |E| := by
    intro a
    rw [zf_row_eq_col]
    set S := ∑ x : Site L, ‖freeKernel L z x a‖ ^ 4 with hS
    have hmo := (hmom L z hη0 hR2' hR3 a).1
    rw [← hS] at hmo
    have hX : (1 + |Real.log z.im|) * (1 + Real.log (kernelRatio z)) ≤ (1 + Real.log 𝔪) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hprod : S * (|z.re| + z.im) ≤ CM * (1 + Real.log 𝔪) ^ 2 := by
      calc S * (|z.re| + z.im) = z.im * S * kernelRatio z := by
            rw [hRdef]; field_simp
        _ ≤ CM * (1 + |Real.log z.im|) * (1 + Real.log (kernelRatio z)) / kernelRatio z *
              kernelRatio z := mul_le_mul_of_nonneg_right hmo hR0.le
        _ = CM * ((1 + |Real.log z.im|) * (1 + Real.log (kernelRatio z))) := by
            field_simp
        _ ≤ CM * (1 + Real.log 𝔪) ^ 2 := mul_le_mul_of_nonneg_left hX hCM.le
    have hpos : 0 < |z.re| + z.im := by positivity
    calc S ≤ CM * (1 + Real.log 𝔪) ^ 2 / (|z.re| + z.im) := by rw [le_div_iff₀ hpos]; exact hprod
      _ ≤ CM * (1 + Real.log 𝔪) ^ 2 / (|E| / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * CM * (1 + Real.log 𝔪) ^ 2 / |E| := by field_simp
  have hJ := zf_freeJ0_le L h𝔪'0 hY0 hrow
  refine hJ.trans (div_le_self (by positivity) (one_le_pow₀ hY1))

end Anderson2D.PathWarm
