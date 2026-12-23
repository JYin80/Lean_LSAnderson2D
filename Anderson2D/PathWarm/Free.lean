module

public import Anderson2D.PathWarm.Defs
public import Anderson2D.PathWarm.RegRoot
public import Anderson2D.PathWarm.RegGap
public import Anderson2D.PathWarm.RegFourth
public import Anderson2D.PathWarm.ZeroRoot
public import Anderson2D.PathWarm.ZeroGap
public import Anderson2D.PathWarm.ZeroFourth
public import Anderson2D.Free.Kernel
public import Anderson2D.Free.Central

/-!
# The free estimates on the transition window

The deterministic part of Proposition 15 [ts:clean]: on the window (19.1) [ts:range] the free root
is unique and satisfies (19.2), (19.3) and the bound on `J(0)` at every trial size.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Fourier Anderson2D.Free Anderson2D.Evol
open Filter Topology

noncomputable section

namespace Anderson2D.PathWarm

/-! ### Weakening the constants -/

/-- The conditions (19.2) [ts:root] only become weaker when `c` decreases and `C` increases. -/
theorem Free_tsRoot_mono {𝔪 E : ℝ} {m : ℂ} {c C c' C' : ℝ} (h : TsRoot 𝔪 E m c C)
    (h𝔪 : 0 ≤ 𝔪) (hc : 0 ≤ c) (hc' : c' ≤ c) (hC : C ≤ C') : TsRoot 𝔪 E m c' C' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hh := Defs_one_le_heightFn 𝔪 E
  have hE := abs_nonneg E
  have him : 0 ≤ m.im := le_trans (mul_nonneg hc (by linarith)) h2
  refine ⟨h1.trans hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hc' (by linarith)) h2
  · exact h3.trans (mul_le_mul_of_nonneg_right hC (by linarith))
  · exact h4.trans (mul_le_mul_of_nonneg_right hC him)
  · exact h5.trans (div_le_div_of_nonneg_right hC h𝔪)
  · exact le_trans (mul_le_mul_of_nonneg_right hc' hE) h6
  · exact h7.trans (mul_le_mul_of_nonneg_right hC hE)

/-- The first two bounds of (19.3) [ts:freq] only become weaker when `c` decreases. -/
theorem Free_tsGapAux_mono {L : ℕ} [NeZero L] {𝔪 E : ℝ} {m : ℂ} {c c' : ℝ}
    (h : TsGapAux L 𝔪 E m c) (hc' : c' ≤ c) : TsGapAux L 𝔪 E m c' :=
  fun ξ => ⟨hc'.trans (h ξ).1, hc'.trans (h ξ).2⟩

/-- The rest of (19.3) [ts:freq] only becomes weaker when `c` decreases and `C` increases, at a
root of nonnegative imaginary part. -/
theorem Free_tsGapOrig_mono {L : ℕ} [NeZero L] {𝔪 E : ℝ} {m : ℂ} {c C c' C' : ℝ}
    (h : TsGapOrig L 𝔪 E m c C) (him : 0 ≤ m.im) (hc' : c' ≤ c) (hC : C ≤ C') :
    TsGapOrig L 𝔪 E m c' C' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ξ => ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h1 ξ
    simp only at a1 a2 a3 ⊢
    refine ⟨fun hξ => hc'.trans (a1 hξ), ?_, ?_⟩
    · refine le_trans ?_ a2
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc' (le_min zero_le_one (sq_nonneg _))) him
    · refine a3.trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) him
  · refine h2.trans ?_
    exact div_le_div_of_nonneg_right hC (by rw [Defs_freeZ_im]; positivity)

/-! ### Logarithmic powers against a power -/

/-- A power of `1 + A log x` times a constant is eventually below any fixed positive power of
`x`. -/
theorem Free_log_pow_le (K A p : ℝ) (k : ℕ) (hk : 0 < k) (hp : 0 < p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → K * (1 + A * Real.log x) ^ k ≤ x ^ p := by
  have hq : 0 < p / k := by positivity
  have h1 : Tendsto (fun x : ℝ => 1 / x ^ (p / k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hq)
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (p / k)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ => ((1 + A * Real.log x) / x ^ (p / k)) ^ k) atTop (𝓝 0) := by
    have := (h1.add (h2.const_mul A)).pow k
    simp only [zero_add, mul_zero, ne_eq, hk.ne', not_false_eq_true, zero_pow] at this
    refine this.congr fun x => ?_
    congr 1
    ring
  have h4 : Tendsto (fun x : ℝ => K * ((1 + A * Real.log x) / x ^ (p / k)) ^ k) atTop (𝓝 0) := by
    simpa using h3.const_mul K
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((h4.eventually (gt_mem_nhds (zero_lt_one' ℝ))).and (eventually_ge_atTop 1))
  refine ⟨max B 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hlt, hx1⟩ := hB x (le_trans (le_max_left _ _) hx)
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos (by linarith) p
  have hxk : (x ^ (p / k)) ^ k = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    field_simp
  rw [div_pow, hxk, ← mul_div_assoc, div_lt_one hxp] at hlt
  exact hlt.le

/-! ### The free estimates -/

/-- The deterministic part of Proposition 15 [ts:clean]: on the window (19.1) [ts:range] the
free root is unique and satisfies (19.2), (19.3) and `J(0) ≤ 𝔟^{.0031}` at every trial size. -/
theorem ts_free (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ CL Ab : ℝ, 7 ≤ CL → 1 ≤ Ab → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (L : ℕ) [NeZero L], Even L → 𝔪 ^ 7 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, TsWindow κ 𝔟 E →
      (∃! m : ℂ, FreeRoot L E (1 / 𝔪) m) ∧
        ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsFree L 𝔪 𝔟 E m c C := by
  obtain ⟨e₁, c₁, C₁, 𝔪₁, he₁, hc₁, hC₁, hzr⟩ := zero_root
  obtain ⟨e₂, c₂, C₂, 𝔪₂, he₂, hc₂, hC₂, hzg⟩ := zero_gap
  obtain ⟨e₃, he₃, hzf⟩ := zero_fourth
  obtain ⟨e₀, he₀, he₀1, he₀2, he₀3⟩ : ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ e₁ ∧ e₀ ≤ e₂ ∧ e₀ ≤ e₃ :=
    ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨c₃, C₃, 𝔪₃, hc₃, hC₃, hrr⟩ := reg_root κ e₀ hκ he₀
  obtain ⟨c₄, C₄, 𝔪₄, hc₄, hC₄, hrg⟩ := reg_gap κ e₀ hκ he₀
  obtain ⟨C₅, 𝔪₅, hC₅, hrf⟩ := reg_fourth κ e₀ hκ he₀
  obtain ⟨c, hc, hcc₁, hcc₂, hcc₃, hcc₄⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₃ ∧ c ≤ c₄ :=
    ⟨min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hC, hCC₁, hCC₂, hCC₃, hCC₄⟩ :
      ∃ C : ℝ, 0 < C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C :=
    ⟨max (max C₁ C₂) (max C₃ C₄), lt_max_of_lt_left (lt_max_of_lt_left hC₁),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro CL Ab hCL hAb
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨C₆, 𝔪₆, hC₆, hzf'⟩ := hzf CL hCL
  obtain ⟨B₁, hB₁1, hB₁⟩ := Free_log_pow_le C₅ Ab (0.0031 : ℝ) 1 one_pos (by norm_num)
  obtain ⟨B₂, hB₂1, hB₂⟩ := Free_log_pow_le (2 * C₆) Ab (0.0001 : ℝ) 2 two_pos (by norm_num)
  obtain ⟨R, hR1, hR3, hR4, hR5⟩ : ∃ R : ℝ, 1 ≤ R ∧ 𝔪₃ ≤ R ∧ 𝔪₄ ≤ R ∧ 𝔪₅ ≤ R :=
    ⟨max 1 (max 𝔪₃ (max 𝔪₄ 𝔪₅)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  refine ⟨max (R ^ 3) (max 𝔪₁ (max 𝔪₂ (max 𝔪₆ ((max B₁ B₂) ^ Ab)))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 L _ hLe hL7 hLC E hE
  have hRm : R ^ 3 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪₂ : 𝔪₂ ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h𝔪
  have h𝔪₆ : 𝔪₆ ≤ 𝔪 :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans h𝔪
  have hBm : (max B₁ B₂) ^ Ab ≤ 𝔪 :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (one_le_pow₀ hR1) hRm
  have h𝔪0 : 0 < 𝔪 := by linarith
  -- the size `R` is below the smallest trial size
  have hR𝔪 : R ≤ 𝔪 ^ (1 / 3 : ℝ) := by
    have : R = (R ^ 3) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hRm (by norm_num)
  have h𝔪3 : 1 ≤ 𝔪 ^ (1 / 3 : ℝ) := Real.one_le_rpow h𝔪1 (by norm_num)
  have h𝔪3' : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one 𝔪
  -- the base `𝔟` is large
  have h𝔟B : max B₁ B₂ ≤ 𝔟 := by
    by_contra hlt
    rw [not_le] at hlt
    have := Real.rpow_lt_rpow h𝔟.le hlt hAb0
    linarith
  have h𝔟B₁ : B₁ ≤ 𝔟 := (le_max_left _ _).trans h𝔟B
  have h𝔟B₂ : B₂ ≤ 𝔟 := (le_max_right _ _).trans h𝔟B
  have h𝔟1 : 1 ≤ 𝔟 := hB₁1.trans h𝔟B₁
  have hlog : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    rw [← Real.log_rpow h𝔟]
    exact Real.log_le_log h𝔪0 h𝔪𝔟
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  -- the window gives `|E| ≥ 𝔪^{-.003}/4`
  have h𝔟E : 𝔟 ^ (-(0.003 : ℝ)) / 2 ≤ |E| := hE.1
  have hE1 : 𝔪 ^ (-(0.003 : ℝ)) / 4 ≤ |E| := by
    have h2 : (1 : ℝ) / 2 ≤ 2 ^ (-(0.003 : ℝ)) := by
      calc (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ 2 ^ (-(0.003 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 * 𝔪) ^ (-(0.003 : ℝ)) ≤ 𝔟 ^ (-(0.003 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h𝔟 h𝔟2 (by norm_num)
    have h4 : (2 * 𝔪) ^ (-(0.003 : ℝ)) = 2 ^ (-(0.003 : ℝ)) * 𝔪 ^ (-(0.003 : ℝ)) :=
      Real.mul_rpow (by norm_num) h𝔪0.le
    have h5 : 0 < 𝔪 ^ (-(0.003 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
    nlinarith
  have hEpos : 0 < |E| :=
    lt_of_lt_of_le (by have := Real.rpow_pos_of_pos h𝔟 (-(0.003 : ℝ)); positivity) h𝔟E
  -- `J(0)` bounds at the level of constants
  have hJreg : ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 →
      C₅ * (1 + Real.log 𝔪') ≤ 𝔟 ^ (0.0031 : ℝ) := by
    intro 𝔪' h1 h2
    have h𝔪'1 : 1 ≤ 𝔪' := h𝔪3.trans h1
    have hl : Real.log 𝔪' ≤ Ab * Real.log 𝔟 :=
      (Real.log_le_log (by linarith) h2).trans hlog
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hC₅.le) (hB₁ 𝔟 h𝔟B₁)
  have hJzero : C₆ * (1 + Real.log 𝔪) ^ 2 / |E| ≤ 𝔟 ^ (0.0031 : ℝ) := by
    have hT : 2 * C₆ * (1 + Ab * Real.log 𝔟) ^ 2 ≤ 𝔟 ^ (0.0001 : ℝ) := hB₂ 𝔟 h𝔟B₂
    have hT' : C₆ * (1 + Real.log 𝔪) ^ 2 ≤ C₆ * (1 + Ab * Real.log 𝔟) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hC₆.le
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [div_le_iff₀ hEpos]
    have h6 : 𝔟 ^ (0.0031 : ℝ) * 𝔟 ^ (-(0.003 : ℝ)) = 𝔟 ^ (0.0001 : ℝ) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have h7 : 0 < 𝔟 ^ (0.0031 : ℝ) := Real.rpow_pos_of_pos h𝔟 _
    nlinarith
  -- nonnegativity of the imaginary part of a root
  have him : ∀ (𝔪' : ℝ) (m : ℂ) (c' C' : ℝ), TsRoot 𝔪' E m c' C' → 0 < c' → 0 ≤ m.im := by
    intro 𝔪' m c' C' h hc'
    have := Defs_one_le_heightFn 𝔪' E
    exact le_trans (mul_nonneg hc'.le (by linarith)) h.2.1
  -- the three claims, by the case split on `|E|`
  have hmain : (∃! m : ℂ, FreeRoot L E (1 / 𝔪) m) ∧
      (∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → ∀ m' : ℂ, FreeRoot L E (1 / 𝔪') m' →
        TsRoot 𝔪' E m' c C ∧ TsGapAux L 𝔪' E m' c ∧ freeJ0 L 𝔪' E m' ≤ 𝔟 ^ (0.0031 : ℝ)) ∧
      (∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → TsGapOrig L 𝔪 E m c C) := by
    by_cases hnz : |E| ≤ e₀
    · -- near zero: `zero_root`, `zero_gap`, `zero_fourth`
      have hr := fun 𝔪' h1 h2 => hzr 𝔪 h𝔪₁ 𝔪' h1 h2 L hLe hL7 E hE1 (hnz.trans he₀1)
      have hg := hzg 𝔪 h𝔪₂ L hLe hL7 E hE1 (hnz.trans he₀2)
      have hf := fun 𝔪' h1 h2 => hzf' 𝔪 h𝔪₆ 𝔪' h1 h2 L hLe hL7 hLC E hE1 (hnz.trans he₀3)
      refine ⟨(hr 𝔪 h𝔪3' le_rfl).1, fun 𝔪' h1 h2 m' hm' => ?_, fun m hm => ?_⟩
      · have h := (hr 𝔪' h1 h2).2 m' hm'
        exact ⟨Free_tsRoot_mono h.1 (by linarith [h𝔪3.trans h1]) hc₁.le hcc₁ hCC₁,
          Free_tsGapAux_mono (hg.1 𝔪' h1 h2 m' hm') hcc₂, (hf 𝔪' h1 h2 m' hm').trans hJzero⟩
      · have hroot := ((hr 𝔪 h𝔪3' le_rfl).2 m hm).1
        exact Free_tsGapOrig_mono (hg.2 m hm) (him _ _ _ _ hroot hc₁) hcc₂ hCC₂
    · -- regular: `reg_root`, `reg_gap`, `reg_fourth`
      have hE1' : e₀ / 2 ≤ |E| := by linarith [not_le.mp hnz]
      have hsz : ∀ 𝔪' : ℝ, 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪' → 𝔪' ≤ 𝔪 → R ≤ 𝔪' ∧ 𝔪' ^ 4 ≤ (L : ℝ) := by
        intro 𝔪' h1 h2
        refine ⟨hR𝔪.trans h1, ?_⟩
        have h𝔪'0 : 0 ≤ 𝔪' := by linarith [h𝔪3.trans h1]
        exact (pow_le_pow_left₀ h𝔪'0 h2 4).trans
          ((pow_le_pow_right₀ h𝔪1 (by norm_num : 4 ≤ 7)).trans hL7)
      have hr := fun 𝔪' h1 h2 => hrr 𝔪' (hR3.trans (hsz 𝔪' h1 h2).1) L hLe (hsz 𝔪' h1 h2).2 E
        hE1' hE.2
      have hg := fun 𝔪' h1 h2 => hrg 𝔪' (hR4.trans (hsz 𝔪' h1 h2).1) L hLe (hsz 𝔪' h1 h2).2 E
        hE1' hE.2
      have hf := fun 𝔪' h1 h2 => hrf 𝔪' (hR5.trans (hsz 𝔪' h1 h2).1) L hLe (hsz 𝔪' h1 h2).2 E
        hE1' hE.2
      refine ⟨(hr 𝔪 h𝔪3' le_rfl).1, fun 𝔪' h1 h2 m' hm' => ?_, fun m hm => ?_⟩
      · have h := (hr 𝔪' h1 h2).2 m' hm'
        exact ⟨Free_tsRoot_mono h (by linarith [h𝔪3.trans h1]) hc₃.le hcc₃ hCC₃,
          Free_tsGapAux_mono ((hg 𝔪' h1 h2 m' hm').1) hcc₄,
          (hf 𝔪' h1 h2 m' hm').trans (hJreg 𝔪' h1 h2)⟩
      · have hroot := (hr 𝔪 h𝔪3' le_rfl).2 m hm
        exact Free_tsGapOrig_mono ((hg 𝔪 h𝔪3' le_rfl m hm).2) (him _ _ _ _ hroot hc₃)
          hcc₄ hCC₄
  exact ⟨hmain.1, fun m hm => ⟨hmain.2.2 m hm, hmain.2.1⟩⟩

end Anderson2D.PathWarm
