module

public import Anderson2D.Profiles.OffsetSelect
public import Anderson2D.Profiles.SpatialStepInputs
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.SpatialStrong
public import Anderson2D.Profiles.SpatialRows
public import Anderson2D.Profiles.EntropyLink
public import Anderson2D.Profiles.Retained
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.PadBound

/-!
# The halving step

The contradiction of §45.2.7–§45.2.8 [step:FL8] along a sequence of step data, and the halving
step (45.13) [eq:FA6] over the inputs of the family.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The crowded mass of (45.29) [eq:FL21] divided by `𝓕 ≥ cZρ`, `ρ ≥ K^{10}ε_H + 𝓑^{−2}`. -/
theorem fl_crowd_ratio {Z L εH ρ FF K x y C c cr : ℝ} (hc : 0 < c) (hZ : 0 < Z) (hK : 1 ≤ K)
    (hε : 0 ≤ εH) (hL0 : 0 ≤ L) (hL : L ≤ K ^ 2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hρ : K ^ 10 * εH + x ≤ ρ) (hF : c * Z * ρ ≤ FF)
    (hcr : cr ≤ C * (Z * L * εH + Z * (y * x))) :
    cr ≤ |C| / c * ((K ^ 8)⁻¹ + y) * FF := by
  have hK0 : 0 < K := by linarith
  have hP : Z * ρ ≤ FF / c := by rw [le_div_iff₀ hc]; linarith
  have hK10 : 0 ≤ K ^ 10 * εH := by positivity
  have hxρ : x ≤ ρ := by linarith
  have h1 : Z * L * εH ≤ (K ^ 8)⁻¹ * (Z * ρ) := by
    have e1 : Z * K ^ 2 * εH = (K ^ 8)⁻¹ * (Z * (K ^ 10 * εH)) := by field_simp
    have h2 : Z * L * εH ≤ Z * K ^ 2 * εH := by
      have := mul_le_mul_of_nonneg_left hL (mul_nonneg hZ.le hε)
      nlinarith
    have h3 : Z * (K ^ 10 * εH) ≤ Z * ρ := mul_le_mul_of_nonneg_left (by linarith) hZ.le
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ K ^ 8))
    linarith
  have h5 : Z * (y * x) ≤ y * (Z * ρ) := by nlinarith [mul_le_mul_of_nonneg_left hxρ hZ.le]
  have hS : 0 ≤ Z * L * εH + Z * (y * x) := by positivity
  have h6 : Z * L * εH + Z * (y * x) ≤ ((K ^ 8)⁻¹ + y) * (FF / c) := by
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ (K ^ 8)⁻¹ + y)
    nlinarith
  calc cr ≤ C * (Z * L * εH + Z * (y * x)) := hcr
    _ ≤ |C| * (Z * L * εH + Z * (y * x)) := mul_le_mul_of_nonneg_right (le_abs_self C) hS
    _ ≤ |C| * (((K ^ 8)⁻¹ + y) * (FF / c)) := mul_le_mul_of_nonneg_left h6 (abs_nonneg C)
    _ = |C| / c * ((K ^ 8)⁻¹ + y) * FF := by ring

/-- `√(𝓕⟨𝒵⟩) ≤ √r · 𝓕` when `1 ≤ D` and `D⟨𝒵⟩ ≤ r𝓕`. -/
theorem fl_sqrt_ratio {FF Zv D r : ℝ} (hF : 0 ≤ FF) (hD : 1 ≤ D) (hDZ : D * Zv ≤ r * FF) :
    Real.sqrt (FF * Zv) ≤ Real.sqrt r * FF := by
  have key : Real.sqrt (r * FF ^ 2) = Real.sqrt r * FF := by
    rw [Real.sqrt_mul' r (sq_nonneg FF), Real.sqrt_sq hF]
  rw [← key]
  rcases le_or_gt 0 Zv with hZ | hZ
  · refine Real.sqrt_le_sqrt ?_
    have : Zv ≤ D * Zv := le_mul_of_one_le_left hZ hD
    nlinarith [mul_le_mul_of_nonneg_left this hF, mul_le_mul_of_nonneg_left hDZ hF]
  · rw [Real.sqrt_eq_zero'.2 (by nlinarith)]
    exact Real.sqrt_nonneg _

/-- §45.2.7–§45.2.8 [step:FL8]: along a sequence of step data carrying the conclusions of
`offset_select` and `spatial_inputs` (each fixed test eventually, the annulus test at
`ϑ = e^{−n}`), with `𝓑 → ∞`, `K → ∞`,
`U → ∞`, `ε_f = 𝓑^{−2}`, `ρ ≥ K^{10}ε_H + 𝓑^{−2}` (45.24) [eq:FL15] and `1 + log N ≤ K²`,
(44.7) [eq:FS6] contradicts (45.27) [eq:FL18]. -/
theorem fl_compose (X : ℕ → FSData) (Kq U ρ εH : ℕ → ℝ) (c₀ c CV CH Cβ : ℝ)
    (Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ) (hc₀ : 0 < c₀) (hc : 0 < c) (hCH : 0 < CH)
    (hCsq : ∀ a σ₀ A, 0 ≤ Csq a σ₀ A)
    (hKap : ∀ a A δ, 0 < Kap a A δ) (hadm : ∀ j, (X j).Admissible)
    (hB : Tendsto (fun j => (X j).Bp) atTop atTop) (hK : Tendsto Kq atTop atTop)
    (hU : Tendsto U atTop atTop) (hεf : ∀ j, (X j).εf = (X j).Bp ^ (-2 : ℝ))
    (hamb : ∀ᶠ j in atTop, (X j).Ambient)
    (hsel : ∀ᶠ j in atTop,
      ((X j).Bp ^ (-4 : ℝ) ≤ (X j).FF ∧ c₀ * (X j).FF ≤ (X j).brk fun q z =>
          fsBroadMass ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) c₀) ∧
      c * (X j).Z * ρ j ≤ (X j).FF ∧
      (X j).D * (X j).Zavg ≤ (CV / (c * U j) + (X j).Bp ^ (-4 : ℝ)) * (X j).FF ∧
      Kq j ^ 10 * εH j + (X j).Bp ^ (-2 : ℝ) ≤ ρ j ∧ 0 ≤ εH j ∧
      1 + Real.log (X j).N ≤ Kq j ^ 2)
    (hloss : ∀ᶠ j in atTop,
      (X j).brk (fun q z => lossPmax (X j).εf⁻¹ ((X j).S q.1) ((X j).wt q z)) ≤
        CH * (X j).FF + (X j).Bp ^ (-5 : ℝ))
    (hcrowd : ∀ a A δ : ℝ, 0 < a → a < 1 → 1 ≤ A → 0 < δ → ∀ᶠ j in atTop,
      (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h a A δ (Kap a A δ) (X j).D) ≤
        Ccr a A δ * ((X j).Z * (1 + Real.log (X j).N) * εH j +
          (X j).Z * (X j).Bp ^ (-5 : ℝ)))
    (hann : ∀ a σ₀ A Af : ℝ, 0 < a → a < 1 → 0 < σ₀ → 1 ≤ A → 0 < Af → ∀ n : ℕ, 1 ≤ n →
      let ϑ := Real.exp (-(n : ℝ))
      ∀ᶠ j in atTop,
      0 ≤ (X j).brk (fun q z => fsAnnulus ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h a σ₀ A Af (X j).εf) ∧
      (X j).brk (fun q z => fsAnnulus ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h a σ₀ A Af (X j).εf) ≤
        (Cann a σ₀ A / Real.log ϑ⁻¹ + Cβ * (X j).beta) * (X j).FF +
          Csq a σ₀ A * Real.sqrt ((X j).FF * (X j).Zavg) +
          (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
            ((X j).b₀ q.1.2 + z) (X j).h a A ϑ (Kap a A ϑ) (X j).D) +
          2 * Af * (X j).εf * Kap a A ϑ * (X j).D * (X j).FF + (X j).Bp ^ (-5 : ℝ)) :
    False := by
  -- limits along the sequence
  have hBinv : ∀ p : ℝ, 0 < p → Tendsto (fun j => (X j).Bp ^ (-p)) atTop (𝓝 0) :=
    fun p hp => (tendsto_rpow_neg_atTop hp).comp hB
  have hβ : Tendsto (fun j => (X j).beta) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hB)
    simpa [FSData.beta, FSData.h, Function.comp_def, one_div] using this
  have hK8 : Tendsto (fun j => (Kq j ^ 8)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0)).comp hK)
  set r2 : ℕ → ℝ := fun j => CV / (c * U j) + (X j).Bp ^ (-4 : ℝ) with hr2d
  have hr2 : Tendsto r2 atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => CV / (c * U j)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := CV)).div_atTop (hU.const_mul_atTop hc)
    simpa [hr2d] using h1.add (hBinv 4 (by norm_num))
  have hB1 : ∀ᶠ j in atTop, 1 ≤ (X j).Bp := hB.eventually_ge_atTop 1
  have hK1 : ∀ᶠ j in atTop, 1 ≤ Kq j := hK.eventually_ge_atTop 1
  -- the common eventual facts
  have hFpos : ∀ᶠ j in atTop, 0 < (X j).FF := by
    filter_upwards [hsel, hB1] with j hs hb
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hs.1.1
  -- the crowded mass, as a multiple of `𝓕`
  have hcr : ∀ a A δ : ℝ, 0 < a → a < 1 → 1 ≤ A → 0 < δ → ∀ᶠ j in atTop,
      (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h a A δ (Kap a A δ) (X j).D) ≤
        |Ccr a A δ| / c * ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ)) * (X j).FF := by
    intro a A δ ha ha1 hA hδ
    filter_upwards [hcrowd a A δ ha ha1 hA hδ, hsel, hamb, hB1, hK1] with j hj hs hA' hb hk
    have hb0 : 0 < (X j).Bp := by linarith
    have h5 : (X j).Bp ^ (-5 : ℝ) = (X j).Bp ^ (-3 : ℝ) * (X j).Bp ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hb0]; norm_num
    have hN : 0 ≤ Real.log (X j).N := Real.log_natCast_nonneg _
    refine fl_crowd_ratio hc hA'.Z_pos hk hs.2.2.2.2.1 (by linarith) hs.2.2.2.2.2
      (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hb0.le _) hs.2.2.2.1 hs.2.1 ?_
    rw [← h5]; exact hj
  have hcrT : ∀ a A δ : ℝ, Tendsto (fun j => |Ccr a A δ| / c *
      ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ))) atTop (𝓝 0) := fun a A δ => by
    simpa using (hK8.add (hBinv 3 (by norm_num))).const_mul (|Ccr a A δ| / c)
  -- (44.2)–(44.5) along the sequence
  have hY : SpatialHyp c₀ (CH + 1) (fun a A δ _ => Kap a A δ) X := by
    refine
      { adm := hadm
        scale := hB
        floor := by simpa [hεf] using hBinv 2 (by norm_num)
        ambient := hamb
        mass := hsel.mono fun j hs => hs.1
        loss := ?_
        annulus := ?_
        crowd := ?_ }
    · filter_upwards [hloss, hsel, hB1] with j hl hs hb
      have hb0 : 0 < (X j).Bp := by linarith
      have : (X j).Bp ^ (-5 : ℝ) ≤ (X j).Bp ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      linarith [hs.1.1]
    · intro a σ₀ A Af ha ha1 hσ hA hAf
      refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
      · filter_upwards [hann a σ₀ A Af ha ha1 hσ hA hAf 1 le_rfl, hFpos] with j hj hF
        exact lt_of_lt_of_le hl (div_nonneg hj.1 hF.le)
      · -- choose `ϑ` with `C_{a,σ₀,A}/log(1/ϑ) < l/2`
        set Lϑ : ℝ := 1 + 2 * |Cann a σ₀ A| / l with hLϑ
        have hLϑ1 : 1 ≤ Lϑ := by
          have : 0 ≤ 2 * |Cann a σ₀ A| / l := by positivity
          linarith
        set n : ℕ := ⌈Lϑ⌉₊ with hn
        have hnL : Lϑ ≤ n := Nat.le_ceil _
        have hn1 : 1 ≤ n := by exact_mod_cast hLϑ1.trans hnL
        set ϑ : ℝ := Real.exp (-(n : ℝ)) with hϑ
        have hϑ0 : 0 < ϑ := Real.exp_pos _
        have hℓ : Real.log ϑ⁻¹ = n := by rw [hϑ, ← Real.exp_neg, neg_neg, Real.log_exp]
        have hfirst : Cann a σ₀ A / Real.log ϑ⁻¹ < l / 2 := by
          rw [hℓ]
          have hL0 : 0 < Lϑ := by linarith
          have hn0 : (0 : ℝ) < n := hL0.trans_le hnL
          rw [div_lt_iff₀ hn0]
          have h1 : Cann a σ₀ A ≤ |Cann a σ₀ A| := le_abs_self _
          have h2 : l / 2 * Lϑ = l / 2 + |Cann a σ₀ A| := by
            rw [hLϑ]; field_simp
          have h3 : l / 2 * Lϑ ≤ l / 2 * n := mul_le_mul_of_nonneg_left hnL (by linarith)
          linarith
        -- the remaining terms tend to zero
        set rest : ℕ → ℝ := fun j => Cβ * (X j).beta + Csq a σ₀ A * Real.sqrt (r2 j) +
          |Ccr a A ϑ| / c * ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ)) +
          (2 * Af * Kap a A ϑ + 1) * (X j).Bp ^ (-1 : ℝ) with hrest
        have hrestT : Tendsto rest atTop (𝓝 0) := by
          have h1 := hβ.const_mul Cβ
          have h2 := (hr2.sqrt).const_mul (Csq a σ₀ A)
          have h3 := hcrT a A ϑ
          have h4 := (hBinv 1 one_pos).const_mul (2 * Af * Kap a A ϑ + 1)
          have := ((h1.add h2).add h3).add h4
          simpa [hrest, Real.sqrt_zero] using this
        filter_upwards [hann a σ₀ A Af ha ha1 hσ hA hAf n hn1, hcr a A ϑ ha ha1 hA hϑ0,
          hsel, hamb, hB1, hFpos, hrestT.eventually (gt_mem_nhds (half_pos hl))]
          with j hj hcj hs hA' hb hF hr
        have hb0 : 0 < (X j).Bp := by linarith
        have hsq := fl_sqrt_ratio hF.le hA'.D_ge hs.2.2.1
        have hfloor : 2 * Af * (X j).εf * Kap a A ϑ * (X j).D * (X j).FF ≤
            2 * Af * Kap a A ϑ * (X j).Bp ^ (-1 : ℝ) * (X j).FF := by
          have hεD : (X j).εf * (X j).D ≤ (X j).Bp ^ (-1 : ℝ) := by
            rw [hεf j]
            calc (X j).Bp ^ (-2 : ℝ) * (X j).D ≤ (X j).Bp ^ (-2 : ℝ) * (X j).Bp :=
                  mul_le_mul_of_nonneg_left hA'.D_le (Real.rpow_nonneg hb0.le _)
              _ = (X j).Bp ^ (-1 : ℝ) := by
                  rw [show (X j).Bp ^ (-1 : ℝ) = (X j).Bp ^ (-2 : ℝ) * (X j).Bp ^ (1 : ℝ) by
                    rw [← Real.rpow_add hb0]; norm_num, Real.rpow_one]
          have hK0 := hKap a A ϑ
          have := mul_le_mul_of_nonneg_left hεD
            (by positivity : (0 : ℝ) ≤ 2 * Af * Kap a A ϑ * (X j).FF)
          nlinarith
        have h5 : (X j).Bp ^ (-5 : ℝ) ≤ (X j).Bp ^ (-1 : ℝ) * (X j).FF := by
          have : (X j).Bp ^ (-5 : ℝ) = (X j).Bp ^ (-1 : ℝ) * (X j).Bp ^ (-4 : ℝ) := by
            rw [← Real.rpow_add hb0]; norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_left hs.1.1 (Real.rpow_nonneg hb0.le _)
        have e1 := mul_le_mul_of_nonneg_left hsq (hCsq a σ₀ A)
        have hbound : (X j).brk (fun q z => fsAnnulus ((X j).S q.1) ((X j).G q.2) (X j).beta
            ((X j).b₀ q.1.2 + z) (X j).h a σ₀ A Af (X j).εf) ≤
            (Cann a σ₀ A / Real.log ϑ⁻¹ + rest j) * (X j).FF := by
          have := hj.2
          simp only [hrest]
          nlinarith [hcj, hfloor, h5, e1]
        rw [div_lt_iff₀ hF]
        calc _ ≤ (Cann a σ₀ A / Real.log ϑ⁻¹ + rest j) * (X j).FF := hbound
          _ < l * (X j).FF := mul_lt_mul_of_pos_right (by linarith) hF
    · intro a A δ ξ ha ha1 hA hδ hξ
      filter_upwards [hcr a A δ ha ha1 hA hδ, hFpos,
        (hcrT a A δ).eventually (gt_mem_nhds hξ)] with j hj hF hr
      exact hj.trans (mul_le_mul_of_nonneg_right hr.le hF.le)
  obtain ⟨c', hc', hlow⟩ := spatial_lower c₀ (CH + 1) hc₀ (by linarith) _ X hY
  obtain ⟨j, hl, hs, hF, hr⟩ :=
    (hlow.and (hsel.and (hFpos.and (hr2.eventually (gt_mem_nhds hc'))))).exists
  have : c' * (X j).FF ≤ r2 j * (X j).FF := hl.trans hs.2.2.1
  have := le_of_mul_le_mul_right this hF
  linarith


/-! ### Monotonicity of the integrands of (44.4) [eq:FS4] and (44.5) [eq:FS5] in the test -/

section Mono

variable {N : ℕ} [NeZero N]

/-- A window row at `a` is a window row at every `a' ≤ a`. -/
private theorem hl_window_mono {S : Matrix (Site N) (Site N) ℂ} {β b a a' h : ℝ} {j : Site N}
    (ha : a' ≤ a) (hw : IsWindowRow S β b a h j) : IsWindowRow S β b a' h j :=
  ⟨⟨hw.1.1, le_trans (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) hw.1.2⟩, hw.2⟩

/-- `𝒩_j(R; A, δ)` increases in `A` and decreases in `δ`, for `R ≥ 0`. -/
private theorem hl_localAp_mono (S : Matrix (Site N) (Site N) ℂ) {R A A' δ δ' : ℝ}
    (hR : 0 ≤ R) (hA : A ≤ A') (hδ : δ' ≤ δ) (j : Site N) :
    localAp (scatW S) R A δ j ≤ localAp (scatW S) R A' δ' j := by
  unfold localAp
  simp only [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ wAlpha (scatW S) i := Finset.sum_nonneg fun k _ => si_W_nonneg S i k
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1.trans (mul_le_mul_of_nonneg_right hA hR), hδ.trans h1.2⟩ h2
  · exact h0
  · exact le_rfl

/-- The row radius is positive. -/
private theorem hl_R_pos (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N) :
    0 < rowRadius S β b j := by
  unfold rowRadius
  positivity

/-- `E_j ≥ 0` for `β ≥ 0`. -/
private theorem hl_E_nonneg (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ)
    (j : Site N) : 0 ≤ fsE S β b j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S j k) (si_Q_bd hβ _ _).1

/-- The integrand of (44.5) [eq:FS5] is nonnegative, and at fixed `K_ap` it increases as `a`
decreases, `A` increases and `δ` decreases. -/
private theorem hl_crowd_mono (S : Matrix (Site N) (Site N) ℂ) {G : Site N → ℝ}
    (hG : ∀ i, 0 ≤ G i) {β : ℝ} (hβ : 0 ≤ β) (b h : ℝ) {a a' A A' δ δ' : ℝ} (Kp D : ℝ)
    (ha : a' ≤ a) (hA : A ≤ A') (hδ : δ' ≤ δ) :
    0 ≤ fsCrowd S G β b h a A δ Kp D ∧
      fsCrowd S G β b h a A δ Kp D ≤ fsCrowd S G β b h a' A' δ' Kp D := by
  have hterm : ∀ j, 0 ≤ G j * scatAlpha S j * fsE S β b j := fun j =>
    mul_nonneg (mul_nonneg (hG j) (si_alpha_nonneg S j)) (hl_E_nonneg S hβ b j)
  unfold fsCrowd
  refine ⟨Finset.sum_nonneg fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    · exact hterm j
    · exact le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨hl_window_mono ha h1.1, lt_of_lt_of_le h1.2
        (hl_localAp_mono S (hl_R_pos S β b j).le hA hδ j)⟩ h2
    · exact hterm j
    · exact le_rfl

/-- The integrand of (44.4) [eq:FS4] is nonnegative, and it increases as `a` and `σ₀` decrease
and `A`, `A_f` increase, for `ε_f ≥ 0`. -/
private theorem hl_ann_mono (S : Matrix (Site N) (Site N) ℂ) {G : Site N → ℝ}
    (hG : ∀ i, 0 ≤ G i) {β : ℝ} (hβ : 0 ≤ β) (b h : ℝ) {a a' σ σ' A A' Af Af' εf : ℝ}
    (hεf : 0 ≤ εf) (ha : a' ≤ a) (hσ : σ' ≤ σ) (hA : A ≤ A') (hAf : Af ≤ Af') :
    0 ≤ fsAnnulus S G β b h a σ A Af εf ∧
      fsAnnulus S G β b h a σ A Af εf ≤ fsAnnulus S G β b h a' σ' A' Af' εf := by
  have hGQ : ∀ j, 0 ≤ G j * fsQ β b (rowRadius S β b j) := fun j =>
    mul_nonneg (hG j) (si_Q_bd hβ _ _).1
  unfold fsAnnulus
  simp only [Finset.sum_filter]
  refine ⟨Finset.sum_nonneg fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    · refine mul_nonneg (hGQ j) (Finset.sum_nonneg fun i _ => ?_)
      split_ifs
      · exact si_W_nonneg S j i
      · exact le_rfl
    · exact le_rfl
  · have hR := (hl_R_pos S β b j).le
    split_ifs with h1 h2
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (hGQ j)
      split_ifs with k1 k2
      · exact le_rfl
      · exact absurd ⟨(mul_le_mul_of_nonneg_right hσ hR).trans k1.1,
          k1.2.1.trans (mul_le_mul_of_nonneg_right hA hR),
          k1.2.2.trans (mul_le_mul_of_nonneg_right hAf hεf)⟩ k2
      · exact si_W_nonneg S j i
      · exact le_rfl
    · exact absurd (hl_window_mono ha h1) h2
    · refine mul_nonneg (hGQ j) (Finset.sum_nonneg fun i _ => ?_)
      split_ifs
      · exact si_W_nonneg S j i
      · exact le_rfl
    · exact le_rfl

end Mono

/-! ### The bracket of §44.1.1 -/

/-- The bracket of a nonnegative integrand is nonnegative. -/
private theorem hl_brk_nonneg {X : FSData} (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  exact mul_nonneg (by positivity)
    (integral_nonneg fun q => intervalIntegral.integral_nonneg hZ fun z _ => h q z)

/-- The bracket is monotone against a jointly measurable bounded integrand, from below by `0`. -/
private theorem hl_brk_mono {X : FSData} (hA : X.Admissible) (hZ : 0 ≤ X.Z)
    {Φ Ψ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (hm : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => Ψ w.1 w.2) {B : ℝ}
    (hB : ∀ q z, |Ψ q z| ≤ B) (h : ∀ q z, 0 ≤ Φ q z ∧ Φ q z ≤ Ψ q z) :
    X.brk Φ ≤ X.brk Ψ := by
  have := hA.fin
  have := si_box_fin X.N
  have hIoc : volume (Set.Ioc (0 : ℝ) X.Z) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hii : ∀ q, IntegrableOn (Ψ q) (Set.Ioc 0 X.Z) := fun q =>
    si_intOn_bdd hIoc (hm.comp (measurable_const.prodMk measurable_id)) (hB q)
  have hHi : Integrable (fun q => ∫ z in Set.Ioc 0 X.Z, Ψ q z)
      (X.κ.prod (volume.restrict (torusBox X.N))) := by
    have hmeas : Measurable fun q => ∫ z in Set.Ioc 0 X.Z, Ψ q z :=
      (hm.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc 0 X.Z))).measurable
    exact Integrable.of_bound hmeas.aestronglyMeasurable (B * volume.real (Set.Ioc (0 : ℝ) X.Z))
      (ae_of_all _ fun q => norm_setIntegral_le_of_norm_le_const hIoc fun z _ =>
        (Real.norm_eq_abs _).le.trans (hB q z))
  unfold FSData.brk FSData.avg
  simp only [intervalIntegral.integral_of_le hZ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun q => setIntegral_nonneg measurableSet_Ioc
    fun z _ => (h q z).1) hHi.integrableOn (ae_of_all _ fun q => ?_)
  exact integral_mono_of_nonneg (ae_of_all _ fun z => (h q z).1) (hii q)
    (ae_of_all _ fun z => (h q z).2)

/-- `G_i ≥ 0` at an admissible step. -/
private theorem hl_G_nonneg {X : FSData} (hA : X.Admissible) (y : ℝ × ℝ) (i : Site X.N) :
    0 ≤ X.G y i := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  exact (si_G_bound hg (X.m + 1) y (siteEmb i)).1

/-- The integrands of (44.4) [eq:FS4] and (44.5) [eq:FS5] are jointly measurable and bounded at
an admissible step with `0 < β ≤ log 2/8`. -/
private theorem hl_good {X : FSData} (hA : X.Admissible) (hβ : 0 < X.beta)
    (hβ8 : X.beta ≤ Real.log 2 / 8) :
    (∀ a A δ Kp : ℝ, Measurable (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => fsCrowd (X.S w.1.1)
        (X.G w.1.2) X.beta (X.b₀ w.1.1.2 + w.2) X.h a A δ Kp X.D) ∧
      ∃ B, ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ),
        |fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a A δ Kp X.D| ≤ B) ∧
    (∀ a σ A Af : ℝ, Measurable (fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => fsAnnulus (X.S w.1.1)
        (X.G w.1.2) X.beta (X.b₀ w.1.1.2 + w.2) X.h a σ A Af X.εf) ∧
      ∃ B, ∀ (q : (X.Ω × ℝ) × (ℝ × ℝ)) (z : ℝ),
        |fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h a σ A Af X.εf| ≤
        B) := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  have hS : ∀ i k, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1 i k :=
    fun i k => (hA.meas i k).comp measurable_fst.fst
  have hG : ∀ i, Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.G w.1.2 i := fun i =>
    (si_G_meas hg (X.m + 1)).comp (measurable_fst.snd.prodMk measurable_const)
  have hb : Measurable fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2 :=
    (hA.b₀_meas.comp measurable_fst.fst.snd).add measurable_snd
  have hI := si_integrands (S := fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.S w.1.1)
    (G := fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.G w.1.2)
    (b := fun w : ((X.Ω × ℝ) × (ℝ × ℝ)) × ℝ => X.b₀ w.1.1.2 + w.2) hS hG hb
    (fun w => hA.unitary w.1.1) (fun w i => (si_G_bound hg (X.m + 1) w.1.2 (siteEmb i)).1)
    (Gm := C₀ / L₀ ^ 2) (fun w i => (si_G_bound hg (X.m + 1) w.1.2 (siteEmb i)).2) hβ hβ8
  refine ⟨fun a A δ Kp => ?_, fun a σ A Af => ?_⟩
  · obtain ⟨hm, B, hB⟩ := hI.2.2.1 X.h a A δ Kp X.D
    refine ⟨hm, B, fun q z => ?_⟩
    have h := hB (q, z)
    rw [abs_of_nonneg h.1]
    exact h.2
  · obtain ⟨hm, B, hB⟩ := hI.2.2.2.1 X.h a σ A Af X.εf
    refine ⟨hm, B, fun q z => ?_⟩
    have h := hB (q, z)
    rw [abs_of_nonneg h.1]
    exact h.2

/-! ### The listed tests and the sequence of §45.2.8 [step:FL8] -/

/-- A sequence of tests `(a_p, σ_p, A_p)`, `(A_{f,r}, ϑ_r)` with `ϑ_r = e^{−(r+1)}` that covers
every test: `a_p, σ_p` below and `A_p` above any given values, and `ϑ_r` below, `A_{f,r}`
above and `log ϑ_r⁻¹` above any given values. -/
private theorem hl_tests : ∃ ta tσ tA tAf tϑ : ℕ → ℝ,
    (∀ p, 0 < ta p ∧ ta p < 1 ∧ 0 < tσ p ∧ 1 ≤ tA p) ∧
    (∀ r, 0 < tAf r ∧ 0 < tϑ r ∧ tϑ r ≤ Real.exp (-1)) ∧
    (∀ a σ₀ A : ℝ, ∃ p : ℕ, 0 < a → 0 < σ₀ → ta p ≤ a ∧ tσ p ≤ σ₀ ∧ A ≤ tA p) ∧
    (∀ δ Af : ℝ, ∀ n : ℕ, ∃ r : ℕ, 0 < δ →
      tϑ r ≤ δ ∧ Af ≤ tAf r ∧ (n : ℝ) ≤ Real.log (tϑ r)⁻¹) := by
  refine ⟨fun p => 1 / ((p : ℝ) + 2), fun p => 1 / ((p : ℝ) + 1), fun p => (p : ℝ) + 1,
    fun r => (r : ℝ) + 1, fun r => Real.exp (-((r : ℝ) + 1)), fun p => ?_, fun r => ?_,
    fun a σ₀ A => ?_, fun δ Af n => ?_⟩
  · refine ⟨by positivity, ?_, by positivity, by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · refine ⟨by positivity, Real.exp_pos _, Real.exp_le_exp.2 ?_⟩
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · refine ⟨⌈max (max (1 / a) (1 / σ₀)) A⌉₊, fun ha hσ => ?_⟩
    have hp := Nat.le_ceil (max (max (1 / a) (1 / σ₀)) A)
    set p : ℕ := ⌈max (max (1 / a) (1 / σ₀)) A⌉₊
    have h1 : 1 / a ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hp
    have h2 : 1 / σ₀ ≤ p := ((le_max_right _ _).trans (le_max_left _ _)).trans hp
    have h3 : A ≤ p := (le_max_right _ _).trans hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    refine ⟨?_, ?_, by linarith⟩
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ ha] at h1
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hσ] at h2
      nlinarith
  · refine ⟨max (max ⌈-Real.log δ⌉₊ ⌈Af⌉₊) n, fun hδ => ?_⟩
    set r : ℕ := max (max ⌈-Real.log δ⌉₊ ⌈Af⌉₊) n
    have h1 : -Real.log δ ≤ r := (Nat.le_ceil _).trans
      (Nat.cast_le.2 ((le_max_left _ _).trans (le_max_left _ _)))
    have h2 : Af ≤ r := (Nat.le_ceil _).trans
      (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_left _ _)))
    have h3 : (n : ℝ) ≤ r := Nat.cast_le.2 (le_max_right _ _)
    refine ⟨?_, by linarith, ?_⟩
    · rw [← Real.exp_log hδ]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [← Real.exp_neg, neg_neg, Real.log_exp]
      linarith

/-- §45.2.8 [step:FL8] along a sequence of step data: the conclusions of `offset_select` and
(45.24) [eq:FL15] at every step, and the conclusions of `spatial_inputs` at step `j` for the
first listed tests `p, r ≤ j`, contradict (44.7) [eq:FS6]. -/
private theorem hl_seq (X : ℕ → FSData) (Kq U ρ εH : ℕ → ℝ) (c₀ c CV CH Cβ : ℝ)
    (Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ) (ta tσ tA tAf tϑ : ℕ → ℝ) (hc₀ : 0 < c₀) (hc : 0 < c)
    (hCH : 0 < CH) (hCsq : ∀ a σ₀ A, 0 ≤ Csq a σ₀ A) (hKap : ∀ a A δ, 0 < Kap a A δ)
    (hcov3 : ∀ a σ₀ A : ℝ, ∃ p : ℕ, 0 < a → 0 < σ₀ → ta p ≤ a ∧ tσ p ≤ σ₀ ∧ A ≤ tA p)
    (hcovr : ∀ δ Af : ℝ, ∀ n : ℕ, ∃ r : ℕ, 0 < δ →
      tϑ r ≤ δ ∧ Af ≤ tAf r ∧ (n : ℝ) ≤ Real.log (tϑ r)⁻¹)
    (hadm : ∀ j, (X j).Admissible) (hamb : ∀ j, (X j).Ambient)
    (hB : Tendsto (fun j => (X j).Bp) atTop atTop) (hK : Tendsto Kq atTop atTop)
    (hU : Tendsto U atTop atTop) (hεf : ∀ j, (X j).εf = (X j).Bp ^ (-2 : ℝ))
    (hsel : ∀ j,
      ((X j).Bp ^ (-4 : ℝ) ≤ (X j).FF ∧ c₀ * (X j).FF ≤ (X j).brk fun q z =>
          fsBroadMass ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) c₀) ∧
      c * (X j).Z * ρ j ≤ (X j).FF ∧
      (X j).D * (X j).Zavg ≤ (CV / (c * U j) + (X j).Bp ^ (-4 : ℝ)) * (X j).FF ∧
      Kq j ^ 10 * εH j + (X j).Bp ^ (-2 : ℝ) ≤ ρ j ∧ 0 ≤ εH j ∧
      1 + Real.log (X j).N ≤ Kq j ^ 2)
    (htest : ∀ j p r : ℕ, p ≤ j → r ≤ j →
      (X j).brk (fun q z => lossPmax (X j).εf⁻¹ ((X j).S q.1) ((X j).wt q z)) ≤
        CH * (X j).FF + (X j).Bp ^ (-5 : ℝ) ∧
      (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h (ta p) (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r))
          (X j).D) ≤
        Ccr (ta p) (tA p) (tϑ r) * ((X j).Z * (1 + Real.log (X j).N) * εH j +
          (X j).Z * (X j).Bp ^ (-5 : ℝ)) ∧
      (X j).brk (fun q z => fsAnnulus ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h (ta p) (tσ p) (tA p) (tAf r) (X j).εf) ≤
        (Cann (ta p) (tσ p) (tA p) / Real.log (tϑ r)⁻¹ + Cβ * (X j).beta) * (X j).FF +
          Csq (ta p) (tσ p) (tA p) * Real.sqrt ((X j).FF * (X j).Zavg) +
          (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
            ((X j).b₀ q.1.2 + z) (X j).h (ta p) (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r))
            (X j).D) +
          2 * tAf r * (X j).εf * Kap (ta p) (tA p) (tϑ r) * (X j).D * (X j).FF +
          (X j).Bp ^ (-5 : ℝ)) :
    False := by
  choose p3 hp3 using hcov3
  choose rr hrr using hcovr
  have hBinv : ∀ s : ℝ, 0 < s → Tendsto (fun j => (X j).Bp ^ (-s)) atTop (𝓝 0) :=
    fun s hs => (tendsto_rpow_neg_atTop hs).comp hB
  have hK8 : Tendsto (fun j => (Kq j ^ 8)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (8 : ℕ) ≠ 0)).comp hK)
  have hB1 : ∀ᶠ j in atTop, Real.exp 16 ≤ (X j).Bp := hB.eventually_ge_atTop _
  have hK1 : ∀ᶠ j in atTop, 1 ≤ Kq j := hK.eventually_ge_atTop 1
  have hβev : ∀ᶠ j in atTop, 0 < (X j).beta ∧ (X j).beta ≤ Real.log 2 / 8 := by
    filter_upwards [hB1] with j hj
    have hpos : 0 < (X j).Bp := (Real.exp_pos 16).trans_le hj
    have h16 : 16 ≤ (X j).h := (Real.le_log_iff_exp_le hpos).2 hj
    have hl2 := Real.log_two_gt_d9
    have hβ : (X j).beta = 1 / (X j).h := rfl
    rw [hβ]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hFpos : ∀ᶠ j in atTop, 0 < (X j).FF := by
    filter_upwards [hB1] with j hj
    have hb0 : 0 < (X j).Bp := (Real.exp_pos 16).trans_le hj
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hb0 _) (hsel j).1.1
  -- the crowded mass at a listed test, as a multiple of `𝓕`
  have hcr : ∀ p r : ℕ, ∀ᶠ j in atTop,
      (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h (ta p) (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r))
          (X j).D) ≤
        |Ccr (ta p) (tA p) (tϑ r)| / c * ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ)) * (X j).FF := by
    intro p r
    filter_upwards [eventually_ge_atTop (max p r), hB1, hK1] with j hj hb hk
    have hb0 : 0 < (X j).Bp := (Real.exp_pos 16).trans_le hb
    have hs := hsel j
    have h5 : (X j).Bp ^ (-5 : ℝ) = (X j).Bp ^ (-3 : ℝ) * (X j).Bp ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hb0]; norm_num
    have hN : 0 ≤ Real.log (X j).N := Real.log_natCast_nonneg _
    refine fl_crowd_ratio hc (hamb j).Z_pos hk hs.2.2.2.2.1 (by linarith) hs.2.2.2.2.2
      (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hb0.le _) hs.2.2.2.1 hs.2.1 ?_
    rw [← h5]
    exact (htest j p r (le_of_max_le_left hj) (le_of_max_le_right hj)).2.1
  refine fl_compose X Kq U ρ εH c₀ c CV CH Cβ
    (fun a A δ => Kap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr δ 0 0)))
    (fun a A δ => Ccr (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr δ 0 0)))
    (fun a σ₀ A => |Cann (ta (p3 a σ₀ A)) (tσ (p3 a σ₀ A)) (tA (p3 a σ₀ A))| + 1)
    (fun a σ₀ A => Csq (ta (p3 a σ₀ A)) (tσ (p3 a σ₀ A)) (tA (p3 a σ₀ A)))
    hc₀ hc hCH (fun _ _ _ => hCsq _ _ _) (fun _ _ _ => hKap _ _ _) hadm hB hK hU hεf
    (Filter.Eventually.of_forall hamb) (Filter.Eventually.of_forall hsel)
    (Filter.Eventually.of_forall fun j => (htest j 0 0 (Nat.zero_le j) (Nat.zero_le j)).1)
    ?_ ?_
  · -- the crowded mass at every test, from the covering listed test
    intro a A δ ha ha1 hA hδ
    obtain ⟨hpa, -, hpA⟩ := hp3 a 1 A ha one_pos
    obtain ⟨hrδ, -, -⟩ := hrr δ 0 0 hδ
    filter_upwards [eventually_ge_atTop (max (p3 a 1 A) (rr δ 0 0)), hβev] with j hj hβj
    have hY := hadm j
    obtain ⟨hm, Bc, hBc⟩ := (hl_good hY hβj.1 hβj.2).1 (ta (p3 a 1 A)) (tA (p3 a 1 A))
      (tϑ (rr δ 0 0)) (Kap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr δ 0 0)))
    refine (hl_brk_mono hY (hamb j).Z_pos.le hm hBc fun q z =>
      hl_crowd_mono _ (hl_G_nonneg hY q.2) hβj.1.le _ _ _ _ hpa hpA hrδ).trans ?_
    exact (htest j _ _ (le_of_max_le_left hj) (le_of_max_le_right hj)).2.1
  · -- the annulus at every test, from the covering listed test
    intro a σ₀ A Af ha ha1 hσ hA hAf n hn ϑ
    obtain ⟨hpa, hpσ, hpA⟩ := hp3 a σ₀ A ha hσ
    obtain ⟨-, hrAf, hrn⟩ := hrr 1 Af n one_pos
    set p := p3 a σ₀ A with hp
    set r := rr 1 Af n with hr
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : (0 : ℝ) < Real.log (tϑ r)⁻¹ := hn0.trans_le hrn
    have hlogϑ : Real.log ϑ⁻¹ = n := by
      change Real.log (Real.exp (-(n : ℝ)))⁻¹ = n
      rw [← Real.exp_neg, neg_neg, Real.log_exp]
    have hcoef : Tendsto (fun j => |Ccr (ta p) (tA p) (tϑ r)| / c *
        ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ)) +
        2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ)) atTop (𝓝 0) := by
      have := ((hK8.add (hBinv 3 (by norm_num))).const_mul (|Ccr (ta p) (tA p) (tϑ r)| / c)).add
        ((hBinv 1 one_pos).const_mul (2 * tAf r * Kap (ta p) (tA p) (tϑ r)))
      simpa using this
    filter_upwards [eventually_ge_atTop (max p r), hβev, hFpos, hcr p r, hB1,
      hcoef.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / n))]
      with j hj hβj hF hcj hb hco
    have hY := hadm j
    have hb0 : 0 < (X j).Bp := (Real.exp_pos 16).trans_le hb
    have hεf0 : 0 ≤ (X j).εf := hY.εf_pos.le
    have hZ0 := (hamb j).Z_pos.le
    obtain ⟨hmA, BA, hBA⟩ := (hl_good hY hβj.1 hβj.2).2 (ta p) (tσ p) (tA p) (tAf r)
    have hmono := fun (q : ((X j).Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) => hl_ann_mono ((X j).S q.1)
      (hl_G_nonneg hY q.2) hβj.1.le ((X j).b₀ q.1.2 + z) (X j).h hεf0 hpa hpσ hpA hrAf
    have h1 := hl_brk_mono hY hZ0 hmA hBA hmono
    have h0 := hl_brk_nonneg hZ0 fun q z => (hmono q z).1
    have h2 := (htest j p r (le_of_max_le_left hj) (le_of_max_le_right hj)).2.2
    have hcrR := hl_brk_nonneg hZ0 fun q z => (hl_crowd_mono ((X j).S q.1)
      (hl_G_nonneg hY q.2) hβj.1.le ((X j).b₀ q.1.2 + z) (X j).h
      (Kap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr ϑ 0 0))) (X j).D
      (le_refl a) (le_refl A) (le_refl ϑ)).1
    have hAf0 : 0 ≤ tAf r := hAf.le.trans hrAf
    have hK0 := hKap (ta p) (tA p) (tϑ r)
    have hD1 := (hamb j).D_ge
    have hfloor : 2 * tAf r * (X j).εf * Kap (ta p) (tA p) (tϑ r) * (X j).D * (X j).FF ≤
        2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ) * (X j).FF := by
      have hεD : (X j).εf * (X j).D ≤ (X j).Bp ^ (-1 : ℝ) := by
        rw [hεf j]
        calc (X j).Bp ^ (-2 : ℝ) * (X j).D ≤ (X j).Bp ^ (-2 : ℝ) * (X j).Bp :=
              mul_le_mul_of_nonneg_left (hamb j).D_le (Real.rpow_nonneg hb0.le _)
          _ = (X j).Bp ^ (-1 : ℝ) := by
              rw [show (X j).Bp ^ (-1 : ℝ) = (X j).Bp ^ (-2 : ℝ) * (X j).Bp ^ (1 : ℝ) by
                rw [← Real.rpow_add hb0]; norm_num, Real.rpow_one]
      have := mul_le_mul_of_nonneg_left hεD
        (by positivity : (0 : ℝ) ≤ 2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).FF)
      nlinarith
    have hfloorR : 0 ≤ 2 * Af * (X j).εf * Kap (ta (p3 a 1 A)) (tA (p3 a 1 A))
        (tϑ (rr ϑ 0 0)) * (X j).D * (X j).FF := by
      have := hKap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr ϑ 0 0))
      have : 0 ≤ (X j).D := by linarith
      positivity
    have hA1 : Cann (ta p) (tσ p) (tA p) / Real.log (tϑ r)⁻¹ ≤
        |Cann (ta p) (tσ p) (tA p)| / n :=
      (div_le_div_of_nonneg_right (le_abs_self _) hL0.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hn0 hrn)
    have hA2 : (Cann (ta p) (tσ p) (tA p) / Real.log (tϑ r)⁻¹ + Cβ * (X j).beta) * (X j).FF ≤
        (|Cann (ta p) (tσ p) (tA p)| / n + Cβ * (X j).beta) * (X j).FF :=
      mul_le_mul_of_nonneg_right (by linarith) hF.le
    have hA3 : |Ccr (ta p) (tA p) (tϑ r)| / c * ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ)) *
        (X j).FF + 2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ) * (X j).FF ≤
        1 / n * (X j).FF := by
      have := mul_le_mul_of_nonneg_right hco.le hF.le
      calc _ = (|Ccr (ta p) (tA p) (tϑ r)| / c * ((Kq j ^ 8)⁻¹ + (X j).Bp ^ (-3 : ℝ)) +
            2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ)) * (X j).FF := by ring
        _ ≤ 1 / n * (X j).FF := this
    have hA4 : ((|Cann (ta p) (tσ p) (tA p)| + 1) / n + Cβ * (X j).beta) * (X j).FF =
        (|Cann (ta p) (tσ p) (tA p)| / n + Cβ * (X j).beta) * (X j).FF + 1 / n * (X j).FF := by
      ring
    refine ⟨h0, ?_⟩
    rw [hlogϑ, hA4]
    linarith

/-! ### (45.24) [eq:FL15] at a failing index -/

/-- `ℛ(a, H) ≥ 0`: the maximum of (45.11) [eq:FL2] contains `0`. -/
private theorem hl_excess_nonneg (Exc : ℕ → ℝ → ℝ → ℝ) (ntop : ℕ) (T : ℝ) (a : ℕ) (H : ℝ) :
    0 ≤ stageExcess Exc ntop T a H := by
  unfold stageExcess
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- `⟨(A − H/2)₊⟩ ≤ ⟨A⟩_𝒜` with `𝒜 = {A > H/2}`, for `H ≥ 0`. -/
private theorem hl_excess_le (e : Experiment) (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) {Bs : ℝ}
    (hBs : 0 < Bs) (G₀ : ℝ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    e.retainExcess hν gr Bs G₀ m jt (H / 2) ≤
      e.cAvg hν gr (fun y => {ω | H / 2 < e.retainA gr Bs G₀ m ω jt y})
        (fun y ω => e.retainA gr Bs G₀ m ω jt y) := by
  have := si_grid_fin e hν gr hmass
  have := si_box_fin e.N
  have : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have hAm := e.retainA_measurable gr Bs G₀ m jt
  set F : (ℝ × ℝ) → e.GridΩ ng → ℝ := fun y ω =>
    ({ω | H / 2 < e.retainA gr Bs G₀ m ω jt y} : Set (e.GridΩ ng)).indicator
      (fun ω => e.retainA gr Bs G₀ m ω jt y) ω with hF
  have hFeq : ∀ y ω, F y ω = if H / 2 < e.retainA gr Bs G₀ m ω jt y then
      e.retainA gr Bs G₀ m ω jt y else 0 := fun y ω => by
    simp only [hF, Set.indicator_apply]
    rfl
  have hFm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2 := by
    simp only [hFeq]
    exact Measurable.ite (measurableSet_lt measurable_const hAm) hAm measurable_const
  have hi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => F p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    refine Integrable.of_bound (hFm.comp measurable_swap).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr jt) ?_
    have h := (Measure.quasiMeasurePreserving_fst (μ := e.gridLaw hν gr)
      (ν := volume.restrict (torusBox e.N))).ae (si_guard_ae e hν gr)
    filter_upwards [h] with p hp
    obtain ⟨h0, h1, -⟩ := e.retainA_bounds hτ0 hτ1 gr hBs G₀ hm hp jt p.2
    rw [Real.norm_eq_abs]
    rw [hFeq]
    split_ifs
    · rw [abs_of_nonneg h0]
      exact h1
    · rw [abs_zero]
      exact h0.trans h1
  have j2 : Integrable (fun y => ∫ ω, F y ω ∂e.gridLaw hν gr)
      (volume.restrict (torusBox e.N)) := hi.integral_prod_right
  have k2 : ∀ᵐ y ∂volume.restrict (torusBox e.N),
      Integrable (fun ω => F y ω) (e.gridLaw hν gr) := hi.prod_left_ae
  unfold Experiment.retainExcess Experiment.cAvg
  simp only [Set.indicator_univ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_of_nonneg (ae_of_all _ fun y => integral_nonneg fun ω => le_max_left _ _)
    j2 ?_
  filter_upwards [k2] with y hy
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_left _ _) hy
    (ae_of_all _ fun ω => ?_)
  change max 0 (e.retainA gr Bs G₀ m ω jt y - H / 2) ≤ F y ω
  rw [hFeq]
  split_ifs with h
  · exact max_le (by linarith) (by linarith)
  · exact max_le le_rfl (by linarith)

/-- (45.24) [eq:FL15] at a failing grid: if `0 ≤ R < ℛ(a', H/2)`, then there are an index
`a' ≤ m ≤ n_top` and a node `j_t` with `a' + s_{j_t}/16 ≤ m` and `R < ⟨A_m(s_{j_t})⟩_𝒜`,
`𝒜 = {A_m(s_{j_t}) > H/2}`. -/
private theorem hl_fail (e : Experiment) (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) {h₀ T : ℝ}
    (hgr : StageGrid gr h₀ T) (K G₀ : ℝ) (a' : ℕ) {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hN : ∀ m : ℕ, m ≤ topIndex T → (2 : ℝ) ^ m ≤ e.N)
    (hfail : R < stageExcess (toStageObs e gr K G₀).excess (topIndex T) T a' (H / 2)) :
    ∃ m jt : ℕ, a' ≤ m ∧ m ≤ topIndex T ∧ jt ≤ ng ∧ (a' : ℝ) + clockTime gr jt / 16 ≤ m ∧
      R < e.cAvg hν gr (fun y => {ω | H / 2 < e.retainA gr (boxScale K) G₀ m ω jt y})
        (fun y ω => e.retainA gr (boxScale K) G₀ m ω jt y) := by
  unfold stageExcess at hfail
  have hmem := Finset.max'_mem (insert 0 ((Finset.Icc a' (topIndex T)).image fun k =>
    (toStageObs e gr K G₀).excess k (min T (16 * ((k - a' : ℕ) : ℝ))) (H / 2)))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 hmem with h0 | hk
  · rw [h0] at hfail
    exact absurd hfail (not_lt.2 hR)
  obtain ⟨m, hm, hfm⟩ := Finset.mem_image.1 hk
  obtain ⟨ham, hmtop⟩ := Finset.mem_Icc.1 hm
  rw [← hfm] at hfail
  have hnode : ∃ jt ≤ ng, clockTime gr jt = min T (16 * ((m - a' : ℕ) : ℝ)) := by
    by_cases hle : 16 * ((m - a' : ℕ) : ℝ) ≤ T
    · obtain ⟨jt, hjt, hjs⟩ := hgr.2 (m - a') hle
      exact ⟨jt, hjt, by rw [hjs, min_eq_right hle]⟩
    · exact ⟨ng, le_rfl, by rw [hgr.1.2, min_eq_left (not_le.1 hle).le]⟩
  obtain ⟨jt, hjt, hjs⟩ := hnode
  refine ⟨m, jt, ham, hmtop, hjt, ?_, ?_⟩
  · have h1 : clockTime gr jt ≤ 16 * ((m - a' : ℕ) : ℝ) := hjs ▸ min_le_right _ _
    rw [Nat.cast_sub ham] at h1
    linarith
  · have hex : (toStageObs e gr K G₀).excess m (min T (16 * ((m - a' : ℕ) : ℝ))) (H / 2) =
        e.retainExcess hν gr (boxScale K) G₀ m jt (H / 2) := by
      simp only [toStageObs, hν, dite_true]
      rw [← hjs, gridIdx_clockTime gr hjt]
    rw [hex] at hfail
    exact hfail.trans_le (hl_excess_le e hmass hτ0 hτ1 hν gr (Real.exp_pos _) G₀ (hN m hmtop) jt
      hH)

/-! ### The hat cutoff -/

/-- (45.13) [eq:FA6] over `ExpInputs'`: `G₀` above `G₀₀ = max(500, C₂₀)` fixed after the
constants of (42.18) [eq:FV1]; then `C_pad` above a constant fixed before `C_T, C_N`; widths
`C₀, U` after `H_fin`. -/
theorem halving_step' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀₀ : ℝ, 500 ≤ G₀₀ ∧ ∀ G₀ : ℝ, G₀₀ ≤ G₀ → ∀ Cin Cbox CHG : ℝ, 0 < Cin → 0 < Cbox →
    ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ {In : ℝ → ℝ → Type*}
      (Xof : (M CT CN : ℝ) → In M CN → Experiment) (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ),
      ExpInputs' χ Xof Kof eps Adm CHG κc → ScaleBand Kof Adm cK CK → 0 < cK →
      ∀ Cpad : ℝ, Cpad₀ ≤ Cpad → ∀ Hfin : ℝ, 0 < Hfin → ∃ Cw U : ℝ, 0 < Cw ∧ 0 < U ∧
        HalvingStep (realStage Xof Kof G₀) Kof Adm (realBudget Xof Kof Cin Cbox) Cpad Hfin
          Cw U := by
  obtain ⟨G₀₀, hG₀₀, c₀, c, CV, hc₀, hc, -, hOS⟩ := offset_select hχ
  obtain ⟨CH, Cβ, hCH, -, hSI⟩ := spatial_inputs hχ
  obtain ⟨ta, tσ, tA, tAf, tϑ, htp, htr, hcov3, hcovr⟩ := hl_tests
  refine ⟨G₀₀, hG₀₀, fun G₀ hG₀ Cin Cbox CHG hCin hCbox => ⟨1, one_pos, ?_⟩⟩
  intro In Xof Kof eps Adm κc cK CK hIn hSB hcK Cpad hCpad Hfin hHfin
  have hCpad0 : 0 < Cpad := one_pos.trans_le hCpad
  have hG₀5 : 500 ≤ G₀ := hG₀₀.trans hG₀
  obtain ⟨Cw, hCw, hOSw⟩ := hOS G₀ hG₀ Cbox hCbox
  obtain ⟨Kap, Ccr, Cann, Csq, hKap, hCsq, hSIt⟩ := hSI Cpad hCpad0 G₀ hG₀5
  refine ⟨Cw, ?_⟩
  by_contra hcon
  have hcon' : ∀ U : ℝ, 0 < U → ¬HalvingStep (realStage Xof Kof G₀) Kof Adm
      (realBudget Xof Kof Cin Cbox) Cpad Hfin Cw U := fun U hU h => hcon ⟨U, hCw, hU, h⟩
  have hstep : ∀ j : ℕ, ∃ (X : FSData) (Kq ρ εH : ℝ), (j : ℝ) ≤ Kq ∧ (j : ℝ) ≤ X.Bp ∧
      X.εf = X.Bp ^ (-2 : ℝ) ∧ X.Admissible ∧ X.Ambient ∧
      ((X.Bp ^ (-4 : ℝ) ≤ X.FF ∧ c₀ * X.FF ≤ X.brk fun q z =>
          fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) ∧
        c * X.Z * ρ ≤ X.FF ∧
        X.D * X.Zavg ≤ (CV / (c * ((j : ℝ) + 1)) + X.Bp ^ (-4 : ℝ)) * X.FF ∧
        Kq ^ 10 * εH + X.Bp ^ (-2 : ℝ) ≤ ρ ∧ 0 ≤ εH ∧ 1 + Real.log X.N ≤ Kq ^ 2) ∧
      ∀ p r : ℕ, p ≤ j → r ≤ j →
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤
          CH * X.FF + X.Bp ^ (-5 : ℝ) ∧
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p) (tA p)
            (tϑ r) (Kap (ta p) (tA p) (tϑ r)) X.D) ≤
          Ccr (ta p) (tA p) (tϑ r) * (X.Z * (1 + Real.log X.N) * εH + X.Z * X.Bp ^ (-5 : ℝ)) ∧
        X.brk (fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p)
            (tσ p) (tA p) (tAf r) X.εf) ≤
          (Cann (ta p) (tσ p) (tA p) / Real.log (tϑ r)⁻¹ + Cβ * X.beta) * X.FF +
            Csq (ta p) (tσ p) (tA p) * Real.sqrt (X.FF * X.Zavg) +
            X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p)
              (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r)) X.D) +
            2 * tAf r * X.εf * Kap (ta p) (tA p) (tϑ r) * X.D * X.FF + X.Bp ^ (-5 : ℝ) := by
    intro j
    have hU : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hfail := hcon' ((j : ℝ) + 1) hU
    unfold HalvingStep at hfail
    push Not at hfail
    obtain ⟨CT, CN, hCT, hCN, hMf⟩ := hfail
    obtain ⟨K₀OS, hOSK⟩ := hOSw Cw le_rfl Cpad ((j : ℝ) + 1) Hfin hCpad0 hU hHfin
    choose K₀SI hK₀SI using fun p r : ℕ => hSIt (ta p) (tσ p) (tA p) (tAf r) (tϑ r) (tϑ r)
      (htp p).1 (htp p).2.1 (htp p).2.2.1 (htp p).2.2.2 (htr r).1 (htr r).2.1 (htr r).2.1
      (htr r).2.2 Cw ((j : ℝ) + 1) Hfin hCw hU hHfin
    obtain ⟨Ksc, hKsc1, hKsc⟩ := padBound_scale (CT := CT) G₀ hCT
    set Kt : ℝ := ∑ p ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (j + 1), |K₀SI p r| with hKt
    set Kstar : ℝ := max (max (max (j : ℝ) CT) (max (CN + 2) (2 * Cin)))
      (max (max (Real.exp 1) K₀OS) (max Kt Ksc)) with hKstar
    obtain ⟨M1, hM1⟩ := hIn.chi CT CN hCT hCN
    obtain ⟨M2, hM2⟩ := hIn.mass CT CN hCT hCN
    obtain ⟨M3, hM3⟩ := hIn.clock CT CN hCT hCN
    obtain ⟨M4, hM4⟩ := hIn.side CT CN hCT hCN
    obtain ⟨M5, hM5⟩ := hIn.incident CT CN hCT hCN
    obtain ⟨M6, hM6⟩ := hIn.accuracy 100 CT CN hCT hCN
    obtain ⟨M7, hM7⟩ := hIn.accuracy 11 CT CN hCT hCN
    obtain ⟨M8, hM8⟩ := hIn.fourth CT CN hCT hCN
    obtain ⟨M9, hM9⟩ := hSB
    obtain ⟨M10, hM10⟩ := padBound_ratio cK Kstar hcK
    obtain ⟨M, hMge, x, hAdm, hBud, a, ha, H, hH, hn⟩ := hMf
      (max (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8)))
        (max (max M9 M10) (max 1 (max CK (Real.exp 1)))))
    simp only [max_le_iff] at hMge
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, ⟨h9, h10⟩, h11, h12, h13⟩ := hMge
    obtain ⟨hχe, hMpos⟩ := hM1 M h1 x hAdm
    have hmass := hM2 M h2 x hAdm
    obtain ⟨hτ0, hτe⟩ := hM3 M h3 x hAdm
    obtain ⟨hNlo, hNhi⟩ := hM4 M h4 x hAdm
    have hinc := hM5 M h5 x hAdm
    obtain ⟨hε0, hε100⟩ := hM6 M h6 x hAdm
    obtain ⟨-, hε11⟩ := hM7 M h7 x hAdm
    have hfourth := hM8 M h8 x hAdm
    obtain ⟨hKlo, hKhi⟩ := hM9 M h9 CN x hAdm
    have hKs : Kstar ≤ Kof M CN x := (hM10 M h10).trans hKlo
    rw [hKstar] at hKs
    simp only [max_le_iff] at hKs
    obtain ⟨⟨⟨hjK, hCTK⟩, hCNK, hCinK⟩, ⟨heK, hOSK0⟩, hKtK, hKscK⟩ := hKs
    set e := Xof M CT CN x with he
    set K := Kof M CN x with hK
    set ε := eps M CT CN x with hε
    have hK1 : 1 ≤ K := hKsc1.trans hKscK
    have hK0 : 0 < K := one_pos.trans_le hK1
    have hKT : K ≤ CT * K := le_mul_of_one_le_left hK0.le hCT
    have hTK2 : CT * K ≤ K ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hCTK hK0.le
    have hT0 : 0 < CT * K := mul_pos (one_pos.trans_le hCT) hK0
    have hτ1 : e.τ < 1 := hτe.trans_lt (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith))
    have hN0 : (0 : ℝ) < e.N := (Real.exp_pos _).trans_le hNlo
    have hlogN : 1 + Real.log e.N ≤ K ^ 2 := by
      have h2e : Real.log e.N ≤ Real.log 2 + CN * K := by
        have := Real.log_le_log hN0 hNhi
        rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
      have h2 := Real.log_two_lt_d9
      have hA : (CN + 2) * K ≤ K ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hCNK hK0.le
      norm_num at h2
      linarith only [hA, h2e, h2, hK1]
    have hscK := hKsc K hKscK
    have hexp : 4 * ε * (CT * K) ≤ Real.log 2 := hscK.2.2.1 ε hε11
    have hχ0 : IsShiftCutoff e.χ := hχe ▸ hχ
    have hbud : BudgetHyp e.law e.initial Cin Cbox K 201 (Real.log M) ⌈Real.exp K⌉₊ := hBud
    have hCK2 : 2 * (Cin * K) ≤ K ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCinK hK0.le
    have hincf : ∀ ncp, 0 < ncp → IncidentHyp (e.withNcp ncp) (κc M CN x) 1 ε (CT * K) ∧
        (e.withNcp ncp).fsup (CT * K) ≤ K ^ 2 := fun ncp hncp => ⟨hinc ncp hncp,
      (padBound_fsup hχ0 hncp hτ0 hτ1 hT0 hε0 (hinc ncp hncp) hbud (by positivity)
        hexp).trans hCK2⟩
    have hbox : ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w, max (boxAvg e.N ⌈Real.exp K⌉₊
        (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤ boxScale K ^ (-10 : ℝ) := by
      have := padBound_box (C := 1) h11 h12 h13 hK1 hKhi
      rw [one_mul] at this
      exact hbud.2.trans this
    have hBs1 : 1 ≤ boxScale K := Real.one_le_exp (by positivity)
    have hLN : ∀ m : ℕ, m ≤ topIndex (CT * K) → boxScale K ^ G₀ * 2 ^ m ≤ e.N := fun m hm =>
      (hscK.2.2.2 m hm).trans ((Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (by linarith only [hCN]) hK0.le)).trans hNlo)
    have hN2 : ∀ m : ℕ, m ≤ topIndex (CT * K) → (2 : ℝ) ^ m ≤ e.N := fun m hm =>
      le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hBs1 (by linarith)))
        (hLN m hm)
    have hKSI : ∀ p r : ℕ, p ≤ j → r ≤ j → K₀SI p r ≤ K := by
      intro p r hp hr
      refine (le_abs_self _).trans (le_trans ?_ hKtK)
      have hpm : p ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hp)
      have hrm : r ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hr)
      exact (Finset.single_le_sum (f := fun r => |K₀SI p r|) (fun _ _ => abs_nonneg _) hrm).trans
        (Finset.single_le_sum (f := fun p => ∑ r ∈ Finset.range (j + 1), |K₀SI p r|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hpm)
    have hOS1 := hOSK K hOSK0 e hχe hMpos hmass (CT * K) (κc M CN x) 1 ε hKT hTK2 one_pos hτ0
      hτe hlogN hε0 hε100 hincf hfourth hbox a ha H hH.1 hH.2
    choose! nOS hnOS using hOS1
    have hSI1 := fun (p r : ℕ) (hp : p ≤ j) (hr : r ≤ j) => hK₀SI p r K (hKSI p r hp hr) e hχe
      hMpos hmass (CT * K) (κc M CN x) 1 ε hKT hTK2 one_pos hτ0 hτe hlogN hε0 hε100 hincf hfourth
      a ha H hH.1 hH.2
    choose! nSI hnSI using hSI1
    set tI := topIndex (CT * K) with htI
    set S3 : Finset (ℕ × ℕ × ℕ) :=
      Finset.range (j + 1) ×ˢ (Finset.range (j + 1) ×ˢ Finset.range (tI + 1)) with hS3
    set n₀ : ℕ := max ((Finset.range (tI + 1)).sup nOS)
      (S3.sup fun t => nSI t.1 t.2.1 t.2.2) with hn₀
    obtain ⟨ncp, hncp, hgrid⟩ := hn n₀
    have hmR : ∀ m : ℕ, m ≤ tI → m ∈ Finset.range (tI + 1) := fun m hm =>
      Finset.mem_range.2 (Nat.lt_succ_of_le hm)
    have hS3m : ∀ p r m : ℕ, p ≤ j → r ≤ j → m ≤ tI → (p, r, m) ∈ S3 := fun p r m hp hr hm =>
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hp),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr), hmR m hm⟩⟩
    have hOS2 := fun (m : ℕ) (hm : m ≤ tI) => hnOS m (hLN m hm) ncp
      (((Finset.le_sup (f := nOS) (hmR m hm)).trans (le_max_left _ _)).trans hncp)
    have hSI2 := fun (p r m : ℕ) (hp : p ≤ j) (hr : r ≤ j) (hm : m ≤ tI) =>
      hnSI p r hp hr m hm (hLN m hm) ncp (((Finset.le_sup
        (f := fun t : ℕ × ℕ × ℕ => nSI t.1 t.2.1 t.2.2) (hS3m p r m hp hr hm)).trans
        (le_max_right _ _)).trans hncp)
    dsimp only at hOS2 hSI2
    choose! hνOS h₀OS hh₀OS hOSg using hOS2
    choose! hνSI h₀SI hh₀SI hSIg using hSI2
    have hν₀ : IsProbabilityMeasure (e.withNcp ncp).shift :=
      Experiment.shift_isProb (e.withNcp ncp) hχ0
    have hR1 : (Finset.range (tI + 1)).Nonempty := Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)
    have hS3n : S3.Nonempty :=
      ⟨(0, 0, 0), hS3m 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    set hmin : ℝ := min ((Finset.range (tI + 1)).inf' hR1 h₀OS)
      (S3.inf' hS3n fun t => h₀SI t.1 t.2.1 t.2.2) with hhmin
    have hmin0 : 0 < hmin := by
      refine lt_min ((Finset.lt_inf'_iff hR1).2 fun m hm =>
        hh₀OS m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))) ((Finset.lt_inf'_iff hS3n).2
          fun t ht => ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 ht
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h2
      exact hh₀SI _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 h3))
    have hminOS : ∀ m, m ≤ tI → hmin ≤ h₀OS m := fun m hm =>
      (min_le_left _ _).trans (Finset.inf'_le _ (hmR m hm))
    have hminSI : ∀ p r m, p ≤ j → r ≤ j → m ≤ tI → hmin ≤ h₀SI p r m := fun p r m hp hr hm =>
      (min_le_right _ _).trans
        (Finset.inf'_le (fun t : ℕ × ℕ × ℕ => h₀SI t.1 t.2.1 t.2.2) (hS3m p r m hp hr hm))
    obtain ⟨ng, gr, hSG, hnot⟩ := hgrid hmin hmin0
    set εH := stageExcess (toStageObs (e.withNcp ncp) gr K G₀).excess tI (CT * K) a H with hεH
    have hεH0 : 0 ≤ εH := hl_excess_nonneg _ _ _ _ _
    have hH0 : 0 ≤ H := hHfin.le.trans hH.1
    have hBinv : boxScale K ^ (-2 : ℝ) ≤ (boxScale K)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hBs1 (by norm_num)
    have hR0 : 0 ≤ K ^ 10 * εH + (boxScale K)⁻¹ := by positivity
    have hlt : K ^ 10 * εH + (boxScale K)⁻¹ < stageExcess
        (toStageObs (e.withNcp ncp) gr K G₀).excess tI (CT * K)
        (a + stageWidth Cw ((j : ℝ) + 1) K H) (H / 2) := not_le.1 hnot
    obtain ⟨m, jt, -, hmtop, hjt, hwin, hρ⟩ := hl_fail (e.withNcp ncp) hmass hτ0.le hτ1.le hν₀
      gr hSG K G₀ _ hH0 hR0 hN2 hlt
    have hρ2 := (hBinv.trans (le_add_of_nonneg_left (by positivity))).trans hρ.le
    obtain ⟨u₀, hu0, hu1, hXadm, hXamb, hbroad, hcZρ, hDZ⟩ := hOSg m hmtop ng gr
      (gridFits_mono hSG.1 (hminOS m hmtop)) jt hjt hwin hρ2
    have h𝒜m : MeasurableSet {p : (ℝ × ℝ) × (e.withNcp ncp).GridΩ ng |
        p.2 ∈ (fun y => {ω | H / 2 < (e.withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y}) p.1} :=
      measurableSet_lt measurable_const ((e.withNcp ncp).retainA_measurable gr (boxScale K) G₀ m jt)
    have hKB : K ≤ boxScale K := by
      have hl : 1 ≤ Real.log K := by
        rw [Real.le_log_iff_exp_le hK0]
        exact heK
      calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
        _ ≤ boxScale K := Real.exp_le_exp.2 (le_self_pow₀ hl (by norm_num))
    refine ⟨moveStep (e.withNcp ncp) hν₀ gr
      (fun y => {ω | H / 2 < (e.withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y}) jt m
      (boxScale K) (√(K * H)) (((j : ℝ) + 1) * √(K * H))
      (moveCurve a (Real.log (boxScale K)) (1 / 16) (u₀ + ((j : ℝ) + 1) * √(K * H))
        (clockTime gr jt)) (stageG e.N (boxScale K ^ G₀ * 2 ^ m)), K,
      (e.withNcp ncp).cAvg hν₀ gr
        (fun y => {ω | H / 2 < (e.withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y})
        (fun y ω => (e.withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y), εH, hjK,
      hjK.trans hKB, rfl, hXadm, hXamb,
      ⟨hbroad, hcZρ, hDZ, (add_le_add_right hBinv _).trans hρ.le, hεH0, hlogN⟩,
      fun p r hp hr => ?_⟩
    obtain ⟨hloss, hcrowd, -, hann⟩ := hSIg p r m hp hr hmtop ng gr
      (stageGrid_mono hSG (hminSI p r m hp hr hmtop)) jt hjt hwin
      (fun y => {ω | H / 2 < (e.withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y}) h𝒜m u₀ hu0 hu1
    exact ⟨hloss, hcrowd, hann⟩
  choose X Kq ρ εH hKj hBj hεf hadm hamb hsel htest using hstep
  exact hl_seq X Kq (fun j => (j : ℝ) + 1) ρ εH c₀ c CV CH Cβ Kap Ccr Cann Csq ta tσ tA tAf tϑ
    hc₀ hc hCH (fun a σ A => (hCsq a σ A).le) hKap hcov3 hcovr hadm hamb
    (tendsto_atTop_mono hBj tendsto_natCast_atTop_atTop)
    (tendsto_atTop_mono hKj tendsto_natCast_atTop_atTop)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hεf hsel htest

/-! ### Checks -/

/-- (45.13) for the matched pair: `n₀` before the law index. -/
theorem halving_step'' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ G₀₀ : ℝ, 500 ≤ G₀₀ ∧ ∀ G₀ : ℝ, G₀₀ ≤ G₀ → ∀ Cin Cbox CHG : ℝ, 0 < Cin → 0 < Cbox →
    ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ {In : ℝ → ℝ → Type}
      (Xb : (M CT CN : ℝ) → In M CN → Experiment)
      (Cof : (M CT CN : ℝ) → (x : In M CN) → ℕ → CellChoice (cellSide (Xb M CT CN x).M))
      (Kof : (M CN : ℝ) → In M CN → ℝ)
      (eps : (M CT CN : ℝ) → In M CN → ℝ) (Adm : (M CN : ℝ) → In M CN → Prop)
      (κc : (M CN : ℝ) → In M CN → ℝ) (cK CK : ℝ),
      SplitInputs χ Xb Cof Kof eps Adm CHG κc → ScaleBand Kof Adm cK CK → 0 < cK →
      ∀ Cpad : ℝ, Cpad₀ ≤ Cpad → ∀ Hfin : ℝ, 0 < Hfin → ∃ Cw U : ℝ, 0 < Cw ∧ 0 < U ∧
        HalvingStep (maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox))
          Kof Adm (fun _ _ _ _ => True) Cpad Hfin Cw U := by
  obtain ⟨G₀₀, hG₀₀, c₀, c, CV, hc₀, hc, -, hOS⟩ := offset_select' hχ
  obtain ⟨CH, Cβ, hCH, -, hSI⟩ := spatial_inputs' hχ
  obtain ⟨ta, tσ, tA, tAf, tϑ, htp, htr, hcov3, hcovr⟩ := hl_tests
  refine ⟨G₀₀, hG₀₀, fun G₀ hG₀ Cin Cbox CHG hCin hCbox => ⟨1, one_pos, ?_⟩⟩
  intro In Xb Cof Kof eps Adm κc cK CK hIn hSB hcK Cpad hCpad Hfin hHfin
  have hCpad0 : 0 < Cpad := one_pos.trans_le hCpad
  have hG₀5 : 500 ≤ G₀ := hG₀₀.trans hG₀
  obtain ⟨Cw, hCw, hOSw⟩ := hOS G₀ hG₀ Cbox hCbox
  obtain ⟨Kap, Ccr, Cann, Csq, hKap, hCsq, hSIt⟩ := hSI Cpad hCpad0 G₀ hG₀5
  refine ⟨Cw, ?_⟩
  by_contra hcon
  have hcon' : ∀ U : ℝ, 0 < U → ¬HalvingStep
      (maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox)) Kof Adm
      (fun _ _ _ _ => True) Cpad Hfin Cw U := fun U hU h => hcon ⟨U, hCw, hU, h⟩
  -- the zero observables have zero excess
  have hzero : ∀ (ntop : ℕ) (T : ℝ) (a : ℕ) (H : ℝ),
      stageExcess (fun _ _ _ => (0 : ℝ)) ntop T a H = 0 := by
    intro ntop T a H
    unfold stageExcess
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_)
      (Finset.le_max' _ 0 (Finset.mem_insert_self _ _))
    simp only [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨k, _, rfl⟩ <;> exact le_rfl
  have hstep : ∀ j : ℕ, ∃ (X : FSData) (Kq ρ εH : ℝ), (j : ℝ) ≤ Kq ∧ (j : ℝ) ≤ X.Bp ∧
      X.εf = X.Bp ^ (-2 : ℝ) ∧ X.Admissible ∧ X.Ambient ∧
      ((X.Bp ^ (-4 : ℝ) ≤ X.FF ∧ c₀ * X.FF ≤ X.brk fun q z =>
          fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) ∧
        c * X.Z * ρ ≤ X.FF ∧
        X.D * X.Zavg ≤ (CV / (c * ((j : ℝ) + 1)) + X.Bp ^ (-4 : ℝ)) * X.FF ∧
        Kq ^ 10 * εH + X.Bp ^ (-2 : ℝ) ≤ ρ ∧ 0 ≤ εH ∧ 1 + Real.log X.N ≤ Kq ^ 2) ∧
      ∀ p r : ℕ, p ≤ j → r ≤ j →
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤
          CH * X.FF + X.Bp ^ (-5 : ℝ) ∧
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p) (tA p)
            (tϑ r) (Kap (ta p) (tA p) (tϑ r)) X.D) ≤
          Ccr (ta p) (tA p) (tϑ r) * (X.Z * (1 + Real.log X.N) * εH + X.Z * X.Bp ^ (-5 : ℝ)) ∧
        X.brk (fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p)
            (tσ p) (tA p) (tAf r) X.εf) ≤
          (Cann (ta p) (tσ p) (tA p) / Real.log (tϑ r)⁻¹ + Cβ * X.beta) * X.FF +
            Csq (ta p) (tσ p) (tA p) * Real.sqrt (X.FF * X.Zavg) +
            X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p)
              (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r)) X.D) +
            2 * tAf r * X.εf * Kap (ta p) (tA p) (tϑ r) * X.D * X.FF + X.Bp ^ (-5 : ℝ) := by
    intro j
    have hU : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hfail := hcon' ((j : ℝ) + 1) hU
    unfold HalvingStep at hfail
    push Not at hfail
    obtain ⟨CT, CN, hCT, hCN, hMf⟩ := hfail
    obtain ⟨K₀OS, hOSK⟩ := hOSw Cw le_rfl Cpad ((j : ℝ) + 1) Hfin hCpad0 hU hHfin
    choose K₀SI hK₀SI using fun p r : ℕ => hSIt (ta p) (tσ p) (tA p) (tAf r) (tϑ r) (tϑ r)
      (htp p).1 (htp p).2.1 (htp p).2.2.1 (htp p).2.2.2 (htr r).1 (htr r).2.1 (htr r).2.1
      (htr r).2.2 Cw ((j : ℝ) + 1) Hfin hCw hU hHfin
    obtain ⟨Ksc, hKsc1, hKsc⟩ := padBound_scale (CT := CT) G₀ hCT
    set Kt : ℝ := ∑ p ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (j + 1), |K₀SI p r| with hKt
    set Kstar : ℝ := max (max (max (j : ℝ) CT) (max (CN + 2) (2 * Cin)))
      (max (max (Real.exp 1) K₀OS) (max Kt Ksc)) with hKstar
    obtain ⟨M1, hM1⟩ := hIn.chi CT CN hCT hCN
    obtain ⟨M2, hM2⟩ := hIn.mass CT CN hCT hCN
    obtain ⟨M3, hM3⟩ := hIn.clock CT CN hCT hCN
    obtain ⟨M4, hM4⟩ := hIn.side CT CN hCT hCN
    obtain ⟨M5, hM5⟩ := hIn.incident CT CN hCT hCN
    obtain ⟨M6, hM6⟩ := hIn.accuracy 100 CT CN hCT hCN
    obtain ⟨M7, hM7⟩ := hIn.accuracy 11 CT CN hCT hCN
    obtain ⟨M8, hM8⟩ := hIn.fourth CT CN hCT hCN
    obtain ⟨M9, hM9⟩ := hSB
    obtain ⟨M10, hM10⟩ := padBound_ratio cK Kstar hcK
    obtain ⟨M, hMge, x, hAdm, -, a, ha, H, hH, hn⟩ := hMf
      (max (max (max (max M1 M2) (max M3 M4)) (max (max M5 M6) (max M7 M8)))
        (max (max M9 M10) (max 1 (max CK (Real.exp 1)))))
    simp only [max_le_iff] at hMge
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, ⟨h9, h10⟩, h11, h12, h13⟩ := hMge
    -- the facts that read no law, at the pair `(x, 1)`
    have hadm1 : Adm M CN x ∧ 1 ≤ 1 := ⟨hAdm, le_rfl⟩
    obtain ⟨hχe, hMpos⟩ := hM1 M h1 (x, 1) hadm1
    obtain ⟨hτ0, hτe⟩ := hM3 M h3 (x, 1) hadm1
    obtain ⟨hNlo, hNhi⟩ := hM4 M h4 (x, 1) hadm1
    obtain ⟨hε0, hε100⟩ := hM6 M h6 (x, 1) hadm1
    obtain ⟨-, hε11⟩ := hM7 M h7 (x, 1) hadm1
    obtain ⟨hKlo, hKhi⟩ := hM9 M h9 CN x hAdm
    have hKs : Kstar ≤ Kof M CN x := (hM10 M h10).trans hKlo
    rw [hKstar] at hKs
    simp only [max_le_iff] at hKs
    obtain ⟨⟨⟨hjK, hCTK⟩, hCNK, hCinK⟩, ⟨heK, hOSK0⟩, hKtK, hKscK⟩ := hKs
    set e := Xb M CT CN x with he
    set K := Kof M CN x with hK
    set ε := eps M CT CN x with hε
    have hχe' : e.χ = χ := hχe
    have hMpos' : 0 < e.M := hMpos
    have hτ0' : 0 < e.τ := hτ0
    have hτe' : e.τ ≤ Real.exp (-(2 * (CT * K))) := hτe
    have hNlo' : Real.exp (CN * K) ≤ e.N := hNlo
    have hNhi' : (e.N : ℝ) ≤ 2 * Real.exp (CN * K) := hNhi
    have hK1 : 1 ≤ K := hKsc1.trans hKscK
    have hK0 : 0 < K := one_pos.trans_le hK1
    have hKT : K ≤ CT * K := le_mul_of_one_le_left hK0.le hCT
    have hTK2 : CT * K ≤ K ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hCTK hK0.le
    have hT0 : 0 < CT * K := mul_pos (one_pos.trans_le hCT) hK0
    have hτ1 : e.τ < 1 := hτe'.trans_lt (by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith))
    have hN0 : (0 : ℝ) < e.N := (Real.exp_pos _).trans_le hNlo'
    have hlogN : 1 + Real.log e.N ≤ K ^ 2 := by
      have h2e : Real.log e.N ≤ Real.log 2 + CN * K := by
        have := Real.log_le_log hN0 hNhi'
        rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
      have h2 := Real.log_two_lt_d9
      have hA : (CN + 2) * K ≤ K ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hCNK hK0.le
      norm_num at h2
      linarith only [hA, h2e, h2, hK1]
    have hscK := hKsc K hKscK
    have hexp : 4 * ε * (CT * K) ≤ Real.log 2 := hscK.2.2.1 ε hε11
    have hχ0 : IsShiftCutoff e.χ := hχe' ▸ hχ
    have hCK2 : 2 * (Cin * K) ≤ K ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCinK hK0.le
    have hBs1 : 1 ≤ boxScale K := Real.one_le_exp (by positivity)
    have hLN : ∀ m : ℕ, m ≤ topIndex (CT * K) → boxScale K ^ G₀ * 2 ^ m ≤ e.N := fun m hm =>
      (hscK.2.2.2 m hm).trans ((Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (by linarith only [hCN]) hK0.le)).trans hNlo')
    have hN2 : ∀ m : ℕ, m ≤ topIndex (CT * K) → (2 : ℝ) ^ m ≤ e.N := fun m hm =>
      le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hBs1 (by linarith)))
        (hLN m hm)
    have hKSI : ∀ p r : ℕ, p ≤ j → r ≤ j → K₀SI p r ≤ K := by
      intro p r hp hr
      refine (le_abs_self _).trans (le_trans ?_ hKtK)
      have hpm : p ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hp)
      have hrm : r ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hr)
      exact (Finset.single_le_sum (f := fun r => |K₀SI p r|) (fun _ _ => abs_nonneg _) hrm).trans
        (Finset.single_le_sum (f := fun p => ∑ r ∈ Finset.range (j + 1), |K₀SI p r|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hpm)
    -- the copy-count thresholds read no law: they are fixed before the law index
    have hOS1 := hOSK K hOSK0 e hχe' hMpos' (CT * K) (κc M CN x) 1 ε hKT hTK2 one_pos hτ0' hτe'
      hlogN hε0 hε100 a ha H hH.1 hH.2
    choose! nOS hnOS using hOS1
    have hSI1 := fun (p r : ℕ) (hp : p ≤ j) (hr : r ≤ j) => hK₀SI p r K (hKSI p r hp hr) e hχe'
      hMpos' (CT * K) (κc M CN x) 1 ε hKT hTK2 one_pos hτ0' hτe' hlogN hε0 hε100 a ha H hH.1 hH.2
    choose! nSI hnSI using hSI1
    set tI := topIndex (CT * K) with htI
    set S3 : Finset (ℕ × ℕ × ℕ) :=
      Finset.range (j + 1) ×ˢ (Finset.range (j + 1) ×ˢ Finset.range (tI + 1)) with hS3
    set n₀ : ℕ := max 1 (max ((Finset.range (tI + 1)).sup nOS)
      (S3.sup fun t => nSI t.1 t.2.1 t.2.2)) with hn₀
    obtain ⟨ncp, hncp, hgrid⟩ := hn n₀
    have hncp1 : 1 ≤ ncp := (le_max_left _ _).trans hncp
    have hncpS : max ((Finset.range (tI + 1)).sup nOS) (S3.sup fun t => nSI t.1 t.2.1 t.2.2) ≤
        ncp := (le_max_right _ _).trans hncp
    by_cases hB : splitBudget Xb Cof Kof Cin Cbox M CT CN x ncp
    case neg =>
      -- off the mask the observables are zero and the step holds trivially
      exfalso
      obtain ⟨ng, gr, -, hnot⟩ := hgrid 1 one_pos
      have hoff : maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox) M CT CN
          x ncp ng gr = ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0⟩ :=
        ite_eq_right fun h => hB h.2
      apply hnot
      rw [hoff]
      change stageExcess (fun _ _ _ => (0 : ℝ)) _ _ _ _ ≤
        K ^ 10 * stageExcess (fun _ _ _ => (0 : ℝ)) _ _ _ _ + (boxScale K)⁻¹
      rw [hzero, hzero]
      positivity
    -- on the mask the law index is `ncp` and the experiment is `e.withCell (Cof … ncp)`
    set cc' := Cof M CT CN x ncp with hcc'
    have hadmn : Adm M CN x ∧ 1 ≤ ncp := ⟨hAdm, hncp1⟩
    have hmass : (e.withCell cc').law Set.univ ≤ 1 := hM2 M h2 (x, ncp) hadmn
    have hinc : ∀ n, 0 < n → IncidentHyp ((e.withCell cc').withNcp n) (κc M CN x) 1 ε (CT * K) :=
      hM5 M h5 (x, ncp) hadmn
    have hfourth : ((e.N : ℝ) ^ 2)⁻¹ * ∫ w, fourthEnergy ((e.withCell cc').initial w)
        ∂(e.withCell cc').law ≤ Real.exp K := hM8 M h8 (x, ncp) hadmn
    have hχ0c : IsShiftCutoff (e.withCell cc').χ := hχ0
    have hbud : BudgetHyp (e.withCell cc').law (e.withCell cc').initial Cin Cbox K 201
        (Real.log M) ⌈Real.exp K⌉₊ := hB
    have hincf : ∀ n, 0 < n → IncidentHyp ((e.withCell cc').withNcp n) (κc M CN x) 1 ε (CT * K) ∧
        ((e.withCell cc').withNcp n).fsup (CT * K) ≤ K ^ 2 := fun n hn => ⟨hinc n hn,
      (padBound_fsup (e := e.withCell cc') hχ0c hn hτ0' hτ1 hT0 hε0 (hinc n hn) hbud
        (by positivity) hexp).trans hCK2⟩
    have hbox : ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N, ∫ w, max (boxAvg e.N ⌈Real.exp K⌉₊
        (siteEnergy ((e.withCell cc').initial w)) z - Cbox * K) 0 ∂(e.withCell cc').law ≤
        boxScale K ^ (-10 : ℝ) := by
      have := padBound_box (C := 1) h11 h12 h13 hK1 hKhi
      rw [one_mul] at this
      exact hbud.2.trans this
    have hmR : ∀ m : ℕ, m ≤ tI → m ∈ Finset.range (tI + 1) := fun m hm =>
      Finset.mem_range.2 (Nat.lt_succ_of_le hm)
    have hS3m : ∀ p r m : ℕ, p ≤ j → r ≤ j → m ≤ tI → (p, r, m) ∈ S3 := fun p r m hp hr hm =>
      Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hp),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr), hmR m hm⟩⟩
    have hOS2 := fun (m : ℕ) (hm : m ≤ tI) => hnOS m (hLN m hm) cc' hmass hincf hfourth hbox ncp
      (((Finset.le_sup (f := nOS) (hmR m hm)).trans (le_max_left _ _)).trans hncpS)
    have hSI2 := fun (p r m : ℕ) (hp : p ≤ j) (hr : r ≤ j) (hm : m ≤ tI) =>
      hnSI p r hp hr m hm (hLN m hm) cc' hmass hincf hfourth ncp (((Finset.le_sup
        (f := fun t : ℕ × ℕ × ℕ => nSI t.1 t.2.1 t.2.2) (hS3m p r m hp hr hm)).trans
        (le_max_right _ _)).trans hncpS)
    dsimp only at hOS2 hSI2
    choose! hνOS h₀OS hh₀OS hOSg using hOS2
    choose! hνSI h₀SI hh₀SI hSIg using hSI2
    have hν₀ : IsProbabilityMeasure ((e.withCell cc').withNcp ncp).shift :=
      Experiment.shift_isProb ((e.withCell cc').withNcp ncp) hχ0c
    have hR1 : (Finset.range (tI + 1)).Nonempty := Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)
    have hS3n : S3.Nonempty :=
      ⟨(0, 0, 0), hS3m 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    set hmin : ℝ := min ((Finset.range (tI + 1)).inf' hR1 h₀OS)
      (S3.inf' hS3n fun t => h₀SI t.1 t.2.1 t.2.2) with hhmin
    have hmin0 : 0 < hmin := by
      refine lt_min ((Finset.lt_inf'_iff hR1).2 fun m hm =>
        hh₀OS m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))) ((Finset.lt_inf'_iff hS3n).2
          fun t ht => ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 ht
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h2
      exact hh₀SI _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 h3))
    have hminOS : ∀ m, m ≤ tI → hmin ≤ h₀OS m := fun m hm =>
      (min_le_left _ _).trans (Finset.inf'_le _ (hmR m hm))
    have hminSI : ∀ p r m, p ≤ j → r ≤ j → m ≤ tI → hmin ≤ h₀SI p r m := fun p r m hp hr hm =>
      (min_le_right _ _).trans
        (Finset.inf'_le (fun t : ℕ × ℕ × ℕ => h₀SI t.1 t.2.1 t.2.2) (hS3m p r m hp hr hm))
    obtain ⟨ng, gr, hSG, hnot⟩ := hgrid hmin hmin0
    have hon : maskStage (splitStage Xb Cof Kof G₀) (splitBudget Xb Cof Kof Cin Cbox) M CT CN x
        ncp ng gr = toStageObs ((e.withCell cc').withNcp ncp) gr K G₀ :=
      ite_eq_left ⟨hncp1, hB⟩
    rw [hon] at hnot
    set εH := stageExcess (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess tI (CT * K)
      a H with hεH
    have hεH0 : 0 ≤ εH := hl_excess_nonneg _ _ _ _ _
    have hH0 : 0 ≤ H := hHfin.le.trans hH.1
    have hBinv : boxScale K ^ (-2 : ℝ) ≤ (boxScale K)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hBs1 (by norm_num)
    have hR0 : 0 ≤ K ^ 10 * εH + (boxScale K)⁻¹ := by positivity
    have hlt : K ^ 10 * εH + (boxScale K)⁻¹ < stageExcess
        (toStageObs ((e.withCell cc').withNcp ncp) gr K G₀).excess tI (CT * K)
        (a + stageWidth Cw ((j : ℝ) + 1) K H) (H / 2) := not_le.1 hnot
    obtain ⟨m, jt, -, hmtop, hjt, hwin, hρ⟩ := hl_fail ((e.withCell cc').withNcp ncp) hmass
      hτ0'.le hτ1.le hν₀ gr hSG K G₀ _ hH0 hR0 hN2 hlt
    have hρ2 := (hBinv.trans (le_add_of_nonneg_left (by positivity))).trans hρ.le
    obtain ⟨u₀, hu0, hu1, hXadm, hXamb, hbroad, hcZρ, hDZ⟩ := hOSg m hmtop ng gr
      (gridFits_mono hSG.1 (hminOS m hmtop)) jt hjt hwin hρ2
    have h𝒜m : MeasurableSet {p : (ℝ × ℝ) × ((e.withCell cc').withNcp ncp).GridΩ ng |
        p.2 ∈ (fun y => {ω | H / 2 <
          ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y}) p.1} :=
      measurableSet_lt measurable_const
        (((e.withCell cc').withNcp ncp).retainA_measurable gr (boxScale K) G₀ m jt)
    have hKB : K ≤ boxScale K := by
      have hl : 1 ≤ Real.log K := by
        rw [Real.le_log_iff_exp_le hK0]
        exact heK
      calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
        _ ≤ boxScale K := Real.exp_le_exp.2 (le_self_pow₀ hl (by norm_num))
    refine ⟨moveStep ((e.withCell cc').withNcp ncp) hν₀ gr
      (fun y => {ω | H / 2 < ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y})
      jt m (boxScale K) (√(K * H)) (((j : ℝ) + 1) * √(K * H))
      (moveCurve a (Real.log (boxScale K)) (1 / 16) (u₀ + ((j : ℝ) + 1) * √(K * H))
        (clockTime gr jt)) (stageG e.N (boxScale K ^ G₀ * 2 ^ m)), K,
      ((e.withCell cc').withNcp ncp).cAvg hν₀ gr
        (fun y => {ω | H / 2 <
          ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y})
        (fun y ω => ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y), εH,
      hjK, hjK.trans hKB, rfl, hXadm, hXamb,
      ⟨hbroad, hcZρ, hDZ, (add_le_add_right hBinv _).trans hρ.le, hεH0, hlogN⟩,
      fun p r hp hr => ?_⟩
    obtain ⟨hloss, hcrowd, -, hann⟩ := hSIg p r m hp hr hmtop ng gr
      (stageGrid_mono hSG (hminSI p r m hp hr hmtop)) jt hjt hwin
      (fun y => {ω | H / 2 <
        ((e.withCell cc').withNcp ncp).retainA gr (boxScale K) G₀ m ω jt y}) h𝒜m u₀ hu0 hu1
    exact ⟨hloss, hcrowd, hann⟩
  choose X Kq ρ εH hKj hBj hεf hadm hamb hsel htest using hstep
  exact hl_seq X Kq (fun j => (j : ℝ) + 1) ρ εH c₀ c CV CH Cβ Kap Ccr Cann Csq ta tσ tA tAf tϑ
    hc₀ hc hCH (fun a σ A => (hCsq a σ A).le) hKap hcov3 hcovr hadm hamb
    (tendsto_atTop_mono hBj tendsto_natCast_atTop_atTop)
    (tendsto_atTop_mono hKj tendsto_natCast_atTop_atTop)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hεf hsel htest

end Anderson2D.Variation
