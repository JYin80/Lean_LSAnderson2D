module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.Recursion
public import AndersonEdge.Removal.OffsetSelect
public import AndersonEdge.Removal.SpatialStepInputs
public import AndersonEdge.Removal.PadBound
public import Anderson2D.Profiles.Halving

/-!
# One step of the iteration

(56.1) [eq:C16], at a free width and with an earlier index and a higher level on the right.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### The crowded mass as a multiple of `𝓕` -/

/-- (56.6) [eq:C21] divided by `𝓕`, with `L = 1 + log N ≤ K²`, `ℓ = log K ≥ 1` and `Z = UD`: from
`ρ ≥ (Lℓ/D) r + 𝓑⁻¹`, `𝓕 ≥ cZρ` and `𝓕 ≥ 𝓑^{−4}`, a bound `C L (r + 𝓑^{−10})` is at most
`|C| (1/(cU) + 𝓑⁻¹) 𝓕`. -/
private theorem hv_crowd_ratio {U D L ℓ r ρ FF K B C c cr : ℝ} (hc : 0 < c) (hU : 0 < U)
    (hD : 0 < D) (hK : 1 ≤ K) (hKB : K ^ 4 ≤ B) (hℓ : 1 ≤ ℓ) (hL0 : 0 ≤ L) (hL : L ≤ K ^ 2)
    (hr : 0 ≤ r) (hρ : L * ℓ / D * r + B⁻¹ ≤ ρ) (hF : c * (U * D) * ρ ≤ FF)
    (hF4 : B ^ (-4 : ℝ) ≤ FF) (hcr : cr ≤ C * L * (r + B ^ (-10 : ℝ))) :
    cr ≤ |C| * (1 / (c * U) + B ^ (-1 : ℝ)) * FF := by
  have hB1 : 1 ≤ B := (one_le_pow₀ hK).trans hKB
  have hB0 : 0 < B := by linarith
  have hLB : L ≤ B := (hL.trans (pow_le_pow_right₀ hK (by norm_num))).trans hKB
  have hBi : 0 ≤ B⁻¹ := inv_nonneg.2 hB0.le
  have h1 : L * r ≤ D * ρ := by
    have e1 : D * (L * ℓ / D * r) = L * r * ℓ := by field_simp
    have h2 : L * r ≤ L * r * ℓ := le_mul_of_one_le_right (mul_nonneg hL0 hr) hℓ
    have h3 := mul_le_mul_of_nonneg_left
      (show L * ℓ / D * r ≤ ρ by linarith) hD.le
    linarith
  have h2 : L * r ≤ 1 / (c * U) * FF := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos hc hU)]
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_pos hc hU).le
    have e1 : D * ρ * (c * U) = c * (U * D) * ρ := by ring
    linarith
  have h3 : L * B ^ (-10 : ℝ) ≤ B ^ (-1 : ℝ) * FF := by
    have e1 : B * B ^ (-10 : ℝ) = B ^ (-9 : ℝ) := by
      rw [show (-9 : ℝ) = 1 + -10 by norm_num, Real.rpow_add hB0, Real.rpow_one]
    have e2 : B ^ (-5 : ℝ) = B ^ (-1 : ℝ) * B ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hB0]; norm_num
    calc L * B ^ (-10 : ℝ) ≤ B * B ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hLB (Real.rpow_nonneg hB0.le _)
      _ = B ^ (-9 : ℝ) := e1
      _ ≤ B ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      _ = B ^ (-1 : ℝ) * B ^ (-4 : ℝ) := e2
      _ ≤ B ^ (-1 : ℝ) * FF := mul_le_mul_of_nonneg_left hF4 (Real.rpow_nonneg hB0.le _)
  have hS : 0 ≤ L * (r + B ^ (-10 : ℝ)) :=
    mul_nonneg hL0 (add_nonneg hr (Real.rpow_nonneg hB0.le _))
  calc cr ≤ C * L * (r + B ^ (-10 : ℝ)) := hcr
    _ = C * (L * (r + B ^ (-10 : ℝ))) := by ring
    _ ≤ |C| * (L * (r + B ^ (-10 : ℝ))) := mul_le_mul_of_nonneg_right (le_abs_self C) hS
    _ ≤ |C| * ((1 / (c * U) + B ^ (-1 : ℝ)) * FF) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (1 / (c * U) + B ^ (-1 : ℝ)) * FF := by ring

/-- `ε_f D ≤ 𝓑⁻¹` for `ε_f = 𝓑^{−2}` and `D ≤ 𝓑`. -/
private theorem hv_floor {B D εf : ℝ} (hB : 0 < B) (hε : εf = B ^ (-2 : ℝ)) (hD : D ≤ B) :
    εf * D ≤ B ^ (-1 : ℝ) := by
  have e1 : B ^ (-1 : ℝ) = B ^ (-2 : ℝ) * B := by
    rw [show (-1 : ℝ) = -2 + 1 by norm_num, Real.rpow_add hB, Real.rpow_one]
  rw [hε, e1]
  exact mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hB.le _)

/-! ### The spatial contradiction (§56.4 [sub:decay-4]) -/

/-- §56.4 [sub:decay-4]: along a sequence of step data with `𝓑 → ∞` and `ε_f = 𝓑^{−2}`, the masses
of (56.4) [eq:C19], the loss bound, the crowded mass at most `|C| ν_j 𝓕` with `ν_j → 0`, the
annular bound at `ϑ = e^{−n}` for every `n ≥ 1`, each at every fixed test eventually, and
`D[𝒱] ≤ r_j 𝓕` with `r_j → 0`, contradict the spatial lower bound. -/
private theorem hv_compose (X : ℕ → FSData) (ν r2 : ℕ → ℝ) (c₀ CH Cβ : ℝ)
    (Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ) (hc₀ : 0 < c₀) (hCH : 0 < CH)
    (hCsq : ∀ a σ₀ A, 0 ≤ Csq a σ₀ A)
    (hKap : ∀ a A δ, 0 < Kap a A δ) (hadm : ∀ j, (X j).Admissible)
    (hB : Tendsto (fun j => (X j).Bp) atTop atTop) (hν : Tendsto ν atTop (𝓝 0))
    (hr2 : Tendsto r2 atTop (𝓝 0)) (hεf : ∀ j, (X j).εf = (X j).Bp ^ (-2 : ℝ))
    (hamb : ∀ᶠ j in atTop, (X j).Ambient)
    (hsel : ∀ᶠ j in atTop,
      ((X j).Bp ^ (-4 : ℝ) ≤ (X j).FF ∧ c₀ * (X j).FF ≤ (X j).brk fun q z =>
          fsBroadMass ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) c₀) ∧
      (X j).D * (X j).Zavg ≤ r2 j * (X j).FF)
    (hloss : ∀ᶠ j in atTop,
      (X j).brk (fun q z => lossPmax (X j).εf⁻¹ ((X j).S q.1) ((X j).wt q z)) ≤
        CH * (X j).FF + (X j).Bp ^ (-5 : ℝ))
    (hcr : ∀ a A δ : ℝ, 0 < a → a < 1 → 1 ≤ A → 0 < δ → ∀ᶠ j in atTop,
      (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h a A δ (Kap a A δ) (X j).D) ≤
        |Ccr a A δ| * ν j * (X j).FF)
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
  have hB1 : ∀ᶠ j in atTop, 1 ≤ (X j).Bp := hB.eventually_ge_atTop 1
  have hFpos : ∀ᶠ j in atTop, 0 < (X j).FF := by
    filter_upwards [hsel, hB1] with j hs hb
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hs.1.1
  have hcrT : ∀ a A δ : ℝ, Tendsto (fun j => |Ccr a A δ| * ν j) atTop (𝓝 0) := fun a A δ => by
    simpa using hν.const_mul |Ccr a A δ|
  -- the hypotheses of the spatial lower bound along the sequence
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
      have : (X j).Bp ^ (-5 : ℝ) ≤ (X j).Bp ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
      linarith [hs.1.1]
    · intro a σ₀ A Af ha ha1 hσ hA hAf
      refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
      · filter_upwards [hann a σ₀ A Af ha ha1 hσ hA hAf 1 le_rfl, hFpos] with j hj hF
        exact lt_of_lt_of_le hl (div_nonneg hj.1 hF.le)
      · -- choose `ϑ` with `C_{a,σ₀,A}/log(1/ϑ) < l/2`
        obtain ⟨n, hn⟩ := exists_nat_gt (1 + 2 * |Cann a σ₀ A| / l)
        have hq : 0 ≤ 2 * |Cann a σ₀ A| / l := by positivity
        have hn0 : (0 : ℝ) < n := by linarith
        have hn1 : 1 ≤ n := by
          have : 0 < n := by exact_mod_cast hn0
          exact this
        set ϑ : ℝ := Real.exp (-(n : ℝ)) with hϑ
        have hϑ0 : 0 < ϑ := Real.exp_pos _
        have hℓ : Real.log ϑ⁻¹ = n := by rw [hϑ, ← Real.exp_neg, neg_neg, Real.log_exp]
        have hfirst : Cann a σ₀ A / Real.log ϑ⁻¹ < l / 2 := by
          rw [hℓ, div_lt_iff₀ hn0]
          have h1 : Cann a σ₀ A ≤ |Cann a σ₀ A| := le_abs_self _
          have h2 : l / 2 * (2 * |Cann a σ₀ A| / l) = |Cann a σ₀ A| := by field_simp
          have h3 := mul_lt_mul_of_pos_left
            (show 2 * |Cann a σ₀ A| / l < (n : ℝ) by linarith) (half_pos hl)
          linarith
        -- the remaining terms tend to zero
        set rest : ℕ → ℝ := fun j => Cβ * (X j).beta + Csq a σ₀ A * Real.sqrt (r2 j) +
          |Ccr a A ϑ| * ν j + (2 * Af * Kap a A ϑ + 1) * (X j).Bp ^ (-1 : ℝ) with hrest
        have hrestT : Tendsto rest atTop (𝓝 0) := by
          have h1 := hβ.const_mul Cβ
          have h2 := (hr2.sqrt).const_mul (Csq a σ₀ A)
          have h4 := (hBinv 1 one_pos).const_mul (2 * Af * Kap a A ϑ + 1)
          have := ((h1.add h2).add (hcrT a A ϑ)).add h4
          simpa [hrest, Real.sqrt_zero] using this
        filter_upwards [hann a σ₀ A Af ha ha1 hσ hA hAf n hn1, hcr a A ϑ ha ha1 hA hϑ0,
          hsel, hamb, hB1, hFpos, hrestT.eventually (gt_mem_nhds (half_pos hl))]
          with j hj hcj hs hA' hb hF hr
        have hb0 : 0 < (X j).Bp := by linarith
        have hsq := fl_sqrt_ratio hF.le hA'.D_ge hs.2
        have hfloor : 2 * Af * (X j).εf * Kap a A ϑ * (X j).D * (X j).FF ≤
            2 * Af * Kap a A ϑ * (X j).Bp ^ (-1 : ℝ) * (X j).FF := by
          have hK0 := hKap a A ϑ
          have := mul_le_mul_of_nonneg_left (hv_floor hb0 (hεf j) hA'.D_le)
            (by positivity : (0 : ℝ) ≤ 2 * Af * Kap a A ϑ * (X j).FF)
          linarith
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
          linarith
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
  have h1 : c' * (X j).FF ≤ r2 j * (X j).FF := hl.trans hs.2
  have h2 := le_of_mul_le_mul_right h1 hF
  linarith

/-! ### Monotonicity of the annular and the crowded integrands in the test -/

section Mono

variable {N : ℕ} [NeZero N]

/-- A window row at `a` is a window row at every `a' ≤ a`. -/
private theorem hv_window_mono {S : Matrix (Site N) (Site N) ℂ} {β b a a' h : ℝ} {j : Site N}
    (ha : a' ≤ a) (hw : IsWindowRow S β b a h j) : IsWindowRow S β b a' h j :=
  ⟨⟨hw.1.1, le_trans (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)) hw.1.2⟩, hw.2⟩

/-- `𝒩_j(R; A, δ)` increases in `A` and decreases in `δ`, for `R ≥ 0`. -/
private theorem hv_localAp_mono (S : Matrix (Site N) (Site N) ℂ) {R A A' δ δ' : ℝ}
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
private theorem hv_R_pos (S : Matrix (Site N) (Site N) ℂ) (β b : ℝ) (j : Site N) :
    0 < rowRadius S β b j := by
  unfold rowRadius
  positivity

/-- `E_j ≥ 0` for `β ≥ 0`. -/
private theorem hv_E_nonneg (S : Matrix (Site N) (Site N) ℂ) {β : ℝ} (hβ : 0 ≤ β) (b : ℝ)
    (j : Site N) : 0 ≤ fsE S β b j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (si_P_nonneg S j k) (si_Q_bd hβ _ _).1

/-- The crowded integrand of §56.3 [sub:decay-3] is nonnegative, and at fixed `K_ap` it increases
as `a` decreases, `A` increases and `δ` decreases. -/
private theorem hv_crowd_mono (S : Matrix (Site N) (Site N) ℂ) {G : Site N → ℝ}
    (hG : ∀ i, 0 ≤ G i) {β : ℝ} (hβ : 0 ≤ β) (b h : ℝ) {a a' A A' δ δ' : ℝ} (Kp D : ℝ)
    (ha : a' ≤ a) (hA : A ≤ A') (hδ : δ' ≤ δ) :
    0 ≤ fsCrowd S G β b h a A δ Kp D ∧
      fsCrowd S G β b h a A δ Kp D ≤ fsCrowd S G β b h a' A' δ' Kp D := by
  have hterm : ∀ j, 0 ≤ G j * scatAlpha S j * fsE S β b j := fun j =>
    mul_nonneg (mul_nonneg (hG j) (si_alpha_nonneg S j)) (hv_E_nonneg S hβ b j)
  unfold fsCrowd
  refine ⟨Finset.sum_nonneg fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩
  · split_ifs
    · exact hterm j
    · exact le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨hv_window_mono ha h1.1, lt_of_lt_of_le h1.2
        (hv_localAp_mono S (hv_R_pos S β b j).le hA hδ j)⟩ h2
    · exact hterm j
    · exact le_rfl

/-- The annular integrand of §56.3 [sub:decay-3] is nonnegative, and it increases as `a` and `σ₀`
decrease and `A`, `A_f` increase, for `ε_f ≥ 0`. -/
private theorem hv_ann_mono (S : Matrix (Site N) (Site N) ℂ) {G : Site N → ℝ}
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
  · have hR := (hv_R_pos S β b j).le
    split_ifs with h1 h2
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (hGQ j)
      split_ifs with k1 k2
      · exact le_rfl
      · exact absurd ⟨(mul_le_mul_of_nonneg_right hσ hR).trans k1.1,
          k1.2.1.trans (mul_le_mul_of_nonneg_right hA hR),
          k1.2.2.trans (mul_le_mul_of_nonneg_right hAf hεf)⟩ k2
      · exact si_W_nonneg S j i
      · exact le_rfl
    · exact absurd (hv_window_mono ha h1) h2
    · refine mul_nonneg (hGQ j) (Finset.sum_nonneg fun i _ => ?_)
      split_ifs
      · exact si_W_nonneg S j i
      · exact le_rfl
    · exact le_rfl

end Mono

/-! ### The bracket of §56.2 [sub:decay-2] -/

/-- The bracket of a nonnegative integrand is nonnegative. -/
private theorem hv_brk_nonneg {X : FSData} (hZ : 0 ≤ X.Z) {Φ : (X.Ω × ℝ) × (ℝ × ℝ) → ℝ → ℝ}
    (h : ∀ q z, 0 ≤ Φ q z) : 0 ≤ X.brk Φ := by
  unfold FSData.brk FSData.avg
  exact mul_nonneg (by positivity)
    (integral_nonneg fun q => intervalIntegral.integral_nonneg hZ fun z _ => h q z)

/-- The bracket is monotone against a jointly measurable bounded integrand, from below by `0`. -/
private theorem hv_brk_mono {X : FSData} (hA : X.Admissible) (hZ : 0 ≤ X.Z)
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
private theorem hv_G_nonneg {X : FSData} (hA : X.Admissible) (y : ℝ × ℝ) (i : Site X.N) :
    0 ≤ X.G y i := by
  obtain ⟨C₀, L₀, -, -, hg⟩ := hA.density
  exact (si_G_bound hg (X.m + 1) y (siteEmb i)).1

/-- The crowded and the annular integrands of §56.3 [sub:decay-3] are jointly measurable and
bounded at an admissible step with `0 < β ≤ log 2/8`. -/
private theorem hv_good {X : FSData} (hA : X.Admissible) (hβ : 0 < X.beta)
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

/-! ### The listed tests and the contradiction of §56.4 [sub:decay-4] -/

/-- A sequence of tests `(a_p, σ_p, A_p)`, `(A_{f,r}, ϑ_r)` with `ϑ_r = e^{−(r+1)}` that covers
every test: `a_p, σ_p` below and `A_p` above any given values, and `ϑ_r` below, `A_{f,r}`
above and `log ϑ_r⁻¹` above any given values. -/
private theorem hv_tests : ∃ ta tσ tA tAf tϑ : ℕ → ℝ,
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
/-- §56.4 [sub:decay-4] along a sequence of step data: the bounds of (56.4) [eq:C19] and
(56.5) [eq:C20] at every step, and the loss, crowded and annular bounds at step `j` for the
first listed tests `p, r ≤ j`, contradict the spatial lower bound. -/
private theorem hv_seq (X : ℕ → FSData) (ν r2 : ℕ → ℝ) (c₀ CH Cβ : ℝ)
    (Kap Ccr Cann Csq : ℝ → ℝ → ℝ → ℝ) (ta tσ tA tAf tϑ : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hCH : 0 < CH) (hCsq : ∀ a σ₀ A, 0 ≤ Csq a σ₀ A) (hKap : ∀ a A δ, 0 < Kap a A δ)
    (hcov3 : ∀ a σ₀ A : ℝ, ∃ p : ℕ, 0 < a → 0 < σ₀ → ta p ≤ a ∧ tσ p ≤ σ₀ ∧ A ≤ tA p)
    (hcovr : ∀ δ Af : ℝ, ∀ n : ℕ, ∃ r : ℕ, 0 < δ →
      tϑ r ≤ δ ∧ Af ≤ tAf r ∧ (n : ℝ) ≤ Real.log (tϑ r)⁻¹)
    (hadm : ∀ j, (X j).Admissible) (hamb : ∀ j, (X j).Ambient)
    (hB : Tendsto (fun j => (X j).Bp) atTop atTop) (hν : Tendsto ν atTop (𝓝 0))
    (hr2 : Tendsto r2 atTop (𝓝 0)) (hεf : ∀ j, (X j).εf = (X j).Bp ^ (-2 : ℝ))
    (hsel : ∀ j,
      ((X j).Bp ^ (-4 : ℝ) ≤ (X j).FF ∧ c₀ * (X j).FF ≤ (X j).brk fun q z =>
          fsBroadMass ((X j).S q.1) ((X j).G q.2) (X j).beta ((X j).b₀ q.1.2 + z) c₀) ∧
      (X j).D * (X j).Zavg ≤ r2 j * (X j).FF)
    (htest : ∀ j p r : ℕ, p ≤ j → r ≤ j →
      (X j).brk (fun q z => lossPmax (X j).εf⁻¹ ((X j).S q.1) ((X j).wt q z)) ≤
        CH * (X j).FF + (X j).Bp ^ (-5 : ℝ) ∧
      (X j).brk (fun q z => fsCrowd ((X j).S q.1) ((X j).G q.2) (X j).beta
          ((X j).b₀ q.1.2 + z) (X j).h (ta p) (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r))
          (X j).D) ≤
        |Ccr (ta p) (tA p) (tϑ r)| * ν j * (X j).FF ∧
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
  have hB1 : ∀ᶠ j in atTop, Real.exp 16 ≤ (X j).Bp := hB.eventually_ge_atTop _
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
  refine hv_compose X ν r2 c₀ CH Cβ
    (fun a A δ => Kap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr δ 0 0)))
    (fun a A δ => Ccr (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr δ 0 0)))
    (fun a σ₀ A => |Cann (ta (p3 a σ₀ A)) (tσ (p3 a σ₀ A)) (tA (p3 a σ₀ A))| + 1)
    (fun a σ₀ A => Csq (ta (p3 a σ₀ A)) (tσ (p3 a σ₀ A)) (tA (p3 a σ₀ A)))
    hc₀ hCH (fun _ _ _ => hCsq _ _ _) (fun _ _ _ => hKap _ _ _) hadm hB hν hr2 hεf
    (Filter.Eventually.of_forall hamb) (Filter.Eventually.of_forall hsel)
    (Filter.Eventually.of_forall fun j => (htest j 0 0 (Nat.zero_le j) (Nat.zero_le j)).1)
    ?_ ?_
  · -- the crowded mass at every test, from the covering listed test
    intro a A δ ha ha1 hA hδ
    obtain ⟨hpa, -, hpA⟩ := hp3 a 1 A ha one_pos
    obtain ⟨hrδ, -, -⟩ := hrr δ 0 0 hδ
    filter_upwards [eventually_ge_atTop (max (p3 a 1 A) (rr δ 0 0)), hβev] with j hj hβj
    have hY := hadm j
    obtain ⟨hm, Bc, hBc⟩ := (hv_good hY hβj.1 hβj.2).1 (ta (p3 a 1 A)) (tA (p3 a 1 A))
      (tϑ (rr δ 0 0)) (Kap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr δ 0 0)))
    refine (hv_brk_mono hY (hamb j).Z_pos.le hm hBc fun q z =>
      hv_crowd_mono _ (hv_G_nonneg hY q.2) hβj.1.le _ _ _ _ hpa hpA hrδ).trans ?_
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
    have hcoef : Tendsto (fun j => |Ccr (ta p) (tA p) (tϑ r)| * ν j +
        2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ)) atTop (𝓝 0) := by
      have := (hν.const_mul |Ccr (ta p) (tA p) (tϑ r)|).add
        ((hBinv 1 one_pos).const_mul (2 * tAf r * Kap (ta p) (tA p) (tϑ r)))
      simpa using this
    filter_upwards [eventually_ge_atTop (max p r), hβev, hFpos, hB1,
      hcoef.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / n))]
      with j hj hβj hF hb hco
    have hY := hadm j
    have hb0 : 0 < (X j).Bp := (Real.exp_pos 16).trans_le hb
    have hεf0 : 0 ≤ (X j).εf := hY.εf_pos.le
    have hZ0 := (hamb j).Z_pos.le
    obtain ⟨hmA, BA, hBA⟩ := (hv_good hY hβj.1 hβj.2).2 (ta p) (tσ p) (tA p) (tAf r)
    have hmono := fun (q : ((X j).Ω × ℝ) × (ℝ × ℝ)) (z : ℝ) => hv_ann_mono ((X j).S q.1)
      (hv_G_nonneg hY q.2) hβj.1.le ((X j).b₀ q.1.2 + z) (X j).h hεf0 hpa hpσ hpA hrAf
    have h1 := hv_brk_mono hY hZ0 hmA hBA hmono
    have h0 := hv_brk_nonneg hZ0 fun q z => (hmono q z).1
    obtain ⟨-, hcj, h2⟩ := htest j p r (le_of_max_le_left hj) (le_of_max_le_right hj)
    have hcrR := hv_brk_nonneg hZ0 fun q z => (hv_crowd_mono ((X j).S q.1)
      (hv_G_nonneg hY q.2) hβj.1.le ((X j).b₀ q.1.2 + z) (X j).h
      (Kap (ta (p3 a 1 A)) (tA (p3 a 1 A)) (tϑ (rr ϑ 0 0))) (X j).D
      (le_refl a) (le_refl A) (le_refl ϑ)).1
    have hAf0 : 0 ≤ tAf r := hAf.le.trans hrAf
    have hK0 := hKap (ta p) (tA p) (tϑ r)
    have hD1 := (hamb j).D_ge
    have hfloor : 2 * tAf r * (X j).εf * Kap (ta p) (tA p) (tϑ r) * (X j).D * (X j).FF ≤
        2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ) * (X j).FF := by
      have := mul_le_mul_of_nonneg_left (hv_floor hb0 (hεf j) (hamb j).D_le)
        (by positivity : (0 : ℝ) ≤ 2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).FF)
      linarith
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
    have hA3 : |Ccr (ta p) (tA p) (tϑ r)| * ν j * (X j).FF +
        2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ) * (X j).FF ≤
        1 / n * (X j).FF := by
      have := mul_le_mul_of_nonneg_right hco.le hF.le
      calc _ = (|Ccr (ta p) (tA p) (tϑ r)| * ν j +
            2 * tAf r * Kap (ta p) (tA p) (tϑ r) * (X j).Bp ^ (-1 : ℝ)) * (X j).FF := by ring
        _ ≤ 1 / n * (X j).FF := this
    have hA4 : ((|Cann (ta p) (tσ p) (tA p)| + 1) / n + Cβ * (X j).beta) * (X j).FF =
        (|Cann (ta p) (tσ p) (tA p)| / n + Cβ * (X j).beta) * (X j).FF + 1 / n * (X j).FF := by
      ring
    refine ⟨h0, ?_⟩
    rw [hlogϑ, hA4]
    linarith

/-! ### (56.2) [eq:C17] at a failing index -/

/-- `r ≥ 0` for the excess `r` of §56.1 [sub:decay-1]: the empty maximum is `0`. -/
private theorem hv_excess_nonneg (Exc : ℕ → ℝ → ℝ → ℝ) (ntop : ℕ) (T : ℝ) (a : ℕ) (H : ℝ) :
    0 ≤ stageExcess Exc ntop T a H := by
  unfold stageExcess
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
/-- `⟨(A − H/2)₊⟩ ≤ ⟨A⟩_𝒜` with `𝒜 = {A > H/2}`, for `H ≥ 0`. -/
private theorem hv_excess_le (e : Removal) [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) {Bs : ℝ}
    (hBs : 0 < Bs) (G₀ : ℝ) {m : ℕ} (hm : (2 : ℝ) ^ m ≤ e.N) (jt : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    e.retainExcess hν gr Bs G₀ m jt (H / 2) ≤
      e.cAvg hν gr (fun y => {ω | H / 2 < e.retainA gr Bs G₀ m ω jt y})
        (fun y ω => e.retainA gr Bs G₀ m ω jt y) := by
  have := spatialInputs_grid_fin e hν gr
  have := si_box_fin e.N
  have : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have hAm := apertureTail_retainA_measurable e gr Bs G₀ m jt
  set F : (ℝ × ℝ) → e.GridΩ ng → ℝ := fun y ω =>
    ({ω | H / 2 < e.retainA gr Bs G₀ m ω jt y} : Set (e.GridΩ ng)).indicator
      (fun ω => e.retainA gr Bs G₀ m ω jt y) ω with hF
  have hFeq : ∀ y ω, F y ω = if H / 2 < e.retainA gr Bs G₀ m ω jt y then
      e.retainA gr Bs G₀ m ω jt y else 0 := fun y ω => by
    simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq]
  have hFm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => F p.1 p.2 := by
    simp only [hFeq]
    exact Measurable.ite (measurableSet_lt measurable_const hAm) hAm measurable_const
  have hi : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => F p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
    refine Integrable.of_bound (hFm.comp measurable_swap).aestronglyMeasurable
      (256 * (e.N : ℝ) ^ 2 * clockTime gr jt) ?_
    have h := (Measure.quasiMeasurePreserving_fst (μ := e.gridLaw hν gr)
      (ν := volume.restrict (torusBox e.N))).ae (spatialInputs_guard_ae e hν gr)
    filter_upwards [h] with p hp
    obtain ⟨h0, h1, -⟩ := apertureTail_retainA_bounds e hτ0 hτ1 gr hBs G₀ hm hp jt p.2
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
  unfold Removal.retainExcess Removal.cAvg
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

/-- (56.2) [eq:C17] at a failing grid: if `R ≥ 0` is below the excess after the index `a'` above
`H/2`, then there are an index `a' ≤ m ≤ n_top` and a node `j_t` with `a' + s_{j_t}/16 ≤ m` and
`R < ⟨A_m(s_{j_t})⟩_𝒜`, `𝒜 = {A_m(s_{j_t}) > H/2}`. -/
private theorem hv_fail (e : Removal) [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng) {h₀ T : ℝ}
    (hgr : StageGrid gr h₀ T) {Bs : ℝ} (hBs : 0 < Bs) (G₀ : ℝ) (a' : ℕ) {H R : ℝ} (hH : 0 ≤ H)
    (hR : 0 ≤ R) (hN : ∀ m : ℕ, m ≤ topIndex T → (2 : ℝ) ^ m ≤ e.N)
    (hfail : R < stageExcess (stageObs e gr Bs G₀) (topIndex T) T a' (H / 2)) :
    ∃ m jt : ℕ, a' ≤ m ∧ m ≤ topIndex T ∧ jt ≤ ng ∧ (a' : ℝ) + clockTime gr jt / 16 ≤ m ∧
      R < e.cAvg hν gr (fun y => {ω | H / 2 < e.retainA gr Bs G₀ m ω jt y})
        (fun y ω => e.retainA gr Bs G₀ m ω jt y) := by
  unfold stageExcess at hfail
  have hmem := Finset.max'_mem (insert 0 ((Finset.Icc a' (topIndex T)).image fun k =>
    stageObs e gr Bs G₀ k (min T (16 * ((k - a' : ℕ) : ℝ))) (H / 2)))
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
  · have hex : stageObs e gr Bs G₀ m (min T (16 * ((m - a' : ℕ) : ℝ))) (H / 2) =
        e.retainExcess hν gr Bs G₀ m jt (H / 2) := by
      simp only [stageObs, hν, dite_true]
      rw [← hjs, gridIdx_clockTime gr hjt]
    rw [hex] at hfail
    exact hfail.trans_le (hv_excess_le e hτ0 hτ1 hν gr hBs G₀ (hN m hmtop) jt hH)

/-! ### The step -/

/-- (56.1) [eq:C16], one step of the iteration at a free width `D`: the excess above `H/2` after the
advance `stageLen` from `a`, against the excess at an earlier index `a' ≤ a` and a higher level
`H' ≥ H`, with the factor `(1 + log N)(log K)/D`. -/
theorem halving_step {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (af Cs : ℝ) :
    ∃ G₀₀ : ℝ, 500 ≤ G₀₀ ∧ ∀ G₀ : ℝ, G₀₀ ≤ G₀ → ∀ Cbox : ℝ, 0 < Cbox →
    ∃ Cpad₀ : ℝ, 0 < Cpad₀ ∧ ∀ Cpad Cht : ℝ, Cpad₀ ≤ Cpad → 0 < Cht → ∀ Hfin : ℝ, 0 < Hfin →
    ∃ Cw U : ℝ, 0 < Cw ∧ 0 < U ∧ ∀ CT : ℝ, 1 ≤ CT → ∃ K₀ : ℝ, ∀ K ℬ : ℝ, K₀ ≤ K →
    ∀ (T τ : ℝ) (N : ℕ) [NeZero N] (sig Astar : ℝ), 0 < sig → 0 < Astar →
    Scales K ℬ af Cs T τ N → T ≤ CT * K → ℬ ^ G₀ * 2 ^ topIndex T ≤ N →
    ∀ a' a : ℕ, Cs * K ≤ a' → a' ≤ a → ∀ H H' D : ℝ, Hfin ≤ H → H ≤ H' → H' ≤ 2 * Cpad * K →
    Width K ℬ Cht H' D →
    ∀ κc q ε : ℝ, ∃ n₀ : ℕ, ∀ e : Removal, e.IsRegular →
      e.χ = χ → e.N = N → e.sig = sig → e.Astar = Astar → e.τ = τ → n₀ ≤ e.ncp →
      StageHyp e K ℬ af T κc q ε →
      (∃ l₀ : ℕ, 1 ≤ l₀ ∧ (l₀ : ℝ) ≤ Real.exp (af * K) ∧ ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N,
        ∫ w, max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤
          ℬ ^ (-15 : ℝ)) →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng), StageGrid gr h₀ T →
        stageExcess (stageObs e gr ℬ G₀) (topIndex T) T (a + stageLen ℬ Cw U K H D) (H / 2) ≤
          (1 + Real.log N) * Real.log K / D *
            stageExcess (stageObs e gr ℬ G₀) (topIndex T) T a' H' + ℬ⁻¹ := by
  obtain ⟨G₀₀, hG₀₀, c₀, c, CV, hc₀, hc, -, hOS⟩ := offset_select hχ af Cs
  obtain ⟨CH, Cβ, hCH, -, hSI⟩ := spatial_inputs hχ af Cs
  obtain ⟨ta, tσ, tA, tAf, tϑ, htp, htr, hcov3, hcovr⟩ := hv_tests
  refine ⟨G₀₀, hG₀₀, fun G₀ hG₀ Cbox hCbox => ⟨1, one_pos, ?_⟩⟩
  intro Cpad Cht hCpad hCht Hfin hHfin
  have hCpad0 : 0 < Cpad := one_pos.trans_le hCpad
  have hG₀5 : 500 ≤ G₀ := hG₀₀.trans hG₀
  obtain ⟨Cw, hCw, hOSw⟩ := hOS G₀ hG₀ Cbox hCbox
  obtain ⟨Kap, Ccr, Cann, Csq, hKap, hCsq, hSIt⟩ := hSI Cpad Cht hCpad0 hCht G₀ hG₀5
  refine ⟨Cw, ?_⟩
  by_contra hcon
  have hstep : ∀ j : ℕ, ∃ X : FSData, (j : ℝ) ≤ X.Bp ∧
      X.εf = X.Bp ^ (-2 : ℝ) ∧ X.Admissible ∧ X.Ambient ∧
      ((X.Bp ^ (-4 : ℝ) ≤ X.FF ∧ c₀ * X.FF ≤ X.brk fun q z =>
          fsBroadMass (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) c₀) ∧
        X.D * X.Zavg ≤ (CV / (c * ((j : ℝ) + 1)) + X.Bp ^ (-4 : ℝ)) * X.FF) ∧
      ∀ p r : ℕ, p ≤ j → r ≤ j →
        X.brk (fun q z => lossPmax X.εf⁻¹ (X.S q.1) (X.wt q z)) ≤
          CH * X.FF + X.Bp ^ (-5 : ℝ) ∧
        X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p) (tA p)
            (tϑ r) (Kap (ta p) (tA p) (tϑ r)) X.D) ≤
          |Ccr (ta p) (tA p) (tϑ r)| * (1 / (c * ((j : ℝ) + 1)) + X.Bp ^ (-1 : ℝ)) * X.FF ∧
        X.brk (fun q z => fsAnnulus (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p)
            (tσ p) (tA p) (tAf r) X.εf) ≤
          (Cann (ta p) (tσ p) (tA p) / Real.log (tϑ r)⁻¹ + Cβ * X.beta) * X.FF +
            Csq (ta p) (tσ p) (tA p) * Real.sqrt (X.FF * X.Zavg) +
            X.brk (fun q z => fsCrowd (X.S q.1) (X.G q.2) X.beta (X.b₀ q.1.2 + z) X.h (ta p)
              (tA p) (tϑ r) (Kap (ta p) (tA p) (tϑ r)) X.D) +
            2 * tAf r * X.εf * Kap (ta p) (tA p) (tϑ r) * X.D * X.FF + X.Bp ^ (-5 : ℝ) := by
    intro j
    by_contra hno
    have hU : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    refine hcon ⟨(j : ℝ) + 1, hCw, hU, fun CT _ => ?_⟩
    obtain ⟨K₀OS, hOSK⟩ := hOSw Cw le_rfl Cpad Cht ((j : ℝ) + 1) Hfin hCpad0 hCht hU hHfin
    choose K₀SI hK₀SI using fun p r : ℕ => hSIt (ta p) (tσ p) (tA p) (tAf r) (tϑ r) (tϑ r)
      (htp p).1 (htp p).2.1 (htp p).2.2.1 (htp p).2.2.2 (htr r).1 (htr r).2.1 (htr r).2.1
      (htr r).2.2 Cw ((j : ℝ) + 1) Hfin hCw hU hHfin
    obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = ∑ p ∈ Finset.range (j + 1),
      ∑ r ∈ Finset.range (j + 1), |K₀SI p r| := ⟨_, rfl⟩
    refine ⟨max (max (j : ℝ) (Real.exp 1)) (max K₀OS Kt), ?_⟩
    intro K ℬ hK T τ N _ sig Astar hsig hAstar hsc _ hNtop a' a ha' haa H H' D hH1 hHH hH2 hWd
      κc q ε
    simp only [max_le_iff] at hK
    obtain ⟨⟨hjK, heK⟩, hOSK0, hKtK⟩ := hK
    have hK1 : 1 ≤ K := (Real.one_le_exp zero_le_one).trans heK
    have hK0 : 0 < K := one_pos.trans_le hK1
    have hℓ1 : 1 ≤ Real.log K := (Real.le_log_iff_exp_le hK0).2 heK
    have hBs1 : 1 ≤ ℬ := (one_le_pow₀ hK1).trans hsc.box_ge
    have hBs0 : 0 < ℬ := one_pos.trans_le hBs1
    have hKB : K ≤ ℬ := (le_self_pow₀ hK1 (by norm_num)).trans hsc.box_ge
    have hT0 : 0 < T := hK0.trans_le hsc.time_ge
    have hτ1 : τ < 1 := hsc.tau_le.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
    have hD0 : 0 < D := by
      have hh : 1 ≤ Real.log ℬ := hℓ1.trans (Real.log_le_log hK0 hKB)
      exact one_pos.trans_le ((one_le_mul_of_one_le_of_one_le (one_le_pow₀ hh) hℓ1).trans hWd.large)
    have hWdH : Width K ℬ Cht H D :=
      { large := hWd.large
        le := hWd.le
        level := hHH.trans hWd.level }
    have haK : Cs * K ≤ a := ha'.trans (by exact_mod_cast haa)
    have hL0 : 0 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
    have hBG : 1 ≤ ℬ ^ G₀ := Real.one_le_rpow hBs1 (by linarith)
    obtain ⟨tI, htI⟩ : ∃ tI : ℕ, tI = topIndex T := ⟨_, rfl⟩
    rw [← htI] at hNtop ⊢
    have hLN : ∀ m : ℕ, m ≤ tI → ℬ ^ G₀ * 2 ^ m ≤ N := fun m hm =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hm) (by linarith)).trans hNtop
    have hN2 : ∀ m : ℕ, m ≤ tI → (2 : ℝ) ^ m ≤ N := fun m hm =>
      (le_mul_of_one_le_left (by positivity) hBG).trans (hLN m hm)
    have hKSI : ∀ p r : ℕ, p ≤ j → r ≤ j → K₀SI p r ≤ K := by
      intro p r hp hr
      refine (le_abs_self _).trans (le_trans ?_ hKtK)
      rw [hKt]
      have hpm : p ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hp)
      have hrm : r ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hr)
      exact (Finset.single_le_sum (f := fun r => |K₀SI p r|) (fun _ _ => abs_nonneg _) hrm).trans
        (Finset.single_le_sum (f := fun p => ∑ r ∈ Finset.range (j + 1), |K₀SI p r|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hpm)
    -- the thresholds, before the experiment
    have hOS1 := fun (m : ℕ) (hm : m ≤ tI) => hOSK K ℬ hOSK0 T τ N sig Astar hsig hAstar hsc a haK
      H D hH1 (hHH.trans hH2) hWdH m (hLN m hm) κc q ε
    choose! nOS hnOS using hOS1
    have hSI1 := fun (p r m : ℕ) (hp : p ≤ j) (hr : r ≤ j) (hm : m ≤ tI) =>
      hK₀SI p r K ℬ (hKSI p r hp hr) T τ N sig Astar hsig hAstar hsc a' a ha' haa H H' D hH1 hHH
        hH2 hWd m (hm.trans_eq htI) (hLN m hm) κc q ε
    choose! nSI hnSI using hSI1
    obtain ⟨S3, hS3⟩ : ∃ S3 : Finset (ℕ × ℕ × ℕ), S3 =
      Finset.range (j + 1) ×ˢ (Finset.range (j + 1) ×ˢ Finset.range (tI + 1)) := ⟨_, rfl⟩
    have hmR : ∀ m : ℕ, m ≤ tI → m ∈ Finset.range (tI + 1) := fun m hm =>
      Finset.mem_range.2 (Nat.lt_succ_of_le hm)
    have hS3m : ∀ p r m : ℕ, p ≤ j → r ≤ j → m ≤ tI → (p, r, m) ∈ S3 := fun p r m hp hr hm => by
      rw [hS3]
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hp),
        Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr), hmR m hm⟩⟩
    refine ⟨max ((Finset.range (tI + 1)).sup nOS) (S3.sup fun t => nSI t.1 t.2.1 t.2.2), ?_⟩
    intro e hreg hχe hNe hsige hAe hτe hncp hst hbox
    have hχ0 : IsShiftCutoff e.χ := hχe ▸ hχ
    have hν₀ : IsProbabilityMeasure e.shift := e.shift_isProb hχ0
    have hbox' : ∃ l₀ : ℕ, 1 ≤ l₀ ∧ (l₀ : ℝ) ≤ Real.exp (af * K) ∧
        ((e.N : ℝ) ^ 2)⁻¹ * ∑ z : Site e.N,
          ∫ w, max (boxAvg e.N l₀ (siteEnergy (e.initial w)) z - Cbox * K) 0 ∂e.law ≤
            ℬ ^ (-10 : ℝ) := by
      obtain ⟨l₀, h1, h2, h3⟩ := hbox
      exact ⟨l₀, h1, h2, h3.trans (Real.rpow_le_rpow_of_exponent_le hBs1 (by norm_num))⟩
    have hOS2 := fun (m : ℕ) (hm : m ≤ tI) => hnOS m hm e hreg hχe hNe hsige hAe hτe
      (((Finset.le_sup (f := nOS) (hmR m hm)).trans (le_max_left _ _)).trans hncp) hst hbox'
    have hSI2 := fun (p r m : ℕ) (hp : p ≤ j) (hr : r ≤ j) (hm : m ≤ tI) =>
      hnSI p r m hp hr hm e hreg hχe hNe hsige hAe hτe (((Finset.le_sup
        (f := fun t : ℕ × ℕ × ℕ => nSI t.1 t.2.1 t.2.2) (hS3m p r m hp hr hm)).trans
        (le_max_right _ _)).trans hncp) hst
    dsimp only at hOS2 hSI2
    choose! hνOS h₀OS hh₀OS hOSg using hOS2
    choose! hνSI h₀SI hh₀SI hSIg using hSI2
    -- one mesh for every index and every listed test
    have hR1 : (Finset.range (tI + 1)).Nonempty := Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _)
    have hS3n : S3.Nonempty :=
      ⟨(0, 0, 0), hS3m 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    obtain ⟨hmin, hhmin⟩ : ∃ hmin : ℝ, hmin = min ((Finset.range (tI + 1)).inf' hR1 h₀OS)
      (S3.inf' hS3n fun t => h₀SI t.1 t.2.1 t.2.2) := ⟨_, rfl⟩
    have hmin0 : 0 < hmin := by
      rw [hhmin]
      refine lt_min ((Finset.lt_inf'_iff hR1).2 fun m hm =>
        hh₀OS m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))) ((Finset.lt_inf'_iff hS3n).2
          fun t ht => ?_)
      rw [hS3] at ht
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 ht
      obtain ⟨h2, h3⟩ := Finset.mem_product.1 h2
      exact hh₀SI _ _ _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 h3))
    have hminOS : ∀ m, m ≤ tI → hmin ≤ h₀OS m := fun m hm => by
      rw [hhmin]
      exact (min_le_left _ _).trans (Finset.inf'_le _ (hmR m hm))
    have hminSI : ∀ p r m, p ≤ j → r ≤ j → m ≤ tI → hmin ≤ h₀SI p r m := fun p r m hp hr hm => by
      rw [hhmin]
      exact (min_le_right _ _).trans
        (Finset.inf'_le (fun t : ℕ × ℕ × ℕ => h₀SI t.1 t.2.1 t.2.2) (hS3m p r m hp hr hm))
    refine ⟨hmin, hmin0, fun ng gr hSG => ?_⟩
    by_contra hnot
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℝ, r0 = stageExcess (stageObs e gr ℬ G₀) tI T a' H' := ⟨_, rfl⟩
    have hr00 : 0 ≤ r0 := hr0 ▸ hv_excess_nonneg _ _ _ _ _
    rw [← hr0] at hnot
    have hH0 : 0 ≤ H := hHfin.le.trans hH1
    have hgain : 0 ≤ (1 + Real.log N) * Real.log K / D * r0 :=
      mul_nonneg (div_nonneg (mul_nonneg hL0 (by linarith)) hD0.le) hr00
    have hBi : 0 < ℬ⁻¹ := inv_pos.2 hBs0
    have hBinv : ℬ ^ (-2 : ℝ) ≤ ℬ⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hBs1 (by norm_num)
    have hlt := not_le.1 hnot
    rw [htI] at hlt
    obtain ⟨m, jt, -, hmtop, hjt, hwin, hρ⟩ := hv_fail e (hτe ▸ hsc.tau_pos.le) (hτe ▸ hτ1.le) hν₀
      gr hSG hBs0 G₀ _ hH0 (add_nonneg hgain hBi.le)
      (fun m hm => by rw [hNe]; exact hN2 m (hm.trans_eq htI.symm)) hlt
    rw [← htI] at hmtop
    have hρ2 := (hBinv.trans (le_add_of_nonneg_left hgain)).trans hρ.le
    obtain ⟨u₀, hu0, hu1, hXadm, hXamb, hbroad, hcZρ, hDZ⟩ := hOSg m hmtop ng gr
      (gridFits_mono hSG.1 (hminOS m hmtop)) jt hjt hwin hρ2
    have h𝒜m : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng |
        p.2 ∈ (fun y => {ω | H / 2 < e.retainA gr ℬ G₀ m ω jt y}) p.1} :=
      measurableSet_lt measurable_const (apertureTail_retainA_measurable e gr ℬ G₀ m jt)
    refine hno ⟨moveStep e hν₀ gr (fun y => {ω | H / 2 < e.retainA gr ℬ G₀ m ω jt y}) jt m ℬ D
      (((j : ℝ) + 1) * D) (moveCurve a (Real.log ℬ) (1 / 16) (u₀ + ((j : ℝ) + 1) * D)
        (clockTime gr jt)) (stageG e.N (ℬ ^ G₀ * 2 ^ m)),
      hjK.trans hKB, rfl, hXadm, hXamb, ⟨hbroad, hDZ⟩, fun p r hp hr => ?_⟩
    obtain ⟨hloss, hcrowd, -, hann⟩ := hSIg p r m hp hr hmtop ng gr
      (stageGrid_mono hSG (hminSI p r m hp hr hmtop)) jt hjt hwin
      (fun y => {ω | H / 2 < e.retainA gr ℬ G₀ m ω jt y}) h𝒜m u₀ hu0 hu1
    have hlogN : Real.log e.N = Real.log N := by rw [hNe]
    rw [← htI, ← hr0, hlogN] at hcrowd
    exact ⟨hloss, hv_crowd_ratio (B := ℬ) hc hU hD0 hK1 hsc.box_ge hℓ1 hL0 hsc.side hr00 hρ.le hcZρ
      hbroad.1 hcrowd, hann⟩
  choose X hBj hεf hadm hamb hsel htest using hstep
  have hBT : Tendsto (fun j => (X j).Bp) atTop atTop :=
    tendsto_atTop_mono hBj tendsto_natCast_atTop_atTop
  have hUT : Tendsto (fun j : ℕ => c * ((j : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have hBinv : ∀ s : ℝ, 0 < s → Tendsto (fun j => (X j).Bp ^ (-s)) atTop (𝓝 0) :=
    fun s hs => (tendsto_rpow_neg_atTop hs).comp hBT
  have hlim : ∀ C s : ℝ, 0 < s → Tendsto (fun j : ℕ => C / (c * ((j : ℝ) + 1)) + (X j).Bp ^ (-s))
      atTop (𝓝 0) := fun C s hs => by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop hUT).add (hBinv s hs)
  exact hv_seq X _ _ c₀ CH Cβ Kap Ccr Cann Csq ta tσ tA tAf tϑ hc₀ hCH
    (fun a σ A => (hCsq a σ A).le) hKap hcov3 hcovr hadm hamb hBT (hlim 1 1 one_pos)
    (hlim CV 4 (by norm_num)) hεf hsel htest

end AndersonEdge
