module

public import Anderson2D.Profiles.GridBridge
public import Anderson2D.Profiles.LinkWeights
public import Anderson2D.Profiles.Sphere
public import Anderson2D.Profiles.SphereEnds
public import Anderson2D.Profiles.SphereDrift
public import Anderson2D.Profiles.InitialSelected
public import Anderson2D.Profiles.LocalAperture
public import Anderson2D.Variation.LogWeights
public import Anderson2D.Variation.Incident
public import Anderson2D.Sampling.Fourth
public import Anderson2D.Clock.Martingale
public import Anderson2D.Profiles.JumpVariance

/-!
# The cut and the layer cake of §43.2.2–§43.2.3

The cut weight and the two-draw error of §43.2.2, (43.13), (43.15), and the layer-cake step of
§43.2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- The cut weight `v_{ik} = w_{ik} 1{r_{ik} ≤ L₀/2}` of §43.2.2. -/
def cutWeight {N : ℕ} (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : ℝ :=
  if ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2 then symWeight ψ b G s y i k else 0

/-- The two-draw moment `T_v = Σ_j α_j Σ_{ik} P_{ji} P_{jk} v_{ik}` of §43.2.2. -/
def twoDraw {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) : ℝ :=
  ∑ j, scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k

/-- The error `E_v` of §43.2.2 for the cut weight at the centre `y`. -/
def cutErr {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (ψ b : ℝ → ℝ)
    (G : ℝ × ℝ → Site N → ℝ)
    (L₀ s : ℝ) (y : ℝ × ℝ) : ℝ :=
  (∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
      |cutWeight ψ b G L₀ s y i k - G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖|) +
    2 * ∑ j, ∑ i, scatW S j i *
      |cutWeight ψ b G L₀ s y i j - G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖|

/-! ### Bounds on the length profile `u_s` -/

section Profile

variable {β : ℝ} {ψ : ℝ → ℝ}

/-- `u ≥ 0`. -/
private theorem ec_u_nonneg (hψ : IsLogLip β ψ) (c r : ℝ) : 0 ≤ profU ψ c r := by
  unfold profU
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (hψ.pos _).le
  · exact le_rfl

/-- `u(r) ≤ r²`, since `ψ ≤ 1`. -/
private theorem ec_u_le_sq (hψ : IsLogLip β ψ) (c r : ℝ) : profU ψ c r ≤ r ^ 2 := by
  unfold profU
  split_ifs
  · exact mul_le_of_le_one_right (sq_nonneg r) (hψ.le_one _)
  · exact sq_nonneg r

/-- `u(0) = 0`. -/
private theorem ec_u_zero (ψ : ℝ → ℝ) (c : ℝ) : profU ψ c 0 = 0 := by simp [profU]

/-- `ψ(v) ≤ ξ` for `v ≥ log₂ L₀ − b(s)`, `s ∈ [0, t₀]`. -/
private theorem ec_tail (hψ : IsLogLip β ψ) {b : ℝ → ℝ} {L₀ t₀ s : ℝ}
    (hs : s ∈ Set.Icc 0 t₀) {v : ℝ} (hv : Real.logb 2 L₀ - b s ≤ v) :
    ψ v ≤ profTail ψ b L₀ t₀ := by
  unfold profTail
  refine le_csSup ⟨1, ?_⟩ ⟨v, ⟨s, hs, hv⟩, rfl⟩
  rintro _ ⟨w, -, rfl⟩
  exact hψ.le_one w

/-- `ξ > 0`. -/
private theorem ec_xi_pos (hψ : IsLogLip β ψ) {b : ℝ → ℝ} {L₀ t₀ s : ℝ}
    (hs : s ∈ Set.Icc 0 t₀) : 0 < profTail ψ b L₀ t₀ :=
  lt_of_lt_of_le (hψ.pos _) (ec_tail hψ hs le_rfl)

/-- `ψ(u) ≤ ψ(v) e^{β|u − v|}`. -/
private theorem ec_loglip (hψ : IsLogLip β ψ) (u v : ℝ) :
    ψ u ≤ ψ v * Real.exp (β * |u - v|) := by
  have h := (abs_le.mp (hψ.lip u v)).2
  calc ψ u = Real.exp (Real.log (ψ u)) := (Real.exp_log (hψ.pos u)).symm
    _ ≤ Real.exp (Real.log (ψ v) + β * |u - v|) := Real.exp_le_exp.mpr (by linarith)
    _ = ψ v * Real.exp (β * |u - v|) := by rw [Real.exp_add, Real.exp_log (hψ.pos v)]

/-- `u(r) ≤ ξ r²` for `r ≥ L₀`. -/
private theorem ec_u_large (hψ : IsLogLip β ψ) {b : ℝ → ℝ} {L₀ t₀ s : ℝ}
    (hs : s ∈ Set.Icc 0 t₀) (hL : 0 < L₀) {r : ℝ} (hr : L₀ ≤ r) :
    profU ψ (b s) r ≤ profTail ψ b L₀ t₀ * r ^ 2 := by
  have hr0 : 0 < r := hL.trans_le hr
  have hlog : Real.logb 2 L₀ ≤ Real.logb 2 r := Real.logb_le_logb_of_le one_lt_two hL hr
  have h := ec_tail hψ (b := b) (L₀ := L₀) hs (v := Real.logb 2 r - b s) (by linarith)
  simp only [profU, hr0, ↓reduceIte]
  calc r ^ 2 * ψ (Real.logb 2 r - b s) ≤ r ^ 2 * profTail ψ b L₀ t₀ :=
        mul_le_mul_of_nonneg_left h (sq_nonneg r)
    _ = profTail ψ b L₀ t₀ * r ^ 2 := mul_comm _ _

/-- For `0 < r ≤ L₀`: `u(r) ≤ ξ r² e` with `e = e^{β log₂(L₀/r)} ≥ 1` and `r e² ≤ L₀`. -/
private theorem ec_u_mid (hψ : IsLogLip β ψ) (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    {b : ℝ → ℝ} {L₀ t₀ s : ℝ} (hs : s ∈ Set.Icc 0 t₀) {r : ℝ} (hr : 0 < r) (hrL : r ≤ L₀) :
    ∃ e : ℝ, 1 ≤ e ∧ r * e ^ 2 ≤ L₀ ∧ profU ψ (b s) r ≤ profTail ψ b L₀ t₀ * r ^ 2 * e := by
  have hL : 0 < L₀ := hr.trans_le hrL
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t := Real.logb 2 L₀ - Real.logb 2 r with ht
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Real.logb_le_logb_of_le one_lt_two hr hrL)
  have hlt : Real.log 2 * t = Real.log L₀ - Real.log r := by
    rw [ht, Real.logb, Real.logb]
    field_simp
  refine ⟨Real.exp (β * t), Real.one_le_exp (mul_nonneg hβ.le ht0), ?_, ?_⟩
  · have h2 : 2 * β * t ≤ Real.log 2 * t := mul_le_mul_of_nonneg_right (by linarith) ht0
    have h1 : Real.exp (β * t) ^ 2 ≤ L₀ / r := by
      rw [sq, ← Real.exp_add, show L₀ / r = Real.exp (Real.log L₀ - Real.log r) by
        rw [Real.exp_sub, Real.exp_log hL, Real.exp_log hr]]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [le_div_iff₀ hr] at h1
    linarith
  · have h := ec_loglip hψ (Real.logb 2 r - b s) (Real.logb 2 L₀ - b s)
    have habs : |Real.logb 2 r - b s - (Real.logb 2 L₀ - b s)| = t := by
      rw [show Real.logb 2 r - b s - (Real.logb 2 L₀ - b s) = -t by rw [ht]; ring, abs_neg,
        abs_of_nonneg ht0]
    rw [habs] at h
    have hξ := ec_tail hψ (b := b) (L₀ := L₀) hs (v := Real.logb 2 L₀ - b s) le_rfl
    simp only [profU, hr, ↓reduceIte]
    calc r ^ 2 * ψ (Real.logb 2 r - b s)
        ≤ r ^ 2 * (ψ (Real.logb 2 L₀ - b s) * Real.exp (β * t)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg r)
      _ ≤ r ^ 2 * (profTail ψ b L₀ t₀ * Real.exp (β * t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hξ (Real.exp_pos _).le) (sq_nonneg r)
      _ = profTail ψ b L₀ t₀ * r ^ 2 * Real.exp (β * t) := by ring

/-- `u(r) ≤ ξ L₀²` for `0 ≤ r ≤ L₀`. -/
private theorem ec_u_le_L (hψ : IsLogLip β ψ) (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    {b : ℝ → ℝ} {L₀ t₀ s : ℝ} (hs : s ∈ Set.Icc 0 t₀) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L₀) :
    profU ψ (b s) r ≤ profTail ψ b L₀ t₀ * L₀ ^ 2 := by
  have hξ := ec_xi_pos hψ (b := b) (L₀ := L₀) hs
  rcases hr.eq_or_lt with h | h
  · rw [← h, ec_u_zero]
    exact mul_nonneg hξ.le (sq_nonneg _)
  · obtain ⟨e, he1, he2, hu⟩ := ec_u_mid hψ hβ hβ2 (b := b) hs h hrL
    have hee : e ≤ e ^ 2 := by nlinarith
    have h1 : r * e ≤ L₀ := le_trans (mul_le_mul_of_nonneg_left hee h.le) he2
    have h2 : r ^ 2 * e ≤ L₀ ^ 2 := by
      have := mul_le_mul hrL h1 (by positivity) (h.le.trans hrL)
      nlinarith
    calc profU ψ (b s) r ≤ profTail ψ b L₀ t₀ * r ^ 2 * e := hu
      _ = profTail ψ b L₀ t₀ * (r ^ 2 * e) := by ring
      _ ≤ profTail ψ b L₀ t₀ * L₀ ^ 2 := mul_le_mul_of_nonneg_left h2 hξ.le

/-- `u(r) ≤ 2ξ r²` for `r ≥ L₀/4`. -/
private theorem ec_u_quarter (hψ : IsLogLip β ψ) (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    {b : ℝ → ℝ} {L₀ t₀ s : ℝ} (hs : s ∈ Set.Icc 0 t₀) (hL : 0 < L₀) {r : ℝ}
    (h4 : L₀ ≤ 4 * r) : profU ψ (b s) r ≤ 2 * profTail ψ b L₀ t₀ * r ^ 2 := by
  have hξ := ec_xi_pos hψ (b := b) (L₀ := L₀) hs
  have hr : 0 < r := by linarith
  have hξr : 0 ≤ profTail ψ b L₀ t₀ * r ^ 2 := mul_nonneg hξ.le (sq_nonneg r)
  rcases le_total L₀ r with h | h
  · have := ec_u_large hψ (b := b) hs hL h
    linarith
  · obtain ⟨e, he1, he2, hu⟩ := ec_u_mid hψ hβ hβ2 (b := b) hs hr h
    have he4 : e ^ 2 ≤ 4 := le_of_mul_le_mul_left (by linarith : r * e ^ 2 ≤ r * 4) hr
    have he : e ≤ 2 := by nlinarith
    calc profU ψ (b s) r ≤ profTail ψ b L₀ t₀ * r ^ 2 * e := hu
      _ ≤ profTail ψ b L₀ t₀ * r ^ 2 * 2 := mul_le_mul_of_nonneg_left he hξr
      _ = 2 * profTail ψ b L₀ t₀ * r ^ 2 := by ring

/-- `u(r) min(1, r/L₀) ≤ ξ r²` for `r ≥ 0`. -/
private theorem ec_u_min (hψ : IsLogLip β ψ) (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    {b : ℝ → ℝ} {L₀ t₀ s : ℝ} (hs : s ∈ Set.Icc 0 t₀) (hL : 0 < L₀) {r : ℝ} (hr : 0 ≤ r) :
    profU ψ (b s) r * min 1 (r / L₀) ≤ profTail ψ b L₀ t₀ * r ^ 2 := by
  have hξ := ec_xi_pos hψ (b := b) (L₀ := L₀) hs
  rcases hr.eq_or_lt with h0 | hpos
  · rw [← h0, ec_u_zero, zero_mul]
    exact mul_nonneg hξ.le (sq_nonneg _)
  rcases le_total L₀ r with h | h
  · calc profU ψ (b s) r * min 1 (r / L₀) ≤ profU ψ (b s) r * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (ec_u_nonneg hψ _ _)
      _ = profU ψ (b s) r := mul_one _
      _ ≤ profTail ψ b L₀ t₀ * r ^ 2 := ec_u_large hψ (b := b) hs hL h
  · obtain ⟨e, he1, he2, hu⟩ := ec_u_mid hψ hβ hβ2 (b := b) hs hpos h
    have hre : e * r ≤ L₀ := by nlinarith
    have hm0 : 0 ≤ min 1 (r / L₀) := le_min zero_le_one (div_nonneg hr hL.le)
    have hξr : 0 ≤ profTail ψ b L₀ t₀ * r ^ 2 := mul_nonneg hξ.le (sq_nonneg r)
    calc profU ψ (b s) r * min 1 (r / L₀)
        ≤ profTail ψ b L₀ t₀ * r ^ 2 * e * (r / L₀) :=
          mul_le_mul hu (min_le_right _ _) hm0 (mul_nonneg hξr (by linarith))
      _ = profTail ψ b L₀ t₀ * r ^ 2 * (e * r / L₀) := by ring
      _ ≤ profTail ψ b L₀ t₀ * r ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hL).mpr hre) hξr
      _ = profTail ψ b L₀ t₀ * r ^ 2 := mul_one _

/-- `u(x) ≤ 8 u(max(a, d))` for `0 ≤ x ≤ a + d`, from the doubling `u(2r) ≤ 2^{2+δ} u(r)`. -/
private theorem ec_u_eight (hψ : IsLogLip β ψ) (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2)
    (c : ℝ) {a d x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxad : x ≤ a + d) :
    profU ψ c x ≤ 8 * profU ψ c (max a d) := by
  obtain ⟨hmono, hdbl⟩ := profU_doubling hβ hβ2 hψ c
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm : 0 ≤ max a d := le_trans ha (le_max_left a d)
  have hx2 : x ≤ 2 * max a d := by linarith [le_max_left a d, le_max_right a d]
  have h1 : profU ψ c x ≤ profU ψ c (2 * max a d) :=
    hmono (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by positivity)) hx2
  rcases hm.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, ec_u_zero] at h1
    rw [← h0, ec_u_zero]
    linarith
  · have h2 := hdbl (max a d) hpos
    have hδ : β / Real.log 2 ≤ 1 := by rw [div_le_one hl2]; linarith
    have h8 : (2 : ℝ) ^ (2 + β / Real.log 2) ≤ 8 := by
      calc (2 : ℝ) ^ (2 + β / Real.log 2) ≤ (2 : ℝ) ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = 8 := by rw [Real.rpow_natCast]; norm_num
    have := mul_le_mul_of_nonneg_right h8 (ec_u_nonneg hψ c (max a d))
    linarith

/-- `u(max(a, d)) ≤ u(a) + u(d)`. -/
private theorem ec_u_max_le (hψ : IsLogLip β ψ) (c a d : ℝ) :
    profU ψ c (max a d) ≤ profU ψ c a + profU ψ c d := by
  rcases max_cases a d with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [ec_u_nonneg hψ c d]
  · linarith [ec_u_nonneg hψ c a]

end Profile

/-! ### The cut weight against a spread kernel -/

section Kernel

variable {N : ℕ} {CG L₀ : ℝ} {G : ℝ × ℝ → Site N → ℝ}

/-- `y ↦ g_i` is integrable on `[0, N)²`. -/
private theorem ec_G_int (hG : IsSpreadKernel N CG L₀ G) (i : Site N) :
    Integrable (fun y => G y i) (volume.restrict (torusBox N)) :=
  Integrable.of_integral_ne_zero (by rw [hG.mass i]; exact one_ne_zero)

/-- The cut weight written out. -/
private theorem ec_cw_eq (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : cutWeight ψ b G L₀ s y i k =
      if ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2 then
        profU ψ (b s) ‖siteVec N i - siteVec N k‖ * (G y i + G y k) / 2 else 0 := rfl

/-- `v ≥ 0`. -/
private theorem ec_cw_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ cutWeight ψ b G L₀ s y i k := by
  rw [ec_cw_eq]
  split_ifs
  · exact div_nonneg (mul_nonneg (ec_u_nonneg hψ _ _) (add_nonneg (hG y i) (hG y k)))
      zero_le_two
  · exact le_rfl

/-- `v_{ki} = v_{ik}`. -/
private theorem ec_cw_symm (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : cutWeight ψ b G L₀ s y k i = cutWeight ψ b G L₀ s y i k := by
  simp only [ec_cw_eq, norm_sub_rev (siteVec N k), add_comm (G y k)]

/-- `y ↦ v_{ik}` is integrable on `[0, N)²`. -/
private theorem ec_cw_int (hG : IsSpreadKernel N CG L₀ G) (ψ b : ℝ → ℝ) (s : ℝ)
    (i k : Site N) :
    Integrable (fun y => cutWeight ψ b G L₀ s y i k) (volume.restrict (torusBox N)) := by
  simp only [ec_cw_eq]
  split_ifs
  · exact (((ec_G_int hG i).add (ec_G_int hG k)).const_mul _).div_const 2
  · exact integrable_zero _ _ _

/-- `∫ v_{ik} = u(r_{ik})` for a kept pair. -/
private theorem ec_cw_integral (hG : IsSpreadKernel N CG L₀ G) (ψ b : ℝ → ℝ) (s : ℝ)
    {i k : Site N} (hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2) :
    ∫ y in torusBox N, cutWeight ψ b G L₀ s y i k =
      profU ψ (b s) ‖siteVec N i - siteVec N k‖ := by
  simp only [ec_cw_eq, hc, ↓reduceIte]
  rw [integral_div, integral_const_mul, integral_add (ec_G_int hG i) (ec_G_int hG k),
    hG.mass, hG.mass]
  ring

end Kernel

/-- (43.13): `v_* ≤ Cξ`, `∫v_{ik} ≤ r_{ik}²`, `∫(w_{ik} − v_{ik}) ≤ Cξ r_{ik}²` and
`∫|v_{ik} − g_j u_s(r_{ik})| ≤ Cξ(r_{ij}² + r_{jk}²)`, for every spread kernel at constant
`C_G`. -/
theorem cut_bounds (CG : ℝ) (hCG : 0 < CG) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (L₀ β t₀ : ℝ) (b ψ : ℝ → ℝ)
      (G : ℝ × ℝ → Site N → ℝ),
      1 ≤ L₀ → L₀ ≤ N → IsSpreadKernel N CG L₀ G → 0 < β → β ≤ Real.log 2 / 2 →
      IsLogLip β ψ → (∀ s ∈ Set.Icc 0 t₀, b s ≤ Real.logb 2 L₀) → ∀ s ∈ Set.Icc 0 t₀,
      let ξ := profTail ψ b L₀ t₀
      let r : Site N → Site N → ℝ := fun i k => ‖siteVec N i - siteVec N k‖
      (∀ y i k, cutWeight ψ b G L₀ s y i k ≤ C * ξ) ∧
      (∀ i k, ∫ y in torusBox N, cutWeight ψ b G L₀ s y i k ≤ r i k ^ 2) ∧
      (∀ i k, ∫ y in torusBox N, (symWeight ψ b G s y i k - cutWeight ψ b G L₀ s y i k) ≤
        C * ξ * r i k ^ 2) ∧
      ∀ i j k, ∫ y in torusBox N,
        |cutWeight ψ b G L₀ s y i k - G y j * profU ψ (b s) (r i k)| ≤
          C * ξ * (r i j ^ 2 + r j k ^ 2) := by
  refine ⟨16 * (1 + CG), by positivity, ?_⟩
  intro N _ L₀ β t₀ b ψ G hL1 _ hG hβ hβ2 hψ _ s hs
  dsimp only
  have hL : 0 < L₀ := by linarith
  have hξ := ec_xi_pos hψ (b := b) (L₀ := L₀) hs
  have hC : 16 ≤ 16 * (1 + CG) := by linarith
  refine ⟨fun y i k => ?_, fun i k => ?_, fun i k => ?_, fun i j k => ?_⟩
  · rw [ec_cw_eq]
    split_ifs with hc
    · have hu := ec_u_le_L hψ hβ hβ2 (b := b) hs (norm_nonneg (siteVec N i - siteVec N k))
        (by linarith : ‖siteVec N i - siteVec N k‖ ≤ L₀)
      have hg : (G y i + G y k) / 2 ≤ CG / L₀ ^ 2 := by linarith [hG.le y i, hG.le y k]
      have hg0 : 0 ≤ (G y i + G y k) / 2 :=
        div_nonneg (add_nonneg (hG.nonneg y i) (hG.nonneg y k)) zero_le_two
      calc profU ψ (b s) ‖siteVec N i - siteVec N k‖ * (G y i + G y k) / 2
          = profU ψ (b s) ‖siteVec N i - siteVec N k‖ * ((G y i + G y k) / 2) := by ring
        _ ≤ (profTail ψ b L₀ t₀ * L₀ ^ 2) * (CG / L₀ ^ 2) :=
            mul_le_mul hu hg hg0 (mul_nonneg hξ.le (sq_nonneg _))
        _ = CG * profTail ψ b L₀ t₀ := by field_simp
        _ ≤ 16 * (1 + CG) * profTail ψ b L₀ t₀ := by nlinarith
    · exact mul_nonneg (by positivity) hξ.le
  · by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · rw [ec_cw_integral hG ψ b s hc]
      exact ec_u_le_sq hψ _ _
    · simp only [ec_cw_eq, hc, ↓reduceIte, integral_zero]
      positivity
  · have hr0 := sq_nonneg ‖siteVec N i - siteVec N k‖
    by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · have h0 : ∀ y, symWeight ψ b G s y i k - cutWeight ψ b G L₀ s y i k = 0 := fun y => by
        simp only [ec_cw_eq, hc, ↓reduceIte, symWeight, sub_self]
      simp only [h0, integral_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hξ.le) hr0
    · have h0 : ∀ y, symWeight ψ b G s y i k - cutWeight ψ b G L₀ s y i k =
          profU ψ (b s) ‖siteVec N i - siteVec N k‖ * (G y i + G y k) / 2 := fun y => by
        simp only [ec_cw_eq, hc, ↓reduceIte, sub_zero, symWeight]
      simp only [h0]
      rw [integral_div, integral_const_mul, integral_add (ec_G_int hG i) (ec_G_int hG k),
        hG.mass, hG.mass]
      have h4 : L₀ ≤ 4 * ‖siteVec N i - siteVec N k‖ := by
        linarith [not_le.mp hc, norm_nonneg (siteVec N i - siteVec N k)]
      have hu := ec_u_quarter hψ hβ hβ2 (b := b) hs hL h4
      have hξr := mul_nonneg hξ.le hr0
      nlinarith
  · have ha := norm_nonneg (siteVec N i - siteVec N j)
    have hd := norm_nonneg (siteVec N j - siteVec N k)
    have hx := norm_nonneg (siteVec N i - siteVec N k)
    have hxad : ‖siteVec N i - siteVec N k‖ ≤
        ‖siteVec N i - siteVec N j‖ + ‖siteVec N j - siteVec N k‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h8 := ec_u_eight hψ hβ hβ2 (b s) ha hx hxad
    have hm := le_trans ha (le_max_left ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖)
    have hm2 : max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ ^ 2 ≤
        ‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2 := by
      rcases max_cases ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ with
        ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
    have hξm := mul_le_mul_of_nonneg_left hm2 hξ.le
    have hξs : 0 ≤ CG * profTail ψ b L₀ t₀ *
        (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2) := by positivity
    by_cases hc : ‖siteVec N i - siteVec N k‖ ≤ L₀ / 2
    · have hux := ec_u_nonneg hψ (b s) ‖siteVec N i - siteVec N k‖
      have hpt : ∀ y, |cutWeight ψ b G L₀ s y i k -
          G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| ≤
          profU ψ (b s) ‖siteVec N i - siteVec N k‖ / 2 *
            (|G y i - G y j| + |G y k - G y j|) := fun y => by
        simp only [ec_cw_eq, hc, ↓reduceIte]
        have e : profU ψ (b s) ‖siteVec N i - siteVec N k‖ * (G y i + G y k) / 2 -
            G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖ =
            profU ψ (b s) ‖siteVec N i - siteVec N k‖ / 2 *
              ((G y i - G y j) + (G y k - G y j)) := by ring
        rw [e, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      have hi1 : Integrable (fun y => |G y i - G y j|) (volume.restrict (torusBox N)) :=
        ((ec_G_int hG i).sub (ec_G_int hG j)).abs
      have hi2 : Integrable (fun y => |G y k - G y j|) (volume.restrict (torusBox N)) :=
        ((ec_G_int hG k).sub (ec_G_int hG j)).abs
      have hs1 : ∫ y in torusBox N, |G y i - G y j| ≤
          CG * min 1 (‖siteVec N i - siteVec N j‖ / L₀) := hG.spread i j
      have hs2 : ∫ y in torusBox N, |G y k - G y j| ≤
          CG * min 1 (‖siteVec N j - siteVec N k‖ / L₀) := by
        rw [← norm_sub_rev (siteVec N k)]
        exact hG.spread k j
      have hmin1 : min 1 (‖siteVec N i - siteVec N j‖ / L₀) ≤
          min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ / L₀) :=
        min_le_min_left _ (div_le_div_of_nonneg_right (le_max_left _ _) hL.le)
      have hmin2 : min 1 (‖siteVec N j - siteVec N k‖ / L₀) ≤
          min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ / L₀) :=
        min_le_min_left _ (div_le_div_of_nonneg_right (le_max_right _ _) hL.le)
      have hum := ec_u_min hψ hβ hβ2 (b := b) hs hL hm
      have hmin0 : 0 ≤ min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ / L₀) :=
        le_min zero_le_one (div_nonneg hm hL.le)
      have h8m := mul_le_mul_of_nonneg_right h8 hmin0
      calc ∫ y in torusBox N, |cutWeight ψ b G L₀ s y i k -
            G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖|
          ≤ ∫ y in torusBox N, profU ψ (b s) ‖siteVec N i - siteVec N k‖ / 2 *
              (|G y i - G y j| + |G y k - G y j|) :=
            integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _)
              ((hi1.add hi2).const_mul _) (ae_of_all _ hpt)
        _ = profU ψ (b s) ‖siteVec N i - siteVec N k‖ / 2 *
              ((∫ y in torusBox N, |G y i - G y j|) + ∫ y in torusBox N, |G y k - G y j|) := by
            rw [integral_const_mul, integral_add hi1 hi2]
        _ ≤ profU ψ (b s) ‖siteVec N i - siteVec N k‖ / 2 *
              (CG * min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ / L₀) +
                CG * min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ / L₀)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact hs1.trans (mul_le_mul_of_nonneg_left hmin1 hCG.le)
            · exact hs2.trans (mul_le_mul_of_nonneg_left hmin2 hCG.le)
        _ = CG * (profU ψ (b s) ‖siteVec N i - siteVec N k‖ *
              min 1 (max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ / L₀)) := by
            ring
        _ ≤ CG * (8 * (profTail ψ b L₀ t₀ *
              max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hCG.le
            nlinarith
        _ ≤ 16 * (1 + CG) * profTail ψ b L₀ t₀ *
              (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2) := by
            nlinarith
    · replace hc := not_le.mp hc
      have h0 : ∀ y, |cutWeight ψ b G L₀ s y i k -
          G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖| =
          G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖ := fun y => by
        simp only [ec_cw_eq, not_le.mpr hc, ↓reduceIte]
        rw [zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (hG.nonneg y j) (ec_u_nonneg hψ _ _))]
      simp only [h0]
      rw [integral_mul_const, hG.mass, one_mul]
      have h4 : L₀ ≤ 4 * max ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖ := by
        linarith [le_max_left ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖,
          le_max_right ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖]
      have hq := ec_u_quarter hψ hβ hβ2 (b := b) hs hL h4
      nlinarith

/-! ### Row sums of the two draws -/

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `W ≥ 0`. -/
private theorem ec_W_nonneg (S : Matrix ι ι ℂ) (i j : ι) : 0 ≤ scatW S i j := sq_nonneg _

/-- `α ≥ 0`. -/
private theorem ec_alpha_nonneg (S : Matrix ι ι ℂ) (j : ι) : 0 ≤ scatAlpha S j :=
  Finset.sum_nonneg fun k _ => ec_W_nonneg S j k

/-- `P ≥ 0`. -/
private theorem ec_P_nonneg (S : Matrix ι ι ℂ) (j i : ι) : 0 ≤ scatP S j i :=
  div_nonneg (ec_W_nonneg S j i) (ec_alpha_nonneg S j)

/-- `α_j P_{ji} = W_{ji}`. -/
private theorem ec_alphaP (S : Matrix ι ι ℂ) (j i : ι) :
    scatAlpha S j * scatP S j i = scatW S j i := by
  unfold scatP
  by_cases h : scatAlpha S j = 0
  · have hW : scatW S j i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ec_W_nonneg S j k)).mp h i
        (Finset.mem_univ i)
    rw [h, hW, zero_mul]
  · field_simp

/-- `Σ_k P_{jk} ≤ 1`. -/
private theorem ec_sumP_le (S : Matrix ι ι ℂ) (j : ι) : ∑ k, scatP S j k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  by_cases h : scatAlpha S j = 0
  · rw [h, div_zero]
    exact zero_le_one
  · rw [show ∑ k, scatW S j k = scatAlpha S j from rfl, div_self h]

/-- `Σ_{ik} α_j P_{ji} P_{jk}(a_i + c_k) ≤ Σ_i W_{ji} a_i + Σ_k W_{jk} c_k` for `a, c ≥ 0`. -/
private theorem ec_two_row (S : Matrix ι ι ℂ) (j : ι) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ k, 0 ≤ c k) :
    ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (a i + c k) ≤
      (∑ i, scatW S j i * a i) + ∑ k, scatW S j k * c k := by
  have e : ∀ i k, scatAlpha S j * scatP S j i * scatP S j k * (a i + c k) =
      scatW S j i * a i * scatP S j k + scatW S j k * c k * scatP S j i := by
    intro i k
    calc scatAlpha S j * scatP S j i * scatP S j k * (a i + c k)
        = (scatAlpha S j * scatP S j i) * a i * scatP S j k +
            (scatAlpha S j * scatP S j k) * c k * scatP S j i := by ring
      _ = _ := by rw [ec_alphaP, ec_alphaP]
  have hsum : ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → ∑ i, ∑ k, f i * scatP S j k ≤ ∑ i, f i := by
    intro f hf
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (hf i) (ec_sumP_le S j)
  calc ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (a i + c k)
      = (∑ i, ∑ k, scatW S j i * a i * scatP S j k) +
          ∑ i, ∑ k, scatW S j k * c k * scatP S j i := by
        simp only [e, Finset.sum_add_distrib]
    _ = (∑ i, ∑ k, scatW S j i * a i * scatP S j k) +
          ∑ k, ∑ i, scatW S j k * c k * scatP S j i := by
        congr 1
        exact Finset.sum_comm
    _ ≤ _ := add_le_add (hsum _ fun i => mul_nonneg (ec_W_nonneg S j i) (ha i))
        (hsum _ fun k => mul_nonneg (ec_W_nonneg S j k) (hc k))

/-- For `B_{jik} ≤ K(r_{ij}² + r_{jk}²)` with `r` symmetric:
`Σ_{jik} α_j P_{ji} P_{jk} B_{jik} ≤ 2K Σ_{ik} W_{ik} r_{ik}²`. -/
private theorem ec_two_sq (S : Matrix ι ι ℂ) (r : ι → ι → ℝ) (hr : ∀ i k, r k i = r i k)
    {K : ℝ} (hK : 0 ≤ K) (B : ι → ι → ι → ℝ) (hB : ∀ j i k, B j i k ≤ K * (r i j ^ 2 + r j k ^ 2)) :
    ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * B j i k ≤
      2 * K * ∑ i, ∑ k, scatW S i k * r i k ^ 2 := by
  have hc : ∀ j i k, 0 ≤ scatAlpha S j * scatP S j i * scatP S j k := fun j i k =>
    mul_nonneg (mul_nonneg (ec_alpha_nonneg S j) (ec_P_nonneg S j i)) (ec_P_nonneg S j k)
  calc ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * B j i k
      ≤ ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
          (K * r i j ^ 2 + K * r j k ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ((hB j i k).trans_eq (by ring)) (hc j i k)
    _ ≤ ∑ j, ((∑ i, scatW S j i * (K * r i j ^ 2)) + ∑ k, scatW S j k * (K * r j k ^ 2)) :=
        Finset.sum_le_sum fun j _ => ec_two_row S j (fun i => K * r i j ^ 2)
          (fun k => K * r j k ^ 2) (fun i => mul_nonneg hK (sq_nonneg _))
          (fun k => mul_nonneg hK (sq_nonneg _))
    _ = 2 * K * ∑ i, ∑ k, scatW S i k * r i k ^ 2 := by
        rw [Finset.sum_add_distrib]
        have e1 : ∑ j, ∑ i, scatW S j i * (K * r i j ^ 2) =
            K * ∑ i, ∑ k, scatW S i k * r i k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hr]
          ring
        have e2 : ∑ j, ∑ k, scatW S j k * (K * r j k ^ 2) =
            K * ∑ i, ∑ k, scatW S i k * r i k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [e1, e2]
        ring

/-- `T_v = Σ_{jik} α_j P_{ji} P_{jk} v_{ik}`. -/
private theorem ec_twoDraw_eq (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) :
    twoDraw S v = ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i k := by
  unfold twoDraw
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The pointwise bound `T_v ≤ 16(d(v) + E_v)` for a symmetric `v ≥ 0` and a profile `U` with
`U_{ik} ≤ 8(U_{ij} + U_{jk})`. -/
private theorem ec_twoDraw_le (S : Matrix ι ι ℂ) (v U : ι → ι → ℝ) (g : ι → ℝ)
    (hv0 : ∀ i k, 0 ≤ v i k) (hvs : ∀ i k, v k i = v i k) (hU0 : ∀ i k, 0 ≤ U i k)
    (hUs : ∀ i k, U k i = U i k) (hg : ∀ j, 0 ≤ g j)
    (hU8 : ∀ i j k, U i k ≤ 8 * U i j + 8 * U j k) :
    twoDraw S v ≤ 16 * (wEnergy S v +
      ((∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * |v i k - g j * U i k|) +
        2 * ∑ j, ∑ i, scatW S j i * |v i j - g j * U i j|)) := by
  have hc : ∀ j i k, 0 ≤ scatAlpha S j * scatP S j i * scatP S j k := fun j i k =>
    mul_nonneg (mul_nonneg (ec_alpha_nonneg S j) (ec_P_nonneg S j i)) (ec_P_nonneg S j k)
  have hkey : ∀ j i k, v i k ≤ |v i k - g j * U i k| + (8 * (g j * U i j) + 8 * (g j * U j k)) := by
    intro j i k
    have h1 := le_abs_self (v i k - g j * U i k)
    have h2 := mul_le_mul_of_nonneg_left (hU8 i j k) (hg j)
    linarith
  have hkey2 : ∀ j i, g j * U i j ≤ v i j + |v i j - g j * U i j| := fun j i => by
    have := neg_abs_le (v i j - g j * U i j)
    linarith
  set E1 := ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * |v i k - g j * U i k|
  set E2 := ∑ j, ∑ i, scatW S j i * |v i j - g j * U i j|
  set Q := ∑ j, ∑ i, scatW S j i * (g j * U i j)
  have hE1 : 0 ≤ E1 := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hc j i k) (abs_nonneg _)
  have hE2 : 0 ≤ E2 := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (ec_W_nonneg S j i) (abs_nonneg _)
  have hdv : 0 ≤ wEnergy S v := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (ec_W_nonneg S i k) (hv0 i k)
  have hQ : Q ≤ wEnergy S v + E2 := by
    have e : wEnergy S v = ∑ j, ∑ i, scatW S j i * v i j := by
      unfold wEnergy
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hvs]
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hkey2 j i) (ec_W_nonneg S j i)
  have hT : twoDraw S v ≤ E1 + 16 * Q := by
    rw [ec_twoDraw_eq]
    have e8 : ∀ f : ι → ι → ℝ, (∀ j i, f j i = g j * U i j) →
        ∑ j, ∑ i, scatW S j i * (8 * f j i) = 8 * Q := by
      intro f hf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf]
      ring
    calc ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i k
        ≤ ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            (|v i k - g j * U i k| + (8 * (g j * U i j) + 8 * (g j * U j k))) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hkey j i k) (hc j i k)
      _ = E1 + ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            (8 * (g j * U i j) + 8 * (g j * U j k)) := by
          simp only [mul_add, Finset.sum_add_distrib, E1]
      _ ≤ E1 + ∑ j, ((∑ i, scatW S j i * (8 * (g j * U i j))) +
            ∑ k, scatW S j k * (8 * (g j * U j k))) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
          exact ec_two_row S j (fun i => 8 * (g j * U i j)) (fun k => 8 * (g j * U j k))
            (fun i => by have := mul_nonneg (hg j) (hU0 i j); linarith)
            (fun k => by have := mul_nonneg (hg j) (hU0 j k); linarith)
      _ = E1 + 16 * Q := by
          rw [Finset.sum_add_distrib, e8 (fun j i => g j * U i j) (fun _ _ => rfl),
            e8 (fun j k => g j * U j k) (fun j k => by rw [hUs])]
          ring
  nlinarith

end Sums

/-! ### Integrals of finite sums -/

section Integrals

variable {κ : Type*} [Fintype κ] {μ : Measure (ℝ × ℝ)}

/-- `∫ Σ_{jik} c_{jik} f_{jik} = Σ_{jik} c_{jik} ∫ f_{jik}`, with integrability. -/
private theorem ec_int_sum3 (c : κ → κ → κ → ℝ) (f : κ → κ → κ → ℝ × ℝ → ℝ)
    (hf : ∀ j i k, Integrable (f j i k) μ) :
    Integrable (fun y => ∑ j, ∑ i, ∑ k, c j i k * f j i k y) μ ∧
      ∫ y, ∑ j, ∑ i, ∑ k, c j i k * f j i k y ∂μ =
        ∑ j, ∑ i, ∑ k, c j i k * ∫ y, f j i k y ∂μ := by
  have h3 : ∀ j i k, Integrable (fun y => c j i k * f j i k y) μ := fun j i k =>
    (hf j i k).const_mul _
  have h2 : ∀ j i, Integrable (fun y => ∑ k, c j i k * f j i k y) μ := fun j i =>
    integrable_finsetSum _ fun k _ => h3 j i k
  have h1 : ∀ j, Integrable (fun y => ∑ i, ∑ k, c j i k * f j i k y) μ := fun j =>
    integrable_finsetSum _ fun i _ => h2 j i
  refine ⟨integrable_finsetSum _ fun j _ => h1 j, ?_⟩
  rw [integral_finsetSum _ fun j _ => h1 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => h2 j i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => h3 j i k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact integral_const_mul _ _

/-- `∫ Σ_{ji} c_{ji} f_{ji} = Σ_{ji} c_{ji} ∫ f_{ji}`, with integrability. -/
private theorem ec_int_sum2 (c : κ → κ → ℝ) (f : κ → κ → ℝ × ℝ → ℝ)
    (hf : ∀ j i, Integrable (f j i) μ) :
    Integrable (fun y => ∑ j, ∑ i, c j i * f j i y) μ ∧
      ∫ y, ∑ j, ∑ i, c j i * f j i y ∂μ = ∑ j, ∑ i, c j i * ∫ y, f j i y ∂μ := by
  have h2 : ∀ j i, Integrable (fun y => c j i * f j i y) μ := fun j i => (hf j i).const_mul _
  have h1 : ∀ j, Integrable (fun y => ∑ i, c j i * f j i y) μ := fun j =>
    integrable_finsetSum _ fun i _ => h2 j i
  refine ⟨integrable_finsetSum _ fun j _ => h1 j, ?_⟩
  rw [integral_finsetSum _ fun j _ => h1 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => h2 j i]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_const_mul _ _

end Integrals

/-- `d = Σ_{ik} W_{ik} r_{ik}²`. -/
private theorem ec_trans_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, ∑ k, scatW S i k * ‖siteVec N i - siteVec N k‖ ^ 2 := by
  unfold transEnergy
  simp only [siteVec_dist_sq, scatW]

/-- (43.15) at a fixed unitary `S`: `∫E_v ≤ Cξd`, `T_v ≤ C(d(v) + E_v)` and
`∫(T_v + d(v)) ≤ Cd`, with `d = Σ_{ik} W_{ik} r_{ik}²`. -/
theorem cut_moments (CG : ℝ) (hCG : 0 < CG) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (L₀ β t₀ : ℝ) (b ψ : ℝ → ℝ)
      (G : ℝ × ℝ → Site N → ℝ),
      1 ≤ L₀ → L₀ ≤ N → IsSpreadKernel N CG L₀ G → 0 < β → β ≤ Real.log 2 / 2 →
      IsLogLip β ψ → (∀ s ∈ Set.Icc 0 t₀, b s ≤ Real.logb 2 L₀) → ∀ s ∈ Set.Icc 0 t₀,
      ∀ S : Matrix (Site N) (Site N) ℂ, S ∈ unitaryGroup (Site N) ℂ →
      let ξ := profTail ψ b L₀ t₀
      (∫ y in torusBox N, cutErr S ψ b G L₀ s y ≤ C * ξ * transEnergy S) ∧
      (∀ y, twoDraw S (cutWeight ψ b G L₀ s y) ≤
        C * (wEnergy S (cutWeight ψ b G L₀ s y) + cutErr S ψ b G L₀ s y)) ∧
      ∫ y in torusBox N, (twoDraw S (cutWeight ψ b G L₀ s y) +
        wEnergy S (cutWeight ψ b G L₀ s y)) ≤ C * transEnergy S := by
  obtain ⟨C₁, hC₁, hcb⟩ := cut_bounds CG hCG
  refine ⟨4 * C₁ + 16, by positivity, ?_⟩
  intro N _ L₀ β t₀ b ψ G hL1 hLN hG hβ hβ2 hψ hb s hs S _
  obtain ⟨-, hc2, -, hc4⟩ := hcb N L₀ β t₀ b ψ G hL1 hLN hG hβ hβ2 hψ hb s hs
  dsimp only at hc2 hc4 ⊢
  have hξ := ec_xi_pos hψ (b := b) (L₀ := L₀) hs
  have hr : ∀ i k : Site N, ‖siteVec N k - siteVec N i‖ = ‖siteVec N i - siteVec N k‖ :=
    fun i k => norm_sub_rev _ _
  have hD0 : 0 ≤ ∑ i, ∑ k, scatW S i k * ‖siteVec N i - siteVec N k‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (ec_W_nonneg S i k) (sq_nonneg _)
  rw [ec_trans_eq]
  refine ⟨?_, fun y => ?_, ?_⟩
  · have hf1 : ∀ j i k : Site N, Integrable (fun y => |cutWeight ψ b G L₀ s y i k -
        G y j * profU ψ (b s) ‖siteVec N i - siteVec N k‖|) (volume.restrict (torusBox N)) :=
      fun j i k => ((ec_cw_int hG ψ b s i k).sub ((ec_G_int hG j).mul_const _)).abs
    obtain ⟨hI1, hE1⟩ := ec_int_sum3 (fun j i k => scatAlpha S j * scatP S j i * scatP S j k)
      _ hf1
    obtain ⟨hI2, hE2⟩ := ec_int_sum2 (fun j i => scatW S j i) _ fun j i => hf1 j i j
    unfold cutErr
    rw [integral_add hI1 (hI2.const_mul 2), integral_const_mul, hE1, hE2]
    have h1 := ec_two_sq S (fun i k => ‖siteVec N i - siteVec N k‖) hr
      (mul_nonneg hC₁.le hξ.le) _ fun j i k => hc4 i j k
    have h2 : ∑ j, ∑ i, scatW S j i * ∫ y in torusBox N, |cutWeight ψ b G L₀ s y i j -
        G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖| ≤
        C₁ * profTail ψ b L₀ t₀ * ∑ i, ∑ k, scatW S i k * ‖siteVec N i - siteVec N k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hc4 i j j
      rw [sub_self, norm_zero] at h
      calc scatW S j i * ∫ y in torusBox N, |cutWeight ψ b G L₀ s y i j -
            G y j * profU ψ (b s) ‖siteVec N i - siteVec N j‖|
          ≤ scatW S j i * (C₁ * profTail ψ b L₀ t₀ *
              (‖siteVec N i - siteVec N j‖ ^ 2 + 0 ^ 2)) :=
            mul_le_mul_of_nonneg_left h (ec_W_nonneg S j i)
        _ = C₁ * profTail ψ b L₀ t₀ * (scatW S j i * ‖siteVec N j - siteVec N i‖ ^ 2) := by
            rw [hr]
            ring
    have hξD := mul_nonneg hξ.le hD0
    beta_reduce at h1 ⊢
    nlinarith
  · have hU8 : ∀ i j k : Site N, profU ψ (b s) ‖siteVec N i - siteVec N k‖ ≤
        8 * profU ψ (b s) ‖siteVec N i - siteVec N j‖ +
          8 * profU ψ (b s) ‖siteVec N j - siteVec N k‖ := by
      intro i j k
      have h := ec_u_eight hψ hβ hβ2 (b s) (norm_nonneg (siteVec N i - siteVec N j))
        (norm_nonneg (siteVec N i - siteVec N k)) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      have h2 := ec_u_max_le hψ (b s) ‖siteVec N i - siteVec N j‖ ‖siteVec N j - siteVec N k‖
      linarith
    have h := ec_twoDraw_le S (cutWeight ψ b G L₀ s y)
      (fun i k => profU ψ (b s) ‖siteVec N i - siteVec N k‖) (G y)
      (ec_cw_nonneg hψ b hG.nonneg L₀ s y) (ec_cw_symm ψ b G L₀ s y)
      (fun i k => ec_u_nonneg hψ _ _) (fun i k => by simp only [hr]) (hG.nonneg y) hU8
    have hE : 0 ≤ wEnergy S (cutWeight ψ b G L₀ s y) + cutErr S ψ b G L₀ s y := by
      refine add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (ec_W_nonneg S i k) (ec_cw_nonneg hψ b hG.nonneg L₀ s y i k)) ?_
      refine add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg
          (ec_alpha_nonneg S j) (ec_P_nonneg S j i)) (ec_P_nonneg S j k)) (abs_nonneg _)) ?_
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (ec_W_nonneg S j i) (abs_nonneg _))
    change twoDraw S (cutWeight ψ b G L₀ s y) ≤
      16 * (wEnergy S (cutWeight ψ b G L₀ s y) + cutErr S ψ b G L₀ s y) at h
    nlinarith
  · have hf : ∀ j i k : Site N, Integrable (fun y => cutWeight ψ b G L₀ s y i k)
        (volume.restrict (torusBox N)) := fun _ i k => ec_cw_int hG ψ b s i k
    obtain ⟨hI1, hE1⟩ := ec_int_sum3 (fun j i k => scatAlpha S j * scatP S j i * scatP S j k)
      _ hf
    obtain ⟨hI2, hE2⟩ := ec_int_sum2 (fun i k => scatW S i k) _ fun i k => hf i i k
    simp only [ec_twoDraw_eq]
    unfold wEnergy
    rw [integral_add hI1 hI2, hE1, hE2]
    have h1 := ec_two_sq S (fun i k => ‖siteVec N i - siteVec N k‖) hr (K := 2) (by norm_num)
      (fun j i k => ∫ y in torusBox N, cutWeight ψ b G L₀ s y i k) fun j i k => by
        have hxad : ‖siteVec N i - siteVec N k‖ ≤
            ‖siteVec N i - siteVec N j‖ + ‖siteVec N j - siteVec N k‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hx := norm_nonneg (siteVec N i - siteVec N k)
        have ha := norm_nonneg (siteVec N i - siteVec N j)
        have hd := norm_nonneg (siteVec N j - siteVec N k)
        have := hc2 i k
        have hsq := mul_le_mul hxad hxad hx (add_nonneg ha hd)
        beta_reduce
        nlinarith [sq_nonneg (‖siteVec N i - siteVec N j‖ - ‖siteVec N j - siteVec N k‖)]
    have h2 : ∑ i, ∑ k, scatW S i k * ∫ y in torusBox N, cutWeight ψ b G L₀ s y i k ≤
        ∑ i, ∑ k, scatW S i k * ‖siteVec N i - siteVec N k‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hc2 i k) (ec_W_nonneg S i k)
    beta_reduce at h1 ⊢
    nlinarith

/-- The layer cake of §43.2.3: for `L ≥ 0`,
`Σ_{ik} P_i P_k (|z_i − z_k|² − |z_i|² − |z_k|²) min(L_i, L_k)
= −2∫_0^∞ |Σ_i P_i z_i 1{L_i ≥ t}|² dt
≤ 0`. -/
theorem layer_cake {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : ι → ℝ) (z : ι → F) (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∑ i, ∑ k, P i * P k * (‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) * min (L i) (L k) ≤ 0 := by
  classical
  -- positive semidefiniteness of `min(L_i, L_k)` against the Gram matrix, by peeling the minimum
  have key : ∀ (n : ℕ) (s : Finset ι) (L : ι → ℝ), s.card ≤ n → (∀ i ∈ s, 0 ≤ L i) →
      0 ≤ ∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k) * min (L i) (L k) := by
    intro n
    induction n with
    | zero =>
      intro s L hs _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs)]
      simp
    | succ n ih =>
      intro s L hs hL
      rcases s.eq_empty_or_nonempty with h | hne
      · rw [h]; simp
      obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image L hne
      set m := L i₀
      set L' : ι → ℝ := fun i => L i - m with hL'
      have hL'0 : ∀ i ∈ s, 0 ≤ L' i := fun i hi => sub_nonneg.mpr (hmin i hi)
      have hsplit : ∀ i ∈ s, ∀ k ∈ s, min (L i) (L k) = m + min (L' i) (L' k) := by
        intro i _ k _
        simp only [hL', min_sub_sub_right]
        ring
      have hgram : 0 ≤ ∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k) := by
        have e : ∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k) =
            inner ℝ (∑ i ∈ s, P i • z i) (∑ k ∈ s, P k • z k) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
        rw [e]
        exact real_inner_self_nonneg
      have hrest : ∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k) * min (L' i) (L' k) =
          ∑ i ∈ s.erase i₀, ∑ k ∈ s.erase i₀,
            P i * P k * inner ℝ (z i) (z k) * min (L' i) (L' k) := by
        have hz : ∀ k ∈ s, min (L' i₀) (L' k) = 0 := fun k hk => by
          rw [show L' i₀ = 0 by simp [hL', m]]
          exact min_eq_left (hL'0 k hk)
        have hz' : ∀ i ∈ s, min (L' i) (L' i₀) = 0 := fun i hi => by
          rw [min_comm]
          exact hz i hi
        rw [← Finset.sum_erase s (a := i₀) (by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [hz k hk, mul_zero])]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_erase s (a := i₀) (by
          rw [hz' i (Finset.mem_of_mem_erase hi), mul_zero])]
      have hIH := ih (s.erase i₀) L' (by
        rw [Finset.card_erase_of_mem hi₀]
        omega) fun i hi => hL'0 i (Finset.mem_of_mem_erase hi)
      have e : ∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k) * min (L i) (L k) =
          m * (∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k)) +
            ∑ i ∈ s, ∑ k ∈ s, P i * P k * inner ℝ (z i) (z k) * min (L' i) (L' k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hsplit i hi k hk]
        ring
      rw [e, hrest]
      exact add_nonneg (mul_nonneg (hL i₀ hi₀) hgram) hIH
  have h := key _ Finset.univ L le_rfl fun i _ => hL i
  have e : ∑ i, ∑ k, P i * P k * (‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) * min (L i) (L k) =
      -2 * ∑ i, ∑ k, P i * P k * inner ℝ (z i) (z k) * min (L i) (L k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_sub_sq_real]
    ring
  rw [e]
  linarith

end Anderson2D.Variation
