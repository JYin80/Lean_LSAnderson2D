module

public import Anderson2D.Profiles.ClipEntropy

/-!
# The deterministic transfer on a triangle, (43.32)–(43.37)

The weak-link sum `𝒲_ϑ`, the transfer on a fixed triangle (43.33), the gain, and the integrated
transfer (43.32)–(43.37).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Transfer

/-- The weak-link sum `𝒲_ϑ` of §43.3.1 at the radii `R_j`, with the weights `g_j`:
pairs with `q_j(R_j) ≥ a`, `c R_j ≤ r_{ij} ≤ C₀ R_j`, `q_i(R_j) ≤ ϑ` and `h_{ij} ≤ ϑ`. -/
def clipWeak {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (g R : Site N → ℝ)
    (ψ : ℝ → ℝ) (bs a cl C₀ ϑ : ℝ) : ℝ :=
  ∑ j, ∑ i, if a ≤ rowQR (scatW S) (R j) j ∧ cl * R j ≤ ‖siteVec N i - siteVec N j‖ ∧
      ‖siteVec N i - siteVec N j‖ ≤ C₀ * R j ∧ rowQR (scatW S) (R j) i ≤ ϑ ∧
      wH (scatW S) i j ≤ ϑ then g j * scatW S j i * profU ψ bs ‖siteVec N i - siteVec N j‖
    else 0

/-! ### Signs and ranges of the weights -/

/-- `W_{ik} ≥ 0`. -/
private theorem clip_W_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem clip_alpha_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (i : Site N) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => clip_W_nonneg S i k

/-- `P_{ik} ≥ 0`. -/
private theorem clip_P_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatP S i k :=
  div_nonneg (clip_W_nonneg S i k) (clip_alpha_nonneg S i)

/-- `Σ_l P_{il} ≤ 1`. -/
private theorem clip_P_sum_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    ∑ l, scatP S i l ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

/-- `α_j P_{jk} = W_{jk}`. -/
private theorem clip_alpha_P {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (j k : Site N) :
    scatAlpha S j * scatP S j k = scatW S j k := by
  by_cases h : scatAlpha S j = 0
  · rw [h, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => clip_W_nonneg S j k).1 h k
      (Finset.mem_univ _)).symm
  · unfold scatP
    field_simp

/-- `P_{jk} > 0` forces `W_{jk} > 0`. -/
private theorem clip_W_pos_of_P {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    {j k : Site N} (h : 0 < scatP S j k) : 0 < scatW S j k := by
  rcases (clip_W_nonneg S j k).eq_or_lt with h0 | h0
  · unfold scatP at h; rw [← h0, zero_div] at h; exact absurd h (lt_irrefl 0)
  · exact h0

/-- `W_{ij} = W_{ji}` for a symmetric matrix. -/
private theorem clip_W_symm {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} (hS : Sᵀ = S)
    (i j : Site N) : scatW S i j = scatW S j i := by
  have h := congrFun (congrFun hS j) i
  rw [Matrix.transpose_apply] at h
  by_cases hij : i = j
  · rw [hij]
  · simp only [scatW, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.one_apply_ne (Ne.symm hij), h]

/-- `Σ_i W_{ij} = α_j` for a symmetric matrix. -/
private theorem clip_col_sum {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} (hS : Sᵀ = S)
    (j : Site N) : ∑ i, scatW S i j = scatAlpha S j :=
  Finset.sum_congr rfl fun i _ => clip_W_symm hS i j

/-- `W_{ik} ≤ α_i`. -/
private theorem clip_W_le_alpha {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (i k : Site N) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => clip_W_nonneg S i k)
    (Finset.mem_univ k)

/-- `q_{ik} ≥ 0`. -/
private theorem clip_q_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ wQ (scatW S) i k :=
  div_nonneg (clip_W_nonneg S i k) (mul_nonneg (clip_alpha_nonneg S i) (clip_alpha_nonneg S k))

/-- `h_{ik} ≥ 0`. -/
private theorem clip_h_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ wH (scatW S) i k :=
  div_nonneg (clip_q_nonneg S i k) (by have := clip_q_nonneg S i k; linarith)

/-- `h_{ik} ≤ 1`. -/
private theorem clip_h_le_one {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    wH (scatW S) i k ≤ 1 :=
  have := clip_q_nonneg S i k
  div_le_one_of_le₀ (by linarith) (by linarith)

/-- `h_{ik} > 0` when `W_{ik} > 0` and `W_{ki} > 0`. -/
private theorem clip_h_pos {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {i k : Site N}
    (h1 : 0 < scatW S i k) (h2 : 0 < scatW S k i) : 0 < wH (scatW S) i k := by
  have hq : 0 < wQ (scatW S) i k :=
    div_pos h1 (mul_pos (h1.trans_le (clip_W_le_alpha S i k)) (h2.trans_le (clip_W_le_alpha S k i)))
  exact div_pos hq (by linarith)

/-- `φ_R ≥ 0`. -/
private theorem clip_phi_nonneg (R r : ℝ) : 0 ≤ phiR R r :=
  le_min zero_le_one (by positivity)

/-- `φ_R ≤ 1`. -/
private theorem clip_phi_le_one (R r : ℝ) : phiR R r ≤ 1 :=
  min_le_left _ _

/-- `u_i(R) ≥ 0`. -/
private theorem clip_rowU_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (i : Site N) : 0 ≤ rowU S R i :=
  Finset.sum_nonneg fun l _ => mul_nonneg (clip_P_nonneg S i l) (clip_phi_nonneg _ _)

/-- `u_i(R) ≤ 1`. -/
private theorem clip_rowU_le_one {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (i : Site N) : rowU S R i ≤ 1 :=
  (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (clip_P_nonneg S i l)
    (clip_phi_le_one _ _)).trans (clip_P_sum_le S i)

/-- `ℓ = log ϑ⁻¹ ≥ 1` for `0 < ϑ ≤ e⁻¹`. -/
private theorem clip_ell_ge {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) :
    1 ≤ Real.log ϑ⁻¹ := by
  rw [Real.log_inv]
  have := Real.log_le_log hϑ hϑe
  rw [Real.log_exp] at this
  linarith

/-- `0 ≤ L_{ik}(q_{ik})`. -/
private theorem clip_entry_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (i k : Site N) : 0 ≤ clipEntry S ϑ i k (wQ (scatW S) i k) := by
  have hu := clip_rowU_nonneg S ‖siteVec N i - siteVec N k‖ i
  have hq := clip_q_nonneg S i k
  unfold clipEntry clipLam
  refine Real.log_nonneg ?_
  have : 0 ≤ (rowU S ‖siteVec N i - siteVec N k‖ i + wQ (scatW S) i k /
      (1 + wQ (scatW S) i k)) / ϑ := div_nonneg (add_nonneg hu (div_nonneg hq (by linarith))) hϑ.le
  linarith

/-! ### The profile weight -/

/-- `w ≥ 0` for a positive profile. -/
private theorem clip_w_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r : ℝ) :
    0 ≤ profU ψ b r := by
  unfold profU; split_ifs
  · exact mul_nonneg (sq_nonneg _) (hψ.pos _).le
  · exact le_refl 0

/-- `ψ_s ≥ 0` for a positive profile. -/
private theorem clip_psi_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r : ℝ) :
    0 ≤ profPsi ψ b r := by
  unfold profPsi; split_ifs
  · exact (hψ.pos _).le
  · exact le_refl 0

/-- `w(r) = r² ψ_s(r)`. -/
private theorem clip_profU_eq (ψ : ℝ → ℝ) (b r : ℝ) : profU ψ b r = r ^ 2 * profPsi ψ b r := by
  unfold profU profPsi; split_ifs <;> simp

/-- `w(0) = 0`. -/
private theorem clip_profU_zero (ψ : ℝ → ℝ) (b : ℝ) : profU ψ b 0 = 0 := by
  unfold profU; simp

/-- `ψ(x) ≤ ψ(y) e^{β|x − y|}` for a `β`-log-Lipschitz profile. -/
private theorem clip_psi_le {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (x y : ℝ) :
    ψ x ≤ ψ y * Real.exp (β * |x - y|) := by
  have hl := hψ.lip x y
  have h1 : Real.log (ψ x) ≤ Real.log (ψ y) + β * |x - y| := by
    have := (abs_le.mp hl).2; linarith
  calc ψ x = Real.exp (Real.log (ψ x)) := (Real.exp_log (hψ.pos _)).symm
    _ ≤ Real.exp (Real.log (ψ y) + β * |x - y|) := Real.exp_le_exp.mpr h1
    _ = _ := by rw [Real.exp_add, Real.exp_log (hψ.pos _)]

/-- `|e^d − 1| ≤ e^{|d|} − 1`. -/
private theorem clip_abs_exp_sub_one (d : ℝ) : |Real.exp d - 1| ≤ Real.exp |d| - 1 := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp d])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    linarith [Real.add_one_le_exp d, Real.add_one_le_exp (-d)]

/-- `|ψ(x) − ψ(y)| ≤ (e^{β|x − y|} − 1) ψ(y)` for a `β`-log-Lipschitz profile. -/
private theorem clip_psi_drift {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (x y : ℝ) :
    |ψ x - ψ y| ≤ (Real.exp (β * |x - y|) - 1) * ψ y := by
  have hx := hψ.pos x
  have hy := hψ.pos y
  set d := Real.log (ψ x) - Real.log (ψ y)
  have hxd : ψ x = ψ y * Real.exp d := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]; field_simp
  have h1 : ψ x - ψ y = ψ y * (Real.exp d - 1) := by rw [hxd]; ring
  rw [h1, abs_mul, abs_of_pos hy, mul_comm]
  refine mul_le_mul_of_nonneg_right ((clip_abs_exp_sub_one d).trans ?_) hy.le
  have := Real.exp_le_exp.mpr (hψ.lip x y)
  linarith

/-- `ψ(log₂ r − b) ≤ ψ(log₂ v − b) e^{|log r − log v|}` for `β ≤ log 2/4`. -/
private theorem clip_psi_ratio {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b r v : ℝ) :
    ψ (Real.logb 2 r - b) ≤ ψ (Real.logb 2 v - b) * Real.exp |Real.log r - Real.log v| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ0 : 0 ≤ β := by
    have := hψ.lip 0 1
    norm_num at this
    linarith [abs_nonneg (Real.log (ψ 0) - Real.log (ψ 1))]
  have hd : |Real.logb 2 r - b - (Real.logb 2 v - b)| =
      |Real.log r - Real.log v| / Real.log 2 := by
    rw [show Real.logb 2 r - b - (Real.logb 2 v - b) = (Real.log r - Real.log v) / Real.log 2 by
      unfold Real.logb; ring, abs_div, abs_of_pos hlog2]
  have hb : β * |Real.logb 2 r - b - (Real.logb 2 v - b)| ≤ |Real.log r - Real.log v| := by
    rw [hd]
    have h0 : 0 ≤ |Real.log r - Real.log v| / Real.log 2 := by positivity
    calc β * (|Real.log r - Real.log v| / Real.log 2)
        ≤ Real.log 2 / 4 * (|Real.log r - Real.log v| / Real.log 2) :=
          mul_le_mul_of_nonneg_right hβ2 h0
      _ = |Real.log r - Real.log v| / 4 := by field_simp
      _ ≤ _ := by have := abs_nonneg (Real.log r - Real.log v); linarith
  exact (clip_psi_le hψ _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb)
    (hψ.pos _).le)

/-- `w(r) v ≤ w(v) r` for `0 < r ≤ v`. -/
private theorem clip_w_up {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hr : 0 < r) (hrv : r ≤ v) : profU ψ b r * v ≤ profU ψ b v * r := by
  have hv : 0 < v := hr.trans_le hrv
  have hp := clip_psi_ratio hψ hβ2 b r v
  have he : Real.exp |Real.log r - Real.log v| = v / r := by
    rw [abs_of_nonpos (by linarith [Real.log_le_log hr hrv]), neg_sub,
      ← Real.log_div hv.ne' hr.ne', Real.exp_log (div_pos hv hr)]
  rw [he] at hp
  unfold profU
  rw [ite_eq_left hr, ite_eq_left hv]
  calc r ^ 2 * ψ (Real.logb 2 r - b) * v ≤ r ^ 2 * (ψ (Real.logb 2 v - b) * (v / r)) * v := by
        gcongr
    _ = v ^ 2 * ψ (Real.logb 2 v - b) * r := by field_simp

/-- `w(r) v³ ≤ w(v) r³` for `0 < v ≤ r`. -/
private theorem clip_w_down {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hv : 0 < v) (hvr : v ≤ r) :
    profU ψ b r * v ^ 3 ≤ profU ψ b v * r ^ 3 := by
  have hr : 0 < r := hv.trans_le hvr
  have hp := clip_psi_ratio hψ hβ2 b r v
  have he : Real.exp |Real.log r - Real.log v| = r / v := by
    rw [abs_of_nonneg (by linarith [Real.log_le_log hv hvr]),
      ← Real.log_div hr.ne' hv.ne', Real.exp_log (div_pos hr hv)]
  rw [he] at hp
  unfold profU
  rw [ite_eq_left hr, ite_eq_left hv]
  calc r ^ 2 * ψ (Real.logb 2 r - b) * v ^ 3 ≤
        r ^ 2 * (ψ (Real.logb 2 v - b) * (r / v)) * v ^ 3 := by gcongr
    _ = v ^ 2 * ψ (Real.logb 2 v - b) * r ^ 3 := by field_simp

/-- `w` is nondecreasing on `[0, ∞)`. -/
private theorem clip_w_mono {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {x y : ℝ} (hxy : x ≤ y) : profU ψ b x ≤ profU ψ b y := by
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    have h := clip_w_up hψ hβ2 b hx hxy
    have h2 : profU ψ b y * x ≤ profU ψ b y * y :=
      mul_le_mul_of_nonneg_left hxy (clip_w_nonneg hψ b y)
    exact le_of_mul_le_mul_right (h.trans h2) hy
  · have : profU ψ b x = 0 := by unfold profU; rw [ite_eq_right hx]
    rw [this]; exact clip_w_nonneg hψ b y

/-- `w(c) ≤ 8(w(x) + w(y))` for `c ≤ x + y`. -/
private theorem clip_w_tri {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {x y c : ℝ} (hc : c ≤ x + y) :
    profU ψ b c ≤ 8 * (profU ψ b x + profU ψ b y) := by
  set M := max x y
  have hM : profU ψ b M ≤ profU ψ b x + profU ψ b y := by
    rcases max_choice x y with h | h
    · rw [show M = x from h]; linarith [clip_w_nonneg hψ b y]
    · rw [show M = y from h]; linarith [clip_w_nonneg hψ b x]
  have hM0 := clip_w_nonneg hψ b M
  suffices profU ψ b c ≤ 8 * profU ψ b M by linarith
  rcases le_or_gt c M with h | h
  · linarith [clip_w_mono hψ hβ2 b h]
  · have hxM : x ≤ M := le_max_left x y
    have hyM : y ≤ M := le_max_right x y
    have hMpos : 0 < M := by linarith
    have hd := clip_w_down hψ hβ2 b hMpos h.le
    have hc3 : c ^ 3 ≤ (2 * M) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have : profU ψ b c * M ^ 3 ≤ 8 * profU ψ b M * M ^ 3 := by
      calc profU ψ b c * M ^ 3 ≤ profU ψ b M * c ^ 3 := hd
        _ ≤ profU ψ b M * (2 * M) ^ 3 := mul_le_mul_of_nonneg_left hc3 hM0
        _ = 8 * profU ψ b M * M ^ 3 := by ring
    exact le_of_mul_le_mul_right this (by positivity)

/-- `r t ψ_s(r) ≤ w(r) + w(t)` for `r, t ≥ 0`. -/
private theorem clip_rt_psi {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r t : ℝ} (hr : 0 ≤ r) :
    r * t * profPsi ψ b r ≤ profU ψ b r + profU ψ b t := by
  have hwr := clip_w_nonneg hψ b r
  have hwt := clip_w_nonneg hψ b t
  have hp := clip_psi_nonneg hψ b r
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0, clip_profU_zero]; simp only [zero_mul]; linarith
  rcases le_total t r with htr | htr
  · have : r * t * profPsi ψ b r ≤ r * r * profPsi ψ b r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr hr) hp
    rw [clip_profU_eq ψ b r] at hwr ⊢
    nlinarith
  · have h := clip_w_up hψ hβ2 b h0 htr
    rw [clip_profU_eq ψ b r] at h
    have : r * (r * t * profPsi ψ b r) ≤ r * profU ψ b t := by nlinarith
    have := le_of_mul_le_mul_left this h0
    linarith

/-- `w(t) ≥ min(1, θ)² w(r)` when `t² ≥ θ r²`, `θ > 0`, `t > 0`. -/
private theorem clip_w_ratio {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) (hrt : θ * r ^ 2 ≤ t ^ 2) :
    min 1 θ ^ 2 * profU ψ b r ≤ profU ψ b t := by
  have hm0 : 0 ≤ min 1 θ := le_min zero_le_one hθ.le
  have hm1 : min 1 θ ≤ 1 := min_le_left _ _
  have hwr := clip_w_nonneg hψ b r
  rcases le_total r t with h | h
  · have := clip_w_mono hψ hβ2 b h
    have : min 1 θ ^ 2 ≤ 1 := pow_le_one₀ hm0 hm1
    nlinarith
  · have hr0 : 0 < r := ht.trans_le h
    have hd := clip_w_down hψ hβ2 b ht h
    have hx : min 1 θ ≤ t ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (min_le_right 1 θ) (sq_nonneg r)).trans hrt
    have hx1 : t ^ 2 / r ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ ht.le h 2
    have h4 : min 1 θ ^ 2 ≤ (t / r) ^ 3 := by
      have e : (t / r) ^ 3 ≥ (t / r) ^ 4 := by
        have h0 : 0 ≤ t / r := by positivity
        have h1 : t / r ≤ 1 := (div_le_one hr0).mpr h
        calc (t / r) ^ 4 = (t / r) ^ 3 * (t / r) := by ring
          _ ≤ (t / r) ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := mul_one _
      have e2 : (t / r) ^ 4 = (t ^ 2 / r ^ 2) ^ 2 := by rw [div_pow, div_pow]; ring
      have : min 1 θ ^ 2 ≤ (t ^ 2 / r ^ 2) ^ 2 := pow_le_pow_left₀ hm0 hx 2
      linarith
    have : min 1 θ ^ 2 * profU ψ b r ≤ (t / r) ^ 3 * profU ψ b r :=
      mul_le_mul_of_nonneg_right h4 hwr
    refine this.trans ?_
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-! ### The transfer on a fixed triangle (43.33) -/

/-- `e^λ e^{|λ|/4} |λ| ≤ 4` for `λ ≤ log 2`. -/
private theorem clip_exp_bound {x : ℝ} (hx : x ≤ Real.log 2) :
    Real.exp x * Real.exp (|x| / 4) * |x| ≤ 4 := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, ← Real.exp_add]
    have e1 := Real.add_one_le_exp (-(3 * x / 4))
    have e2 : Real.exp (x + -x / 4) * Real.exp (-(3 * x / 4)) = 1 := by
      rw [← Real.exp_add, show x + -x / 4 + -(3 * x / 4) = 0 by ring, Real.exp_zero]
    have hpos := Real.exp_pos (x + -x / 4)
    have := mul_le_mul_of_nonneg_left e1 hpos.le
    nlinarith
  · rw [abs_of_nonneg h]
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have e1 : Real.exp x ≤ 2 := by
      calc Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hx
        _ = 2 := Real.exp_log two_pos
    have e2 : Real.exp (x / 4) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    have := Real.exp_pos x
    have := Real.exp_pos (x / 4)
    have hx1 : x ≤ 1 := by linarith
    have : Real.exp x * Real.exp (x / 4) ≤ 4 := by nlinarith
    nlinarith

/-- The replacement bound of §43.3.7: for `0 < v ≤ 2V`,
`v V |ψ_s(v) 𝓛(v) − ψ_s(V) 𝓛(V)| ≤ 32 (1 + βℓ) w(V)`. -/
private theorem clip_core {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) {β : ℝ} {ψ : ℝ → ℝ} (hβ : 0 < β)
    (hβ2 : β ≤ Real.log 2 / 4) (hψ : IsLogLip β ψ) (bs : ℝ) (i j k : Site N) {v V : ℝ}
    (hv : 0 < v) (hV : 0 < V) (hvV : v ≤ 2 * V) :
    v * V * |profPsi ψ bs v * clipLT S ϑ i j k v - profPsi ψ bs V * clipLT S ϑ i j k V| ≤
      32 * (1 + β * Real.log ϑ⁻¹) * profU ψ bs V := by
  obtain ⟨hLb, hLl, -, -⟩ := clipLT_bounds S hϑ hϑe i j k
  set ℓ := Real.log ϑ⁻¹ with hℓdef
  have hℓ : 1 ≤ ℓ := clip_ell_ge hϑ hϑe
  set L := clipLT S ϑ i j k
  set lam := Real.log v - Real.log V with hlam
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlamle : lam ≤ Real.log 2 := by
    have : Real.log v ≤ Real.log (2 * V) := Real.log_le_log hv hvV
    rw [Real.log_mul (by norm_num) hV.ne'] at this
    linarith
  have hvexp : v = V * Real.exp lam := by
    rw [hlam, Real.exp_sub, Real.exp_log hv, Real.exp_log hV]; field_simp
  -- the two factors
  have hLv := hLl v V hv hV
  rw [Real.log_div hv.ne' hV.ne', ← hlam] at hLv
  obtain ⟨hLV0, hLV1⟩ := hLb V
  have hpv : profPsi ψ bs v = ψ (Real.logb 2 v - bs) := by simp only [profPsi, hv, ite_true]
  have hpV : profPsi ψ bs V = ψ (Real.logb 2 V - bs) := by simp only [profPsi, hV, ite_true]
  set xv := Real.logb 2 v - bs
  set xV := Real.logb 2 V - bs
  have hψV := hψ.pos xV
  have hψv := hψ.pos xv
  set δ := β * |xv - xV| with hδ
  have hxd : |xv - xV| = |lam| / Real.log 2 := by
    rw [show xv - xV = lam / Real.log 2 by simp only [xv, xV, hlam, Real.logb]; ring, abs_div,
      abs_of_pos hlog2]
  have hδ1 : δ ≤ |lam| / 4 := by
    rw [hδ, hxd]
    have h0 : 0 ≤ |lam| / Real.log 2 := by positivity
    calc β * (|lam| / Real.log 2) ≤ Real.log 2 / 4 * (|lam| / Real.log 2) :=
          mul_le_mul_of_nonneg_right hβ2 h0
      _ = |lam| / 4 := by field_simp
  have hδ2 : δ ≤ 2 * β * |lam| := by
    rw [hδ, hxd]
    rw [mul_div_assoc', div_le_iff₀ hlog2]
    have := abs_nonneg lam
    nlinarith [mul_nonneg (mul_nonneg hβ.le this) (by linarith : (0 : ℝ) ≤ 2 * Real.log 2 - 1)]
  have hδ0 : 0 ≤ δ := by positivity
  have hexpδ : Real.exp δ ≤ Real.exp (|lam| / 4) := Real.exp_le_exp.mpr hδ1
  have hψle : ψ xv ≤ ψ xV * Real.exp (|lam| / 4) :=
    (clip_psi_le hψ xv xV).trans (mul_le_mul_of_nonneg_left hexpδ hψV.le)
  have hdrift : |ψ xv - ψ xV| ≤ 2 * β * |lam| * Real.exp (|lam| / 4) * ψ xV := by
    refine (clip_psi_drift hψ xv xV).trans ?_
    have e1 : Real.exp δ - 1 ≤ δ * Real.exp δ := by
      have := Real.add_one_le_exp (-δ)
      have h2 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos δ]
    have e2 : δ * Real.exp δ ≤ 2 * β * |lam| * Real.exp (|lam| / 4) :=
      mul_le_mul hδ2 hexpδ (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (e1.trans e2) hψV.le
  have hsplit : profPsi ψ bs v * L v - profPsi ψ bs V * L V =
      ψ xv * (L v - L V) + (ψ xv - ψ xV) * L V := by rw [hpv, hpV]; ring
  have hbound : |profPsi ψ bs v * L v - profPsi ψ bs V * L V| ≤
      ψ xV * Real.exp (|lam| / 4) * |lam| * (4 + 8 * β * ℓ) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hψv, abs_of_nonneg hLV0]
    have t1 : ψ xv * |L v - L V| ≤ ψ xV * Real.exp (|lam| / 4) * (4 * |lam|) :=
      mul_le_mul hψle hLv (abs_nonneg _) (by positivity)
    have t2 : |ψ xv - ψ xV| * L V ≤ 2 * β * |lam| * Real.exp (|lam| / 4) * ψ xV * (4 * ℓ) :=
      mul_le_mul hdrift hLV1 hLV0 (by positivity)
    nlinarith
  have hw : profU ψ bs V = V ^ 2 * ψ xV := by rw [clip_profU_eq, hpV]
  have hE := clip_exp_bound hlamle
  calc v * V * |profPsi ψ bs v * L v - profPsi ψ bs V * L V|
      ≤ v * V * (ψ xV * Real.exp (|lam| / 4) * |lam| * (4 + 8 * β * ℓ)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = V ^ 2 * ψ xV * (Real.exp lam * Real.exp (|lam| / 4) * |lam|) * (4 + 8 * β * ℓ) := by
        rw [hvexp]; ring
    _ ≤ V ^ 2 * ψ xV * 4 * (4 + 8 * β * ℓ) := by
        have : 0 ≤ V ^ 2 * ψ xV := by positivity
        have h8 : 0 ≤ 4 + 8 * β * ℓ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE this) h8
    _ ≤ 32 * (1 + β * ℓ) * profU ψ bs V := by
        rw [hw]
        have : 0 ≤ V ^ 2 * ψ xV := by positivity
        have : 0 ≤ β * ℓ := by positivity
        nlinarith

/-- `z² A ≤ 2K` from `z V |A| ≤ K`, `0 ≤ z ≤ 2V`. -/
private theorem clip_aux1 {z V A K : ℝ} (hz : 0 ≤ z) (hzV : z ≤ 2 * V) (h : z * V * |A| ≤ K) :
    z ^ 2 * A ≤ 2 * K := by
  have h1 : z ^ 2 * A ≤ z ^ 2 * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) (sq_nonneg z)
  have h2 : z ^ 2 ≤ z * (2 * V) := by rw [sq]; exact mul_le_mul_of_nonneg_left hzV hz
  have h3 : z ^ 2 * |A| ≤ z * (2 * V) * |A| := mul_le_mul_of_nonneg_right h2 (abs_nonneg A)
  linarith

/-- `−r² A ≤ K` from `r V |A| ≤ K`, `0 ≤ r ≤ V`. -/
private theorem clip_aux2 {r V A K : ℝ} (hr : 0 ≤ r) (hrV : r ≤ V) (h : r * V * |A| ≤ K) :
    -(r ^ 2 * A) ≤ K := by
  have h1 : -(r ^ 2 * A) ≤ r ^ 2 * |A| := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs A) (sq_nonneg r)
  have h2 : r ^ 2 ≤ r * V := by rw [sq]; exact mul_le_mul_of_nonneg_left hrV hr
  have h3 : r ^ 2 * |A| ≤ r * V * |A| := mul_le_mul_of_nonneg_right h2 (abs_nonneg A)
  linarith

/-- (43.33) on a fixed triangle `i, j, k`, with `a_i = X_i − X_j`, `a_k = X_k − X_j`
and `L = 𝓛_{jik}`. -/
theorem clip_triangle : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    (ϑ : ℝ), 0 < ϑ → ϑ ≤ Real.exp (-1) →
    ∀ (β : ℝ) (ψ : ℝ → ℝ) (bs : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
    ∀ i j k : Site N,
      let r := ‖siteVec N i - siteVec N j‖
      let t := ‖siteVec N j - siteVec N k‖
      let z := ‖siteVec N i - siteVec N k‖
      let L := clipLT S ϑ i j k
      let wt := profU ψ bs
      wt z * L z ≤ wt r * L r + wt t * L t -
        2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
          profPsi ψ bs r * L r +
        C * (1 + β * Real.log ϑ⁻¹) * (wt r + wt t) := by
  refine ⟨192, by norm_num, fun N _ S ϑ hϑ hϑe β ψ bs hβ hβ2 hψ i j k => ?_⟩
  intro r t z L wt
  set ℓ := Real.log ϑ⁻¹
  have hℓ : 1 ≤ ℓ := clip_ell_ge hϑ hϑe
  set p := @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j)
  have hwf : ∀ v, wt v * L v = v ^ 2 * (profPsi ψ bs v * L v) := fun v => by
    simp only [wt, clip_profU_eq]; ring
  have hr0 : 0 ≤ r := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have ht' : ‖siteVec N k - siteVec N j‖ = t := norm_sub_rev _ _
  have hz2 : z ^ 2 = r ^ 2 + t ^ 2 - 2 * p := by
    have h := norm_sub_sq_real (siteVec N i - siteVec N j) (siteVec N k - siteVec N j)
    rw [show siteVec N i - siteVec N j - (siteVec N k - siteVec N j) =
      siteVec N i - siteVec N k by abel, ht'] at h
    simp only [z, r, p]
    linarith
  have hp : |p| ≤ r * t := by
    have := abs_real_inner_le_norm (siteVec N i - siteVec N j) (siteVec N k - siteVec N j)
    rwa [ht'] at this
  have hzrt : z ≤ r + t := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hwr := clip_w_nonneg hψ bs r
  have hwt := clip_w_nonneg hψ bs t
  have hβℓ : 0 ≤ β * ℓ := by positivity
  set V := max r t with hVdef
  have hrV : r ≤ V := le_max_left r t
  have htV : t ≤ V := le_max_right r t
  have hV0 : 0 ≤ V := hr0.trans hrV
  rcases hV0.eq_or_lt with hV | hV
  · have hr : r = 0 := le_antisymm (by linarith) hr0
    have ht : t = 0 := le_antisymm (by linarith) ht0
    have hz : z = 0 := le_antisymm (by linarith) hz0
    have hp0 : p = 0 := by
      rw [hr, zero_mul] at hp; exact abs_nonpos_iff.mp hp
    rw [hz, hr, ht, hp0]
    simp only [wt, clip_profU_zero]
    simp
  set F := profPsi ψ bs V * L V
  set K := 32 * (1 + β * ℓ) * wt V with hKdef
  have hK0 : 0 ≤ K := by have := clip_w_nonneg hψ bs V; positivity
  have hD : ∀ v, 0 ≤ v → v ≤ 2 * V → v * V * |profPsi ψ bs v * L v - F| ≤ K := by
    intro v hv0 hv2
    rcases hv0.eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul]; exact hK0
    · exact clip_core S hϑ hϑe hβ hβ2 hψ bs i j k h hV hv2
  have hwV : wt V ≤ wt r + wt t := by
    rcases max_cases r t with ⟨h, -⟩ | ⟨h, -⟩
    · rw [hVdef, h]; linarith
    · rw [hVdef, h]; linarith
  have hDz := hD z hz0 (by linarith)
  have hDr := hD r hr0 (by linarith)
  have hDt := hD t ht0 (by linarith)
  have key : wt z * L z - (wt r * L r + wt t * L t - 2 * p * profPsi ψ bs r * L r) =
      z ^ 2 * (profPsi ψ bs z * L z - F) - r ^ 2 * (profPsi ψ bs r * L r - F) -
        t ^ 2 * (profPsi ψ bs t * L t - F) + 2 * p * (profPsi ψ bs r * L r - F) := by
    rw [hwf z, hwf r, hwf t]
    linear_combination F * hz2
  have a1 := clip_aux1 hz0 (by linarith) hDz
  have a2 := clip_aux2 hr0 hrV hDr
  have a3 := clip_aux2 ht0 htV hDt
  have a4 : 2 * p * (profPsi ψ bs r * L r - F) ≤ 2 * K := by
    have h0 := abs_nonneg (profPsi ψ bs r * L r - F)
    have h1 : p * (profPsi ψ bs r * L r - F) ≤ |p| * |profPsi ψ bs r * L r - F| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |p| * |profPsi ψ bs r * L r - F| ≤ r * V * |profPsi ψ bs r * L r - F| := by
      have : |p| ≤ r * V := hp.trans (mul_le_mul_of_nonneg_left htV hr0)
      exact mul_le_mul_of_nonneg_right this h0
    linarith
  have hfin : 6 * K ≤ 192 * (1 + β * ℓ) * (wt r + wt t) := by
    have : 0 ≤ 1 + β * ℓ := by linarith
    have := mul_le_mul_of_nonneg_left hwV this
    rw [hKdef]
    linarith
  linarith

/-! ### The triangle excess (41.7) with its constant -/

section Excess

variable {ι : Type*} [Fintype ι]

/-- `q log₊(a/h(q)) ≤ a` for `q > 0` and `0 ≤ a ≤ 1`, with `h(q) = q/(1+q)`: the single-entry
bound `q_ij log₊(h_ik/h_ij) ≤ C h_ik` of (41.7) [eq:H-ratio], with `C = 1`. -/
private theorem clip_tri_key {q a : ℝ} (hq : 0 < q) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    q * Real.posLog (a / (q / (1 + q))) ≤ a := by
  have h1 : a / (q / (1 + q)) = a * (1 + q) / q := by field_simp
  rw [h1]
  have hy0 : 0 ≤ a * (1 + q) / q := by positivity
  by_cases hy : a * (1 + q) / q ≤ 1
  · have h0 : Real.posLog (a * (1 + q) / q) = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg hy0]; exact hy)
    rw [h0, mul_zero]
    exact ha0
  · push Not at hy
    have hlog : Real.posLog (a * (1 + q) / q) = Real.log (a * (1 + q) / q) :=
      Real.posLog_eq_log (by rw [abs_of_nonneg hy0]; exact hy.le)
    rw [hlog]
    have hpos : 0 < a * (1 + q) / q := lt_trans one_pos hy
    have hl := Real.log_le_sub_one_of_pos hpos
    have e : q * (a * (1 + q) / q - 1) = a * (1 + q) - q := by field_simp
    calc q * Real.log (a * (1 + q) / q) ≤ q * (a * (1 + q) / q - 1) :=
          mul_le_mul_of_nonneg_left hl hq.le
      _ = a * (1 + q) - q := e
      _ ≤ a := by nlinarith

section Rows

variable {W : ι → ι → ℝ}

private theorem clip_tri_alpha_nonneg (hW : ∀ i k, 0 ≤ W i k) (i : ι) : 0 ≤ wAlpha W i :=
  Finset.sum_nonneg fun k _ => hW i k

private theorem clip_tri_le_alpha (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : W i k ≤ wAlpha W i :=
  Finset.single_le_sum (f := fun k => W i k) (fun k _ => hW i k) (Finset.mem_univ k)

private theorem clip_tri_q_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wQ W i k :=
  div_nonneg (hW i k) (mul_nonneg (clip_tri_alpha_nonneg hW i) (clip_tri_alpha_nonneg hW k))

private theorem clip_tri_h_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wH W i k :=
  div_nonneg (clip_tri_q_nonneg hW i k) (by linarith [clip_tri_q_nonneg hW i k])

private theorem clip_tri_h_le_one (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : wH W i k ≤ 1 := by
  have h0 := clip_tri_q_nonneg hW i k
  unfold wH
  rw [div_le_one (by linarith)]
  linarith

/-- `α_i α_k h_ik ≤ W_ik`, used in (41.7). -/
private theorem clip_tri_alpha_h_le (hW : ∀ i k, 0 ≤ W i k) (i k : ι) :
    wAlpha W i * wAlpha W k * wH W i k ≤ W i k := by
  have h0 := clip_tri_q_nonneg hW i k
  have hh : wH W i k ≤ wQ W i k := by
    unfold wH
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hA := clip_tri_alpha_nonneg hW i
  have hB := clip_tri_alpha_nonneg hW k
  have hq : wAlpha W i * wAlpha W k * wQ W i k ≤ W i k := by
    by_cases hz : wAlpha W i * wAlpha W k = 0
    · rw [hz, zero_mul]; exact hW i k
    · unfold wQ
      rw [mul_div_cancel₀ _ hz]
  calc wAlpha W i * wAlpha W k * wH W i k ≤ wAlpha W i * wAlpha W k * wQ W i k :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg hA hB)
    _ ≤ W i k := hq

/-- `Σ_j α_j q_jk ≤ 1` for a symmetric nonnegative array (the identity `Σ_j α_j q_jk = 1`
of (41.7) [eq:H-ratio] when `α_k > 0`). -/
private theorem clip_tri_sum_alpha_q (hW : ∀ i k, 0 ≤ W i k) (hsym : ∀ i k, W i k = W k i)
    (k : ι) :
    ∑ j, wAlpha W j * wQ W j k ≤ 1 := by
  have hterm : ∀ j, wAlpha W j * wQ W j k = W j k / wAlpha W k := by
    intro j
    by_cases hj : wAlpha W j = 0
    · have : W j k = 0 :=
        le_antisymm (hj ▸ clip_tri_le_alpha hW j k) (hW j k)
      rw [hj, this]; simp
    · unfold wQ
      rw [← mul_div_assoc, mul_div_mul_left _ _ hj]
  simp_rw [hterm]
  rw [← Finset.sum_div]
  have hs : ∑ j, W j k = wAlpha W k := by
    unfold wAlpha
    exact Finset.sum_congr rfl fun j _ => hsym j k
  rw [hs]
  by_cases hk : wAlpha W k = 0
  · rw [hk]; simp
  · rw [div_self hk]

private theorem clip_tri_q_symm (hsym : ∀ i k, W i k = W k i) (i k : ι) :
    wQ W i k = wQ W k i := by
  unfold wQ
  rw [hsym i k, mul_comm]

/-- The pointwise bound behind (41.7) [eq:H-ratio] for one triple `(j, i, k)`. -/
private theorem clip_tri_term (hW : ∀ i k, 0 ≤ W i k) (hsym : ∀ i k, W i k = W k i)
    {w : ι → ι → ℝ} (hw : ∀ i k, 0 ≤ w i k) (j i k : ι) :
    wAlpha W j * wP W j i * wP W j k * w i k *
        (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) ≤
      w i k * (wAlpha W i * wAlpha W k * wH W i k) *
        (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) := by
  have hAi := clip_tri_alpha_nonneg hW i
  have hAj := clip_tri_alpha_nonneg hW j
  have hAk := clip_tri_alpha_nonneg hW k
  have hrhs : 0 ≤ w i k * (wAlpha W i * wAlpha W k * wH W i k) *
      (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) := by
    have := clip_tri_h_nonneg hW i k
    have := clip_tri_q_nonneg hW j k
    have := clip_tri_q_nonneg hW i j
    have := hw i k
    positivity
  by_cases hz : W j i = 0 ∨ W j k = 0
  · have hc : wP W j i * wP W j k = 0 := by
      rcases hz with hz | hz
      · simp [wP, hz]
      · simp [wP, hz]
    have : wAlpha W j * wP W j i * wP W j k * w i k *
        (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) = 0 := by
      calc _ = wAlpha W j * (wP W j i * wP W j k) * w i k *
            (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) := by ring
        _ = 0 := by rw [hc]; ring
    rw [this]; exact hrhs
  · push Not at hz
    have hji : 0 < W j i := lt_of_le_of_ne (hW j i) (Ne.symm hz.1)
    have hjk : 0 < W j k := lt_of_le_of_ne (hW j k) (Ne.symm hz.2)
    have hAj' : 0 < wAlpha W j := lt_of_lt_of_le hji (clip_tri_le_alpha hW j i)
    have hAi' : 0 < wAlpha W i := lt_of_lt_of_le (by rw [hsym i j]; exact hji)
      (clip_tri_le_alpha hW i j)
    have hAk' : 0 < wAlpha W k := lt_of_lt_of_le (by rw [hsym k j]; exact hjk)
      (clip_tri_le_alpha hW k j)
    have hqij : 0 < wQ W i j := by
      unfold wQ
      exact div_pos (by rw [hsym i j]; exact hji) (mul_pos hAi' hAj')
    have hqjk : 0 < wQ W j k := by
      unfold wQ
      exact div_pos hjk (mul_pos hAj' hAk')
    have hcoef : wAlpha W j * wP W j i * wP W j k =
        wAlpha W i * wAlpha W j * wAlpha W k * wQ W i j * wQ W j k := by
      unfold wP wQ
      rw [hsym j i]
      field_simp
    have e1 := clip_tri_key hqij (clip_tri_h_nonneg hW i k) (clip_tri_h_le_one hW i k)
    have e2 := clip_tri_key hqjk (clip_tri_h_nonneg hW i k) (clip_tri_h_le_one hW i k)
    have hH1 : wH W i j = wQ W i j / (1 + wQ W i j) := rfl
    have hH2 : wH W j k = wQ W j k / (1 + wQ W j k) := rfl
    rw [← hH1] at e1
    rw [← hH2] at e2
    have hL1 := Real.posLog_nonneg (x := wH W i k / wH W i j)
    have hL2 := Real.posLog_nonneg (x := wH W i k / wH W j k)
    have hh := clip_tri_h_nonneg hW i k
    have hwik := hw i k
    set L1 := Real.posLog (wH W i k / wH W i j)
    set L2 := Real.posLog (wH W i k / wH W j k)
    set qij := wQ W i j
    set qjk := wQ W j k
    set h := wH W i k
    have hc0 : 0 ≤ wAlpha W i * wAlpha W j * wAlpha W k * w i k := by positivity
    calc wAlpha W j * wP W j i * wP W j k * w i k * (L1 + L2)
        = (wAlpha W i * wAlpha W j * wAlpha W k * w i k) *
            (qjk * (qij * L1) + qij * (qjk * L2)) := by rw [hcoef]; ring
      _ ≤ (wAlpha W i * wAlpha W j * wAlpha W k * w i k) * (qjk * h + qij * h) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          have := mul_le_mul_of_nonneg_left e1 hqjk.le
          have := mul_le_mul_of_nonneg_left e2 hqij.le
          linarith
      _ = _ := by ring

end Rows

/-- (41.7): for any symmetric `W ≥ 0` and any `w ≥ 0`,
`Σ_{jik} α_j P_ji P_jk w_ik (log₊(h_ik/h_ij) + log₊(h_ik/h_jk)) ≤ C Σ_ik W_ik w_ik`. -/
private theorem clip_triangle_excess (W w : ι → ι → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (hsym : ∀ i k, W i k = W k i) (hw : ∀ i k, 0 ≤ w i k) :
      ∑ j, ∑ i, ∑ k, wAlpha W j * wP W j i * wP W j k * w i k *
          (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) ≤
        2 * ∑ i, ∑ k, W i k * w i k := by
  have hs1 := clip_tri_sum_alpha_q hW hsym
  have hs2 : ∀ i, ∑ j, wAlpha W j * wQ W i j ≤ 1 := fun i => by
    simp_rw [clip_tri_q_symm hsym i]
    exact hs1 i
  calc ∑ j, ∑ i, ∑ k, wAlpha W j * wP W j i * wP W j k * w i k *
          (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k))
      ≤ ∑ j, ∑ i, ∑ k, w i k * (wAlpha W i * wAlpha W k * wH W i k) *
          (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          clip_tri_term hW hsym hw j i k
    _ = ∑ i, ∑ k, w i k * (wAlpha W i * wAlpha W k * wH W i k) *
          ((∑ j, wAlpha W j * wQ W j k) + (∑ j, wAlpha W j * wQ W i j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, W i k * w i k * 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        have h1 := hs1 k
        have h2 := hs2 i
        have hwk := hw i k
        have hh := clip_tri_alpha_h_le hW i k
        have hA : 0 ≤ w i k * (wAlpha W i * wAlpha W k * wH W i k) :=
          mul_nonneg hwk (mul_nonneg (mul_nonneg (clip_tri_alpha_nonneg hW i)
            (clip_tri_alpha_nonneg hW k)) (clip_tri_h_nonneg hW i k))
        calc w i k * (wAlpha W i * wAlpha W k * wH W i k) *
              ((∑ j, wAlpha W j * wQ W j k) + (∑ j, wAlpha W j * wQ W i j))
            ≤ (w i k * (wAlpha W i * wAlpha W k * wH W i k)) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) hA
          _ ≤ (w i k * W i k) * 2 := by
              have := mul_le_mul_of_nonneg_left hh hwk
              linarith
          _ = W i k * w i k * 2 := by ring
    _ = 2 * ∑ i, ∑ k, W i k * w i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

end Excess

/-! ### The gain on a counted pair (43.36) -/

/-- The upper-tail selection of §43.3.7 on one row: with weights `P_k ≥ 0`, `Σ P ≤ 1`,
lengths `t_k` and `a ≤ Σ_k P_k min(1, t_k²/R²)`, the draws with `t_k² ≥ (a/2) R²` whose upper
tail has mass at least `a/4` carry mass at least `a/4`. -/
private theorem clip_good_mass {ι : Type*} [Fintype ι] (P t : ι → ℝ) (hP : ∀ k, 0 ≤ P k)
    (hP1 : ∑ k, P k ≤ 1) {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hq : a ≤ ∑ k, P k * min 1 (t k ^ 2 / R ^ 2)) :
    a / 4 ≤ ∑ k, if a / 2 * R ^ 2 ≤ t k ^ 2 ∧
      a / 4 ≤ ∑ l, (if t k ≤ t l then P l else 0) then P k else 0 := by
  set tail : ι → ℝ := fun k => ∑ l, (if t k ≤ t l then P l else 0) with htail
  have hE1 : a / 2 ≤ ∑ k, if a / 2 * R ^ 2 ≤ t k ^ 2 then P k else 0 := by
    have h1 : ∑ k, P k * min 1 (t k ^ 2 / R ^ 2) ≤
        ∑ k, ((if a / 2 * R ^ 2 ≤ t k ^ 2 then P k else 0) + a / 2 * P k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hm0 : 0 ≤ min 1 (t k ^ 2 / R ^ 2) := le_min zero_le_one (by positivity)
      split_ifs with h
      · have := mul_le_of_le_one_right (hP k) (min_le_left 1 (t k ^ 2 / R ^ 2))
        have := mul_nonneg ha.le (hP k)
        linarith
      · push Not at h
        have hx : t k ^ 2 / R ^ 2 < a / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
        have := mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans hx.le) (hP k)
        linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ a / 2)
    linarith
  have hB : ∑ k, (if tail k < a / 4 then P k else 0) ≤ a / 4 := by
    by_cases hne : (Finset.univ.filter fun k => tail k < a / 4).Nonempty
    · obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ t hne
      have hk0' : tail k0 < a / 4 := (Finset.mem_filter.mp hk0).2
      refine le_trans ?_ hk0'.le
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) h2
      · exact hP k
      · exact le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∀ k, ¬ tail k < a / 4 := fun k h => by
        have : k ∈ Finset.univ.filter fun k => tail k < a / 4 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hne] at this; exact absurd this (Finset.notMem_empty k)
      rw [Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (this k)]]
      positivity
  have hsplit : ∑ k, (if a / 2 * R ^ 2 ≤ t k ^ 2 then P k else 0) ≤
      ∑ k, ((if a / 2 * R ^ 2 ≤ t k ^ 2 ∧ a / 4 ≤ tail k then P k else 0) +
        (if tail k < a / 4 then P k else 0)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h1 : a / 2 * R ^ 2 ≤ t k ^ 2
    · by_cases h2 : a / 4 ≤ tail k
      · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, ite_eq_right (not_lt.mpr h2)]; simp
      · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2), ite_eq_left (lt_of_not_ge h2)]; simp
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
      split_ifs <;> linarith [hP k]
  rw [Finset.sum_add_distrib] at hsplit
  linarith

/-- `log(1 + X/ϑ) = log(ϑ + X) − log ϑ`. -/
private theorem clip_log_split {ϑ X : ℝ} (hϑ : 0 < ϑ) (hX : 0 ≤ X) :
    Real.log (1 + X / ϑ) = Real.log (ϑ + X) - Real.log ϑ := by
  rw [← Real.log_div (by linarith) hϑ.ne']
  congr 1
  field_simp

/-- `u_i(t) ≤ (2/a) q_i(R)` for `t² ≥ (a/2) R²`, `0 < a ≤ 2`. -/
private theorem clip_rowU_le_rowQR {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    {a R t : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hR : 0 < R) (ht : 0 < t)
    (hRt : a / 2 * R ^ 2 ≤ t ^ 2) (i : Site N) :
    rowU S t i ≤ 2 / a * rowQR (scatW S) R i := by
  unfold rowU rowQR
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  set d := ‖siteVec N i - siteVec N l‖
  have hP := clip_P_nonneg S i l
  have hwP : wP (scatW S) i l = scatP S i l := rfl
  rw [hwP]
  set x := d ^ 2 / R ^ 2
  set y := d ^ 2 / t ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hyx : y ≤ 2 / a * x := by
    have h1 : d ^ 2 / t ^ 2 ≤ d ^ 2 / (a / 2 * R ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) hRt
    have h2 : d ^ 2 / (a / 2 * R ^ 2) = 2 / a * (d ^ 2 / R ^ 2) := by field_simp
    rw [h2] at h1; exact h1
  have hphi : phiR t d = min 1 (y ^ 2) := by
    unfold phiR; congr 1; simp only [y]; rw [div_pow, div_pow]; ring
  have h1 : min 1 (y ^ 2) ≤ min 1 y := by
    rcases le_total y 1 with h | h
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by nlinarith)
    · rw [min_eq_left h]; exact min_le_left _ _
  have h2a : (1 : ℝ) ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
  have h2 : min 1 y ≤ 2 / a * min 1 x := by
    rcases le_total x 1 with h | h
    · rw [min_eq_right h]; exact (min_le_right _ _).trans hyx
    · rw [min_eq_left h, mul_one]; exact (min_le_left _ _).trans h2a
  rw [hphi]
  calc scatP S i l * min 1 (y ^ 2) ≤ scatP S i l * (2 / a * min 1 x) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hP
    _ = 2 / a * (scatP S i l * min 1 x) := by ring

/-- `Σ_l P_{jl} 1{t ≤ r_{jl}} ≤ u_j(t)` for `t > 0`. -/
private theorem clip_tail_le_rowU {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {t : ℝ}
    (ht : 0 < t) (j : Site N) :
    ∑ l, (if t ≤ ‖siteVec N j - siteVec N l‖ then scatP S j l else 0) ≤ rowU S t j := by
  unfold rowU
  refine Finset.sum_le_sum fun l _ => ?_
  have hP := clip_P_nonneg S j l
  split_ifs with h
  · have : phiR t ‖siteVec N j - siteVec N l‖ = 1 := by
      unfold phiR
      refine min_eq_left ?_
      have : 1 ≤ ‖siteVec N j - siteVec N l‖ / t := by rw [le_div_iff₀ ht]; linarith
      exact one_le_pow₀ this
    rw [this, mul_one]
  · exact mul_nonneg hP (clip_phi_nonneg _ _)

/-- The logarithmic bounds of §43.3.7 at one draw `k` with `t = r_{jk} > 0` and `P_{jk} > 0`:
`𝓛_{jik}(t) − L_{jk} ≤ log 8 + u_i(t)/(8u_j(t)) + φ_t(r_{ij})/u_j(t)`, and on a counted pair
with `t² ≥ (a/2) R_j²` and `u_j(t) ≥ a/4` the difference is at most
`log((19 + 2/a)(4/a)) − ℓ`. -/
private theorem clip_LT_entry {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (i j k : Site N) (huj : 0 < rowU S ‖siteVec N j - siteVec N k‖ j) :
    clipLT S ϑ i j k ‖siteVec N j - siteVec N k‖ - clipEntry S ϑ j k (wQ (scatW S) j k) ≤
      Real.log 8 + rowU S ‖siteVec N j - siteVec N k‖ i /
        (8 * rowU S ‖siteVec N j - siteVec N k‖ j) +
        phiR ‖siteVec N j - siteVec N k‖ ‖siteVec N i - siteVec N j‖ /
          rowU S ‖siteVec N j - siteVec N k‖ j := by
  set t := ‖siteVec N j - siteVec N k‖
  set ui := rowU S t i
  set uj := rowU S t j
  set φ := phiR t ‖siteVec N i - siteVec N j‖
  set h := wH (scatW S) i j
  set h' := wH (scatW S) j k
  have hui := clip_rowU_nonneg S t i
  have hφ := clip_phi_nonneg t ‖siteVec N i - siteVec N j‖
  have hh := clip_h_nonneg S i j
  have hh1 := clip_h_le_one S i j
  have hh' := clip_h_nonneg S j k
  have hm : min h h' ≤ h' := min_le_right _ _
  have hm0 : 0 ≤ min h h' := le_min hh hh'
  set X := ui + 8 * h * (φ + uj) + 2 * min h h'
  set Y := uj + h'
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hLT : clipLT S ϑ i j k t = Real.log (1 + X / ϑ) := rfl
  have hLe : clipEntry S ϑ j k (wQ (scatW S) j k) = Real.log (1 + Y / ϑ) := rfl
  set qa := ui / uj
  set qb := φ / uj
  have hqa : 0 ≤ qa := by positivity
  have hqb : 0 ≤ qb := by positivity
  have hXY : ϑ + X ≤ (ϑ + Y) * (8 + (qa + 8 * qb)) := by
    have e1 : uj * qa = ui := by simp only [qa]; field_simp
    have e2 : uj * qb = φ := by simp only [qb]; field_simp
    have h1 : 8 * h * (φ + uj) ≤ 8 * (φ + uj) := by
      have : 0 ≤ φ + uj := by positivity
      nlinarith
    have h2 : (ϑ + Y) * (qa + 8 * qb) ≥ uj * (qa + 8 * qb) :=
      mul_le_mul_of_nonneg_right (by simp only [Y]; linarith) (by positivity)
    nlinarith
  rw [hLT, hLe, clip_log_split hϑ hX, clip_log_split hϑ hY]
  have hlog : Real.log (ϑ + X) ≤ Real.log (ϑ + Y) + Real.log (8 + (qa + 8 * qb)) := by
    rw [← Real.log_mul (by linarith) (by positivity)]
    exact Real.log_le_log (by linarith) hXY
  have h8 : Real.log (8 + (qa + 8 * qb)) ≤ Real.log 8 + (qa + 8 * qb) / 8 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (8 + (qa + 8 * qb)) / 8)
    rw [Real.log_div (by positivity) (by norm_num)] at this
    linarith
  have e : ui / (8 * uj) = qa / 8 := by simp only [qa]; field_simp
  rw [e]
  linarith

/-- The strengthened bound of §43.3.7 on a counted pair: `𝓛_{jik}(t) − L_{jk} ≤ C_a − ℓ` when
`h_{ij} ≤ ϑ`, `u_i(t) ≤ 2ϑ/a` and `u_j(t) ≥ a/4`. -/
private theorem clip_LT_entry_gain {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ a : ℝ}
    (hϑ : 0 < ϑ) (ha : 0 < a) (i j k : Site N)
    (hh : wH (scatW S) i j ≤ ϑ)
    (hui : rowU S ‖siteVec N j - siteVec N k‖ i ≤ 2 / a * ϑ)
    (huj : a / 4 ≤ rowU S ‖siteVec N j - siteVec N k‖ j) :
    clipLT S ϑ i j k ‖siteVec N j - siteVec N k‖ - clipEntry S ϑ j k (wQ (scatW S) j k) ≤
      Real.log ((19 + 2 / a) * (4 / a)) - Real.log ϑ⁻¹ := by
  set t := ‖siteVec N j - siteVec N k‖
  set ui := rowU S t i
  set uj := rowU S t j
  set φ := phiR t ‖siteVec N i - siteVec N j‖
  set h := wH (scatW S) i j
  set h' := wH (scatW S) j k
  have hui0 := clip_rowU_nonneg S t i
  have huj0 := clip_rowU_nonneg S t j
  have huj1 := clip_rowU_le_one S t j
  have hφ := clip_phi_nonneg t ‖siteVec N i - siteVec N j‖
  have hφ1 := clip_phi_le_one t ‖siteVec N i - siteVec N j‖
  have hh0 := clip_h_nonneg S i j
  have hh' := clip_h_nonneg S j k
  have hm : min h h' ≤ h := min_le_left _ _
  have hm0 : 0 ≤ min h h' := le_min hh0 hh'
  set X := ui + 8 * h * (φ + uj) + 2 * min h h'
  set Y := uj + h'
  have hX : 0 ≤ X := by positivity
  have hLT : clipLT S ϑ i j k t = Real.log (1 + X / ϑ) := rfl
  have hLe : clipEntry S ϑ j k (wQ (scatW S) j k) = Real.log (1 + Y / ϑ) := rfl
  have hXb : X ≤ ϑ * (18 + 2 / a) := by
    have : 8 * h * (φ + uj) ≤ 8 * ϑ * 2 := by
      have : φ + uj ≤ 2 := by linarith
      have : 0 ≤ φ + uj := by positivity
      nlinarith
    have : 2 / a * ϑ = ϑ * (2 / a) := by ring
    nlinarith
  have hL1 : Real.log (1 + X / ϑ) ≤ Real.log (19 + 2 / a) := by
    refine Real.log_le_log (by positivity) ?_
    have : X / ϑ ≤ 18 + 2 / a := by rw [div_le_iff₀ hϑ]; linarith
    linarith
  have hL2 : Real.log (a / 4) + Real.log ϑ⁻¹ ≤ Real.log (1 + Y / ϑ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : a / 4 * ϑ⁻¹ ≤ Y / ϑ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by simp only [Y]; linarith) hϑ.le
    have : 0 ≤ Y / ϑ := by positivity
    linarith
  have hC : Real.log ((19 + 2 / a) * (4 / a)) = Real.log (19 + 2 / a) - Real.log (a / 4) := by
    rw [Real.log_mul (by positivity) (by positivity),
      show (4 : ℝ) / a = (a / 4)⁻¹ by field_simp, Real.log_inv]
    ring
  rw [hLT, hLe, hC]
  linarith

/-- (43.36) and the gain of §43.3.7 on one pair `(j, i)`: the transfer to the second leg
`Σ_k P_{jk} w(t)(𝓛_{jik}(t) − L_{jk})`, plus `c ℓ w(r_{ij})` on a counted pair, is at most
`C_d w(r_{ij}) + (C_d/8) E_i + C' E_j`, given the two lines of (43.27) at row `j` with
constant `C_d`. -/
private theorem clip_gain_pair {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) {β : ℝ} {ψ : ℝ → ℝ}
    (hβ2 : β ≤ Real.log 2 / 4) (hψ : IsLogLip β ψ) (bs : ℝ) {a C₀ Cd : ℝ} (ha : 0 < a)
    (hC₀ : 0 < C₀) (cl : ℝ) (R : Site N → ℝ) (hR : ∀ j, 0 < R j) (j i : Site N)
    (hd1 : ∑ k ∈ Finset.univ.filter (fun k => 0 < ‖siteVec N j - siteVec N k‖),
        scatP S j k * profU ψ bs ‖siteVec N j - siteVec N k‖ *
          phiR ‖siteVec N j - siteVec N k‖ ‖siteVec N i - siteVec N j‖ /
          rowU S ‖siteVec N j - siteVec N k‖ j ≤ Cd * profU ψ bs ‖siteVec N i - siteVec N j‖)
    (hd3 : ∑ k ∈ Finset.univ.filter (fun k => 0 < ‖siteVec N j - siteVec N k‖),
        scatP S j k * profU ψ bs ‖siteVec N j - siteVec N k‖ *
          rowU S ‖siteVec N j - siteVec N k‖ i / rowU S ‖siteVec N j - siteVec N k‖ j ≤
        Cd * ∑ k, scatP S i k * profU ψ bs ‖siteVec N i - siteVec N k‖) :
    a / 4 * min 1 (a / (2 * C₀ ^ 2)) ^ 2 * Real.log ϑ⁻¹ *
        (if a ≤ rowQR (scatW S) (R j) j ∧ cl * R j ≤ ‖siteVec N i - siteVec N j‖ ∧
          ‖siteVec N i - siteVec N j‖ ≤ C₀ * R j ∧ rowQR (scatW S) (R j) i ≤ ϑ ∧
          wH (scatW S) i j ≤ ϑ then profU ψ bs ‖siteVec N i - siteVec N j‖ else 0) +
      ∑ k, scatP S j k * profU ψ bs ‖siteVec N j - siteVec N k‖ *
        (clipLT S ϑ i j k ‖siteVec N j - siteVec N k‖ - clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
      Cd * profU ψ bs ‖siteVec N i - siteVec N j‖ +
        Cd / 8 * ∑ k, scatP S i k * profU ψ bs ‖siteVec N i - siteVec N k‖ +
        max (Real.log 8) (Real.log ((19 + 2 / a) * (4 / a))) *
          ∑ k, scatP S j k * profU ψ bs ‖siteVec N j - siteVec N k‖ := by
  set w := profU ψ bs with hwdef
  set ℓ := Real.log ϑ⁻¹ with hℓdef
  have hℓ : 1 ≤ ℓ := clip_ell_ge hϑ hϑe
  set r := ‖siteVec N i - siteVec N j‖ with hrdef
  set tl : Site N → ℝ := fun k => ‖siteVec N j - siteVec N k‖ with htldef
  set Cs := Real.log ((19 + 2 / a) * (4 / a))
  set C' := max (Real.log 8) Cs
  set κ := min 1 (a / (2 * C₀ ^ 2))
  have hl8 : Real.log 8 ≤ C' := le_max_left _ _
  have hCs : Cs ≤ C' := le_max_right _ _
  have hw0 : ∀ v, 0 ≤ w v := clip_w_nonneg hψ bs
  have hwz : w 0 = 0 := clip_profU_zero ψ bs
  have hP := clip_P_nonneg S j
  set D1 : Site N → ℝ := fun k => if 0 < tl k then
    scatP S j k * w (tl k) * rowU S (tl k) i / rowU S (tl k) j else 0
  set D2 : Site N → ℝ := fun k => if 0 < tl k then
    scatP S j k * w (tl k) * phiR (tl k) r / rowU S (tl k) j else 0
  rw [Finset.sum_filter] at hd1 hd3
  have hD1 : ∑ k, D1 k ≤ Cd * ∑ k, scatP S i k * w ‖siteVec N i - siteVec N k‖ := hd3
  have hD2 : ∑ k, D2 k ≤ Cd * w r := hd1
  have hPk : ∀ k, scatP S j k ≤ ∑ l, (if tl k ≤ tl l then scatP S j l else 0) := fun k => by
    have := Finset.single_le_sum (f := fun l => if tl k ≤ tl l then scatP S j l else 0)
      (fun l _ => by split_ifs; exacts [hP l, le_rfl]) (Finset.mem_univ k)
    simpa using this
  -- the bound at one draw
  have hgen : ∀ k, scatP S j k * w (tl k) * (clipLT S ϑ i j k (tl k) -
      clipEntry S ϑ j k (wQ (scatW S) j k)) ≤ C' * (scatP S j k * w (tl k)) + D1 k / 8 + D2 k := by
    intro k
    by_cases ht : 0 < tl k
    · have hd1k : D1 k = scatP S j k * w (tl k) * rowU S (tl k) i / rowU S (tl k) j :=
        ite_eq_left ht
      have hd2k : D2 k = scatP S j k * w (tl k) * phiR (tl k) r / rowU S (tl k) j := ite_eq_left ht
      rcases (hP k).eq_or_lt with hP0 | hPpos
      · rw [hd1k, hd2k, ← hP0]; simp
      have huj : 0 < rowU S (tl k) j :=
        hPpos.trans_le ((hPk k).trans (clip_tail_le_rowU S ht j))
      have hb := clip_LT_entry S hϑ i j k huj
      have hpw : 0 ≤ scatP S j k * w (tl k) := mul_nonneg (hP k) (hw0 _)
      rw [hd1k, hd2k]
      calc scatP S j k * w (tl k) * (clipLT S ϑ i j k (tl k) -
            clipEntry S ϑ j k (wQ (scatW S) j k))
          ≤ scatP S j k * w (tl k) * (C' + rowU S (tl k) i / (8 * rowU S (tl k) j) +
              phiR (tl k) r / rowU S (tl k) j) :=
            mul_le_mul_of_nonneg_left (by linarith) hpw
        _ = _ := by field_simp
    · have h0 : tl k = 0 := le_antisymm (not_lt.mp ht) (norm_nonneg _)
      have hd1k : D1 k = 0 := ite_eq_right ht
      have hd2k : D2 k = 0 := ite_eq_right ht
      rw [hd1k, hd2k, h0, hwz]; simp
  have hEj : ∑ k, C' * (scatP S j k * w (tl k)) =
      C' * ∑ k, scatP S j k * w ‖siteVec N j - siteVec N k‖ := by rw [Finset.mul_sum]
  by_cases hc : a ≤ rowQR (scatW S) (R j) j ∧ cl * R j ≤ r ∧ r ≤ C₀ * R j ∧
      rowQR (scatW S) (R j) i ≤ ϑ ∧ wH (scatW S) i j ≤ ϑ
  · rw [ite_eq_left hc]
    obtain ⟨hqj, -, hrR, hqi, hhij⟩ := hc
    have hRj := hR j
    have ha1 : a ≤ 1 := by
      refine hqj.trans ?_
      refine (Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hP k)
        (min_le_left 1 _)).trans (clip_P_sum_le S j)
    set tail : Site N → ℝ := fun k => ∑ l, (if tl k ≤ tl l then scatP S j l else 0)
    set G : Site N → ℝ := fun k => if a / 2 * R j ^ 2 ≤ tl k ^ 2 ∧ a / 4 ≤ tail k then
      scatP S j k * w (tl k) else 0
    have hgain : ∀ k, scatP S j k * w (tl k) * (clipLT S ϑ i j k (tl k) -
        clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
          C' * (scatP S j k * w (tl k)) + D1 k / 8 + D2 k - ℓ * G k := by
      intro k
      by_cases hg : a / 2 * R j ^ 2 ≤ tl k ^ 2 ∧ a / 4 ≤ tail k
      · have hGk : G k = scatP S j k * w (tl k) := ite_eq_left hg
        obtain ⟨hg1, hg2⟩ := hg
        have ht : 0 < tl k := by
          have : 0 < tl k ^ 2 := lt_of_lt_of_le (by positivity) hg1
          exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)
        have huj : a / 4 ≤ rowU S (tl k) j := hg2.trans (clip_tail_le_rowU S ht j)
        have huj0 : 0 < rowU S (tl k) j := lt_of_lt_of_le (by positivity) huj
        have hui : rowU S (tl k) i ≤ 2 / a * ϑ :=
          (clip_rowU_le_rowQR S ha (by linarith) hRj ht hg1 i).trans
            (mul_le_mul_of_nonneg_left hqi (by positivity))
        have hb := clip_LT_entry_gain S hϑ ha i j k hhij hui huj
        have hd1k : D1 k = scatP S j k * w (tl k) * rowU S (tl k) i / rowU S (tl k) j :=
          ite_eq_left ht
        have hd2k : D2 k = scatP S j k * w (tl k) * phiR (tl k) r / rowU S (tl k) j :=
          ite_eq_left ht
        have hpw : 0 ≤ scatP S j k * w (tl k) := mul_nonneg (hP k) (hw0 _)
        have hq1 : 0 ≤ rowU S (tl k) i / (8 * rowU S (tl k) j) := by
          have := clip_rowU_nonneg S (tl k) i; positivity
        have hq2 : 0 ≤ phiR (tl k) r / rowU S (tl k) j := by
          have := clip_phi_nonneg (tl k) r; positivity
        rw [hGk, hd1k, hd2k]
        calc scatP S j k * w (tl k) * (clipLT S ϑ i j k (tl k) -
              clipEntry S ϑ j k (wQ (scatW S) j k))
            ≤ scatP S j k * w (tl k) * (C' + rowU S (tl k) i / (8 * rowU S (tl k) j) +
                phiR (tl k) r / rowU S (tl k) j - ℓ) :=
              mul_le_mul_of_nonneg_left (by linarith) hpw
          _ = _ := by field_simp
      · have hGk : G k = 0 := ite_eq_right hg
        rw [hGk, mul_zero, sub_zero]
        exact hgen k
    have hmass := clip_good_mass (scatP S j) tl hP (clip_P_sum_le S j) ha hRj hqj
    have hGsum : a / 4 * κ ^ 2 * w r ≤ ∑ k, G k := by
      have hθ : 0 < a / (2 * C₀ ^ 2) := by positivity
      have hκ : ∀ k, (a / 2 * R j ^ 2 ≤ tl k ^ 2 ∧ a / 4 ≤ tail k) →
          κ ^ 2 * w r ≤ w (tl k) := by
        rintro k ⟨hg1, -⟩
        have ht : 0 < tl k := by
          have : 0 < tl k ^ 2 := lt_of_lt_of_le (by positivity) hg1
          exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)
        refine clip_w_ratio hψ hβ2 bs ht hθ ?_
        have hr2 : r ^ 2 ≤ C₀ ^ 2 * R j ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hrR 2
        calc a / (2 * C₀ ^ 2) * r ^ 2 ≤ a / (2 * C₀ ^ 2) * (C₀ ^ 2 * R j ^ 2) :=
              mul_le_mul_of_nonneg_left hr2 hθ.le
          _ = a / 2 * R j ^ 2 := by field_simp
          _ ≤ tl k ^ 2 := hg1
      have hκ0 : 0 ≤ κ ^ 2 * w r := mul_nonneg (sq_nonneg _) (hw0 _)
      calc a / 4 * κ ^ 2 * w r = κ ^ 2 * w r * (a / 4) := by ring
        _ ≤ κ ^ 2 * w r * ∑ k, (if a / 2 * R j ^ 2 ≤ tl k ^ 2 ∧ a / 4 ≤ tail k then
              scatP S j k else 0) := mul_le_mul_of_nonneg_left hmass hκ0
        _ = ∑ k, (if a / 2 * R j ^ 2 ≤ tl k ^ 2 ∧ a / 4 ≤ tail k then
              scatP S j k * (κ ^ 2 * w r) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
        _ ≤ ∑ k, G k := by
            refine Finset.sum_le_sum fun k _ => ?_
            simp only [G]
            split_ifs with hg
            · exact mul_le_mul_of_nonneg_left (hκ k hg) (hP k)
            · exact le_rfl
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hgain k
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hEj,
      ← Finset.sum_div, ← Finset.mul_sum] at hsum
    have hℓ0 : 0 ≤ ℓ := by linarith
    have := mul_le_mul_of_nonneg_left hGsum hℓ0
    have e : a / 4 * κ ^ 2 * ℓ * w r = ℓ * (a / 4 * κ ^ 2 * w r) := by ring
    linarith
  · rw [ite_eq_right hc, mul_zero, zero_add]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hgen k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hEj, ← Finset.sum_div] at hsum
    linarith

/-- (43.36) and the gain of §43.3.7, pointwise in the radii: the
transfer to the second leg, `Σ_{jik} g_j W_{ij} P_{jk} w(t)(𝓛_{jik}(t) − L_{jk})`, plus
`c ℓ 𝒲_ϑ` is at most `C_a Σ_{ji} g_j W_{ij}(w(r_{ij}) + E_i + E_j)`. -/
theorem clip_gain (a C₀ : ℝ) (ha : 0 < a) (hC₀ : 0 < C₀) :
    ∃ Ca c : ℝ, 0 < Ca ∧ 0 < c ∧ ∀ (N : ℕ) [NeZero N] (S : Matrix (Site N) (Site N) ℂ),
      Sᵀ = S → ∀ (g : Site N → ℝ), (∀ j, 0 ≤ g j) → ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ Real.exp (-1) →
    ∀ (β : ℝ) (ψ : ℝ → ℝ) (bs : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
    ∀ (cl : ℝ) (R : Site N → ℝ), (∀ j, 0 < R j) →
      let r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖
      let wt := profU ψ bs
      let E : Site N → ℝ := fun i => (∑ k, scatP S i k * wt (r i k))
      c * Real.log ϑ⁻¹ * clipWeak S g R ψ bs a cl C₀ ϑ +
          ∑ j, ∑ i, ∑ k, g j * scatW S i j * scatP S j k * wt (r j k) *
            (clipLT S ϑ i j k (r j k) - clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
        Ca * ∑ j, ∑ i, g j * scatW S i j * (wt (r i j) + E i + E j) := by
  obtain ⟨Cd, hCd, hdy⟩ := dyadic_sums
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  set C' := max (Real.log 8) (Real.log ((19 + 2 / a) * (4 / a)))
  have hC' : 0 ≤ C' := hl8.le.trans (le_max_left _ _)
  refine ⟨Cd + C', a / 4 * min 1 (a / (2 * C₀ ^ 2)) ^ 2, by linarith,
    mul_pos (by positivity) (pow_pos (lt_min one_pos (by positivity)) 2),
    fun N _ S hS g hg ϑ hϑ hϑe β ψ bs hβ hβ2 hψ cl R hR => ?_⟩
  intro r wt E
  set c := a / 4 * min 1 (a / (2 * C₀ ^ 2)) ^ 2
  set ℓ := Real.log ϑ⁻¹
  have hw0 : ∀ v, 0 ≤ wt v := clip_w_nonneg hψ bs
  have hE0 : ∀ i, 0 ≤ E i := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (clip_P_nonneg S i k) (hw0 _)
  have hpair : ∀ j i, c * ℓ * (if a ≤ rowQR (scatW S) (R j) j ∧ cl * R j ≤ r i j ∧
        r i j ≤ C₀ * R j ∧ rowQR (scatW S) (R j) i ≤ ϑ ∧ wH (scatW S) i j ≤ ϑ then
          wt (r i j) else 0) +
        ∑ k, scatP S j k * wt (r j k) *
          (clipLT S ϑ i j k (r j k) - clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
      (Cd + C') * (wt (r i j) + E i + E j) := fun j i => by
    obtain ⟨hd1, -, -⟩ := hdy N β ψ bs hβ hβ2 hψ S j i
    obtain ⟨-, -, hd3⟩ := hdy N β ψ bs hβ hβ2 hψ S j i
    have h := clip_gain_pair S hϑ hϑe hβ2 hψ bs ha hC₀ cl R hR j i
      (hd1 ‖siteVec N i - siteVec N j‖ (norm_nonneg _)) hd3
    have hd : Cd / 8 * E i ≤ Cd * E i := by
      have := mul_nonneg hCd.le (hE0 i); linarith
    have : Cd * wt (r i j) + Cd / 8 * E i + C' * E j ≤ (Cd + C') * (wt (r i j) + E i + E j) := by
      have := mul_nonneg hC' (hw0 (r i j))
      have := mul_nonneg hC' (hE0 i)
      have := mul_nonneg hCd.le (hE0 j)
      nlinarith
    exact h.trans (by linarith)
  have hlhs : c * ℓ * clipWeak S g R ψ bs a cl C₀ ϑ +
      ∑ j, ∑ i, ∑ k, g j * scatW S i j * scatP S j k * wt (r j k) *
        (clipLT S ϑ i j k (r j k) - clipEntry S ϑ j k (wQ (scatW S) j k)) =
      ∑ j, ∑ i, g j * scatW S i j * (c * ℓ * (if a ≤ rowQR (scatW S) (R j) j ∧
        cl * R j ≤ r i j ∧ r i j ≤ C₀ * R j ∧ rowQR (scatW S) (R j) i ≤ ϑ ∧
        wH (scatW S) i j ≤ ϑ then wt (r i j) else 0) +
        ∑ k, scatP S j k * wt (r j k) *
          (clipLT S ϑ i j k (r j k) - clipEntry S ϑ j k (wQ (scatW S) j k))) := by
    unfold clipWeak
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · simp only [r, wt]
      rw [clip_W_symm hS j i]
      split_ifs <;> ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hgW : 0 ≤ g j * scatW S i j := mul_nonneg (hg j) (clip_W_nonneg S i j)
  calc g j * scatW S i j * (c * ℓ * _ + _)
      ≤ g j * scatW S i j * ((Cd + C') * (wt (r i j) + E i + E j)) :=
        mul_le_mul_of_nonneg_left (hpair j i) hgW
    _ = _ := by ring

/-! ### The integrated transfer (43.37) -/

/-- `λ_R ≥ 0`. -/
private theorem clip_sphereLam_nonneg (N : ℕ) (R : ℝ) (x y : ℝ × ℝ) : 0 ≤ sphereLam N R x y := by
  unfold sphereLam lamRaw; positivity

/-- `P_n ≥ 0`. -/
private theorem clip_kerP_nonneg (N : ℕ) : ∀ (n : ℕ) (x z : ℝ × ℝ), 0 ≤ kerP N n x z
  | 0, x, z => clip_sphereLam_nonneg N 1 x z
  | n + 1, x, z => by
      simp only [kerP]
      exact integral_nonneg fun y =>
        mul_nonneg (clip_sphereLam_nonneg _ _ _ _) (clip_kerP_nonneg N n y z)

/-- `G_{m+1,y}(x) ≥ 0` for `g = λ_{L₀} ∗ π`. -/
private theorem clip_G_nonneg (N m : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)) (y x : ℝ × ℝ) :
    0 ≤ gKer N (m + 1) (clipG N L₀ π) y x := by
  simp only [gKer]
  refine integral_nonneg fun z => mul_nonneg ?_ (clip_kerP_nonneg N m z x)
  unfold clipG stageG
  exact integral_nonneg fun a => clip_sphereLam_nonneg _ _ _ _

/-- The pointwise transfer of §43.3.7 on one triangle `(j, i, k)` with weight
`ω g_j W_{ij} P_{jk}`: `L⁺` is replaced by `𝓛(z)` (the excess against `g_i w(z)` and
`|g_i − g_j| w(z)`), then (43.33), then `𝓛(r)` by `L_{ij}` by (43.34); what remains is the
second-leg term and the scalar-product term with `L_{ij}`. -/
private theorem clip_term {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ} (hS : Sᵀ = S)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) {β : ℝ} {ψ : ℝ → ℝ} (hβ : 0 < β)
    (hβ2 : β ≤ Real.log 2 / 4) (hψ : IsLogLip β ψ) (bs : ℝ) {CT : ℝ} (hCT : 0 ≤ CT)
    {om Gi Gj : ℝ} (hom0 : 0 ≤ om) (hom1 : om ≤ 1) (hGi : 0 ≤ Gi) (hGj : 0 ≤ Gj)
    (i j k : Site N)
    (htri : profU ψ bs ‖siteVec N i - siteVec N k‖ *
        clipLT S ϑ i j k ‖siteVec N i - siteVec N k‖ ≤
      profU ψ bs ‖siteVec N i - siteVec N j‖ * clipLT S ϑ i j k ‖siteVec N i - siteVec N j‖ +
        profU ψ bs ‖siteVec N j - siteVec N k‖ * clipLT S ϑ i j k ‖siteVec N j - siteVec N k‖ -
        2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
          profPsi ψ bs ‖siteVec N i - siteVec N j‖ *
          clipLT S ϑ i j k ‖siteVec N i - siteVec N j‖ +
        CT * (1 + β * Real.log ϑ⁻¹) *
          (profU ψ bs ‖siteVec N i - siteVec N j‖ + profU ψ bs ‖siteVec N j - siteVec N k‖)) :
    om * Gj * scatW S i j * scatP S j k *
        (profU ψ bs ‖siteVec N i - siteVec N k‖ * clipLplus S ϑ i j k -
          profU ψ bs ‖siteVec N i - siteVec N j‖ * clipEntry S ϑ i j (wQ (scatW S) i j) -
          profU ψ bs ‖siteVec N j - siteVec N k‖ * clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
      scatW S i j * scatP S j k * (Gi * profU ψ bs ‖siteVec N i - siteVec N k‖) *
          (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
            Real.posLog (wH (scatW S) i k / wH (scatW S) j k)) +
        (59 + CT * (1 + β * Real.log ϑ⁻¹)) * (Gj * scatW S i j * scatP S j k *
          (profU ψ bs ‖siteVec N i - siteVec N j‖ + profU ψ bs ‖siteVec N j - siteVec N k‖)) +
        (Real.log ϑ⁻¹ + 2) * (scatW S i j * scatP S j k * |Gi - Gj| *
          profU ψ bs ‖siteVec N i - siteVec N k‖) +
        om * Gj * scatW S i j * scatP S j k * profU ψ bs ‖siteVec N j - siteVec N k‖ *
          (clipLT S ϑ i j k ‖siteVec N j - siteVec N k‖ - clipEntry S ϑ j k (wQ (scatW S) j k)) +
        om * Gj * scatW S i j * scatP S j k *
          (-2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
            profPsi ψ bs ‖siteVec N i - siteVec N j‖ * clipEntry S ϑ i j (wQ (scatW S) i j)) := by
  obtain ⟨-, -, hL3, hL4⟩ := clipLT_bounds S hϑ hϑe i j k
  have hℓ : 1 ≤ Real.log ϑ⁻¹ := clip_ell_ge hϑ hϑe
  set ℓ := Real.log ϑ⁻¹ with hℓdef
  set r := ‖siteVec N i - siteVec N j‖ with hrdef
  set t := ‖siteVec N j - siteVec N k‖ with htdef
  set z := ‖siteVec N i - siteVec N k‖ with hzdef
  set p := @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) with hpdef
  have hwr := clip_w_nonneg hψ bs r
  have hwt := clip_w_nonneg hψ bs t
  have hwz := clip_w_nonneg hψ bs z
  have hψr := clip_psi_nonneg hψ bs r
  set w := profU ψ bs with hwdef
  set L := clipLT S ϑ i j k with hLdef
  set Lp := clipLplus S ϑ i j k
  set Lij := clipEntry S ϑ i j (wQ (scatW S) i j)
  set Ljk := clipEntry S ϑ j k (wQ (scatW S) j k)
  set ψr := profPsi ψ bs r
  have hW := clip_W_nonneg S i j
  have hP := clip_P_nonneg S j k
  set W := scatW S i j with hWdef
  set P := scatP S j k with hPdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht' : ‖siteVec N k - siteVec N j‖ = t := norm_sub_rev _ _
  have hp : |p| ≤ r * t := by
    have := abs_real_inner_le_norm (siteVec N i - siteVec N j) (siteVec N k - siteVec N j)
    rwa [ht'] at this
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl18 : Real.log 18 ≤ 17 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18); linarith
  have hβℓ : 0 ≤ β * ℓ := by positivity
  set lam := om * Gj * W * P with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlamG : lam ≤ Gj * W * P := by
    have : om * (Gj * W * P) ≤ 1 * (Gj * W * P) :=
      mul_le_mul_of_nonneg_right hom1 (by positivity)
    have e : lam = om * (Gj * W * P) := by rw [hlam]; ring
    linarith
  set X2 := Gj * W * P * (w r + w t) with hX2def
  have hX2 : 0 ≤ X2 := by positivity
  -- (43.33)
  have hA2 : lam * (w z * L z - (w r * L r + w t * L t - 2 * p * ψr * L r)) ≤
      CT * (1 + β * ℓ) * X2 := by
    have h1 : w z * L z - (w r * L r + w t * L t - 2 * p * ψr * L r) ≤
        CT * (1 + β * ℓ) * (w r + w t) := by linarith [htri]
    have hc : 0 ≤ CT * (1 + β * ℓ) * (w r + w t) := by positivity
    calc _ ≤ lam * (CT * (1 + β * ℓ) * (w r + w t)) := mul_le_mul_of_nonneg_left h1 hlam0
      _ ≤ Gj * W * P * (CT * (1 + β * ℓ) * (w r + w t)) :=
          mul_le_mul_of_nonneg_right hlamG hc
      _ = _ := by rw [hX2def]; ring
  -- (43.34): `𝓛(r)` against `L_{ij}`
  have hA34 : w r * (L r - Lij) + -2 * p * ψr * (L r - Lij) ≤ 51 * (w r + w t) := by
    rcases hr0.eq_or_lt with h0 | h0
    · have e1 : w r = 0 := by rw [← h0]; exact clip_profU_zero ψ bs
      have e2 : ψr = 0 := by
        simp only [ψr, profPsi]; rw [ite_eq_right (by rw [← h0]; exact lt_irrefl 0)]
      rw [e1, e2]; simp only [zero_mul, mul_zero, add_zero]; positivity
    · obtain ⟨h1, h2⟩ := hL3 h0
      have hd0 : 0 ≤ L r - Lij := by linarith
      have hd1 : L r - Lij ≤ 17 := by linarith
      have e3 : w r * (L r - Lij) ≤ w r * 17 := mul_le_mul_of_nonneg_left hd1 hwr
      have hrt := clip_rt_psi hψ hβ2 bs (t := t) hr0
      have e4 : -2 * p * ψr * (L r - Lij) ≤ 2 * (r * t * ψr * (L r - Lij)) := by
        have h5 : -p ≤ r * t := (neg_le_abs p).trans hp
        have hpos : 0 ≤ ψr * (L r - Lij) := mul_nonneg hψr hd0
        have := mul_le_mul_of_nonneg_right h5 hpos
        linarith
      have e5 : r * t * ψr * (L r - Lij) ≤ (w r + w t) * 17 :=
        mul_le_mul hrt hd1 hd0 (by positivity)
      linarith
  have hA34' : lam * (w r * (L r - Lij)) + lam * (-2 * p * ψr * (L r - Lij)) ≤ 51 * X2 := by
    rw [← mul_add]
    calc _ ≤ lam * (51 * (w r + w t)) := mul_le_mul_of_nonneg_left hA34 hlam0
      _ ≤ Gj * W * P * (51 * (w r + w t)) := mul_le_mul_of_nonneg_right hlamG (by positivity)
      _ = _ := by rw [hX2def]; ring
  -- the excess of `L⁺` over `𝓛(z)`
  set pl1 := Real.posLog (wH (scatW S) i k / wH (scatW S) i j)
  set pl2 := Real.posLog (wH (scatW S) i k / wH (scatW S) j k)
  have hpl1 : 0 ≤ pl1 := Real.posLog_nonneg
  have hpl2 : 0 ≤ pl2 := Real.posLog_nonneg
  set X1 := W * P * (Gi * w z) * (pl1 + pl2) with hX1def
  set X3 := W * P * |Gi - Gj| * w z with hX3def
  have hab := abs_nonneg (Gi - Gj)
  have hX1 : 0 ≤ X1 := by positivity
  have hX3 : 0 ≤ X3 := by positivity
  have hA1 : lam * (w z * (Lp - L z)) ≤ X1 + 8 * X2 + (ℓ + 2) * X3 := by
    by_cases hpos : 0 < W ∧ 0 < P
    · obtain ⟨hW', hP'⟩ := hpos
      have hjk : 0 < scatW S j k := clip_W_pos_of_P S hP'
      have hh1 : 0 < wH (scatW S) i j :=
        clip_h_pos S hW' (by rw [← clip_W_symm hS i j]; exact hW')
      have hh2 : 0 < wH (scatW S) j k :=
        clip_h_pos S hjk (by rw [← clip_W_symm hS j k]; exact hjk)
      have hex := hL4 hh1 hh2
      set Ep := min (ℓ + Real.log 2) (Real.log 2 + pl1 + pl2)
      have hE1 : Ep ≤ ℓ + Real.log 2 := min_le_left _ _
      have hE2 : Ep ≤ Real.log 2 + pl1 + pl2 := min_le_right _ _
      have hEp0 : 0 ≤ Ep := le_min (by linarith) (by linarith)
      have hzrt : z ≤ r + t := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hwz8 := clip_w_tri hψ hβ2 bs hzrt
      have hGj' : Gj ≤ Gi + |Gi - Gj| := by have := neg_abs_le (Gi - Gj); linarith
      have hGi' : Gi ≤ Gj + |Gi - Gj| := by have := le_abs_self (Gi - Gj); linarith
      have core : Gj * (w z * Ep) ≤ Gi * w z * (pl1 + pl2) + 8 * (Gj * (w r + w t)) +
          (ℓ + 2) * (|Gi - Gj| * w z) := by
        have s1 : Gj * (w z * Ep) ≤ (Gi + |Gi - Gj|) * (w z * Ep) :=
          mul_le_mul_of_nonneg_right hGj' (by positivity)
        have s2 : Gi * (w z * Ep) ≤ Gi * (w z * (Real.log 2 + pl1 + pl2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE2 hwz) hGi
        have s3 : |Gi - Gj| * (w z * Ep) ≤ |Gi - Gj| * (w z * (ℓ + Real.log 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE1 hwz) hab
        have s4 : Gi * w z * Real.log 2 ≤ Gi * w z * 1 :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
        have s5 : Gi * w z ≤ (Gj + |Gi - Gj|) * w z := mul_le_mul_of_nonneg_right hGi' hwz
        have s6 : Gj * w z ≤ Gj * (8 * (w r + w t)) := mul_le_mul_of_nonneg_left hwz8 hGj
        have s7 : |Gi - Gj| * w z * Real.log 2 ≤ |Gi - Gj| * w z * 1 :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
        linarith
      calc lam * (w z * (Lp - L z)) ≤ lam * (w z * Ep) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex hwz) hlam0
        _ ≤ Gj * W * P * (w z * Ep) := mul_le_mul_of_nonneg_right hlamG (by positivity)
        _ = W * P * (Gj * (w z * Ep)) := by ring
        _ ≤ W * P * (Gi * w z * (pl1 + pl2) + 8 * (Gj * (w r + w t)) +
              (ℓ + 2) * (|Gi - Gj| * w z)) := mul_le_mul_of_nonneg_left core (by positivity)
        _ = X1 + 8 * X2 + (ℓ + 2) * X3 := by rw [hX1def, hX2def, hX3def]; ring
    · have hWP : W * P = 0 := by
        rcases not_and_or.mp hpos with h | h
        · rw [le_antisymm (not_lt.mp h) hW, zero_mul]
        · rw [le_antisymm (not_lt.mp h) hP, mul_zero]
      have e : lam = om * Gj * (W * P) := by rw [hlam]; ring
      rw [e, hWP, mul_zero, zero_mul]
      positivity
  have key : lam * (w z * Lp - w r * Lij - w t * Ljk) =
      lam * (w z * (Lp - L z)) + lam * (w z * L z - (w r * L r + w t * L t - 2 * p * ψr * L r)) +
      lam * (w r * (L r - Lij)) + lam * (-2 * p * ψr * (L r - Lij)) +
      lam * w t * (L t - Ljk) + lam * (-2 * p * ψr * Lij) := by ring
  rw [key]
  have e59 : (59 + CT * (1 + β * ℓ)) * X2 = 8 * X2 + CT * (1 + β * ℓ) * X2 + 51 * X2 := by ring
  rw [e59]
  linarith

/-- The final count of constants in (43.37): the five pieces of the pointwise transfer
summed over the triangles, against `D_w`, the spatial error and the square-root term. -/
private theorem clip_assemble {ℓ βℓ CT Cg CK Dw A B Cc Q cg Wk T S1 S2 S3 S5 S6 X5 : ℝ}
    (hℓ : 1 ≤ ℓ) (hβℓ : 0 ≤ βℓ) (hCT : 0 ≤ CT) (hCg : 0 ≤ Cg) (hCK : 0 ≤ CK) (hDw : 0 ≤ Dw)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ Cc) (hQ : 0 ≤ Q)
    (hT : T ≤ S1 + (59 + CT * (1 + βℓ)) * S2 + (ℓ + 2) * S3 + S5 + S6)
    (h1 : S1 ≤ 2 * Dw) (h2 : S2 ≤ 2 * Dw) (h3 : S3 ≤ B) (h5 : cg * ℓ * Wk + S5 ≤ Cg * X5)
    (h5' : X5 ≤ 3 * Dw + Cc) (h6 : S6 ≤ 8 * ℓ * (CK * Q + CK * A)) :
    T ≤ -(cg * ℓ * Wk) + (122 + 2 * CT + 3 * Cg) * (1 + βℓ) * Dw +
      (3 + Cg + 8 * CK) * ℓ * (Q + (A + B + Cc)) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have p1 : (59 + CT * (1 + βℓ)) * S2 ≤ (59 + CT * (1 + βℓ)) * (2 * Dw) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have p2 : (ℓ + 2) * S3 ≤ (ℓ + 2) * B := mul_le_mul_of_nonneg_left h3 (by linarith)
  have p3 : Cg * X5 ≤ Cg * (3 * Dw + Cc) := mul_le_mul_of_nonneg_left h5' hCg
  have q1 : 0 ≤ βℓ * Dw := mul_nonneg hβℓ hDw
  have q2 : 0 ≤ Cg * (βℓ * Dw) := mul_nonneg hCg q1
  have q3 : B ≤ ℓ * B := le_mul_of_one_le_left hB hℓ
  have q4 : Cg * Cc ≤ Cg * (ℓ * Cc) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hC hℓ) hCg
  have r1 : 0 ≤ ℓ * Q := mul_nonneg hℓ0 hQ
  have r2 : 0 ≤ ℓ * A := mul_nonneg hℓ0 hA
  have r3 : 0 ≤ ℓ * Cc := mul_nonneg hℓ0 hC
  have r4 : 0 ≤ Cg * (ℓ * Q) := mul_nonneg hCg r1
  have r5 : 0 ≤ Cg * (ℓ * A) := mul_nonneg hCg r2
  have r6 : 0 ≤ Cg * (ℓ * B) := mul_nonneg hCg (mul_nonneg hℓ0 hB)
  have r7 : 0 ≤ CK * (ℓ * B) := mul_nonneg hCK (mul_nonneg hℓ0 hB)
  have r8 : 0 ≤ CK * (ℓ * Cc) := mul_nonneg hCK r3
  have r9 : 0 ≤ ℓ * B := mul_nonneg hℓ0 hB
  linarith

/-- (43.37) at a fixed matrix and centre, pointwise in the radii: the transfer sum of
(43.29) with the weights `ω_j g_j` is at most `−c ℓ 𝒲_ϑ` (weights `ω_j g_j`) plus
`C_a(1 + βℓ) D_w + C ℓ (√(D_w Z'_{ψ,≥}) + spatial error)`. -/
theorem clip_transfer (a C₀ : ℝ) (ha : 0 < a) (hC₀ : 0 < C₀) :
    ∃ C Ca c : ℝ, 0 < C ∧ 0 < Ca ∧ 0 < c ∧ ∀ (N m : ℕ) [NeZero N] (L₀ : ℝ)
      (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ → L₀ ≤ N →
    ∀ (S : Matrix (Site N) (Site N) ℂ), Sᵀ = S →
    ∀ (ω : Site N → ℝ), (∀ j, 0 ≤ ω j ∧ ω j ≤ 1) → ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ Real.exp (-1) →
    ∀ (β : ℝ) (b ψ rs : ℝ → ℝ) (s Δ : ℝ), 0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
      0 < rs s →
      (∀ r, 0 < r → ψ (Real.logb 2 r - b s) * (min 1 (r / 2 ^ m) + min 1 (rs s / r)) ≤ Δ) →
    ∀ (cl : ℝ) (R : Site N → ℝ), (∀ j, 0 < R j) → ∀ y : ℝ × ℝ,
      let g := clipG N L₀ π
      let G : ℝ × ℝ → Site N → ℝ := fun yc i => gKer N (m + 1) g yc (siteEmb i)
      let r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖
      let wt := profU ψ (b s)
      let ℓ := Real.log ϑ⁻¹
      let Dw := wEnergy S (oneWeight ψ b G s y)
      ∑ j, ∑ i, ∑ k, ω j * G y j * scatW S i j * scatP S j k *
          (wt (r i k) * clipLplus S ϑ i j k - wt (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j) -
            wt (r j k) * clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
        -(c * ℓ * clipWeak S (fun j => ω j * G y j) R ψ (b s) a cl C₀ ϑ) +
          Ca * (1 + β * ℓ) * Dw +
          C * ℓ * (Real.sqrt (Dw * clipZ N m g y S ψ (b s) (rs s)) +
            clipErr S ψ b G L₀ s Δ y) := by
  obtain ⟨CT, hCT, htri⟩ := clip_triangle
  obtain ⟨Cg, cg, hCg, hcg, hgain⟩ := clip_gain a C₀ ha hC₀
  obtain ⟨CK, hCK, hcent⟩ := centroid_tagged
  refine ⟨3 + Cg + 8 * CK, 122 + 2 * CT + 3 * Cg, cg, by positivity, by positivity, hcg,
    fun N m _ L₀ π hπ hmL hLN S hS ω hω ϑ hϑ hϑe β b ψ rs s Δ hβ hβ2 hψ hrs hΔ cl R hR y => ?_⟩
  intro g G r wt ℓ Dw
  have hℓ : 1 ≤ ℓ := clip_ell_ge hϑ hϑe
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hβℓ' : 0 ≤ β * ℓ := mul_nonneg hβ.le hℓ0
  have hG0 : ∀ i, 0 ≤ G y i := fun i => clip_G_nonneg N m L₀ π y (siteEmb i)
  have hw0 : ∀ v, 0 ≤ wt v := clip_w_nonneg hψ (b s)
  have hW := clip_W_nonneg S
  have hPn := clip_P_nonneg S
  set E : Site N → ℝ := fun i => ∑ k, scatP S i k * wt (r i k) with hEdef
  have hE0 : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun k _ => mul_nonneg (hPn i k) (hw0 _)
  have hΔ0 : 0 ≤ Δ := by
    have h := hΔ 1 one_pos
    have h1 : 0 ≤ min 1 (1 / (2 : ℝ) ^ m) := le_min zero_le_one (by positivity)
    have h2 : 0 ≤ min 1 (rs s / 1) := le_min zero_le_one (by rw [div_one]; exact hrs.le)
    exact le_trans (mul_nonneg (hψ.pos _).le (add_nonneg h1 h2)) h
  -- the three nonnegative parts of the spatial error
  set A := Δ * ∑ j, G y j * rowEn (scatW S) (siteVec N) j with hAdef
  set B := ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k *
    (|clipV ψ b G L₀ s y i k - G y j * wt (r i k)| + |clipV ψ b G L₀ s y i j - G y j * wt (r i j)| +
      |clipV ψ b G L₀ s y j k - G y j * wt (r j k)| +
      |G y i - G y j| * (wt (r i j) + wt (r j k) + wt (r i k))) with hBdef
  set Cc := ∑ i, ∑ j, scatW S i j * |G y i - G y j| * (E i + E j) with hCcdef
  have hsplit : clipErr S ψ b G L₀ s Δ y = A + B + Cc := rfl
  have hA0 : 0 ≤ A := mul_nonneg hΔ0 (Finset.sum_nonneg fun j _ => mul_nonneg (hG0 j)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hW j k) (sq_nonneg _)))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hW i j) (hPn j k)) (by
      have := hw0 (r i j); have := hw0 (r j k); have := hw0 (r i k); positivity)
  have hC0 : 0 ≤ Cc := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hW i j) (abs_nonneg _)) (add_nonneg (hE0 i) (hE0 j))
  have hDw : Dw = ∑ i, ∑ k, scatW S i k * (G y i * wt (r i k)) := rfl
  have hDw0 : 0 ≤ Dw := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hW i k) (mul_nonneg (hG0 i) (hw0 _))
  -- sums against `g_j W_{ij}`
  have hT1 : ∑ j, ∑ i, G y j * scatW S i j * wt (r i j) = Dw := by
    rw [hDw]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [clip_W_symm hS i j, show r i j = r j i from norm_sub_rev _ _]; ring
  have hT2 : ∑ j, ∑ i, G y j * scatW S i j * E j = Dw := by
    rw [hDw]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, clip_col_sum hS j, hEdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← clip_alpha_P S j k]; ring
  have hT3 : ∑ j, ∑ i, G y j * scatW S i j * E i ≤ Dw + Cc := by
    have h1 : ∑ j, ∑ i, G y j * scatW S i j * E i ≤
        ∑ j, ∑ i, (G y i * scatW S i j * E i + scatW S i j * |G y i - G y j| * E i) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      have hGj : G y j ≤ G y i + |G y i - G y j| := by
        have := neg_abs_le (G y i - G y j); linarith
      have := mul_le_mul_of_nonneg_right hGj (mul_nonneg (hW i j) (hE0 i))
      linarith
    have h2 : ∑ j, ∑ i, G y i * scatW S i j * E i = Dw := by
      rw [Finset.sum_comm, hDw]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      change G y i * scatAlpha S i * E i = _
      rw [hEdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← clip_alpha_P S i k]; ring
    have h3 : ∑ j, ∑ i, scatW S i j * |G y i - G y j| * E i ≤ Cc := by
      rw [Finset.sum_comm, hCcdef]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have := mul_nonneg (mul_nonneg (hW i j) (abs_nonneg (G y i - G y j))) (hE0 j)
      linarith
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    linarith
  have hX2 : ∑ j, ∑ i, ∑ k, G y j * scatW S i j * scatP S j k * (wt (r i j) + wt (r j k)) ≤
      2 * Dw := by
    have e : ∀ j i, ∑ k, G y j * scatW S i j * scatP S j k * (wt (r i j) + wt (r j k)) =
        G y j * scatW S i j * wt (r i j) * (∑ k, scatP S j k) + G y j * scatW S i j * E j := by
      intro j i
      rw [hEdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [e]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib, Finset.sum_add_distrib, hT2]
    have : ∑ j, ∑ i, G y j * scatW S i j * wt (r i j) * (∑ k, scatP S j k) ≤
        ∑ j, ∑ i, G y j * scatW S i j * wt (r i j) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hG0 j) (hW i j)) (hw0 _)) (clip_P_sum_le S j)
    linarith
  -- the triangle excess (41.7)
  have hX1 : ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * (G y i * wt (r i k)) *
      (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
        Real.posLog (wH (scatW S) i k / wH (scatW S) j k)) ≤ 2 * Dw := by
    have h := clip_triangle_excess (scatW S) (fun i k => G y i * wt (r i k)) hW
      (fun i k => clip_W_symm hS i k) (fun i k => mul_nonneg (hG0 i) (hw0 _))
    have e : ∀ j i k, scatW S i j * scatP S j k * (G y i * wt (r i k)) *
        (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
          Real.posLog (wH (scatW S) i k / wH (scatW S) j k)) =
        wAlpha (scatW S) j * wP (scatW S) j i * wP (scatW S) j k * (G y i * wt (r i k)) *
        (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
          Real.posLog (wH (scatW S) i k / wH (scatW S) j k)) := by
      intro j i k
      have h1 : wAlpha (scatW S) j * wP (scatW S) j i = scatW S i j := by
        rw [clip_W_symm hS i j]; exact clip_alpha_P S j i
      rw [h1]; rfl
    simp_rw [e]
    exact h
  -- the spatial part with `|g_i − g_j|`
  have hX3 : ∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * |G y i - G y j| * wt (r i k) ≤ B := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
      fun k _ => ?_
    have hWP := mul_nonneg (hW i j) (hPn j k)
    have := hw0 (r i j); have := hw0 (r j k); have := hw0 (r i k)
    have hab := abs_nonneg (G y i - G y j)
    have h1 : |G y i - G y j| * wt (r i k) ≤
        |clipV ψ b G L₀ s y i k - G y j * wt (r i k)| +
          |clipV ψ b G L₀ s y i j - G y j * wt (r i j)| +
          |clipV ψ b G L₀ s y j k - G y j * wt (r j k)| +
          |G y i - G y j| * (wt (r i j) + wt (r j k) + wt (r i k)) := by
      have := abs_nonneg (clipV ψ b G L₀ s y i k - G y j * wt (r i k))
      have := abs_nonneg (clipV ψ b G L₀ s y i j - G y j * wt (r i j))
      have := abs_nonneg (clipV ψ b G L₀ s y j k - G y j * wt (r j k))
      nlinarith
    calc scatW S i j * scatP S j k * |G y i - G y j| * wt (r i k) =
        scatW S i j * scatP S j k * (|G y i - G y j| * wt (r i k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hWP
  -- the second leg and the gain
  have hX5 := hgain N S hS (fun j => ω j * G y j) (fun j => mul_nonneg (hω j).1 (hG0 j)) ϑ hϑ
    hϑe β ψ (b s) hβ hβ2 hψ cl R hR
  have hX5' : ∑ j, ∑ i, (fun j => ω j * G y j) j * scatW S i j *
      (wt (r i j) + E i + E j) ≤ 3 * Dw + Cc := by
    have h1 : ∑ j, ∑ i, (fun j => ω j * G y j) j * scatW S i j * (wt (r i j) + E i + E j) ≤
        ∑ j, ∑ i, (G y j * scatW S i j * wt (r i j) + G y j * scatW S i j * E i +
          G y j * scatW S i j * E j) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      have hγ : ω j * G y j ≤ G y j := by
        have := mul_le_mul_of_nonneg_right (hω j).2 (hG0 j); linarith
      have hc : 0 ≤ scatW S i j * (wt (r i j) + E i + E j) :=
        mul_nonneg (hW i j) (by have := hw0 (r i j); have := hE0 i; have := hE0 j; positivity)
      have := mul_le_mul_of_nonneg_right hγ hc
      simp only
      linarith
    simp only [Finset.sum_add_distrib] at h1
    linarith
  -- the scalar-product term and (43.24)
  have hcent' := hcent N m L₀ π hπ hmL hLN S ψ (b s) (rs s) Δ (fun v => (hψ.pos v).le) hrs hΔ y
  have hX6 : ∑ j, ∑ i, ∑ k, ω j * G y j * scatW S i j * scatP S j k *
      (-2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
        profPsi ψ (b s) (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j)) ≤
      8 * ℓ * (CK * Real.sqrt (Dw * clipZ N m g y S ψ (b s) (rs s)) + CK * A) := by
    have hrow : ∀ j i, ∑ k, ω j * G y j * scatW S i j * scatP S j k *
        (-2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
          profPsi ψ (b s) (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j)) ≤
        8 * ℓ * (G y j * scatW S j i * r i j * profPsi ψ (b s) (r i j) *
          ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖) := by
      intro j i
      set M := ∑ k, scatP S j k • (siteVec N k - siteVec N j)
      have hinner : @inner ℝ _ _ (siteVec N i - siteVec N j) M =
          ∑ k, scatP S j k * @inner ℝ _ _ (siteVec N i - siteVec N j)
            (siteVec N k - siteVec N j) := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
      set c := ω j * G y j * scatW S i j * profPsi ψ (b s) (r i j) *
        clipEntry S ϑ i j (wQ (scatW S) i j)
      have e : ∑ k, ω j * G y j * scatW S i j * scatP S j k *
          (-2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
            profPsi ψ (b s) (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j)) =
          -2 * c * @inner ℝ _ _ (siteVec N i - siteVec N j) M := by
        rw [hinner, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, clip_W_symm hS j i]
      have hψ0 := clip_psi_nonneg hψ (b s) (r i j)
      rcases (norm_nonneg (siteVec N i - siteVec N j)).eq_or_lt with h0 | h0
      · have : profPsi ψ (b s) (r i j) = 0 := by
          simp only [profPsi, r]; rw [ite_eq_right (by rw [← h0]; exact lt_irrefl 0)]
        simp only [c, this, mul_zero, zero_mul, le_refl]
      · obtain ⟨hLb, -, hL3, -⟩ := clipLT_bounds S hϑ hϑe i j j
        have hLij := (hL3 h0).1.trans (hLb _).2
        have hL0 := clip_entry_nonneg S hϑ i j
        have hc0 : 0 ≤ c := by
          have := (hω j).1; have := hG0 j; have := hW i j; positivity
        have hcG : c ≤ G y j * scatW S i j * profPsi ψ (b s) (r i j) * (4 * ℓ) := by
          have h1 : ω j * G y j ≤ G y j := by
            have := mul_le_mul_of_nonneg_right (hω j).2 (hG0 j); linarith
          have h2 : 0 ≤ scatW S i j * profPsi ψ (b s) (r i j) := mul_nonneg (hW i j) hψ0
          calc c = ω j * G y j * (scatW S i j * profPsi ψ (b s) (r i j)) *
                clipEntry S ϑ i j (wQ (scatW S) i j) := by simp only [c]; ring
            _ ≤ G y j * (scatW S i j * profPsi ψ (b s) (r i j)) * (4 * ℓ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 h2) hLij hL0
                  (mul_nonneg (hG0 j) h2)
            _ = _ := by ring
        have hcs := abs_real_inner_le_norm (siteVec N i - siteVec N j) M
        have h1 : -2 * c * @inner ℝ _ _ (siteVec N i - siteVec N j) M ≤
            2 * c * (r i j * ‖M‖) := by
          have := neg_abs_le (@inner ℝ _ _ (siteVec N i - siteVec N j) M)
          have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * c)
          nlinarith
        have h2 : 2 * c * (r i j * ‖M‖) ≤
            2 * (G y j * scatW S i j * profPsi ψ (b s) (r i j) * (4 * ℓ)) * (r i j * ‖M‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc _ ≤ _ := h1.trans h2
          _ = _ := by ring
    calc _ ≤ ∑ j, ∑ i, 8 * ℓ * (G y j * scatW S j i * r i j * profPsi ψ (b s) (r i j) *
          ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hrow j i
      _ = 8 * ℓ * ∑ j, ∑ i, G y j * scatW S j i * r i j * profPsi ψ (b s) (r i j) *
          ‖∑ k, scatP S j k • (siteVec N k - siteVec N j)‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ ≤ 8 * ℓ * (CK * Real.sqrt (Dw * clipZ N m g y S ψ (b s) (rs s)) + CK * A) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e : CK * A = CK * Δ * ∑ j, G y j * rowEn (scatW S) (siteVec N) j := by
            rw [hAdef]; ring
          rw [e]
          exact hcent'
  -- one triangle at a time
  have hterm : ∀ j i k, ω j * G y j * scatW S i j * scatP S j k *
      (wt (r i k) * clipLplus S ϑ i j k - wt (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j) -
        wt (r j k) * clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
      scatW S i j * scatP S j k * (G y i * wt (r i k)) *
          (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
            Real.posLog (wH (scatW S) i k / wH (scatW S) j k)) +
        (59 + CT * (1 + β * ℓ)) * (G y j * scatW S i j * scatP S j k *
          (wt (r i j) + wt (r j k))) +
        (ℓ + 2) * (scatW S i j * scatP S j k * |G y i - G y j| * wt (r i k)) +
        ω j * G y j * scatW S i j * scatP S j k * wt (r j k) *
          (clipLT S ϑ i j k (r j k) - clipEntry S ϑ j k (wQ (scatW S) j k)) +
        ω j * G y j * scatW S i j * scatP S j k *
          (-2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
            profPsi ψ (b s) (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j)) := fun j i k =>
    clip_term hS hϑ hϑe hβ hβ2 hψ (b s) hCT.le (hω j).1 (hω j).2 (hG0 i) (hG0 j) i j k
      (htri N S ϑ hϑ hϑe β ψ (b s) hβ hβ2 hψ i j k)
  have hsum : ∑ j, ∑ i, ∑ k, ω j * G y j * scatW S i j * scatP S j k *
      (wt (r i k) * clipLplus S ϑ i j k - wt (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j) -
        wt (r j k) * clipEntry S ϑ j k (wQ (scatW S) j k)) ≤
      (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * (G y i * wt (r i k)) *
          (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
            Real.posLog (wH (scatW S) i k / wH (scatW S) j k))) +
        (59 + CT * (1 + β * ℓ)) * (∑ j, ∑ i, ∑ k, G y j * scatW S i j * scatP S j k *
          (wt (r i j) + wt (r j k))) +
        (ℓ + 2) * (∑ j, ∑ i, ∑ k, scatW S i j * scatP S j k * |G y i - G y j| * wt (r i k)) +
        (∑ j, ∑ i, ∑ k, ω j * G y j * scatW S i j * scatP S j k * wt (r j k) *
          (clipLT S ϑ i j k (r j k) - clipEntry S ϑ j k (wQ (scatW S) j k))) +
        ∑ j, ∑ i, ∑ k, ω j * G y j * scatW S i j * scatP S j k *
          (-2 * @inner ℝ _ _ (siteVec N i - siteVec N j) (siteVec N k - siteVec N j) *
            profPsi ψ (b s) (r i j) * clipEntry S ϑ i j (wQ (scatW S) i j)) := by
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum
      fun k _ => hterm j i k).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hsq := Real.sqrt_nonneg (Dw * clipZ N m g y S ψ (b s) (rs s))
  rw [hsplit]
  exact clip_assemble hℓ hβℓ' hCT.le hCg.le hCK.le hDw0 hA0 hB0 hC0 hsq hsum hX1 hX2 hX3 hX5 hX5'
    hX6

end Transfer

end Anderson2D.Variation
