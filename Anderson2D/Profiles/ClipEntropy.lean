module

public import Anderson2D.Profiles.ClipKernel
public import Anderson2D.Profiles.EntropyLink
public import Anderson2D.Profiles.SpatialTest
public import Anderson2D.Profiles.Retained

/-!
# The clipped entropy on weak links, §43.3.3

The cutoff `φ_R`, the row quantities `u_i(R)`, `A_ij(R)`, the frozen entries `Λ(u, q)` and `L_ik`,
the functional `ℱ` of (43.28), the triangle quantities of (43.32), and their bounds (43.27),
(43.34).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section Entropy

open scoped Classical

/-- `φ_R(r) = min(1, (r/R)⁴)` of §43.3.3. -/
def phiR (R r : ℝ) : ℝ := min 1 ((r / R) ^ 4)

/-- `u_i(R) = Σ_l P_{il} φ_R(r_{il})` of §43.3.3. -/
def rowU {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i : Site N) : ℝ :=
  ∑ l, scatP S i l * phiR R ‖siteVec N i - siteVec N l‖

/-- `A_{ij}(R) = Σ_l P_{jl} φ_R(r_{il})` of §43.3.3. -/
def rowA {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i j : Site N) : ℝ :=
  ∑ l, scatP S j l * phiR R ‖siteVec N i - siteVec N l‖

/-- `Λ(u, q) = log(1 + (u + q/(1 + q))/ϑ)` of (43.28). -/
def clipLam (ϑ u q : ℝ) : ℝ := Real.log (1 + (u + q / (1 + q)) / ϑ)

/-- The entry functions `L_{ik}(q) = Λ(u_i(r_{ik}), q)` of (43.28). -/
def clipEntry {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (ϑ : ℝ) (i k : Site N) :
    ℝ → ℝ :=
  clipLam ϑ (rowU S ‖siteVec N i - siteVec N k‖ i)

/-- `ℱ = Σ_{ik} v_{ik} W_{ik} L_{ik}` of (43.28). -/
def clipF {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (v : Site N → Site N → ℝ)
    (ϑ : ℝ) : ℝ :=
  entropyHL S v (clipEntry S ϑ)

/-- `L⁺_{jik}` of §43.3.3 at `z = r_{ik}`. -/
def clipLplus {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (ϑ : ℝ) (i j k : Site N) :
    ℝ :=
  Real.log (1 + (rowU S ‖siteVec N i - siteVec N k‖ i +
    wH (scatW S) i j * rowA S ‖siteVec N i - siteVec N k‖ i j + wH (scatW S) i k +
    wH (scatW S) i j * wH (scatW S) j k) / ϑ)

/-- `𝓛_{jik}(v)` of (43.32). -/
def clipLT {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (ϑ : ℝ) (i j k : Site N)
    (v : ℝ) : ℝ :=
  Real.log (1 + (rowU S v i + 8 * wH (scatW S) i j *
    (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) +
    2 * min (wH (scatW S) i j) (wH (scatW S) j k)) / ϑ)

/-! ### Signs and ranges of the weights -/

/-- `W_{ik} ≥ 0`. -/
private theorem ce_W_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem ce_alpha_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => ce_W_nonneg S i k

/-- `P_{ik} ≥ 0`. -/
private theorem ce_P_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ scatP S i k :=
  div_nonneg (ce_W_nonneg S i k) (ce_alpha_nonneg S i)

/-- `Σ_l P_{il} ≤ 1`. -/
private theorem ce_P_sum_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    ∑ l, scatP S i l ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

/-- `q_{ik} ≥ 0`. -/
private theorem ce_q_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ wQ (scatW S) i k :=
  div_nonneg (ce_W_nonneg S i k) (mul_nonneg (ce_alpha_nonneg S i) (ce_alpha_nonneg S k))

/-- `h_{ik} ≥ 0`. -/
private theorem ce_h_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ wH (scatW S) i k :=
  div_nonneg (ce_q_nonneg S i k) (by have := ce_q_nonneg S i k; linarith)

/-- `h_{ik} ≤ 1`. -/
private theorem ce_h_le_one {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    wH (scatW S) i k ≤ 1 :=
  have := ce_q_nonneg S i k
  div_le_one_of_le₀ (by linarith) (by linarith)

/-- `φ_R ≥ 0`. -/
private theorem ce_phi_nonneg (R r : ℝ) : 0 ≤ phiR R r :=
  le_min zero_le_one (by positivity)

/-- `φ_R ≤ 1`. -/
private theorem ce_phi_le_one (R r : ℝ) : phiR R r ≤ 1 :=
  min_le_left _ _

/-- `φ_r(r) = 1` for `r > 0`. -/
private theorem ce_phi_self {r : ℝ} (hr : 0 < r) : phiR r r = 1 := by
  unfold phiR; rw [div_self hr.ne', one_pow, min_self]

/-- `u_i(R) ≥ 0`. -/
private theorem ce_rowU_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (i : Site N) : 0 ≤ rowU S R i :=
  Finset.sum_nonneg fun l _ => mul_nonneg (ce_P_nonneg S i l) (ce_phi_nonneg _ _)

/-- `u_i(R) ≤ 1`. -/
private theorem ce_rowU_le_one {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (i : Site N) : rowU S R i ≤ 1 :=
  (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (ce_P_nonneg S i l)
    (ce_phi_le_one _ _)).trans (ce_P_sum_le S i)

/-- `A_{ij}(R) ≥ 0`. -/
private theorem ce_rowA_nonneg {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ)
    (i j : Site N) : 0 ≤ rowA S R i j :=
  Finset.sum_nonneg fun l _ => mul_nonneg (ce_P_nonneg S j l) (ce_phi_nonneg _ _)

/-! ### The cutoff on a triangle -/

/-- `(x + y)⁴ ≤ 8(x⁴ + y⁴)`. -/
private theorem ce_pow4_add (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  nlinarith [mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)), pow_two_nonneg ((x - y) ^ 2)]

/-- `φ_R(c) ≤ 8(φ_R(a) + φ_R(b))` for `0 ≤ c ≤ a + b`. -/
private theorem ce_phi_tri (R : ℝ) {a b c : ℝ} (hc : 0 ≤ c) (hab : c ≤ a + b) :
    phiR R c ≤ 8 * (phiR R a + phiR R b) := by
  have h4 : (c / R) ^ 4 ≤ 8 * ((a / R) ^ 4 + (b / R) ^ 4) := by
    have h1 : (c / R) ^ 4 ≤ ((a + b) / R) ^ 4 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hab 4) (by positivity)
    have h2 := ce_pow4_add (a / R) (b / R)
    rw [← add_div] at h2
    linarith
  have hpa := ce_phi_nonneg R a
  have hpb := ce_phi_nonneg R b
  have hc1 := ce_phi_le_one R c
  unfold phiR at hpa hpb hc1 ⊢
  rcases le_total 1 ((a / R) ^ 4) with h | h
  · rw [min_eq_left h]; linarith
  rcases le_total 1 ((b / R) ^ 4) with h' | h'
  · rw [min_eq_left h']; linarith
  rw [min_eq_right h, min_eq_right h']
  exact (min_le_right _ _).trans h4

/-- §43.3.3: `A_{ij}(R) ≤ 8(φ_R(r_{ij}) + u_j(R))`. -/
theorem rowA_le {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i j : Site N) :
    rowA S R i j ≤ 8 * (phiR R ‖siteVec N i - siteVec N j‖ + rowU S R j) := by
  set A := phiR R ‖siteVec N i - siteVec N j‖
  have hA := ce_phi_nonneg R ‖siteVec N i - siteVec N j‖
  have hP := ce_P_sum_le S j
  have h1 : rowA S R i j ≤ ∑ l, scatP S j l *
      (8 * (A + phiR R ‖siteVec N j - siteVec N l‖)) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (ce_phi_tri R (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _)) (ce_P_nonneg S j l)
  have h2 : ∑ l, scatP S j l * (8 * (A + phiR R ‖siteVec N j - siteVec N l‖)) =
      8 * A * (∑ l, scatP S j l) + 8 * rowU S R j := by
    unfold rowU
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  nlinarith

/-! ### The dyadic sums (43.27) -/

/-- `w ≥ 0` for a positive profile. -/
private theorem ce_w_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b r : ℝ) :
    0 ≤ profU ψ b r := by
  unfold profU; split_ifs
  · exact mul_nonneg (sq_nonneg _) (hψ.pos _).le
  · exact le_refl 0

/-- `ψ(log₂ r − b) ≤ ψ(log₂ v − b) e^{|log r − log v|}` for `β ≤ log 2/4`. -/
private theorem ce_psi_ratio {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b r v : ℝ) :
    ψ (Real.logb 2 r - b) ≤ ψ (Real.logb 2 v - b) * Real.exp |Real.log r - Real.log v| := by
  have hl := hψ.lip (Real.logb 2 r - b) (Real.logb 2 v - b)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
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
  have h1 : Real.log (ψ (Real.logb 2 r - b)) ≤
      Real.log (ψ (Real.logb 2 v - b)) + |Real.log r - Real.log v| := by
    have := (abs_le.mp hl).2; linarith
  calc ψ (Real.logb 2 r - b) = Real.exp (Real.log (ψ (Real.logb 2 r - b))) :=
        (Real.exp_log (hψ.pos _)).symm
    _ ≤ Real.exp (Real.log (ψ (Real.logb 2 v - b)) + |Real.log r - Real.log v|) :=
        Real.exp_le_exp.mpr h1
    _ = _ := by rw [Real.exp_add, Real.exp_log (hψ.pos _)]

/-- `w(r) v ≤ w(v) r` for `0 < r ≤ v`. -/
private theorem ce_w_up {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hr : 0 < r) (hrv : r ≤ v) : profU ψ b r * v ≤ profU ψ b v * r := by
  have hv : 0 < v := hr.trans_le hrv
  have hp := ce_psi_ratio hψ hβ2 b r v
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
private theorem ce_w_down {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hv : 0 < v) (hvr : v ≤ r) :
    profU ψ b r * v ^ 3 ≤ profU ψ b v * r ^ 3 := by
  have hr : 0 < r := hv.trans_le hvr
  have hp := ce_psi_ratio hψ hβ2 b r v
  have he : Real.exp |Real.log r - Real.log v| = r / v := by
    rw [abs_of_nonneg (by linarith [Real.log_le_log hv hvr]),
      ← Real.log_div hr.ne' hv.ne', Real.exp_log (div_pos hr hv)]
  rw [he] at hp
  unfold profU
  rw [ite_eq_left hr, ite_eq_left hv]
  calc r ^ 2 * ψ (Real.logb 2 r - b) * v ^ 3 ≤
        r ^ 2 * (ψ (Real.logb 2 v - b) * (r / v)) * v ^ 3 := by gcongr
    _ = v ^ 2 * ψ (Real.logb 2 v - b) * r ^ 3 := by field_simp

/-- `w(r) φ_r(v) ≤ w(v) r/v` and `≤ w(v) v/r` for `r, v > 0`. -/
private theorem ce_g_bound {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    profU ψ b r * phiR r v ≤ profU ψ b v * (r / v) ∧
      profU ψ b r * phiR r v ≤ profU ψ b v * (v / r) := by
  have hwr := ce_w_nonneg hψ b r
  have hwv := ce_w_nonneg hψ b v
  rcases le_total r v with h | h
  · have h1 : profU ψ b r * phiR r v ≤ profU ψ b v * (r / v) := by
      have := ce_w_up hψ hβ2 b hr h
      have h2 : profU ψ b r ≤ profU ψ b v * (r / v) := by
        rw [mul_div_assoc', le_div_iff₀ hv]; exact this
      exact (mul_le_of_le_one_right hwr (ce_phi_le_one _ _)).trans h2
    refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left ?_ hwv)⟩
    exact (div_le_one hv |>.mpr h).trans ((one_le_div hr).mpr h)
  · have h1 : profU ψ b r * phiR r v ≤ profU ψ b v * (v / r) := by
      have := ce_w_down hψ hβ2 b hv h
      have h2 : profU ψ b r * phiR r v ≤ profU ψ b r * (v / r) ^ 4 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hwr
      refine h2.trans ?_
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      calc profU ψ b r * v ^ 4 = profU ψ b r * v ^ 3 * v := by ring
        _ ≤ profU ψ b v * r ^ 3 * v := mul_le_mul_of_nonneg_right this hv.le
        _ = profU ψ b v * (v / r) * r ^ 4 := by field_simp
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left ?_ hwv), h1⟩
    exact (div_le_one hr |>.mpr h).trans ((one_le_div hv).mpr h)

/-- `w` is nondecreasing on `[0, ∞)`. -/
private theorem ce_w_mono {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {x y : ℝ} (hxy : x ≤ y) : profU ψ b x ≤ profU ψ b y := by
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    have h := ce_w_up hψ hβ2 b hx hxy
    have h2 : profU ψ b y * x ≤ profU ψ b y * y :=
      mul_le_mul_of_nonneg_left hxy (ce_w_nonneg hψ b y)
    exact le_of_mul_le_mul_right (h.trans h2) hy
  · have : profU ψ b x = 0 := by unfold profU; rw [ite_eq_right hx]
    rw [this]; exact ce_w_nonneg hψ b y

/-- `w(c) ≤ 8(w(x) + w(y))` for `c ≤ x + y`. -/
private theorem ce_w_tri {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4)
    (b : ℝ) {x y c : ℝ} (hc : c ≤ x + y) :
    profU ψ b c ≤ 8 * (profU ψ b x + profU ψ b y) := by
  set M := max x y
  have hM : profU ψ b M ≤ profU ψ b x + profU ψ b y := by
    rcases max_choice x y with h | h
    · rw [show M = x from h]; linarith [ce_w_nonneg hψ b y]
    · rw [show M = y from h]; linarith [ce_w_nonneg hψ b x]
  have hM0 := ce_w_nonneg hψ b M
  suffices profU ψ b c ≤ 8 * profU ψ b M by linarith
  rcases le_or_gt c M with h | h
  · linarith [ce_w_mono hψ hβ2 b h]
  · have hxM : x ≤ M := le_max_left x y
    have hyM : y ≤ M := le_max_right x y
    have hMpos : 0 < M := by linarith
    have hd := ce_w_down hψ hβ2 b hMpos h.le
    have hc3 : c ^ 3 ≤ (2 * M) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have : profU ψ b c * M ^ 3 ≤ 8 * profU ψ b M * M ^ 3 := by
      calc profU ψ b c * M ^ 3 ≤ profU ψ b M * c ^ 3 := hd
        _ ≤ profU ψ b M * (2 * M) ^ 3 := mul_le_mul_of_nonneg_left hc3 hM0
        _ = 8 * profU ψ b M * M ^ 3 := by ring
    exact le_of_mul_le_mul_right this (by positivity)

/-- `Σ_{m ∈ s} 2^{−m} ≤ 2`. -/
private theorem ce_geom_le (s : Finset ℕ) : ∑ m ∈ s, ((1 : ℝ) / 2) ^ m ≤ 2 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (s.sup id + 1))
    (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)))
    (fun _ _ _ => by positivity)) (sum_geometric_two_le _)

/-- `(1/2)^m = 2^{−m}`. -/
private theorem ce_half_pow (m : ℕ) : ((1 : ℝ) / 2) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [one_div, inv_pow, _root_.zpow_neg, zpow_natCast]

/-- The first line of (43.27) for one row, with weights `P_l ≥ 0` and distances `x_l ≥ 0`:
`Σ_{k : x_k > 0} P_k w(x_k) φ_{x_k}(v)/u(x_k) ≤ 128 w(v)`. -/
private theorem ce_first {ι : Type*} [Fintype ι] (P x : ι → ℝ) (hP : ∀ l, 0 ≤ P l)
    {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (hβ2 : β ≤ Real.log 2 / 4) (b v : ℝ) (hv : 0 ≤ v) :
    ∑ k ∈ Finset.univ.filter (fun k => 0 < x k),
      P k * profU ψ b (x k) * phiR (x k) v / ∑ l, P l * phiR (x k) (x l) ≤
        128 * profU ψ b v := by
  rcases hv.eq_or_lt with hv0 | hv0
  · subst hv0
    have h0 : profU ψ b 0 = 0 := by unfold profU; simp
    rw [h0, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
    have : phiR (x k) 0 = 0 := by unfold phiR; simp
    rw [this]; simp
  set K := Finset.univ.filter (fun k => 0 < x k) with hK
  set n₀ := Int.log 2 v
  set τ : ℤ → ℝ := fun n => if n ≤ n₀ then (2 : ℝ) ^ (n - n₀) else (2 : ℝ) ^ (n₀ + 1 - n)
    with hτdef
  have hw := ce_w_nonneg hψ b v
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by
    simp only [hτdef]; split_ifs <;> positivity
  have hlo : ∀ y : ℝ, 0 < y → (2 : ℝ) ^ Int.log 2 y ≤ y := fun y hy => by
    have := Int.zpow_log_le_self (b := 2) (by norm_num) hy; exact_mod_cast this
  have hhi : ∀ y : ℝ, y < (2 : ℝ) ^ (Int.log 2 y + 1) := fun y => by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) y; exact_mod_cast this
  have hv1 := hlo v hv0
  have hv2 := hhi v
  have hxk : ∀ k ∈ K, 0 < x k := fun k hk => (Finset.mem_filter.mp hk).2
  -- the bound of `w(x_k) φ_{x_k}(v)` in the bin of `x_k`
  have hg : ∀ k ∈ K, profU ψ b (x k) * phiR (x k) v ≤ 2 * profU ψ b v * τ (Int.log 2 (x k)) := by
    intro k hk
    have hx := hxk k hk
    set n := Int.log 2 (x k)
    have hk1 := hlo (x k) hx
    have hk2 := hhi (x k)
    obtain ⟨g1, g2⟩ := ce_g_bound hψ hβ2 b hx hv0
    by_cases hn : n ≤ n₀
    · have hτn : τ n = (2 : ℝ) ^ (n - n₀) := by simp only [hτdef]; rw [ite_eq_left hn]
      rw [hτn]
      have e : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ (n - n₀) * (2 : ℝ) ^ n₀ := by
        rw [mul_assoc, ← zpow_add₀ two_ne_zero, sub_add_cancel, zpow_add_one₀ two_ne_zero]; ring
      have : x k / v ≤ 2 * (2 : ℝ) ^ (n - n₀) := by
        rw [div_le_iff₀ hv0]
        have : 2 * (2 : ℝ) ^ (n - n₀) * (2 : ℝ) ^ n₀ ≤ 2 * (2 : ℝ) ^ (n - n₀) * v :=
          mul_le_mul_of_nonneg_left hv1 (by positivity)
        linarith
      calc profU ψ b (x k) * phiR (x k) v ≤ profU ψ b v * (x k / v) := g1
        _ ≤ profU ψ b v * (2 * (2 : ℝ) ^ (n - n₀)) := mul_le_mul_of_nonneg_left this hw
        _ = _ := by ring
    · have hτn : τ n = (2 : ℝ) ^ (n₀ + 1 - n) := by simp only [hτdef]; rw [ite_eq_right hn]
      rw [hτn]
      have e : (2 : ℝ) ^ (n₀ + 1) = (2 : ℝ) ^ (n₀ + 1 - n) * (2 : ℝ) ^ n := by
        rw [← zpow_add₀ two_ne_zero, sub_add_cancel]
      have : v / x k ≤ (2 : ℝ) ^ (n₀ + 1 - n) := by
        rw [div_le_iff₀ hx]
        have : (2 : ℝ) ^ (n₀ + 1 - n) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n₀ + 1 - n) * x k :=
          mul_le_mul_of_nonneg_left hk1 (by positivity)
        linarith
      have h2 : 0 ≤ profU ψ b v * (2 : ℝ) ^ (n₀ + 1 - n) := by positivity
      calc profU ψ b (x k) * phiR (x k) v ≤ profU ψ b v * (v / x k) := g2
        _ ≤ profU ψ b v * (2 : ℝ) ^ (n₀ + 1 - n) := mul_le_mul_of_nonneg_left this hw
        _ ≤ _ := by linarith
  -- one bin
  have hbin : ∀ n, ∑ k ∈ K with Int.log 2 (x k) = n,
      P k * profU ψ b (x k) * phiR (x k) v / ∑ l, P l * phiR (x k) (x l) ≤
        32 * profU ψ b v * τ n := by
    intro n
    set Kn := K.filter (fun k => Int.log 2 (x k) = n)
    set m := ∑ l ∈ Kn, P l
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun l _ => hP l
    have hmem : ∀ k ∈ Kn, k ∈ K ∧ Int.log 2 (x k) = n := fun k hk => Finset.mem_filter.mp hk
    have hu : ∀ k ∈ Kn, m / 16 ≤ ∑ l, P l * phiR (x k) (x l) := by
      intro k hk
      obtain ⟨hkK, hkn⟩ := hmem k hk
      have hx := hxk k hkK
      have hk2 := hhi (x k)
      rw [hkn] at hk2
      calc m / 16 = ∑ l ∈ Kn, P l * (1 / 16) := by rw [← Finset.sum_mul]; ring
        _ ≤ ∑ l ∈ Kn, P l * phiR (x k) (x l) := by
          refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hP l)
          obtain ⟨hlK, hln⟩ := hmem l hl
          have hl1 := hlo (x l) (hxk l hlK)
          rw [hln] at hl1
          have e : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
            rw [zpow_add_one₀ two_ne_zero]; ring
          have hh : 1 / 2 ≤ x l / x k := by rw [le_div_iff₀ hx]; linarith
          have h4 : (1 / 2 : ℝ) ^ 4 ≤ (x l / x k) ^ 4 := pow_le_pow_left₀ (by norm_num) hh 4
          unfold phiR
          exact le_min (by norm_num) (by norm_num at h4 ⊢; linarith)
        _ ≤ ∑ l, P l * phiR (x k) (x l) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun l _ _ => mul_nonneg (hP l) (ce_phi_nonneg _ _))
    rcases hm0.eq_or_lt with hm | hm
    · have hPz : ∀ k ∈ Kn, P k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hP l).mp hm.symm
      rw [Finset.sum_eq_zero fun k hk => by rw [hPz k hk]; simp]
      exact mul_nonneg (by positivity) (hτ0 n)
    · calc ∑ k ∈ Kn, P k * profU ψ b (x k) * phiR (x k) v / ∑ l, P l * phiR (x k) (x l)
          ≤ ∑ k ∈ Kn, P k * (2 * profU ψ b v * τ n) / (m / 16) := by
            refine Finset.sum_le_sum fun k hk => ?_
            obtain ⟨hkK, hkn⟩ := hmem k hk
            have hgk := hg k hkK
            rw [hkn] at hgk
            have hu0 : 0 ≤ ∑ l, P l * phiR (x k) (x l) :=
              Finset.sum_nonneg fun l _ => mul_nonneg (hP l) (ce_phi_nonneg _ _)
            rw [mul_assoc]
            refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgk (hP k)) hu0).trans ?_
            exact div_le_div_of_nonneg_left (mul_nonneg (hP k) (by positivity)) (by positivity)
              (hu k hk)
        _ = 32 * profU ψ b v * τ n := by
            rw [← Finset.sum_div, ← Finset.sum_mul]
            field_simp
            ring
  -- the sum over bins
  have hτs : ∑ n ∈ K.image (fun k => Int.log 2 (x k)), τ n ≤ 4 := by
    set T := K.image (fun k => Int.log 2 (x k))
    rw [← Finset.sum_filter_add_sum_filter_not T (fun n => n ≤ n₀)]
    have hA : ∑ n ∈ T with n ≤ n₀, τ n ≤ 2 := by
      have e : ∀ n ∈ T.filter (fun n => n ≤ n₀), τ n = ((1 : ℝ) / 2) ^ ((n₀ - n).toNat) := by
        intro n hn
        have hn' := (Finset.mem_filter.mp hn).2
        simp only [hτdef]
        rw [ite_eq_left hn', ce_half_pow, Int.toNat_of_nonneg (by omega)]
        congr 1; ring
      rw [Finset.sum_congr rfl e, ← Finset.sum_image (g := fun n => (n₀ - n).toNat)]
      · exact ce_geom_le _
      · intro a ha c hc hac
        have ha' := (Finset.mem_filter.mp ha).2
        have hc' := (Finset.mem_filter.mp hc).2
        simp only at hac
        omega
    have hB : ∑ n ∈ T with ¬ n ≤ n₀, τ n ≤ 2 := by
      have e : ∀ n ∈ T.filter (fun n => ¬ n ≤ n₀),
          τ n = ((1 : ℝ) / 2) ^ ((n - n₀ - 1).toNat) := by
        intro n hn
        have hn' := (Finset.mem_filter.mp hn).2
        simp only [hτdef]
        rw [ite_eq_right hn', ce_half_pow, Int.toNat_of_nonneg (by omega)]
        congr 1; ring
      rw [Finset.sum_congr rfl e, ← Finset.sum_image (g := fun n => (n - n₀ - 1).toNat)]
      · exact ce_geom_le _
      · intro a ha c hc hac
        have ha' := (Finset.mem_filter.mp ha).2
        have hc' := (Finset.mem_filter.mp hc).2
        simp only at hac
        omega
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (t := K.image (fun k => Int.log 2 (x k)))
    (fun k hk => Finset.mem_image_of_mem _ hk)]
  calc _ ≤ ∑ n ∈ K.image (fun k => Int.log 2 (x k)), 32 * profU ψ b v * τ n :=
        Finset.sum_le_sum fun n _ => hbin n
    _ = 32 * profU ψ b v * ∑ n ∈ K.image (fun k => Int.log 2 (x k)), τ n := by
        rw [Finset.mul_sum]
    _ ≤ 32 * profU ψ b v * 4 := mul_le_mul_of_nonneg_left hτs (by positivity)
    _ = 128 * profU ψ b v := by ring

/-- (43.27), with its consequence for `u_j(r_{ik})` in the numerator. -/
theorem dyadic_sums : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (β : ℝ) (ψ : ℝ → ℝ) (bs : ℝ),
    0 < β → β ≤ Real.log 2 / 4 → IsLogLip β ψ →
    ∀ (S : Matrix (Site N) (Site N) ℂ) (i j : Site N),
      let r : Site N → Site N → ℝ := fun a d => ‖siteVec N a - siteVec N d‖
      let w : ℝ → ℝ := profU ψ bs
      (∀ v, 0 ≤ v → ∑ k ∈ Finset.univ.filter (fun k => 0 < r i k),
          scatP S i k * w (r i k) * phiR (r i k) v / rowU S (r i k) i ≤ C * w v) ∧
      ∑ k ∈ Finset.univ.filter (fun k => 0 < r i k),
          scatP S i k * w (r i k) * rowA S (r i k) i j / rowU S (r i k) i ≤
        C * (w (r i j) + ∑ k, scatP S j k * w (r j k)) ∧
      ∑ k ∈ Finset.univ.filter (fun k => 0 < r i k),
          scatP S i k * w (r i k) * rowU S (r i k) j / rowU S (r i k) i ≤
        C * ∑ k, scatP S j k * w (r j k) := by
  refine ⟨1024, by norm_num, fun N _ β ψ bs _ hβ2 hψ S i j => ?_⟩
  intro r w
  set K := Finset.univ.filter (fun k => 0 < r i k)
  have hfirst : ∀ v, 0 ≤ v → ∑ k ∈ K,
      scatP S i k * w (r i k) * phiR (r i k) v / rowU S (r i k) i ≤ 128 * w v :=
    fun v hv => ce_first (scatP S i) (fun l => r i l) (ce_P_nonneg S i) hψ hβ2 bs v hv
  have hw0 : ∀ t, 0 ≤ w t := ce_w_nonneg hψ bs
  have hE0 : 0 ≤ ∑ k, scatP S j k * w (r j k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ce_P_nonneg S j k) (hw0 _)
  have hswap : ∀ y : Site N → ℝ, ∑ k ∈ K, scatP S i k * w (r i k) *
      (∑ l, scatP S j l * phiR (r i k) (y l)) / rowU S (r i k) i =
      ∑ l, scatP S j l * ∑ k ∈ K, scatP S i k * w (r i k) * phiR (r i k) (y l) /
        rowU S (r i k) i := by
    intro y
    simp_rw [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  refine ⟨fun v hv => (hfirst v hv).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (hw0 v)), ?_, ?_⟩
  · calc ∑ k ∈ K, scatP S i k * w (r i k) * rowA S (r i k) i j / rowU S (r i k) i
        = ∑ l, scatP S j l * ∑ k ∈ K, scatP S i k * w (r i k) * phiR (r i k) (r i l) /
            rowU S (r i k) i := hswap (fun l => r i l)
      _ ≤ ∑ l, scatP S j l * (128 * (8 * (w (r i j) + w (r j l)))) := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ce_P_nonneg S j l)
          refine (hfirst _ (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact ce_w_tri hψ hβ2 bs (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ = 1024 * (w (r i j) * (∑ l, scatP S j l) + ∑ l, scatP S j l * w (r j l)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 1024 * (w (r i j) + ∑ k, scatP S j k * w (r j k)) := by
          have := mul_le_of_le_one_right (hw0 (r i j)) (ce_P_sum_le S j)
          linarith
  · calc ∑ k ∈ K, scatP S i k * w (r i k) * rowU S (r i k) j / rowU S (r i k) i
        = ∑ l, scatP S j l * ∑ k ∈ K, scatP S i k * w (r i k) * phiR (r i k) (r j l) /
            rowU S (r i k) i := hswap (fun l => r j l)
      _ ≤ ∑ l, scatP S j l * (128 * w (r j l)) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hfirst _ (norm_nonneg _))
            (ce_P_nonneg S j l)
      _ = 128 * ∑ k, scatP S j k * w (r j k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ 1024 * ∑ k, scatP S j k * w (r j k) := by linarith

/-! ### The frozen entry `Λ` -/

/-- `ℓ = log ϑ⁻¹ ≥ 1` for `0 < ϑ ≤ e⁻¹`. -/
private theorem ce_ell_ge {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) :
    1 ≤ Real.log ϑ⁻¹ := by
  rw [Real.log_inv]
  have := Real.log_le_log hϑ hϑe
  rw [Real.log_exp] at this
  linarith

/-- `ϑ ≤ 1` for `ϑ ≤ e⁻¹`. -/
private theorem ce_theta_le_one {ϑ : ℝ} (hϑe : ϑ ≤ Real.exp (-1)) : ϑ ≤ 1 :=
  hϑe.trans (Real.exp_le_one_iff.mpr (by norm_num))

/-- `log 3 ≤ 2`. -/
private theorem ce_log3_le : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith

/-- `log(1 + X/ϑ) = log(ϑ + X) − log ϑ`. -/
private theorem ce_log_split {ϑ X : ℝ} (hϑ : 0 < ϑ) (hX : 0 ≤ X) :
    Real.log (1 + X / ϑ) = Real.log (ϑ + X) - Real.log ϑ := by
  rw [← Real.log_div (by linarith) hϑ.ne']
  congr 1
  field_simp

/-- `0 ≤ log(1 + X/ϑ)` for `X ≥ 0`. -/
private theorem ce_log_nonneg {ϑ X : ℝ} (hϑ : 0 < ϑ) (hX : 0 ≤ X) :
    0 ≤ Real.log (1 + X / ϑ) :=
  Real.log_nonneg (by have := div_nonneg hX hϑ.le; linarith)

/-- `log(1 + X/ϑ) ≤ log(1 + Y/ϑ)` for `0 ≤ X ≤ Y`. -/
private theorem ce_log_mono {ϑ X Y : ℝ} (hϑ : 0 < ϑ) (hX : 0 ≤ X) (hXY : X ≤ Y) :
    Real.log (1 + X / ϑ) ≤ Real.log (1 + Y / ϑ) :=
  Real.log_le_log (by have := div_nonneg hX hϑ.le; linarith)
    (by have := div_le_div_of_nonneg_right hXY hϑ.le; linarith)

/-- `log(1 + X/ϑ) ≤ log 3 + log ϑ⁻¹` for `0 ≤ X ≤ 2` and `ϑ ≤ 1`. -/
private theorem ce_log_le_three {ϑ X : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hX : 0 ≤ X) (hX2 : X ≤ 2) :
    Real.log (1 + X / ϑ) ≤ Real.log ϑ⁻¹ + Real.log 3 := by
  rw [ce_log_split hϑ hX, Real.log_inv]
  have : Real.log (ϑ + X) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
  linarith

/-- `q/(1 + q) ∈ [0, 1)` for `q ≥ 0`. -/
private theorem ce_sig {q : ℝ} (hq : 0 ≤ q) : 0 ≤ q / (1 + q) ∧ q / (1 + q) < 1 :=
  ⟨div_nonneg hq (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- `0 ≤ Λ(u, q) ≤ ℓ + log 3` for `u ∈ [0, 1]`, `q ≥ 0`. -/
private theorem ce_lam_range {ϑ u q : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hq : 0 ≤ q) : 0 ≤ clipLam ϑ u q ∧ clipLam ϑ u q ≤ Real.log ϑ⁻¹ + Real.log 3 := by
  obtain ⟨h0, h1⟩ := ce_sig hq
  exact ⟨ce_log_nonneg hϑ (by linarith), ce_log_le_three hϑ hϑ1 (by linarith) (by linarith)⟩

/-- `|log(x + σ) − log(y + σ)| ≤ |log x − log y|` for `x, y > 0`, `σ ≥ 0`. -/
private theorem ce_log_shift {x y σ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ : 0 ≤ σ) :
    |Real.log (x + σ) - Real.log (y + σ)| ≤ |Real.log x - Real.log y| := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a →
      |Real.log (a + σ) - Real.log (b + σ)| ≤ |Real.log a - Real.log b| := by
    intro a b ha hb hba
    have h1 : Real.log (b + σ) ≤ Real.log (a + σ) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log b ≤ Real.log a := Real.log_le_log hb hba
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      ← Real.log_div (by linarith) (by linarith), ← Real.log_div ha.ne' hb.ne']
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_div_iff₀ (by linarith) hb]
    nlinarith
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm (Real.log x)]
    exact key y x hy hx h

/-- `Λ(u, e^t) = log(a + (a + 1)e^t) − log(1 + e^t) − log ϑ` with `a = ϑ + u`. -/
private theorem ce_lam_exp {ϑ u : ℝ} (hϑ : 0 < ϑ) (hu : 0 ≤ u) :
    (fun t => clipLam ϑ u (Real.exp t)) = fun t =>
      Real.log (ϑ + u + (ϑ + u + 1) * Real.exp t) - Real.log (1 + Real.exp t) - Real.log ϑ := by
  funext t
  have he := Real.exp_pos t
  unfold clipLam
  rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div (by positivity) hϑ.ne']
  congr 1
  field_simp
  ring

/-- The first derivative in `log q`: `(a + 1)e^t/(a + (a + 1)e^t) − e^t/(1 + e^t)`. -/
private theorem ce_lam_d1 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun t => Real.log (a + (a + 1) * Real.exp t) - Real.log (1 + Real.exp t) - c)
      ((a + 1) * Real.exp t / (a + (a + 1) * Real.exp t) - Real.exp t / (1 + Real.exp t)) t := by
  have he := Real.exp_pos t
  have h1 : HasDerivAt (fun t => a + (a + 1) * Real.exp t) ((a + 1) * Real.exp t) t :=
    ((Real.hasDerivAt_exp t).const_mul (a + 1)).const_add a
  have h2 : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  exact ((h1.log (by positivity)).sub (h2.log (by positivity))).sub_const c

/-- The second derivative in `log q`: `a(a + 1)e^t/(a + (a + 1)e^t)² − e^t/(1 + e^t)²`. -/
private theorem ce_lam_d2 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun t => (a + 1) * Real.exp t / (a + (a + 1) * Real.exp t) -
        Real.exp t / (1 + Real.exp t))
      (a * (a + 1) * Real.exp t / (a + (a + 1) * Real.exp t) ^ 2 -
        Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have he := Real.exp_pos t
  have h0 : HasDerivAt (fun t => (a + 1) * Real.exp t) ((a + 1) * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul (a + 1)
  have h1 : HasDerivAt (fun t => a + (a + 1) * Real.exp t) ((a + 1) * Real.exp t) t :=
    h0.const_add a
  have h2 : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  convert (h0.div h1 (by positivity)).sub ((Real.hasDerivAt_exp t).div h2 (by positivity))
    using 1
  field_simp
  ring

/-- `0 ≤ x y/(x + y)² ≤ 1/4` for `x, y ≥ 0`, `x + y > 0`. -/
private theorem ce_amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    0 ≤ x * y / (x + y) ^ 2 ∧ x * y / (x + y) ^ 2 ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - y)]

/-- `0 ≤ y/(x + y) ≤ 1` for `x, y ≥ 0`, `x + y > 0`. -/
private theorem ce_frac {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    0 ≤ y / (x + y) ∧ y / (x + y) ≤ 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith) hxy.le⟩

/-- The bounds on `Λ` of §43.3.4: for `u ∈ [0, 1]` the entry function is
log-smooth with constant `3ℓ`, `0 ≤ Λ ≤ ℓ + log 3`, and `|Λ(u, q) − Λ(u', q)|` is at most
`|log(ϑ + u) − log(ϑ + u')|`. -/
theorem clipLam_bounds {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) :
    (∀ u, 0 ≤ u → u ≤ 1 → IsLogSmooth (3 * Real.log ϑ⁻¹) (clipLam ϑ u)) ∧
    (∀ u q, 0 ≤ u → u ≤ 1 → 0 ≤ q →
      0 ≤ clipLam ϑ u q ∧ clipLam ϑ u q ≤ Real.log ϑ⁻¹ + Real.log 3) ∧
    (∀ u u' q, 0 ≤ u → 0 ≤ u' → 0 ≤ q →
      |clipLam ϑ u q - clipLam ϑ u' q| ≤ |Real.log (ϑ + u) - Real.log (ϑ + u')|) := by
  have hϑ1 := ce_theta_le_one hϑe
  have hℓ := ce_ell_ge hϑ hϑe
  have h3 := ce_log3_le
  refine ⟨fun u hu hu1 => ?_, fun u q hu hu1 hq => ce_lam_range hϑ hϑ1 hu hu1 hq,
    fun u u' q hu hu' hq => ?_⟩
  · have ha : 0 < ϑ + u := by linarith
    have hF := ce_lam_exp hϑ hu
    have hd1 : deriv (fun t => clipLam ϑ u (Real.exp t)) = fun t =>
        (ϑ + u + 1) * Real.exp t / (ϑ + u + (ϑ + u + 1) * Real.exp t) -
          Real.exp t / (1 + Real.exp t) := by
      rw [hF]; funext t; exact (ce_lam_d1 (c := Real.log ϑ) ha t).deriv
    have hd2 : iteratedDeriv 2 (fun t => clipLam ϑ u (Real.exp t)) = fun t =>
        (ϑ + u) * (ϑ + u + 1) * Real.exp t / (ϑ + u + (ϑ + u + 1) * Real.exp t) ^ 2 -
          Real.exp t / (1 + Real.exp t) ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; funext t; exact (ce_lam_d2 ha t).deriv
    refine ⟨?_, ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · refine ContinuousAt.continuousWithinAt ?_
      unfold clipLam
      refine ContinuousAt.log ?_ ?_
      · refine continuousAt_const.add (ContinuousAt.div_const (continuousAt_const.add
          (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num))) _)
      · simp only [zero_div, add_zero]
        have := div_nonneg hu hϑ.le
        linarith
    · rw [hF]
      have hpos : ∀ t, 0 < ϑ + u + (ϑ + u + 1) * Real.exp t := fun t => by
        have := Real.exp_pos t; positivity
      have hpos' : ∀ t, 0 < 1 + Real.exp t := fun t => by have := Real.exp_pos t; positivity
      exact (((contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).log
        fun t => (hpos t).ne').sub ((contDiff_const.add Real.contDiff_exp).log
          fun t => (hpos' t).ne')).sub contDiff_const
    · obtain ⟨h0, h1⟩ := ce_lam_range (q := Real.exp t) hϑ hϑ1 hu hu1 (Real.exp_pos t).le
      rw [abs_of_nonneg h0]
      linarith
    · rw [hd1]
      have he := Real.exp_pos t
      obtain ⟨a0, a1⟩ := ce_frac (x := ϑ + u) (y := (ϑ + u + 1) * Real.exp t) ha.le
        (by positivity) (by positivity)
      obtain ⟨b0, b1⟩ := ce_frac (x := 1) (y := Real.exp t) zero_le_one he.le (by positivity)
      rw [abs_le]
      constructor <;> linarith
    · rw [hd2]
      have he := Real.exp_pos t
      obtain ⟨a0, a1⟩ := ce_amgm (x := ϑ + u) (y := (ϑ + u + 1) * Real.exp t) ha.le
        (by positivity) (by positivity)
      obtain ⟨b0, b1⟩ := ce_amgm (x := 1) (y := Real.exp t) zero_le_one he.le (by positivity)
      rw [← mul_assoc] at a0 a1
      rw [one_mul] at b0 b1
      beta_reduce
      rw [abs_le]
      constructor <;> linarith
  · obtain ⟨hs0, -⟩ := ce_sig hq
    unfold clipLam
    rw [ce_log_split hϑ (by linarith), ce_log_split hϑ (by linarith), sub_sub_sub_cancel_right,
      ← add_assoc, ← add_assoc]
    exact ce_log_shift (by linarith) (by linarith) hs0

/-! ### The functional `ℱ` -/

/-- `|e^d − 1| ≤ e^{|d|} − 1`. -/
private theorem ce_abs_exp_sub_one (d : ℝ) : |Real.exp d - 1| ≤ Real.exp |d| - 1 := by
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp d])]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    linarith [Real.add_one_le_exp d, Real.add_one_le_exp (-d)]

/-- A log-Lipschitz profile has `β ≥ 0`. -/
private theorem ce_beta_nonneg {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) : 0 ≤ β := by
  have := hψ.lip 0 1
  norm_num at this
  linarith [abs_nonneg (Real.log (ψ 0) - Real.log (ψ 1))]

/-- `|ψ(x) − ψ(y)| ≤ (e^{β|x − y|} − 1) ψ(y)` for a `β`-log-Lipschitz profile. -/
private theorem ce_psi_drift {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (x y : ℝ) :
    |ψ x - ψ y| ≤ (Real.exp (β * |x - y|) - 1) * ψ y := by
  have hx := hψ.pos x
  have hy := hψ.pos y
  set d := Real.log (ψ x) - Real.log (ψ y)
  have hxd : ψ x = ψ y * Real.exp d := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]; field_simp
  have h1 : ψ x - ψ y = ψ y * (Real.exp d - 1) := by rw [hxd]; ring
  rw [h1, abs_mul, abs_of_pos hy, mul_comm]
  refine mul_le_mul_of_nonneg_right ((ce_abs_exp_sub_one d).trans ?_) hy.le
  have := Real.exp_le_exp.mpr (hψ.lip x y)
  linarith

/-- The drift of the ordered weight between two times. -/
private theorem ce_clipV_drift {N : ℕ} {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    (G : ℝ × ℝ → Site N → ℝ) (hG : ∀ y i, 0 ≤ G y i) (L₀ s s' : ℝ) (y : ℝ × ℝ)
    (i k : Site N) :
    |clipV ψ b G L₀ s' y i k - clipV ψ b G L₀ s y i k| ≤
      (Real.exp (β * |b s' - b s|) - 1) * oneWeight ψ b G s y i k := by
  have hβ := ce_beta_nonneg hψ
  have hE : 0 ≤ Real.exp (β * |b s' - b s|) - 1 := by
    have := Real.one_le_exp (mul_nonneg hβ (abs_nonneg (b s' - b s))); linarith
  have hG' := hG y i
  unfold clipV oneWeight
  split_ifs with h
  · unfold profU
    split_ifs with hr
    · set r := ‖siteVec N i - siteVec N k‖
      have hd := ce_psi_drift hψ (Real.logb 2 r - b s') (Real.logb 2 r - b s)
      rw [show Real.logb 2 r - b s' - (Real.logb 2 r - b s) = -(b s' - b s) by ring,
        abs_neg] at hd
      rw [show G y i * (r ^ 2 * ψ (Real.logb 2 r - b s')) -
          G y i * (r ^ 2 * ψ (Real.logb 2 r - b s)) =
          G y i * r ^ 2 * (ψ (Real.logb 2 r - b s') - ψ (Real.logb 2 r - b s)) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      calc G y i * r ^ 2 * |ψ (Real.logb 2 r - b s') - ψ (Real.logb 2 r - b s)|
          ≤ G y i * r ^ 2 * ((Real.exp (β * |b s' - b s|) - 1) * ψ (Real.logb 2 r - b s)) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = _ := by ring
    · simp
  · simp only [sub_self, abs_zero]
    exact mul_nonneg hE (mul_nonneg hG' (ce_w_nonneg hψ _ _))

/-- `0 ≤ clipV ≤ oneWeight`. -/
private theorem ce_clipV_range {N : ℕ} {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    (G : ℝ × ℝ → Site N → ℝ) (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ clipV ψ b G L₀ s y i k ∧ clipV ψ b G L₀ s y i k ≤ oneWeight ψ b G s y i k := by
  have h0 := mul_nonneg (hG y i) (ce_w_nonneg hψ (b s) ‖siteVec N i - siteVec N k‖)
  unfold clipV oneWeight
  split_ifs
  · exact ⟨h0, le_refl _⟩
  · exact ⟨le_refl 0, h0⟩

/-- `0 ≤ L_{ik}(q_{ik}) ≤ 3ℓ`. -/
private theorem ce_entry_range {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (i k : Site N) :
    0 ≤ clipEntry S ϑ i k (wQ (scatW S) i k) ∧
      clipEntry S ϑ i k (wQ (scatW S) i k) ≤ 3 * Real.log ϑ⁻¹ := by
  obtain ⟨h0, h1⟩ := ce_lam_range (u := rowU S ‖siteVec N i - siteVec N k‖ i) hϑ
    (ce_theta_le_one hϑe) (ce_rowU_nonneg S _ i) (ce_rowU_le_one S _ i) (ce_q_nonneg S i k)
  have := ce_ell_ge hϑ hϑe
  have := ce_log3_le
  exact ⟨h0, by unfold clipEntry; linarith⟩

/-- §43.3.3: `0 ≤ ℱ ≤ 3ℓ D_w` and, at a fixed matrix, the change of `ℱ` between
two times is at most `(e^{β|b(s') − b(s)|} − 1) 3ℓ D_w`. -/
theorem clipF_bounds {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ)
    (G : ℝ × ℝ → Site N → ℝ) (hG : ∀ y i, 0 ≤ G y i) (L₀ s s' : ℝ) (y : ℝ × ℝ) :
    0 ≤ clipF S (clipV ψ b G L₀ s y) ϑ ∧
    clipF S (clipV ψ b G L₀ s y) ϑ ≤ 3 * Real.log ϑ⁻¹ * wEnergy S (oneWeight ψ b G s y) ∧
    |clipF S (clipV ψ b G L₀ s' y) ϑ - clipF S (clipV ψ b G L₀ s y) ϑ| ≤
      (Real.exp (β * |b s' - b s|) - 1) *
        (3 * Real.log ϑ⁻¹ * wEnergy S (oneWeight ψ b G s y)) := by
  have hΛr := ce_entry_range S hϑ hϑe
  have hV := ce_clipV_range hψ b G hG L₀ s y
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (ce_W_nonneg S i k) (hV i k).1) (hΛr i k).1
  · unfold clipF entropyHL wEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hW := ce_W_nonneg S i k
    calc scatW S i k * clipV ψ b G L₀ s y i k * clipEntry S ϑ i k (wQ (scatW S) i k)
        ≤ scatW S i k * oneWeight ψ b G s y i k * (3 * Real.log ϑ⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hV i k).2 hW) (hΛr i k).2 (hΛr i k).1
            (mul_nonneg hW ((hV i k).1.trans (hV i k).2))
      _ = _ := by ring
  · have hdiff : clipF S (clipV ψ b G L₀ s' y) ϑ - clipF S (clipV ψ b G L₀ s y) ϑ =
        ∑ i, ∑ k, scatW S i k * (clipV ψ b G L₀ s' y i k - clipV ψ b G L₀ s y i k) *
          clipEntry S ϑ i k (wQ (scatW S) i k) := by
      unfold clipF entropyHL
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold wEnergy
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hW := ce_W_nonneg S i k
    have hD := ce_clipV_drift hψ b G hG L₀ s s' y i k
    rw [abs_mul, abs_mul, abs_of_nonneg hW, abs_of_nonneg (hΛr i k).1]
    calc scatW S i k * |clipV ψ b G L₀ s' y i k - clipV ψ b G L₀ s y i k| *
          clipEntry S ϑ i k (wQ (scatW S) i k)
        ≤ scatW S i k * ((Real.exp (β * |b s' - b s|) - 1) * oneWeight ψ b G s y i k) *
          (3 * Real.log ϑ⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD hW) (hΛr i k).2 (hΛr i k).1
            (mul_nonneg hW ((abs_nonneg _).trans hD))
      _ = _ := by ring

/-! ### The triangle quantities `𝓛` and `L⁺` -/

/-- `ϑ⁴ + 19ϑ³ ≤ 1` for `0 < ϑ ≤ e⁻¹`. -/
private theorem ce_theta_poly {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) :
    ϑ ^ 4 + 19 * ϑ ^ 3 ≤ 1 := by
  have he : Real.exp (-1) ≤ 37 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have h := hϑe.trans he
  have h3 : ϑ ^ 3 ≤ (37 / 100) ^ 3 := pow_le_pow_left₀ hϑ.le h 3
  have h4 : ϑ ^ 4 ≤ (37 / 100) ^ 4 := pow_le_pow_left₀ hϑ.le h 4
  norm_num at h3 h4
  linarith

/-- `log(1 + X/ϑ) ≤ 4ℓ` for `0 ≤ X ≤ 19` and `0 < ϑ ≤ e⁻¹`. -/
private theorem ce_log_le_four {ϑ X : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (hX : 0 ≤ X)
    (hX19 : X ≤ 19) : Real.log (1 + X / ϑ) ≤ 4 * Real.log ϑ⁻¹ := by
  rw [show 4 * Real.log ϑ⁻¹ = Real.log (ϑ⁻¹ ^ 4) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by have := div_nonneg hX hϑ.le; linarith) ?_
  have hp := ce_theta_poly hϑ hϑe
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  have : (1 + X / ϑ) * ϑ ^ 4 = ϑ ^ 4 + X * ϑ ^ 3 := by field_simp
  rw [this]
  have : X * ϑ ^ 3 ≤ 19 * ϑ ^ 3 := mul_le_mul_of_nonneg_right hX19 (by positivity)
  linarith

/-- `log(1 + X/ϑ) − log(1 + Y/ϑ) = log((ϑ + X)/(ϑ + Y))`. -/
private theorem ce_log_sub {ϑ X Y : ℝ} (hϑ : 0 < ϑ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.log (1 + X / ϑ) - Real.log (1 + Y / ϑ) = Real.log ((ϑ + X) / (ϑ + Y)) := by
  rw [ce_log_split hϑ hX, ce_log_split hϑ hY, Real.log_div (by linarith) (by linarith)]
  ring

/-- Scale comparison of the cutoff: for `0 < v ≤ v'`, `φ_{v'} ≤ φ_v ≤ (v'/v)⁴ φ_{v'}`. -/
private theorem ce_phi_scale {v v' : ℝ} (hv : 0 < v) (hvv : v ≤ v') (x : ℝ) :
    phiR v' x ≤ phiR v x ∧ phiR v x ≤ (v' / v) ^ 4 * phiR v' x := by
  have hv' : 0 < v' := hv.trans_le hvv
  have hX : (x / v') ^ 4 ≤ (x / v) ^ 4 := by
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hv.le hvv 4)
  have hlam : 1 ≤ (v' / v) ^ 4 := one_le_pow₀ ((one_le_div hv).mpr hvv)
  have hXe : (x / v) ^ 4 = (v' / v) ^ 4 * (x / v') ^ 4 := by
    rw [← mul_pow]; congr 1; field_simp
  unfold phiR
  refine ⟨min_le_min_left _ hX, ?_⟩
  rw [hXe]
  rcases le_total 1 ((x / v') ^ 4) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]; exact min_le_right _ _

/-- Scale comparison of the row quantity `u_i`. -/
private theorem ce_rowU_scale {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {v v' : ℝ}
    (hv : 0 < v) (hvv : v ≤ v') (i : Site N) :
    rowU S v' i ≤ rowU S v i ∧ rowU S v i ≤ (v' / v) ^ 4 * rowU S v' i := by
  unfold rowU
  refine ⟨Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (ce_phi_scale hv hvv _).1 (ce_P_nonneg S i l), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have := mul_le_mul_of_nonneg_left (ce_phi_scale hv hvv ‖siteVec N i - siteVec N l‖).2
    (ce_P_nonneg S i l)
  linarith

/-- The numerator of `𝓛_{jik}(v)`. -/
private theorem ce_LT_eq {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (ϑ : ℝ)
    (i j k : Site N) (v : ℝ) :
    clipLT S ϑ i j k v = Real.log (1 + (rowU S v i + 8 * wH (scatW S) i j *
      (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) +
      2 * min (wH (scatW S) i j) (wH (scatW S) j k)) / ϑ) := rfl

/-- One direction of the scale bound: `0 ≤ 𝓛(v) − 𝓛(v') ≤ 4 log(v'/v)` for `0 < v ≤ v'`. -/
private theorem ce_LT_scale {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (i j k : Site N) {v v' : ℝ} (hv : 0 < v) (hvv : v ≤ v') :
    0 ≤ clipLT S ϑ i j k v - clipLT S ϑ i j k v' ∧
      clipLT S ϑ i j k v - clipLT S ϑ i j k v' ≤ 4 * Real.log (v' / v) := by
  set h := wH (scatW S) i j
  set m := min (wH (scatW S) i j) (wH (scatW S) j k)
  have hh := ce_h_nonneg S i j
  have hm : 0 ≤ m := le_min hh (ce_h_nonneg S j k)
  set lam := (v' / v) ^ 4 with hlamdef
  have hlam : 1 ≤ lam := one_le_pow₀ ((one_le_div hv).mpr hvv)
  obtain ⟨ui1, ui2⟩ := ce_rowU_scale S hv hvv i
  obtain ⟨uj1, uj2⟩ := ce_rowU_scale S hv hvv j
  obtain ⟨p1, p2⟩ := ce_phi_scale hv hvv ‖siteVec N i - siteVec N j‖
  have a0 := ce_rowU_nonneg S v' i
  have a1 := ce_rowU_nonneg S v' j
  have a2 := ce_phi_nonneg v' ‖siteVec N i - siteVec N j‖
  set X := rowU S v i + 8 * h * (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) + 2 * m
  set Y := rowU S v' i + 8 * h * (phiR v' ‖siteVec N i - siteVec N j‖ + rowU S v' j) + 2 * m
  have hY : 0 ≤ Y := by positivity
  have hYX : Y ≤ X := by
    have : 8 * h * (phiR v' ‖siteVec N i - siteVec N j‖ + rowU S v' j) ≤
        8 * h * (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hXY : X ≤ lam * Y := by
    have : 8 * h * (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) ≤
        8 * h * (lam * (phiR v' ‖siteVec N i - siteVec N j‖ + rowU S v' j)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 2 * m ≤ lam * (2 * m) := le_mul_of_one_le_left (by positivity) hlam
    have : lam * Y = lam * rowU S v' i +
        8 * h * (lam * (phiR v' ‖siteVec N i - siteVec N j‖ + rowU S v' j)) + lam * (2 * m) := by
      ring
    linarith
  rw [ce_LT_eq, ce_LT_eq, ce_log_sub hϑ (hY.trans hYX) hY]
  refine ⟨Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)), ?_⟩
  rw [show 4 * Real.log (v' / v) = Real.log lam by rw [hlamdef, Real.log_pow]; norm_num]
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- (43.34) and the bounds on `𝓛_{jik}` and `L⁺_{jik}` of §43.3.7:
`0 ≤ 𝓛 ≤ 4ℓ`, `|𝓛(v) − 𝓛(v')| ≤ 4|log(v/v')|`, `L_{ij} ≤ 𝓛(r_{ij}) ≤ L_{ij} + log 18`, and
on triples with `h_{ij}, h_{jk} > 0` the excess `L⁺_{jik} − 𝓛_{jik}(r_{ik})` is at most
`min(ℓ + log 2, log 2 + log₊(h_{ik}/h_{ij}) + log₊(h_{ik}/h_{jk}))`. -/
theorem clipLT_bounds {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) {ϑ : ℝ}
    (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (i j k : Site N) :
    (∀ v, 0 ≤ clipLT S ϑ i j k v ∧ clipLT S ϑ i j k v ≤ 4 * Real.log ϑ⁻¹) ∧
    (∀ v v', 0 < v → 0 < v' →
      |clipLT S ϑ i j k v - clipLT S ϑ i j k v'| ≤ 4 * |Real.log (v / v')|) ∧
    (0 < ‖siteVec N i - siteVec N j‖ →
      clipEntry S ϑ i j (wQ (scatW S) i j) ≤ clipLT S ϑ i j k ‖siteVec N i - siteVec N j‖ ∧
      clipLT S ϑ i j k ‖siteVec N i - siteVec N j‖ ≤
        clipEntry S ϑ i j (wQ (scatW S) i j) + Real.log 18) ∧
    (0 < wH (scatW S) i j → 0 < wH (scatW S) j k →
      clipLplus S ϑ i j k - clipLT S ϑ i j k ‖siteVec N i - siteVec N k‖ ≤
        min (Real.log ϑ⁻¹ + Real.log 2) (Real.log 2 +
          Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
          Real.posLog (wH (scatW S) i k / wH (scatW S) j k))) := by
  have hϑ1 := ce_theta_le_one hϑe
  have hh := ce_h_nonneg S i j
  have hh1 := ce_h_le_one S i j
  have hhjk := ce_h_nonneg S j k
  have hhjk1 := ce_h_le_one S j k
  have hhik := ce_h_nonneg S i k
  have hhik1 := ce_h_le_one S i k
  have hm : 0 ≤ min (wH (scatW S) i j) (wH (scatW S) j k) := le_min hh hhjk
  have hm1 : min (wH (scatW S) i j) (wH (scatW S) j k) ≤ wH (scatW S) i j := min_le_left _ _
  refine ⟨fun v => ?_, fun v v' hv hv' => ?_, fun hr => ?_, fun h1 h2 => ?_⟩
  · have u0 := ce_rowU_nonneg S v i
    have u1 := ce_rowU_le_one S v i
    have w0 := ce_rowU_nonneg S v j
    have w1 := ce_rowU_le_one S v j
    have p0 := ce_phi_nonneg v ‖siteVec N i - siteVec N j‖
    have p1 := ce_phi_le_one v ‖siteVec N i - siteVec N j‖
    have hA : 8 * wH (scatW S) i j * (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) ≤ 16 := by
      nlinarith
    have hB : 0 ≤ 8 * wH (scatW S) i j * (phiR v ‖siteVec N i - siteVec N j‖ + rowU S v j) := by
      positivity
    rw [ce_LT_eq]
    exact ⟨ce_log_nonneg hϑ (by linarith), ce_log_le_four hϑ hϑe (by linarith) (by linarith)⟩
  · rcases le_total v v' with h | h
    · obtain ⟨a, b⟩ := ce_LT_scale S hϑ i j k hv h
      rw [abs_of_nonneg a, abs_of_nonpos (Real.log_nonpos (by positivity)
        ((div_le_one hv').mpr h)), ← Real.log_inv, inv_div]
      exact b
    · obtain ⟨a, b⟩ := ce_LT_scale S hϑ i j k hv' h
      rw [abs_sub_comm, abs_of_nonneg a, abs_of_nonneg (Real.log_nonneg ((one_le_div hv').mpr h))]
      exact b
  · have hφ := ce_phi_self hr
    have u0 := ce_rowU_nonneg S ‖siteVec N i - siteVec N j‖ i
    have w0 := ce_rowU_nonneg S ‖siteVec N i - siteVec N j‖ j
    have w1 := ce_rowU_le_one S ‖siteVec N i - siteVec N j‖ j
    have hent : clipEntry S ϑ i j (wQ (scatW S) i j) = Real.log (1 +
        (rowU S ‖siteVec N i - siteVec N j‖ i + wH (scatW S) i j) / ϑ) := rfl
    rw [ce_LT_eq, hent, hφ]
    set U := rowU S ‖siteVec N i - siteVec N j‖ i
    set h := wH (scatW S) i j
    set m := min (wH (scatW S) i j) (wH (scatW S) j k)
    have hlo : U + h ≤ U + 8 * h * (1 + rowU S ‖siteVec N i - siteVec N j‖ j) + 2 * m := by
      nlinarith
    have hup : U + 8 * h * (1 + rowU S ‖siteVec N i - siteVec N j‖ j) + 2 * m ≤ U + 18 * h := by
      nlinarith
    refine ⟨ce_log_mono hϑ (by linarith) hlo, ?_⟩
    refine (ce_log_mono hϑ (by positivity) hup).trans ?_
    have hpos : 0 < 1 + (U + h) / ϑ := by
      have := div_nonneg (add_nonneg u0 hh) hϑ.le; linarith
    rw [← Real.log_mul hpos.ne' (by norm_num)]
    refine Real.log_le_log (by have := div_nonneg (by positivity : 0 ≤ U + 18 * h) hϑ.le; linarith)
      ?_
    have : (U + 18 * h) / ϑ ≤ 18 * ((U + h) / ϑ) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hϑ]; linarith
    nlinarith
  · set z := ‖siteVec N i - siteVec N k‖
    set h := wH (scatW S) i j
    set h' := wH (scatW S) j k
    set g := wH (scatW S) i k
    set m := min h h'
    have hm0 : 0 < m := lt_min h1 h2
    have hA := rowA_le S z i j
    have a0 := ce_rowA_nonneg S z i j
    have u0 := ce_rowU_nonneg S z i
    have w0 := ce_rowU_nonneg S z j
    have p0 := ce_phi_nonneg z ‖siteVec N i - siteVec N j‖
    set Y := ϑ + rowU S z i + 8 * h * (phiR z ‖siteVec N i - siteVec N j‖ + rowU S z j) + m
    have hYϑ : ϑ ≤ Y := by
      have : 0 ≤ 8 * h * (phiR z ‖siteVec N i - siteVec N j‖ + rowU S z j) := by positivity
      linarith
    have hhh : h * h' ≤ m := le_min (by nlinarith) (by nlinarith)
    have hP : 0 ≤ rowU S z i + h * rowA S z i j + g + h * h' := by positivity
    have hL : 0 ≤ rowU S z i + 8 * h * (phiR z ‖siteVec N i - siteVec N j‖ + rowU S z j) +
        2 * m := by positivity
    have hexc : clipLplus S ϑ i j k - clipLT S ϑ i j k z ≤ Real.log ((Y + g) / (Y + m)) := by
      rw [ce_LT_eq]
      unfold clipLplus
      rw [ce_log_sub hϑ hP hL]
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      have e1 : ϑ + (rowU S z i + 8 * h * (phiR z ‖siteVec N i - siteVec N j‖ + rowU S z j) +
          2 * m) = Y + m := by ring
      rw [e1]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : h * rowA S z i j ≤ h * (8 * (phiR z ‖siteVec N i - siteVec N j‖ + rowU S z j)) :=
        mul_le_mul_of_nonneg_left hA hh
      linarith
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine le_min (hexc.trans ?_) (hexc.trans ?_)
    · rw [← Real.log_mul (by positivity) (by norm_num)]
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]
      have : ϑ⁻¹ * 2 * (Y + m) ≥ ϑ⁻¹ * 2 * Y := by
        have : 0 ≤ ϑ⁻¹ * 2 := by positivity
        nlinarith
      have hYi : ϑ⁻¹ * Y ≥ 1 := by
        rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ hϑ]; linarith
      have : ϑ⁻¹ * 2 * Y ≥ Y + 1 := by
        have : ϑ⁻¹ * Y ≥ Y := by
          have : 1 ≤ ϑ⁻¹ := one_le_inv_iff₀.mpr ⟨hϑ, hϑ1⟩
          nlinarith
        linarith
      linarith
    · have hpl : Real.log ((Y + g) / (Y + m)) ≤ Real.posLog (g / m) := by
        rcases le_or_gt g m with hgm | hgm
        · exact (Real.log_nonpos (by positivity)
            ((div_le_one (by linarith)).mpr (by linarith))).trans Real.posLog_nonneg
        · refine le_trans ?_ (le_max_right _ _)
          refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
          rw [div_le_div_iff₀ (by linarith) hm0]
          nlinarith
      have hsplit : Real.posLog (g / m) ≤ Real.posLog (g / h) + Real.posLog (g / h') := by
        rcases min_choice h h' with hc | hc
        · rw [show m = h from hc]; linarith [Real.posLog_nonneg (x := g / h')]
        · rw [show m = h' from hc]; linarith [Real.posLog_nonneg (x := g / h)]
      linarith

end Entropy

end Anderson2D.Variation
