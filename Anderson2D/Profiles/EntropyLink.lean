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

public import Anderson2D.Profiles.EntropyCut
public import Anderson2D.Variation.SingleEntry
public import Anderson2D.Profiles.EntropyGen
public import Anderson2D.Profiles.EntropyVar

/-!
# The entropy link on the clock grid, (43.12)

The integrated loss of the symmetric and the one-sided link weight on the clock grid of the
experiment, and of the one-sided weight with the loss clipped by maxima, bounded by the
integrated weighted energy, the initial boundary term and the feeding terms, (43.12).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-- `a'_{ik} = max(h_{ik}, A^{-1})`, the clipping by maxima of §43.2.1. -/
def clipAmax {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℝ) (S : Matrix ι ι ℂ) (i k : ι) : ℝ :=
  max (wH (scatW S) i k) A⁻¹

/-- The loss `𝒫(w)` of (43.10) with `a_{ik}` replaced by `max(h_{ik}, A^{-1})`. -/
def lossPmax {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℝ) (S : Matrix ι ι ℂ)
    (w : ι → ι → ℝ) : ℝ :=
  ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
    (w i k * Real.posLog (min (clipAmax A S i j) (clipAmax A S j k) /
        (clipAmax A S i k + clipAmax A S i j * clipAmax A S j k)) +
      w i j * Real.posLog (clipAmax A S i j / clipAmax A S j k))

/-! ### Row facts of `W`, `α`, `P` and the clipped entries -/

section RowFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `W_{ik} ≥ 0`. -/
private theorem el_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_j ≥ 0`. -/
private theorem el_alpha_nonneg (S : Matrix ι ι ℂ) (j : ι) : 0 ≤ scatAlpha S j :=
  Finset.sum_nonneg fun k _ => el_W_nonneg S j k

/-- `P_{jk} ≥ 0`. -/
private theorem el_P_nonneg (S : Matrix ι ι ℂ) (j k : ι) : 0 ≤ scatP S j k :=
  div_nonneg (el_W_nonneg S j k) (el_alpha_nonneg S j)

/-- `W_{jk} ≤ α_j`. -/
private theorem el_W_le_alpha (S : Matrix ι ι ℂ) (j k : ι) : scatW S j k ≤ scatAlpha S j :=
  Finset.single_le_sum (f := fun k => scatW S j k) (fun k _ => el_W_nonneg S j k)
    (Finset.mem_univ k)

/-- `α_j P_{jk} = W_{jk}`. -/
private theorem el_alpha_mul_P (S : Matrix ι ι ℂ) (j k : ι) :
    scatAlpha S j * scatP S j k = scatW S j k := by
  unfold scatP
  rcases (el_alpha_nonneg S j).eq_or_lt with h | h
  · have hW : scatW S j k = 0 :=
      le_antisymm (h ▸ el_W_le_alpha S j k) (el_W_nonneg S j k)
    rw [← h, hW, zero_mul]
  · field_simp

/-- `Σ_k P_{jk} ≤ 1`. -/
private theorem el_sum_P_le (S : Matrix ι ι ℂ) (j : ι) : ∑ k, scatP S j k ≤ 1 := by
  unfold scatP; rw [← Finset.sum_div, show (∑ k, scatW S j k) = scatAlpha S j from rfl]
  rcases (el_alpha_nonneg S j).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_self h.ne']

/-- `h_{ik} ≥ 0`. -/
private theorem el_wH_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wH (scatW S) i k := by
  have hq : 0 ≤ wQ (scatW S) i k := by
    unfold wQ wAlpha
    exact div_nonneg (el_W_nonneg S i k) (mul_nonneg
      (Finset.sum_nonneg fun k _ => el_W_nonneg S i k)
      (Finset.sum_nonneg fun j _ => el_W_nonneg S k j))
  unfold wH; positivity

/-- `h_{ik} ≤ 1`. -/
private theorem el_wH_le_one (S : Matrix ι ι ℂ) (i k : ι) : wH (scatW S) i k ≤ 1 := by
  have hq : 0 ≤ wQ (scatW S) i k := by
    unfold wQ wAlpha
    exact div_nonneg (el_W_nonneg S i k) (mul_nonneg
      (Finset.sum_nonneg fun k _ => el_W_nonneg S i k)
      (Finset.sum_nonneg fun j _ => el_W_nonneg S k j))
  unfold wH
  rw [div_le_one (by linarith)]
  linarith

/-- `log₊` is monotone on `[0, ∞)`. -/
private theorem el_posLog_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.posLog x ≤ Real.posLog y := by
  unfold Real.posLog
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    rw [max_self]; exact le_max_left (0 : ℝ) (Real.log y)
  · exact max_le_max (le_refl (0 : ℝ)) (Real.log_le_log h hxy)

/-- `log₊ x' ≤ log₊ x + log c` when `0 ≤ x' ≤ c x` and `c ≥ 1`. -/
private theorem el_posLog_le_add {x x' c : ℝ} (hx' : 0 ≤ x') (hc : 1 ≤ c) (h : x' ≤ c * x) :
    Real.posLog x' ≤ Real.posLog x + Real.log c := by
  have h1 := el_posLog_mono hx' h
  have h2 : Real.posLog (c * x) ≤ Real.posLog c + Real.posLog x := Real.posLog_mul
  have h3 : Real.posLog c = Real.log c :=
    Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hc)
  linarith

end RowFacts

/-! ### Clipping by maxima -/

section ClipMax

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `0 < A⁻¹ ≤ a'_{ik}`. -/
private theorem el_clipAmax_pos {A : ℝ} (hA : 0 < A) (S : Matrix ι ι ℂ) (i k : ι) :
    0 < clipAmax A S i k :=
  lt_of_lt_of_le (inv_pos.2 hA) (le_max_right _ _)

/-- `a'_{ik} ≤ a_{ik} ≤ 2 a'_{ik}`. -/
private theorem el_clip_sandwich {A : ℝ} (hA : 0 < A) (S : Matrix ι ι ℂ) (i k : ι) :
    clipAmax A S i k ≤ clipA A S i k ∧ clipA A S i k ≤ 2 * clipAmax A S i k := by
  have hh := el_wH_nonneg S i k
  have hA' : 0 < A⁻¹ := inv_pos.2 hA
  unfold clipAmax clipA
  refine ⟨max_le (by linarith) (by linarith), ?_⟩
  have h1 := le_max_left (wH (scatW S) i k) A⁻¹
  have h2 := le_max_right (wH (scatW S) i k) A⁻¹
  linarith

/-- The first logarithm grows by at most `log 4` under clipping by maxima. -/
private theorem el_log1_le {A : ℝ} (hA : 0 < A) (S : Matrix ι ι ℂ) (i j k : ι) :
    Real.posLog (min (clipAmax A S i j) (clipAmax A S j k) /
        (clipAmax A S i k + clipAmax A S i j * clipAmax A S j k)) ≤
      Real.posLog (min (clipA A S i j) (clipA A S j k) /
        (clipA A S i k + clipA A S i j * clipA A S j k)) + Real.log 4 := by
  obtain ⟨hij1, hij2⟩ := el_clip_sandwich hA S i j
  obtain ⟨hjk1, hjk2⟩ := el_clip_sandwich hA S j k
  obtain ⟨hik1, hik2⟩ := el_clip_sandwich hA S i k
  have pij := el_clipAmax_pos hA S i j
  have pjk := el_clipAmax_pos hA S j k
  have pik := el_clipAmax_pos hA S i k
  set a := clipA A S i j
  set b := clipA A S j k
  set c := clipA A S i k
  set a' := clipAmax A S i j
  set b' := clipAmax A S j k
  set c' := clipAmax A S i k
  have hD' : 0 < c' + a' * b' := by positivity
  have hD : 0 < c + a * b := by nlinarith
  have hmin : min a' b' ≤ min a b := min_le_min hij1 hjk1
  have hden : c + a * b ≤ 4 * (c' + a' * b') := by nlinarith
  refine el_posLog_le_add (div_nonneg (le_min pij.le pjk.le) hD'.le) (by norm_num) ?_
  calc min a' b' / (c' + a' * b') ≤ min a b / ((c + a * b) / 4) :=
        div_le_div₀ (le_min (by linarith) (by linarith)) hmin (by positivity) (by linarith)
    _ = 4 * (min a b / (c + a * b)) := by field_simp

/-- The second logarithm grows by at most `log 4` under clipping by maxima. -/
private theorem el_log2_le {A : ℝ} (hA : 0 < A) (S : Matrix ι ι ℂ) (i j k : ι) :
    Real.posLog (clipAmax A S i j / clipAmax A S j k) ≤
      Real.posLog (clipA A S i j / clipA A S j k) + Real.log 4 := by
  obtain ⟨hij1, -⟩ := el_clip_sandwich hA S i j
  obtain ⟨-, hjk2⟩ := el_clip_sandwich hA S j k
  have pij := el_clipAmax_pos hA S i j
  have pjk := el_clipAmax_pos hA S j k
  have hb : 0 < clipA A S j k := by linarith [(el_clip_sandwich hA S j k).1]
  refine el_posLog_le_add (div_nonneg pij.le pjk.le) (by norm_num) ?_
  have hab : 0 ≤ clipA A S i j / clipA A S j k := div_nonneg (by linarith) hb.le
  calc clipAmax A S i j / clipAmax A S j k ≤ clipA A S i j / (clipA A S j k / 2) :=
        div_le_div₀ (by linarith) hij1 (by positivity) (by linarith)
    _ = 2 * (clipA A S i j / clipA A S j k) := by field_simp
    _ ≤ 4 * (clipA A S i j / clipA A S j k) := by linarith

end ClipMax

/-- Clipping by maxima changes each logarithm by at most `log 4`:
`𝒫_max(w) ≤ 𝒫(w) + log 4 (T_w + Σ_{ji} W_{ji} w_{ij})`. -/
theorem lossPmax_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ} (hA : 0 < A)
    (S : Matrix ι ι ℂ) {w : ι → ι → ℝ} (hw : ∀ i k, 0 ≤ w i k) :
    lossPmax A S w ≤
      lossP A S w + Real.log 4 * (twoDraw S w + ∑ j, ∑ i, scatW S j i * w i j) := by
  have hc : ∀ j i k, 0 ≤ scatAlpha S j * scatP S j i * scatP S j k := fun j i k =>
    mul_nonneg (mul_nonneg (el_alpha_nonneg S j) (el_P_nonneg S j i)) (el_P_nonneg S j k)
  have hterm : ∀ j i k, scatAlpha S j * scatP S j i * scatP S j k *
      (w i k * Real.posLog (min (clipAmax A S i j) (clipAmax A S j k) /
          (clipAmax A S i k + clipAmax A S i j * clipAmax A S j k)) +
        w i j * Real.posLog (clipAmax A S i j / clipAmax A S j k)) ≤
      scatAlpha S j * scatP S j i * scatP S j k *
        (w i k * Real.posLog (min (clipA A S i j) (clipA A S j k) /
            (clipA A S i k + clipA A S i j * clipA A S j k)) +
          w i j * Real.posLog (clipA A S i j / clipA A S j k)) +
        Real.log 4 * (scatAlpha S j * scatP S j i * scatP S j k * w i k) +
        Real.log 4 * (scatAlpha S j * scatP S j i * scatP S j k * w i j) := by
    intro j i k
    have h1 := mul_le_mul_of_nonneg_left (el_log1_le hA S i j k) (hw i k)
    have h2 := mul_le_mul_of_nonneg_left (el_log2_le hA S i j k) (hw i j)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hc j i k)
    linarith
  have hsecond : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * w i j ≤
      ∑ j, ∑ i, scatW S j i * w i j := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have e : ∑ k, scatAlpha S j * scatP S j i * scatP S j k * w i j =
        scatW S j i * w i j * ∑ k, scatP S j k := by
      rw [Finset.mul_sum, ← el_alpha_mul_P S j i]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg (el_W_nonneg S j i) (hw i j)) (el_sum_P_le S j)
  have hfirst : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * w i k =
      twoDraw S w := by
    unfold twoDraw
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold lossPmax
  calc _ ≤ ∑ j, ∑ i, ∑ k, (scatAlpha S j * scatP S j i * scatP S j k *
        (w i k * Real.posLog (min (clipA A S i j) (clipA A S j k) /
            (clipA A S i k + clipA A S i j * clipA A S j k)) +
          w i j * Real.posLog (clipA A S i j / clipA A S j k)) +
        Real.log 4 * (scatAlpha S j * scatP S j i * scatP S j k * w i k) +
        Real.log 4 * (scatAlpha S j * scatP S j i * scatP S j k * w i j)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun k _ => hterm j i k
    _ = lossP A S w + Real.log 4 *
          (∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * w i k) +
        Real.log 4 * (∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * w i j) := by
        unfold lossP
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        rw [hfirst]; nlinarith [mul_le_mul_of_nonneg_left hsecond hl4]

/-! ### Bounds at a unitary state -/

section UnitBounds

variable {N : ℕ} [NeZero N]

/-- The number of sites is `N²`. -/
private theorem el_card : (Fintype.card (Site N) : ℝ) = (N : ℝ) ^ 2 := by
  rw [Fintype.card_prod, ZMod.card]; push_cast; ring

/-- `Σ_i c = N² c` over the sites. -/
private theorem el_sum_const (c : ℝ) : ∑ _i : Site N, c = (N : ℝ) ^ 2 * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, el_card]

/-- `W_{ik} ≤ 4` at a unitary state. -/
private theorem el_W_le_four {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i k : Site N) : scatW S i k ≤ 4 := by
  have h1 : ‖S i k‖ ≤ 1 := entry_norm_bound_of_unitary hS i k
  have h2 : ‖(1 : Matrix (Site N) (Site N) ℂ) i k‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have h3 : ‖(S - 1) i k‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold scatW
  have h0 := norm_nonneg ((S - 1) i k)
  nlinarith

/-- `α_j ≤ 4N²` at a unitary state. -/
private theorem el_alpha_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (j : Site N) : scatAlpha S j ≤ 4 * (N : ℝ) ^ 2 := by
  calc scatAlpha S j ≤ ∑ _k : Site N, (4 : ℝ) := Finset.sum_le_sum fun k _ => el_W_le_four hS j k
    _ = 4 * (N : ℝ) ^ 2 := by rw [el_sum_const]; ring

/-- `r_{ik}² ≤ N²`. -/
private theorem el_r_sq_le (i k : Site N) : ‖siteVec N i - siteVec N k‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
  rw [siteVec_dist_sq]; refine (chordSq_le_diam i k).trans ?_
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi2 : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (N : ℝ)]

omit [NeZero N] in
/-- `r_{ik}² ≤ 2(r_{ij}² + r_{jk}²)`. -/
private theorem el_r_sq_tri (i j k : Site N) : ‖siteVec N i - siteVec N k‖ ^ 2 ≤ 2 *
    (‖siteVec N i - siteVec N j‖ ^ 2 + ‖siteVec N j - siteVec N k‖ ^ 2) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (siteVec N j) (siteVec N k)
  have h0 := norm_nonneg (siteVec N i - siteVec N k)
  nlinarith [sq_nonneg (‖siteVec N i - siteVec N j‖ - ‖siteVec N j - siteVec N k‖)]

/-- `d(S) = Σ_{ik} W_{ik} r_{ik}²`. -/
private theorem el_transEnergy_eq (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, ∑ k, scatW S i k * ‖siteVec N i - siteVec N k‖ ^ 2 := by
  unfold transEnergy scatW
  simp only [siteVec_dist_sq]

/-- `0 ≤ d(S)`. -/
private theorem el_transEnergy_nonneg (S : Matrix (Site N) (Site N) ℂ) : 0 ≤ transEnergy S := by
  rw [el_transEnergy_eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (el_W_nonneg S i k) (sq_nonneg _)

/-- `d(S) ≤ 4N⁶` at a unitary state. -/
private theorem el_transEnergy_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) : transEnergy S ≤ 4 * (N : ℝ) ^ 6 := by
  rw [el_transEnergy_eq]
  calc _ ≤ ∑ _i : Site N, ∑ _k : Site N, 4 * (N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul (el_W_le_four hS i k) (el_r_sq_le i k) (sq_nonneg _) (by norm_num)
    _ = 4 * (N : ℝ) ^ 6 := by simp only [el_sum_const]; ring

/-- `0 ≤ d(v)` for `v ≥ 0`. -/
private theorem el_wEnergy_nonneg (S : Matrix (Site N) (Site N) ℂ) {v : Site N → Site N → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) : 0 ≤ wEnergy S v :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (el_W_nonneg S i k) (hv i k)

/-- `d(v) ≤ 4N⁴ v_*` at a unitary state for `0 ≤ v ≤ v_*`. -/
private theorem el_wEnergy_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {v : Site N → Site N → ℝ} {vm : ℝ} (hv : ∀ i k, 0 ≤ v i k) (hvm : ∀ i k, v i k ≤ vm) :
    wEnergy S v ≤ 4 * (N : ℝ) ^ 4 * vm := by
  have hvm0 : 0 ≤ vm := (hv 0 0).trans (hvm 0 0)
  calc wEnergy S v ≤ ∑ _i : Site N, ∑ _k : Site N, 4 * vm :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul (el_W_le_four hS i k) (hvm i k) (hv i k) (by norm_num)
    _ = 4 * (N : ℝ) ^ 4 * vm := by simp only [el_sum_const]; ring

/-- `d(v') ≤ κ d(v)` when `v' ≤ κ v`. -/
private theorem el_wEnergy_mono (S : Matrix (Site N) (Site N) ℂ) {v v' : Site N → Site N → ℝ}
    {κ : ℝ} (h : ∀ i k, v' i k ≤ κ * v i k) : wEnergy S v' ≤ κ * wEnergy S v := by
  unfold wEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (h i k) (el_W_nonneg S i k)
  linarith

/-- `q_{ik} ≥ 0`. -/
private theorem el_wQ_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (el_W_nonneg S i k) (mul_nonneg
    (Finset.sum_nonneg fun k _ => el_W_nonneg S i k)
    (Finset.sum_nonneg fun j _ => el_W_nonneg S k j))

/-- `0 ≤ L(q) ≤ ℓ = log(2 + A)` for `q ≥ 0`, `A ≥ 0`. -/
private theorem el_logL_bounds {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) :
    0 ≤ logL A q ∧ logL A q ≤ Real.log (2 + A) := by
  have h1 : 0 ≤ A * q / (1 + q) := by positivity
  have h2 : A * q / (1 + q) ≤ A := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold logL
  exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) (by linarith)⟩

/-- `0 ≤ ℋ(v) ≤ 4N⁴ v_* ℓ` at a unitary state for `0 ≤ v ≤ v_*`. -/
private theorem el_entropyH_bounds {A : ℝ} (hA : 0 ≤ A) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {v : Site N → Site N → ℝ} {vm : ℝ}
    (hv : ∀ i k, 0 ≤ v i k) (hvm : ∀ i k, v i k ≤ vm) :
    0 ≤ entropyH A S v ∧ entropyH A S v ≤ 4 * (N : ℝ) ^ 4 * vm * Real.log (2 + A) := by
  have hL := fun i k => el_logL_bounds hA (el_wQ_nonneg S i k)
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (el_W_nonneg S i k) (hv i k)) (hL i k).1, ?_⟩
  have hvm0 : 0 ≤ vm := (hv 0 0).trans (hvm 0 0)
  calc entropyH A S v ≤ ∑ _i : Site N, ∑ _k : Site N, 4 * vm * Real.log (2 + A) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul (mul_le_mul (el_W_le_four hS i k) (hvm i k) (hv i k) (by norm_num))
            (hL i k).2 (hL i k).1 (by positivity)
    _ = _ := by simp only [el_sum_const]; ring

/-- `ℋ(v') − ℋ(v) ≤ δ ℓ d(v)` when `v' − v ≤ δ v`, `v ≥ 0`, `δ ≥ 0`. -/
private theorem el_entropyH_step {A : ℝ} (hA : 0 ≤ A) (S : Matrix (Site N) (Site N) ℂ)
    {v v' : Site N → Site N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ i k, 0 ≤ v i k)
    (h : ∀ i k, v' i k - v i k ≤ δ * v i k) :
    entropyH A S v' - entropyH A S v ≤ δ * Real.log (2 + A) * wEnergy S v := by
  unfold entropyH wEnergy
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hL := el_logL_bounds hA (el_wQ_nonneg S i k)
  have hW := el_W_nonneg S i k
  have h1 : scatW S i k * logL A (wQ (scatW S) i k) * (v' i k - v i k) ≤
      scatW S i k * logL A (wQ (scatW S) i k) * (δ * v i k) :=
    mul_le_mul_of_nonneg_left (h i k) (mul_nonneg hW hL.1)
  have h2 : scatW S i k * logL A (wQ (scatW S) i k) * (δ * v i k) ≤
      scatW S i k * Real.log (2 + A) * (δ * v i k) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL.2 hW)
      (mul_nonneg hδ (hv i k))
  nlinarith

/-- `0 ≤ T_v` for `v ≥ 0`. -/
private theorem el_twoDraw_nonneg (S : Matrix (Site N) (Site N) ℂ) {v : Site N → Site N → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) : 0 ≤ twoDraw S v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (el_alpha_nonneg S j)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (el_P_nonneg S j i) (el_P_nonneg S j k)) (hv i k))

/-- `Σ_{ik} P_{ji} P_{jk} v_{ik} ≤ v_*`. -/
private theorem el_PP_le (S : Matrix (Site N) (Site N) ℂ) {v : Site N → Site N → ℝ} {vm : ℝ}
    (hvm : ∀ i k, v i k ≤ vm) (hvm0 : 0 ≤ vm) (j : Site N) :
    ∑ i, ∑ k, scatP S j i * scatP S j k * v i k ≤ vm := by
  calc ∑ i, ∑ k, scatP S j i * scatP S j k * v i k ≤
        ∑ i, ∑ k, scatP S j i * scatP S j k * vm :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hvm i k)
            (mul_nonneg (el_P_nonneg S j i) (el_P_nonneg S j k))
    _ = vm * ((∑ i, scatP S j i) * ∑ k, scatP S j k) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ vm * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (el_sum_P_le S j) (el_sum_P_le S j)
          (Finset.sum_nonneg fun k _ => el_P_nonneg S j k) zero_le_one) hvm0
    _ = vm := by ring

/-- `T_v ≤ 4N⁴ v_*` at a unitary state for `0 ≤ v ≤ v_*`. -/
private theorem el_twoDraw_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {v : Site N → Site N → ℝ} {vm : ℝ} (hv : ∀ i k, 0 ≤ v i k) (hvm : ∀ i k, v i k ≤ vm) :
    twoDraw S v ≤ 4 * (N : ℝ) ^ 4 * vm := by
  have hvm0 : 0 ≤ vm := (hv 0 0).trans (hvm 0 0)
  calc twoDraw S v ≤ ∑ _j : Site N, 4 * (N : ℝ) ^ 2 * vm :=
        Finset.sum_le_sum fun j _ => mul_le_mul (el_alpha_le hS j) (el_PP_le S hvm hvm0 j)
          (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (el_P_nonneg S j i) (el_P_nonneg S j k)) (hv i k))
          (by positivity)
    _ = 4 * (N : ℝ) ^ 4 * vm := by rw [el_sum_const]; ring

end UnitBounds

/-! ### The loss `𝒫` -/

section Loss

variable {N : ℕ} [NeZero N]

/-- The coefficient `α_j P_{ji} P_{jk} ≥ 0` of the loss. -/
private theorem el_c_nonneg (S : Matrix (Site N) (Site N) ℂ) (j i k : Site N) :
    0 ≤ scatAlpha S j * scatP S j i * scatP S j k :=
  mul_nonneg (mul_nonneg (el_alpha_nonneg S j) (el_P_nonneg S j i)) (el_P_nonneg S j k)

/-- `0 ≤ 𝒫(v)` for `v ≥ 0`. -/
private theorem el_lossP_nonneg (A : ℝ) (S : Matrix (Site N) (Site N) ℂ)
    {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k) : 0 ≤ lossP A S v :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (el_c_nonneg S j i k) (add_nonneg (mul_nonneg (hv i k) Real.posLog_nonneg)
      (mul_nonneg (hv i j) Real.posLog_nonneg))

/-- `κ 𝒫(v) ≤ 𝒫(v')` when `κ v ≤ v'`. -/
private theorem el_lossP_mono (A : ℝ) (S : Matrix (Site N) (Site N) ℂ) {v v' : Site N → Site N → ℝ}
    {κ : ℝ} (h : ∀ i k, κ * v i k ≤ v' i k) : κ * lossP A S v ≤ lossP A S v' := by
  unfold lossP
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hc := el_c_nonneg S j i k
  have h1 := mul_le_mul_of_nonneg_right (h i k)
    (Real.posLog_nonneg (x := min (clipA A S i j) (clipA A S j k) /
      (clipA A S i k + clipA A S i j * clipA A S j k)))
  have h2 := mul_le_mul_of_nonneg_right (h i j)
    (Real.posLog_nonneg (x := clipA A S i j / clipA A S j k))
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
  linarith

/-- `𝒫` is additive in the weight. -/
private theorem el_lossP_add (A : ℝ) (S : Matrix (Site N) (Site N) ℂ) (v u : Site N → Site N → ℝ) :
    lossP A S (fun i k => v i k + u i k) = lossP A S v + lossP A S u := by
  unfold lossP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The first logarithm of the loss is at most `ℓ = log(2 + A)` for `A ≥ 1`. -/
private theorem el_log1_le_ell {A : ℝ} (hA : 1 ≤ A) (S : Matrix (Site N) (Site N) ℂ)
    (i j k : Site N) :
    Real.posLog (min (clipA A S i j) (clipA A S j k) /
      (clipA A S i k + clipA A S i j * clipA A S j k)) ≤ Real.log (2 + A) := by
  have hA0 : 0 < A := by linarith
  have hAi : 0 < A⁻¹ := inv_pos.2 hA0
  have hij : A⁻¹ ≤ clipA A S i j := by unfold clipA; linarith [el_wH_nonneg S i j]
  have hjk : A⁻¹ ≤ clipA A S j k := by unfold clipA; linarith [el_wH_nonneg S j k]
  have hik : A⁻¹ ≤ clipA A S i k := by unfold clipA; linarith [el_wH_nonneg S i k]
  have hD : clipA A S i j * A⁻¹ ≤ clipA A S i k + clipA A S i j * clipA A S j k := by
    nlinarith
  have hX : min (clipA A S i j) (clipA A S j k) /
      (clipA A S i k + clipA A S i j * clipA A S j k) ≤ A := by
    rw [div_le_iff₀ (by nlinarith)]
    calc min (clipA A S i j) (clipA A S j k) ≤ clipA A S i j := min_le_left _ _
      _ = A * (clipA A S i j * A⁻¹) := by field_simp
      _ ≤ A * (clipA A S i k + clipA A S i j * clipA A S j k) :=
          mul_le_mul_of_nonneg_left hD hA0.le
  have hX0 : 0 ≤ min (clipA A S i j) (clipA A S j k) /
      (clipA A S i k + clipA A S i j * clipA A S j k) :=
    div_nonneg (le_min (by linarith) (by linarith)) (by nlinarith)
  calc _ ≤ Real.posLog A := el_posLog_mono hX0 hX
    _ = Real.log A := Real.posLog_eq_log (by rw [abs_of_pos hA0]; exact hA)
    _ ≤ Real.log (2 + A) := Real.log_le_log hA0 (by linarith)

/-- The second logarithm of the loss is at most `ℓ = log(2 + A)` for `A ≥ 1`. -/
private theorem el_log2_le_ell {A : ℝ} (hA : 1 ≤ A) (S : Matrix (Site N) (Site N) ℂ)
    (i j k : Site N) : Real.posLog (clipA A S i j / clipA A S j k) ≤ Real.log (2 + A) := by
  have hA0 : 0 < A := by linarith
  have hAi : 0 < A⁻¹ := inv_pos.2 hA0
  have hjk : A⁻¹ ≤ clipA A S j k := by unfold clipA; linarith [el_wH_nonneg S j k]
  have hij0 : 0 ≤ clipA A S i j := by unfold clipA; linarith [el_wH_nonneg S i j]
  have hij1 : clipA A S i j ≤ 1 + A⁻¹ := by unfold clipA; linarith [el_wH_le_one S i j]
  have hX : clipA A S i j / clipA A S j k ≤ 1 + A := by
    rw [div_le_iff₀ (by linarith)]
    calc clipA A S i j ≤ 1 + A⁻¹ := hij1
      _ = (1 + A) * A⁻¹ := by field_simp; ring
      _ ≤ (1 + A) * clipA A S j k := mul_le_mul_of_nonneg_left hjk (by linarith)
  have hX0 : 0 ≤ clipA A S i j / clipA A S j k := div_nonneg hij0 (by linarith)
  calc _ ≤ Real.posLog (1 + A) := el_posLog_mono hX0 hX
    _ = Real.log (1 + A) := Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; linarith)
    _ ≤ Real.log (2 + A) := Real.log_le_log (by linarith) (by linarith)

/-- `Σ_{ji} W_{ji} v_{ij} ≤ 4N⁴ v_*` at a unitary state for `0 ≤ v ≤ v_*`. -/
private theorem el_sumW_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {v : Site N → Site N → ℝ} {vm : ℝ} (hv : ∀ i k, 0 ≤ v i k) (hvm : ∀ i k, v i k ≤ vm) :
    ∑ j, ∑ i, scatW S j i * v i j ≤ 4 * (N : ℝ) ^ 4 * vm := by
  have hvm0 : 0 ≤ vm := (hv 0 0).trans (hvm 0 0)
  calc ∑ j, ∑ i, scatW S j i * v i j ≤ ∑ _j : Site N, ∑ _i : Site N, 4 * vm :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul (el_W_le_four hS j i) (hvm i j) (hv i j) (by norm_num)
    _ = 4 * (N : ℝ) ^ 4 * vm := by simp only [el_sum_const]; ring

/-- `𝒫(v) ≤ ℓ (T_v + Σ_{ji} W_{ji} v_{ij})` for `v ≥ 0`, `A ≥ 1`. -/
private theorem el_lossP_le_ell {A : ℝ} (hA : 1 ≤ A) (S : Matrix (Site N) (Site N) ℂ)
    {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k) :
    lossP A S v ≤ Real.log (2 + A) * (twoDraw S v + ∑ j, ∑ i, scatW S j i * v i j) := by
  set ℓ := Real.log (2 + A)
  have hterm : ∀ j i k, scatAlpha S j * scatP S j i * scatP S j k *
      (v i k * Real.posLog (min (clipA A S i j) (clipA A S j k) /
          (clipA A S i k + clipA A S i j * clipA A S j k)) +
        v i j * Real.posLog (clipA A S i j / clipA A S j k)) ≤
      ℓ * (scatAlpha S j * scatP S j i * scatP S j k * v i k) +
        ℓ * (scatAlpha S j * scatP S j i * scatP S j k * v i j) := by
    intro j i k
    have h1 := mul_le_mul_of_nonneg_left (el_log1_le_ell hA S i j k) (hv i k)
    have h2 := mul_le_mul_of_nonneg_left (el_log2_le_ell hA S i j k) (hv i j)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (el_c_nonneg S j i k)
    linarith
  have hsecond : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i j ≤
      ∑ j, ∑ i, scatW S j i * v i j := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have e : ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i j =
        scatW S j i * v i j * ∑ k, scatP S j k := by
      rw [Finset.mul_sum, ← el_alpha_mul_P S j i]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg (el_W_nonneg S j i) (hv i j)) (el_sum_P_le S j)
  have hfirst : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i k =
      twoDraw S v := by
    unfold twoDraw
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hl : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  unfold lossP
  calc _ ≤ ∑ j, ∑ i, ∑ k, (ℓ * (scatAlpha S j * scatP S j i * scatP S j k * v i k) +
        ℓ * (scatAlpha S j * scatP S j i * scatP S j k * v i j)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun k _ => hterm j i k
    _ = ℓ * (∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i k) +
        ℓ * (∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i j) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        rw [hfirst, mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsecond hl)

/-- `𝒫(v) ≤ 8N⁴ v_* ℓ` at a unitary state for `0 ≤ v ≤ v_*`, `A ≥ 1`. -/
private theorem el_lossP_le {A : ℝ} (hA : 1 ≤ A) {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {v : Site N → Site N → ℝ} {vm : ℝ} (hv : ∀ i k, 0 ≤ v i k)
    (hvm : ∀ i k, v i k ≤ vm) : lossP A S v ≤ 8 * (N : ℝ) ^ 4 * vm * Real.log (2 + A) := by
  have hl : 0 ≤ Real.log (2 + A) := Real.log_nonneg (by linarith)
  have h1 := el_twoDraw_le hS hv hvm
  have h2 := el_sumW_le hS hv hvm
  calc lossP A S v ≤ Real.log (2 + A) * (twoDraw S v + ∑ j, ∑ i, scatW S j i * v i j) :=
        el_lossP_le_ell hA S hv
    _ ≤ Real.log (2 + A) * (4 * (N : ℝ) ^ 4 * vm + 4 * (N : ℝ) ^ 4 * vm) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hl
    _ = _ := by ring

/-- `T_v = Σ_{jik} α_j P_{ji} P_{jk} v_{ik}`. -/
private theorem el_twoDraw_eq (S : Matrix (Site N) (Site N) ℂ) (v : Site N → Site N → ℝ) :
    twoDraw S v = ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * v i k := by
  unfold twoDraw
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `T_{v'} ≤ κ T_v` when `v' ≤ κ v`. -/
private theorem el_twoDraw_mono (S : Matrix (Site N) (Site N) ℂ) {v v' : Site N → Site N → ℝ}
    {κ : ℝ} (h : ∀ i k, v' i k ≤ κ * v i k) : twoDraw S v' ≤ κ * twoDraw S v := by
  rw [el_twoDraw_eq, el_twoDraw_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (h i k) (el_c_nonneg S j i k)
  linarith

/-- `T` is additive in the weight. -/
private theorem el_twoDraw_add (S : Matrix (Site N) (Site N) ℂ) (v u : Site N → Site N → ℝ) :
    twoDraw S (fun i k => v i k + u i k) = twoDraw S v + twoDraw S u := by
  rw [el_twoDraw_eq, el_twoDraw_eq, el_twoDraw_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Loss

/-! ### The link weights -/

section Weights

variable {N : ℕ} [NeZero N] {β CG L₀ : ℝ} {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site N → ℝ}

/-- `0 ≤ u(r) ≤ r²` for a log-Lipschitz profile. -/
private theorem el_profU_bounds (hψ : IsLogLip β ψ) (c r : ℝ) :
    0 ≤ profU ψ c r ∧ profU ψ c r ≤ r ^ 2 := by
  unfold profU
  split_ifs
  · exact ⟨mul_nonneg (sq_nonneg _) (hψ.pos _).le,
      mul_le_of_le_one_right (sq_nonneg r) (hψ.le_one _)⟩
  · exact ⟨le_rfl, sq_nonneg r⟩

/-- `0 ≤ w_{ik} ≤ C_G N²` for the symmetric weight. -/
private theorem el_sym_bounds (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel N CG L₀ G)
    (s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ symWeight ψ b G s y i k ∧ symWeight ψ b G s y i k ≤ CG * (N : ℝ) ^ 2 := by
  obtain ⟨hu0, hu1⟩ := el_profU_bounds hψ (b s) ‖siteVec N i - siteVec N k‖
  have hr := el_r_sq_le i k
  have hgi := hG.nonneg y i
  have hgk := hG.nonneg y k
  have hL2 : 1 ≤ L₀ ^ 2 := by nlinarith
  have hCG0 : 0 ≤ CG := by
    have := hG.le y i; have : 0 ≤ CG / L₀ ^ 2 := le_trans hgi this
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => by nlinarith [h.2]
  have hgle : ∀ j, G y j ≤ CG := fun j =>
    (hG.le y j).trans (div_le_self hCG0 hL2)
  unfold symWeight
  refine ⟨by positivity, ?_⟩
  have h1 : (G y i + G y k) / 2 ≤ CG := by linarith [hgle i, hgle k]
  calc profU ψ (b s) ‖siteVec N i - siteVec N k‖ * (G y i + G y k) / 2 =
      profU ψ (b s) ‖siteVec N i - siteVec N k‖ * ((G y i + G y k) / 2) := by ring
    _ ≤ (N : ℝ) ^ 2 * CG := mul_le_mul (hu1.trans hr) h1 (by positivity) (sq_nonneg _)
    _ = CG * (N : ℝ) ^ 2 := by ring

/-- `0 ≤ v_{ik} ≤ w_{ik}` for the cut weight. -/
private theorem el_cut_bounds (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel N CG L₀ G)
    (s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ cutWeight ψ b G L₀ s y i k ∧ cutWeight ψ b G L₀ s y i k ≤ symWeight ψ b G s y i k := by
  have h := (el_sym_bounds (b := b) hψ hL₀ hG s y i k).1
  unfold cutWeight
  split_ifs
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

omit [NeZero N] in
/-- The symmetric weight is symmetric. -/
private theorem el_sym_symm (s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    symWeight ψ b G s y k i = symWeight ψ b G s y i k := by
  unfold symWeight
  rw [norm_sub_rev]
  ring

/-- `ψ(u) ≤ ψ(v) e^{β|u − v|}`. -/
private theorem el_psi_le (hψ : IsLogLip β ψ) (u v : ℝ) : ψ u ≤ ψ v * Real.exp (β * |u - v|) := by
  have h := (abs_le.mp (hψ.lip u v)).2
  calc ψ u = Real.exp (Real.log (ψ u)) := (Real.exp_log (hψ.pos u)).symm
    _ ≤ Real.exp (Real.log (ψ v) + β * |u - v|) := Real.exp_le_exp.mpr (by linarith)
    _ = ψ v * Real.exp (β * |u - v|) := by rw [Real.exp_add, Real.exp_log (hψ.pos v)]

omit [NeZero N] in
/-- `v_{ik}(s') ≤ e^{β|b(s') − b(s)|} v_{ik}(s)`. -/
private theorem el_cut_time (hψ : IsLogLip β ψ) (hG : IsSpreadKernel N CG L₀ G) (s s' : ℝ)
    (y : ℝ × ℝ) (i k : Site N) : cutWeight ψ b G L₀ s' y i k ≤ Real.exp (β * |b s' - b s|) *
    cutWeight ψ b G L₀ s y i k := by
  have hg : 0 ≤ (G y i + G y k) / 2 := by linarith [hG.nonneg y i, hG.nonneg y k]
  unfold cutWeight symWeight
  split_ifs
  · unfold profU
    split_ifs with hr
    · have h := el_psi_le hψ (Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s')
        (Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s)
      rw [show Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s' -
          (Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s) = -(b s' - b s) by ring,
        abs_neg] at h
      have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg ‖siteVec N i - siteVec N k‖)
      calc ‖siteVec N i - siteVec N k‖ ^ 2 * ψ (Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s') *
            (G y i + G y k) / 2 =
          ‖siteVec N i - siteVec N k‖ ^ 2 * ψ (Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s') *
            ((G y i + G y k) / 2) := by ring
        _ ≤ ‖siteVec N i - siteVec N k‖ ^ 2 * (ψ (Real.logb 2 ‖siteVec N i - siteVec N k‖ - b s) *
            Real.exp (β * |b s' - b s|)) * ((G y i + G y k) / 2) :=
            mul_le_mul_of_nonneg_right h2 hg
        _ = _ := by ring
    · simp
  · simp

end Weights

/-! ### Measurability of the link objects in the entries -/

section Meas

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
  {X : α → Matrix (Site N) (Site N) ℂ} {Y : α → Site N → Site N → ℝ}

omit [NeZero N] in
/-- `a ↦ W_{ik}(X a)` is measurable. -/
private theorem el_mW (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => scatW (X a) i k := by
  simp only [scatW, Matrix.sub_apply]
  exact ((hX i k).sub measurable_const).norm.pow_const 2

/-- `a ↦ α_j(X a)` is measurable. -/
private theorem el_mAlpha (hX : ∀ i k, Measurable fun a => X a i k) (j : Site N) :
    Measurable fun a => scatAlpha (X a) j :=
  Finset.measurable_sum _ fun k _ => el_mW hX j k

/-- `a ↦ P_{jk}(X a)` is measurable. -/
private theorem el_mP (hX : ∀ i k, Measurable fun a => X a i k) (j k : Site N) :
    Measurable fun a => scatP (X a) j k :=
  (el_mW hX j k).div (el_mAlpha hX j)

/-- `a ↦ q_{ik}(X a)` is measurable. -/
private theorem el_mQ (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => wQ (scatW (X a)) i k := by
  unfold wQ wAlpha
  exact (el_mW hX i k).div ((Finset.measurable_sum _ fun k _ => el_mW hX i k).mul
    (Finset.measurable_sum _ fun j _ => el_mW hX k j))

/-- `a ↦ h_{ik}(X a)` is measurable. -/
private theorem el_mH (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => wH (scatW (X a)) i k := by
  unfold wH
  exact (el_mQ hX i k).div (measurable_const.add (el_mQ hX i k))

/-- `a ↦ a_{ik}(X a)` is measurable. -/
private theorem el_mClip (A : ℝ) (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => clipA A (X a) i k :=
  (el_mH hX i k).add measurable_const

/-- `a ↦ a'_{ik}(X a)` is measurable. -/
private theorem el_mClipMax (A : ℝ) (hX : ∀ i k, Measurable fun a => X a i k) (i k : Site N) :
    Measurable fun a => clipAmax A (X a) i k :=
  (el_mH hX i k).max measurable_const

/-- `log₊` is measurable. -/
private theorem el_mPosLog : Measurable Real.posLog := by
  unfold Real.posLog; exact measurable_const.max Real.measurable_log

/-- `a ↦ ℋ(X a, Y a)` is measurable. -/
private theorem el_mEntropyH (A : ℝ) (hX : ∀ i k, Measurable fun a => X a i k)
    (hY : ∀ i k, Measurable fun a => Y a i k) : Measurable fun a => entropyH A (X a) (Y a) := by
  unfold entropyH logL
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
  exact ((el_mW hX i k).mul (hY i k)).mul (Real.measurable_log.comp
    (measurable_const.add ((measurable_const.mul (el_mQ hX i k)).div
      (measurable_const.add (el_mQ hX i k)))))

/-- `a ↦ d(X a, Y a)` is measurable. -/
private theorem el_mWEnergy (hX : ∀ i k, Measurable fun a => X a i k)
    (hY : ∀ i k, Measurable fun a => Y a i k) : Measurable fun a => wEnergy (X a) (Y a) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    (el_mW hX i k).mul (hY i k)

/-- `a ↦ 𝒫(X a, Y a)` is measurable. -/
private theorem el_mLossP (A : ℝ) (hX : ∀ i k, Measurable fun a => X a i k)
    (hY : ∀ i k, Measurable fun a => Y a i k) : Measurable fun a => lossP A (X a) (Y a) := by
  unfold lossP
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_
  refine (((el_mAlpha hX j).mul (el_mP hX j i)).mul (el_mP hX j k)).mul ?_
  refine ((hY i k).mul (el_mPosLog.comp ?_)).add ((hY i j).mul (el_mPosLog.comp ?_))
  · exact ((el_mClip A hX i j).min (el_mClip A hX j k)).div
      ((el_mClip A hX i k).add ((el_mClip A hX i j).mul (el_mClip A hX j k)))
  · exact (el_mClip A hX i j).div (el_mClip A hX j k)

/-- `a ↦ 𝒫_max(X a, Y a)` is measurable. -/
private theorem el_mLossPmax (A : ℝ) (hX : ∀ i k, Measurable fun a => X a i k)
    (hY : ∀ i k, Measurable fun a => Y a i k) : Measurable fun a => lossPmax A (X a) (Y a) := by
  unfold lossPmax
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_
  refine (((el_mAlpha hX j).mul (el_mP hX j i)).mul (el_mP hX j k)).mul ?_
  refine ((hY i k).mul (el_mPosLog.comp ?_)).add ((hY i j).mul (el_mPosLog.comp ?_))
  · exact ((el_mClipMax A hX i j).min (el_mClipMax A hX j k)).div
      ((el_mClipMax A hX i k).add ((el_mClipMax A hX i j).mul (el_mClipMax A hX j k)))
  · exact (el_mClipMax A hX i j).div (el_mClipMax A hX j k)

/-- `a ↦ d(X a)` is measurable. -/
private theorem el_mTrans (hX : ∀ i k, Measurable fun a => X a i k) :
    Measurable fun a => transEnergy (X a) := by
  simp only [el_transEnergy_eq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    (el_mW hX i k).mul measurable_const

end Meas

/-! ### Measurability on the clock space -/

section ClockMeas

variable {ι : Type*} [Fintype ι] {n m : ℕ}

omit [Fintype ι] in
/-- The seed of node `k` is measurable. -/
private theorem el_seed_meas (k : ℕ) : Measurable fun c : ClockSpace ι n m => clockSeedAt c k := by
  unfold clockSeedAt; by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dite_eq_right hk]
    exact measurable_const

omit [Fintype ι] in
/-- The coin of copy `a` on step `i` is measurable. -/
private theorem el_coin_meas (i : ℕ) (a : Fin m) :
    Measurable fun c : ClockSpace ι n m => clockCoin c i a :=
  (measurable_pi_apply a).comp (measurable_fst.comp (el_seed_meas (i + 1)))

omit [Fintype ι] in
/-- Membership in the rung set at node `k` is measurable. -/
private theorem el_memRung_meas (k : ℕ) (a : Fin m) :
    MeasurableSet {c : ClockSpace ι n m | a ∈ clockRung c k} := by
  have h : {c : ClockSpace ι n m | a ∈ clockRung c k} =
      ⋃ i, ⋃ (_ : i < k), (fun c : ClockSpace ι n m => clockCoin c i a) ⁻¹' {true} := by
    ext c
    simp [clockRung]
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    el_coin_meas i a (measurableSet_singleton true)

omit [Fintype ι] in
/-- The event `{A_k = A}` is measurable. -/
private theorem el_rung_meas (k : ℕ) (A : Finset (Fin m)) :
    MeasurableSet {c : ClockSpace ι n m | clockRung c k = A} := by
  have h : {c : ClockSpace ι n m | clockRung c k = A} =
      ⋂ a, {c : ClockSpace ι n m | a ∈ clockRung c k ↔ a ∈ A} := by
    ext c
    simp [Finset.ext_iff]
  rw [h]
  refine MeasurableSet.iInter fun a => ?_
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using el_memRung_meas k a
  · simpa only [ha, iff_false, Set.compl_ofPred] using (el_memRung_meas k a).compl

omit [Fintype ι] in
/-- The shift of copy `a` at node `j` is the shift drawn at its closure step. -/
private theorem el_Y_eq (c : ClockSpace ι n m) (j : ℕ) (a : Fin m) :
    clockY c j a = ∑ i ∈ Finset.range j,
      if clockCoin c i a = true ∧ a ∉ clockRung c i then (clockSeedAt c (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung c (j + 1) ↔ a ∈ clockRung c j ∨ clockCoin c j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung c j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY; rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY c j a = 0 := ite_eq_right h
      rw [hzero, zero_add]; unfold clockY; by_cases hc : clockCoin c j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin c i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift; rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin c j a = true ∧ a ∉ clockRung c j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung c (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

omit [Fintype ι] in
/-- The shifts at node `j` are measurable. -/
private theorem el_Y_meas (j : ℕ) : Measurable fun c : ClockSpace ι n m => clockY c j := by
  refine Measurable.of_eval fun a => ?_; simp_rw [el_Y_eq]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · exact (el_coin_meas i a (measurableSet_singleton true)).inter (el_memRung_meas i a).compl
  · exact (measurable_pi_apply a).comp (measurable_snd.comp (el_seed_meas (i + 1)))

omit [Fintype ι] in
/-- A state function, jointly measurable in a parameter and the shifts for every closed set,
is measurable at node `k` jointly with the parameter. -/
private theorem el_node_meas {β : Type*} [MeasurableSpace β]
    {H : β → Finset (Fin m) → (Fin m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : β × (Fin m → ℝ) => H p.1 A p.2) (k : ℕ) :
    Measurable fun p : β × ClockSpace ι n m => H p.1 (clockRung p.2 k) (clockY p.2 k) := by
  have hsum : (fun p : β × ClockSpace ι n m => H p.1 (clockRung p.2 k) (clockY p.2 k)) =
      fun p => ∑ A : Finset (Fin m), if clockRung p.2 k = A then H p.1 A (clockY p.2 k) else 0 := by
    funext p
    rw [Finset.sum_ite_eq Finset.univ (clockRung p.2 k) fun A => H p.1 A (clockY p.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ => Measurable.ite ?_
    ((hH A).comp (measurable_fst.prodMk ((el_Y_meas k).comp measurable_snd))) measurable_const
  exact measurable_snd (el_rung_meas k A)

omit [Fintype ι] in
/-- A state function measurable in the shifts for every closed set is measurable at node `k`. -/
private theorem el_node_meas' {H : Finset (Fin m) → (Fin m → ℝ) → ℝ} (hH : ∀ A, Measurable (H A))
    (k : ℕ) : Measurable fun c : ClockSpace ι n m => H (clockRung c k) (clockY c k) := by
  have h := el_node_meas (β := Unit) (H := fun _ A y => H A y) (ι := ι) (n := n)
    (fun A => (hH A).comp measurable_snd) k
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

/-- The generator of a parametrized state function is jointly measurable. -/
private theorem el_gen_meas {β : Type*} [MeasurableSpace β] (ν : Fin m → Measure ℝ)
    [∀ a, SFinite (ν a)] {F : β → Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hF : ∀ A s, Measurable fun p : β × (Fin m → ℝ) => F p.1 A p.2 s) (A : Finset (Fin m))
    (s : ℝ) : Measurable fun p : β × (Fin m → ℝ) => clockGen ν (F p.1) A p.2 s := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (β × (Fin m → ℝ)) × ℝ =>
      F q.1.1 (insert a A) (Function.update q.1.2 a q.2) s - F q.1.1 A q.1.2 s :=
    ((hF (insert a A) s).comp (measurable_fst.fst.prodMk
      (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))).sub
      ((hF A s).comp measurable_fst)
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (p : β × (Fin m → ℝ)) (z : ℝ) =>
      F p.1 (insert a A) (Function.update p.2 a z) s - F p.1 A p.2 s)
    hj.stronglyMeasurable).measurable

/-- The squared-jump rate of a parametrized state function is jointly measurable. -/
private theorem el_sq_meas {β : Type*} [MeasurableSpace β] (ν : Fin m → Measure ℝ)
    [∀ a, SFinite (ν a)] {F : β → Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ}
    (hF : ∀ A s, Measurable fun p : β × (Fin m → ℝ) => F p.1 A p.2 s) (A : Finset (Fin m))
    (s : ℝ) : Measurable fun p : β × (Fin m → ℝ) => clockSqRate ν (F p.1) A p.2 s := by
  unfold clockSqRate
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (β × (Fin m → ℝ)) × ℝ =>
      (F q.1.1 (insert a A) (Function.update q.1.2 a q.2) s - F q.1.1 A q.1.2 s) ^ 2 :=
    (((hF (insert a A) s).comp (measurable_fst.fst.prodMk
      (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))).sub
      ((hF A s).comp measurable_fst)).pow_const 2
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (p : β × (Fin m → ℝ)) (z : ℝ) =>
      (F p.1 (insert a A) (Function.update p.2 a z) s - F p.1 A p.2 s) ^ 2)
    hj.stronglyMeasurable).measurable

/-- The generator of a state function measurable in the shifts is measurable. -/
private theorem el_gen_meas₀ (ν : Fin m → Measure ℝ) [∀ a, SFinite (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} (hF : ∀ A s, Measurable fun y => F A y s)
    (A : Finset (Fin m)) (s : ℝ) : Measurable fun y => clockGen ν F A y s := by
  unfold clockGen
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (Fin m → ℝ) × ℝ =>
      F (insert a A) (Function.update q.1 a q.2) s - F A q.1 s :=
    ((hF (insert a A) s).comp measurable_update').sub ((hF A s).comp measurable_fst)
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (y : Fin m → ℝ) (z : ℝ) => F (insert a A) (Function.update y a z) s - F A y s)
    hj.stronglyMeasurable).measurable

/-- The squared-jump rate of a state function measurable in the shifts is measurable. -/
private theorem el_sq_meas₀ (ν : Fin m → Measure ℝ) [∀ a, SFinite (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} (hF : ∀ A s, Measurable fun y => F A y s)
    (A : Finset (Fin m)) (s : ℝ) : Measurable fun y => clockSqRate ν F A y s := by
  unfold clockSqRate
  refine Finset.measurable_sum _ fun a _ => ?_
  have hj : Measurable fun q : (Fin m → ℝ) × ℝ =>
      (F (insert a A) (Function.update q.1 a q.2) s - F A q.1 s) ^ 2 :=
    (((hF (insert a A) s).comp measurable_update').sub ((hF A s).comp measurable_fst)).pow_const 2
  exact (StronglyMeasurable.integral_prod_right (ν := ν a)
    (f := fun (y : Fin m → ℝ) (z : ℝ) => (F (insert a A) (Function.update y a z) s - F A y s) ^ 2)
    hj.stronglyMeasurable).measurable

end ClockMeas

/-! ### Elementary estimates -/

section Elementary

/-- `√x √y ≤ (t x + y/t)/2` for `x, y ≥ 0`, `t > 0`. -/
private theorem el_amgm {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    Real.sqrt x * Real.sqrt y ≤ (t * x + y / t) / 2 := by
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have h : 0 ≤ (t * Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
  have key : 2 * t * (Real.sqrt x * Real.sqrt y) ≤ t ^ 2 * x + y := by nlinarith
  have e : (t * x + y / t) / 2 = (t ^ 2 * x + y) / (2 * t) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
private theorem el_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- If `X ≤ (t a + b/t)/2` for all `t > 0`, then `X ≤ √a √b`. -/
private theorem el_sqrt_of_amgm {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * a + b / t) / 2) : X ≤ Real.sqrt a * Real.sqrt b := by
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    rw [Real.sqrt_zero, zero_mul]; by_contra hX; push Not at hX
    have h1 := h ((b + 1) / X) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : b * X / (b + 1) < 2 * X := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    rw [Real.sqrt_zero, mul_zero]; by_contra hX; push Not at hX
    have h1 := h (X / (a + 1)) (by positivity)
    rw [zero_div, add_zero] at h1
    have h2 : X / (a + 1) * a < 2 * X := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hsa := Real.sqrt_pos.2 ha0
  have hsb := Real.sqrt_pos.2 hb0
  have h1 := h (Real.sqrt b / Real.sqrt a) (div_pos hsb hsa)
  have e : (Real.sqrt b / Real.sqrt a * a + b / (Real.sqrt b / Real.sqrt a)) / 2 =
      Real.sqrt a * Real.sqrt b := by
    have e1 : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
    have e2 : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb).symm
    rw [e1, e2]
    field_simp
    rw [Real.sqrt_sq hsa.le, Real.sqrt_sq hsb.le]
    ring
  linarith

/-- `∫ √f ≤ √(μ(Ω)) √(∫ f)` for `f ≥ 0` integrable on a finite measure. -/
private theorem el_int_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) {c : ℝ} (hc : μ.real Set.univ ≤ c) : ∫ x,
    Real.sqrt (f x) ∂μ ≤ Real.sqrt (∫ x, f x ∂μ) * Real.sqrt c := by
  have hc0 : 0 ≤ c := le_trans measureReal_nonneg hc
  have hsi : Integrable (fun x => Real.sqrt (f x)) μ := by
    refine Integrable.mono' ((hf.add (integrable_const 1)).div_const 2)
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := el_amgm (hf0 x) zero_le_one one_pos
    rw [Real.sqrt_one, mul_one, one_mul, div_one] at this; simpa using this
  refine el_sqrt_of_amgm (integral_nonneg hf0) hc0 fun t ht => ?_
  have hpt : ∀ x, Real.sqrt (f x) ≤ (t * f x + 1 / t) / 2 := fun x => by
    have := el_amgm (hf0 x) zero_le_one ht; rwa [Real.sqrt_one, mul_one] at this
  calc ∫ x, Real.sqrt (f x) ∂μ ≤ ∫ x, (t * f x + 1 / t) / 2 ∂μ :=
        integral_mono hsi (((hf.const_mul t).add (integrable_const _)).div_const 2) hpt
    _ = (t * ∫ x, f x ∂μ + μ.real Set.univ * (1 / t)) / 2 := by
        rw [integral_div, integral_add (hf.const_mul t) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul]
    _ ≤ (t * ∫ x, f x ∂μ + c / t) / 2 := by
        have : μ.real Set.univ * (1 / t) ≤ c / t := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hc ht.le
        linarith

/-- `√((D + ε)(E + ε')) ≤ √(D E) + √(ε B + ε' B + ε ε')` when `D, E ≤ B`. -/
private theorem el_sqrt_shift {D E ε ε' B : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (hDB : D ≤ B) (hEB : E ≤ B) :
    Real.sqrt ((D + ε) * (E + ε')) ≤ Real.sqrt (D * E) + Real.sqrt (ε * B + ε' * B + ε * ε') := by
  have h1 : (D + ε) * (E + ε') ≤ D * E + (ε * B + ε' * B + ε * ε') := by nlinarith
  calc Real.sqrt ((D + ε) * (E + ε')) ≤ Real.sqrt (D * E + (ε * B + ε' * B + ε * ε')) :=
        Real.sqrt_le_sqrt h1
    _ ≤ _ := el_sqrt_add_le (by positivity) (by nlinarith)

/-- `n K e^{−c n} ≤ ε` for all large `n`. -/
private theorem el_exp_small {c K ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n : ℝ) * K * Real.exp (-(c * n)) ≤ ε := by
  refine ⟨⌈2 * K / (c ^ 2 * ε)⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : (⌈2 * K / (c ^ 2 * ε)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hceil := Nat.le_ceil (2 * K / (c ^ 2 * ε))
  have hexp : (c * n) ^ 2 / 2 ≤ Real.exp (c * n) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ c * n)
    nlinarith [sq_nonneg (c * n)]
  have hpos : 0 < Real.exp (c * n) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have h2 : 2 * K / (c ^ 2 * ε) ≤ n := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith [mul_le_mul_of_nonneg_left hexp hε.le]

end Elementary

/-! ### The compensated jump sum on the clock grid -/

section ClockSum

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- `|𝓛F| ≤ m · 2‖F‖`. -/
private theorem el_gen_abs (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ} (hFb : ∀ A y s, |F A y s| ≤ Fb)
    (A : Finset (Fin m)) (y : Fin m → ℝ) (s : ℝ) : |clockGen ν F A y s| ≤ m * (2 * Fb) := by
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ 0 0)
  unfold clockGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) s - F A y s) ∂ν a| ≤
        ∑ _a ∈ Aᶜ, 2 * Fb := Finset.sum_le_sum fun a _ => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := 2 * Fb) (ae_of_all _ fun z => ?_)).trans
            (by rw [probReal_univ, mul_one])
          rw [Real.norm_eq_abs]; have h1 := hFb (insert a A) (Function.update y a z) s
          have h2 := hFb A y s; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    _ ≤ m * (2 * Fb) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- `|ΓF| ≤ m (2‖F‖)²`. -/
private theorem el_sq_abs (ν : Fin m → Measure ℝ) [∀ a, IsProbabilityMeasure (ν a)]
    {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ} (hFb : ∀ A y s, |F A y s| ≤ Fb)
    (A : Finset (Fin m)) (y : Fin m → ℝ) (s : ℝ) : |clockSqRate ν F A y s| ≤ m * (2 * Fb) ^ 2 := by
  unfold clockSqRate
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Aᶜ, |∫ z, (F (insert a A) (Function.update y a z) s - F A y s) ^ 2 ∂ν a| ≤
        ∑ _a ∈ Aᶜ, (2 * Fb) ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le_const (C := (2 * Fb) ^ 2)
            (ae_of_all _ fun z => ?_)).trans (by rw [probReal_univ, mul_one])
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := hFb (insert a A) (Function.update y a z) s; have h2 := hFb A y s
          have h3 : |F (insert a A) (Function.update y a z) s - F A y s| ≤ 2 * Fb := by
            rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
          calc (F (insert a A) (Function.update y a z) s - F A y s) ^ 2 =
              |F (insert a A) (Function.update y a z) s - F A y s| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * Fb) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ ≤ m * (2 * Fb) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The sum `R` over `k < J` of the jump parts minus `h_k 𝓛F(A_k, y_k, s_{k+1})` has
`𝖤R² ≤ 2 Σ_k (𝖤 h_k ΓF + 6m²‖F‖²h_k²) + 2 (Σ_k 3m²‖F‖h_k²)²`. -/
private theorem el_clock_R (g : GridNodes n) (ν : Fin m → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] {F : Finset (Fin m) → (Fin m → ℝ) → ℝ → ℝ} {Fb : ℝ}
    (hFm : ∀ A s, Measurable fun y => F A y s) (hFb : ∀ A y s, |F A y s| ≤ Fb) (J : ℕ) : ∫ c,
    (∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k * clockGen ν F (clockRung c k)
    (clockY c k) (clockTime g (k + 1)))) ^ 2 ∂(clockMeasure (ι := ι) g ν) ≤ 2 *
    (∑ k ∈ Finset.range J, ((∫ c, clockStep g k * clockSqRate ν F (clockRung c k) (clockY c k)
    (clockTime g (k + 1)) ∂(clockMeasure (ι := ι) g ν)) + 6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2)) +
    2 * (∑ k ∈ Finset.range J, 3 * m ^ 2 * Fb * clockStep g k ^ 2) ^ 2 := by
  set μ := clockMeasure (ι := ι) g ν with hμ
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb ∅ 0 0)
  -- measurability of the node quantities
  have hjm : ∀ k, Measurable (clockJump (ι := ι) g F k) := fun k => by
    have h1 := el_node_meas' (ι := ι) (n := n) (H := fun A y => F A y (clockTime g (k + 1)))
      (fun A => hFm A _) (k + 1)
    have h2 := el_node_meas' (ι := ι) (n := n) (H := fun A y => F A y (clockTime g (k + 1)))
      (fun A => hFm A _) k
    change Measurable fun c => F (clockRung c (k + 1)) (clockY c (k + 1)) (clockTime g (k + 1)) -
      F (clockRung c k) (clockY c k) (clockTime g (k + 1))
    exact h1.sub h2
  have hgm : ∀ (k : ℕ) (s : ℝ), Measurable fun c : ClockSpace ι n m =>
      clockGen ν F (clockRung c k) (clockY c k) s := fun k s => by
    exact el_node_meas' (H := fun A y => clockGen ν F A y s)
      (fun A => el_gen_meas₀ ν hFm A s) k
  have hsm : ∀ (k : ℕ) (s : ℝ), Measurable fun c : ClockSpace ι n m =>
      clockSqRate ν F (clockRung c k) (clockY c k) s := fun k s => by
    exact el_node_meas' (H := fun A y => clockSqRate ν F A y s)
      (fun A => el_sq_meas₀ ν hFm A s) k
  -- bounds
  have hjb : ∀ k c, |clockJump (ι := ι) g F k c| ≤ 2 * Fb := fun k c => by
    unfold clockJump; have h1 := hFb (clockRung c (k + 1)) (clockY c (k + 1)) (clockTime g (k + 1))
    have h2 := hFb (clockRung c k) (clockY c k) (clockTime g (k + 1)); rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hgb := el_gen_abs ν hFb
  have hsb := el_sq_abs ν hFb
  -- integrability
  have hjL2 : ∀ k, MemLp (clockJump (ι := ι) g F k) 2 μ := fun k =>
    MemLp.of_bound (hjm k).aestronglyMeasurable (2 * Fb)
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hjb k c)
  have hji : ∀ k, Integrable (clockJump (ι := ι) g F k) μ := fun k =>
    (hjL2 k).integrable one_le_two
  have hgi : ∀ k s, Integrable (fun c : ClockSpace ι n m =>
      clockGen ν F (clockRung c k) (clockY c k) s) μ := fun k s =>
    Integrable.of_bound (hgm k s).aestronglyMeasurable (m * (2 * Fb))
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hgb _ _ _)
  have hsi : ∀ k s, Integrable (fun c : ClockSpace ι n m =>
      clockSqRate ν F (clockRung c k) (clockY c k) s) μ := fun k s =>
    Integrable.of_bound (hsm k s).aestronglyMeasurable (m * (2 * Fb) ^ 2)
      (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hsb _ _ _)
  set D : ℕ → ClockSpace ι n m → ℝ := fun k c =>
    clockJump g F k c - μ[clockJump g F k | clockPast ι n m k] c with hD
  set E : ℕ → ClockSpace ι n m → ℝ := fun k c =>
    μ[clockJump g F k | clockPast ι n m k] c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)) with hE
  have hDL2 : ∀ k, MemLp (D k) 2 μ := fun k => (hjL2 k).sub ((hjL2 k).condExp one_le_two)
  have hSL2 : MemLp (fun c => ∑ k ∈ Finset.range J, D k c) 2 μ := by
    have := memLp_finsetSum' (Finset.range J) fun k _ => hDL2 k
    refine this.ae_eq (ae_of_all _ fun c => ?_); simp [Finset.sum_apply]
  have hEi : ∀ k, Integrable (E k) μ := fun k =>
    integrable_condExp.sub ((hgi k _).const_mul _)
  have he : ∀ c, ∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1))) =
      (∑ k ∈ Finset.range J, D k c) + ∑ k ∈ Finset.range J, E k c := fun c => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hD, hE]
    ring
  set B := ∑ k ∈ Finset.range J, 3 * m ^ 2 * Fb * clockStep g k ^ 2 with hB
  have hEae : ∀ᵐ c ∂μ, |∑ k ∈ Finset.range J, E k c| ≤ B := by
    have h := ae_all_iff.2 fun k : ℕ => clock_step_mean (ι := ι) g ν hFm hFb k
    filter_upwards [h] with c hc
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hc k)
  have hRm : Measurable fun c => ∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1))) :=
    Finset.measurable_sum _ fun k _ => (hjm k).sub (measurable_const.mul (hgm k _))
  have hRb : ∀ c, |∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)))| ≤
      ∑ k ∈ Finset.range J, (2 * Fb + |clockStep g k| * (m * (2 * Fb))) := fun c =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      refine (abs_sub _ _).trans (add_le_add (hjb k c) ?_); rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgb _ _ _) (abs_nonneg _))
  have hR2i : Integrable (fun c => (∑ k ∈ Finset.range J, (clockJump g F k c - clockStep g k *
      clockGen ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)))) ^ 2) μ := by
    refine Integrable.of_bound (hRm.pow_const 2).aestronglyMeasurable
      ((∑ k ∈ Finset.range J, (2 * Fb + |clockStep g k| * (m * (2 * Fb)))) ^ 2)
      (ae_of_all _ fun c => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRb c) 2
  -- the martingale part
  have hM : ∫ c, (∑ k ∈ Finset.range J, D k c) ^ 2 ∂μ ≤
      ∑ k ∈ Finset.range J, ∫ c, clockJump g F k c ^ 2 ∂μ := by
    have hdoob := clock_doob (ι := ι) g ν hFm hFb J
    have hiso := clock_isometry_jump (ι := ι) g ν hFm hFb J
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hiso
    filter_upwards [hdoob] with c hc
    rw [hc]
    simp only [hD]
    ring
  have hjsq : ∀ k, ∫ c, clockJump g F k c ^ 2 ∂μ ≤
      ∫ c, clockStep g k * clockSqRate ν F (clockRung c k) (clockY c k) (clockTime g (k + 1)) ∂μ +
        6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2 := fun k => by
    have h := clock_step_sq (ι := ι) g ν hFm hFb k
    rw [← integral_condExp (gridPast_le k)]
    have hci : Integrable (μ[fun c => clockJump g F k c ^ 2 | clockPast ι n m k]) μ :=
      integrable_condExp
    calc ∫ c, (μ[fun c => clockJump g F k c ^ 2 | clockPast ι n m k]) c ∂μ ≤
          ∫ c, (clockStep g k * clockSqRate ν F (clockRung c k) (clockY c k)
            (clockTime g (k + 1)) + 6 * m ^ 2 * Fb ^ 2 * clockStep g k ^ 2) ∂μ := by
          refine integral_mono_ae hci (((hsi k _).const_mul _).add (integrable_const _)) ?_
          filter_upwards [h] with c hc
          have := (abs_le.1 hc).2
          linarith
      _ = _ := by
          rw [integral_add ((hsi k _).const_mul _) (integrable_const _), integral_const,
            probReal_univ, one_smul]
  calc _ ≤ ∫ c, (2 * (∑ k ∈ Finset.range J, D k c) ^ 2 + 2 * B ^ 2) ∂μ := by
        refine integral_mono_ae hR2i ((hSL2.integrable_sq.const_mul 2).add (integrable_const _)) ?_
        filter_upwards [hEae] with c hc; rw [he c]
        have h1 : (∑ k ∈ Finset.range J, E k c) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        nlinarith [sq_nonneg ((∑ k ∈ Finset.range J, D k c) - ∑ k ∈ Finset.range J, E k c)]
    _ = 2 * ∫ c, (∑ k ∈ Finset.range J, D k c) ^ 2 ∂μ + 2 * B ^ 2 := by
        rw [integral_add (hSL2.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ _ := by
        have := hM.trans (Finset.sum_le_sum fun k _ => hjsq k); linarith

end ClockSum

/-! ### The experiment: measurability, the feeding terms and the count event -/

section Exp

variable (e : Experiment)

/-- The matrix `U₀ = B diag(ω_j μ_j) B` of (43.16) at the state `(A, y)`. -/
def entropyLink_U0 (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) :
    Matrix (Site e.N) (Site e.N) ℂ :=
  (e.state w A y - 1) * Matrix.diagonal (fun j => (copyOmega e.τ (e.closed A) j : ℂ) *
    e.copyMean w A y j) * (e.state w A y - 1)

/-- `M_v = Σ_{ik} v_{ik} |(U₀)_{ik}|²` of (43.16). -/
def entropyLink_M (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (v : Site e.N → Site e.N → ℝ) : ℝ :=
  ∑ i, ∑ k, v i k * ‖entropyLink_U0 e w A y i k‖ ^ 2

/-- `J_v = Σ_j ω_j |μ_j| (d_j(v) + α_j T_j(v))` of (43.16). -/
def entropyLink_J (w : e.Sample) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (v : Site e.N → Site e.N → ℝ) : ℝ :=
  ∑ j, copyOmega e.τ (e.closed A) j * ‖e.copyMean w A y j‖ *
    ((∑ k, scatW (e.state w A y) j k * v j k) +
      scatAlpha (e.state w A y) j * ∑ i, ∑ k, scatP (e.state w A y) j i *
        scatP (e.state w A y) j k * v i k)

/-- `z ↦ μ(z)` is measurable. -/
private theorem el_mCloseMean (ν : Measure ℝ) [SFinite ν] (β : ℝ) :
    Measurable fun z : ℂ => closeMean ν β z := by
  unfold closeMean
  refine Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) measurable_const ?_
  have h : Measurable fun q : ℂ × ℝ => closeGamma q.1 (closePhase β q.2) := by
    unfold closeGamma closePhase; fun_prop
  exact (StronglyMeasurable.integral_prod_right (ν := ν)
    (f := fun (z : ℂ) (y : ℝ) => closeGamma z (closePhase β y)) h.stronglyMeasurable).measurable

/-- The angular mean at site `i` is measurable in the sample and the shifts. -/
private theorem el_mCopyMean [SFinite e.shift] (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
  unfold Experiment.copyMean
  split_ifs
  · refine (el_mCloseMean _ _).comp (measurable_const.add (measurable_const.mul ?_))
    simp only [Matrix.sub_apply]; exact (e.state_measurable A i i).sub measurable_const
  · exact measurable_const

/-- The entries of the state are measurable in a parameter that maps measurably to the sample
and the shifts. -/
private theorem el_mState {α : Type*} [MeasurableSpace α] (A : Finset (Fin e.m))
    {f : α → e.Sample × (Fin e.m → ℝ)} (hf : Measurable f) (i k : Site e.N) :
    Measurable fun a => e.state (f a).1 A (f a).2 i k :=
  (e.state_measurable A i k).comp hf

/-- `𝒥` is measurable in the sample and the shifts. -/
private theorem el_mFeed [SFinite e.shift] (A : Finset (Fin e.m)) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.feedJ p.1 A p.2 := by
  unfold Experiment.feedJ siteEnergy
  refine Finset.measurable_sum _ fun i _ => (measurable_const.mul
    (el_mCopyMean e A i).norm).mul ?_
  exact Finset.measurable_sum _ fun j _ =>
    (el_mW (el_mState e A measurable_id) i j).mul measurable_const

/-- A state function, jointly measurable in a parameter, the sample and the shifts for every
closed set, is measurable at node `k` of the grid jointly with the parameter. -/
private theorem el_grid_meas {n : ℕ} {β : Type*} [MeasurableSpace β]
    {H : β → e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : (β × e.Sample) × (Fin e.m → ℝ) => H p.1.1 p.1.2 A p.2) (k : ℕ) :
    Measurable fun p : β × e.GridΩ n => H p.1 p.2.1 (clockRung p.2.2 k) (clockY p.2.2 k) := by
  have h := el_node_meas (ι := Fin 1) (n := n) (β := β × e.Sample)
    (H := fun q A y => H q.1 q.2 A y) hH k
  exact h.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- The weights `v`, `w`, `g_i u` are measurable in the centre. -/
private theorem el_mWeights {ψ b : ℝ → ℝ} {G : ℝ × ℝ → Site e.N → ℝ}
    (hG : ∀ i, Measurable fun y => G y i) (L₀ s : ℝ) (i k : Site e.N) : Measurable
    (fun y => symWeight ψ b G s y i k) ∧ Measurable (fun y => cutWeight ψ b G L₀ s y i k) ∧
    Measurable (fun y => oneWeight ψ b G s y i k) := by
  have hs : Measurable fun y => symWeight ψ b G s y i k := by
    unfold symWeight; exact (measurable_const.mul ((hG i).add (hG k))).div_const 2
  refine ⟨hs, ?_, ?_⟩
  · unfold cutWeight
    split_ifs
    · exact hs
    · exact measurable_const
  · unfold oneWeight
    exact (hG i).mul measurable_const

/-- `‖μ_i‖ ≤ C` at every state with nonnegative strengths, from the bound of the angular mean
at the copy scale. -/
private theorem el_copyMean_le (hτ0 : 0 ≤ e.τ) {Cμ : ℝ} (hCμ : 0 ≤ Cμ)
    (hang : ∀ z : ℂ, ‖z‖ < 1 → ‖closeMean e.shift (copyBeta e.τ e.ncp) z‖ ≤ Cμ)
    {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (i : Site e.N) : ‖e.copyMean w A y i‖ ≤ Cμ := by
  unfold Experiment.copyMean
  split_ifs with hn
  · set p := copyP e.τ (e.closed A) i
    have hβ0 : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have hn1 : (1 : ℝ) ≤ openCount (e.closed A) i := Nat.one_le_cast.2 hn
    have hp0 : 0 ≤ p := div_nonneg hβ0 (by unfold copyT; positivity)
    have hp1 : p ≤ 1 := by
      change copyBeta e.τ e.ncp / copyT e.τ (e.closed A) i ≤ 1; unfold copyT
      rcases hβ0.eq_or_lt with h | h
      · rw [← h, zero_div]; exact zero_le_one
      · rw [div_le_one (by nlinarith)]; nlinarith
    have hS := entry_norm_bound_of_unitary (e.state_unitary hτ0 hτ1 hw A y).1 i i
    have hb : ‖1 + (p : ℂ) * (e.state w A y - 1) i i‖ ≤ 1 := by
      have e1 : 1 + (p : ℂ) * (e.state w A y - 1) i i =
          ((1 - p : ℝ) : ℂ) + (p : ℂ) * e.state w A y i i := by
        rw [Matrix.sub_apply, Matrix.one_apply_eq]; push_cast; ring
      rw [e1]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg hp0]
      nlinarith
    by_cases h1 : ‖1 + (p : ℂ) * (e.state w A y - 1) i i‖ = 1
    · simp only [closeMean, h1, ↓reduceIte, norm_zero]; exact hCμ
    · exact hang _ (lt_of_le_of_ne hb h1)
  · rw [norm_zero]; exact hCμ

end Exp

/-! ### Grid times, the box and the count event -/

section Grid

variable {n : ℕ}

/-- Node times are monotone. -/
private theorem el_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  have h : ∀ i, clockTime g i = g.time ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
    intro i; unfold clockTime; split_ifs with hi
    · exact congrArg g.time (Fin.ext (min_eq_left hi).symm)
    · exact congrArg g.time (Fin.ext (min_eq_right (not_le.1 hi).le).symm)
  intro i j hij; rw [h, h]; exact g.strictMono.monotone (min_le_min hij le_rfl)

/-- `s_0 = 0`. -/
private theorem el_time_zero (g : GridNodes n) : clockTime g 0 = 0 := by
  simpa [clockTime] using g.time_zero

/-- `s_j ≥ 0`. -/
private theorem el_time_nonneg (g : GridNodes n) (j : ℕ) : 0 ≤ clockTime g j :=
  (el_time_zero g).symm.le.trans (el_time_mono g j.zero_le)

/-- `h_j ≥ 0`. -/
private theorem el_step_nonneg (g : GridNodes n) (j : ℕ) : 0 ≤ clockStep g j :=
  sub_nonneg.2 (el_time_mono g j.le_succ)

/-- `Σ_{k<j} h_k = s_j`. -/
private theorem el_step_sum (g : GridNodes n) (j : ℕ) :
    ∑ k ∈ Finset.range j, clockStep g k = clockTime g j := by
  have := Finset.sum_range_sub (clockTime g) j
  rw [el_time_zero, sub_zero] at this
  exact this

/-- `Σ_{k<j} h_k² ≤ s_j h₀` when every step before `j` is at most `h₀`. -/
private theorem el_step_sq_sum (g : GridNodes n) {j : ℕ} {h₀ : ℝ} (hh : ∀ k < j, clockStep g k ≤ h₀)
    : ∑ k ∈ Finset.range j, clockStep g k ^ 2 ≤ clockTime g j * h₀ := by
  rw [← el_step_sum g j, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hh k (Finset.mem_range.1 hk)) (el_step_nonneg g k)

end Grid

/-- The box `[0, N)²` has finite measure. -/
private theorem el_box_finite (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  have hc : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
    isCompact_Icc.prod isCompact_Icc
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono Set.Ico_subset_Icc_self
    Set.Ico_subset_Icc_self)) hc.measure_lt_top

/-- The box `[0, N)²` has area `N²`. -/
private theorem el_box_vol (N : ℕ) : volume.real (torusBox N) = (N : ℝ) ^ 2 := by
  rw [torusBox, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- `0 ≤ ξ ≤ 1`. -/
private theorem el_xi_bounds {β : ℝ} {ψ : ℝ → ℝ} (hψ : IsLogLip β ψ) (b : ℝ → ℝ) {L₀ t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : 0 ≤ profTail ψ b L₀ t₀ ∧ profTail ψ b L₀ t₀ ≤ 1 := by
  have hne : (ψ '' {v | ∃ s ∈ Set.Icc 0 t₀, Real.logb 2 L₀ - b s ≤ v}).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ ⟨0, ⟨le_rfl, ht₀⟩, le_rfl⟩⟩
  have hbdd : BddAbove (ψ '' {v | ∃ s ∈ Set.Icc 0 t₀, Real.logb 2 L₀ - b s ≤ v}) :=
    ⟨1, by rintro _ ⟨v, -, rfl⟩; exact hψ.le_one v⟩
  refine ⟨?_, csSup_le hne (by rintro _ ⟨v, -, rfl⟩; exact hψ.le_one v)⟩
  obtain ⟨x, hx⟩ := hne
  exact le_trans (by obtain ⟨v, -, rfl⟩ := hx; exact (hψ.pos v).le) (le_csSup hbdd hx)

section Count

variable (e : Experiment)

/-- The clock labels of the copies at site `x`. -/
def entropyLink_Labs (x : Site e.N) : Finset (Fin e.m) :=
  Finset.univ.map ⟨fun k : Fin e.ncp => e.lab (x, k), fun k k' h => by
    have := e.lab.injective h; simpa using this⟩

/-- There are `n_cp` labels at each site. -/
private theorem el_labs_card (x : Site e.N) : (entropyLink_Labs e x).card = e.ncp := by
  simp [entropyLink_Labs]

/-- `n_x` is the number of labels at `x` outside the clock set. -/
private theorem el_openCount_eq (A : Finset (Fin e.m)) (x : Site e.N) :
    openCount (e.closed A) x = (entropyLink_Labs e x \ A).card := by
  unfold openCount
  have : entropyLink_Labs e x \ A =
      (Finset.univ.filter fun k : Fin e.ncp => (x, k) ∉ e.closed A).map
      ⟨fun k : Fin e.ncp => e.lab (x, k), fun k k' h => by
        have := e.lab.injective h
        simpa using this⟩ := by
    ext a
    simp only [entropyLink_Labs, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_filter, Experiment.closed]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, fun ⟨a', ha', he⟩ => hk (by rw [← e.lab.apply_symm_apply a', he] at ha'; exact ha'),
        rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, fun h => hk ⟨_, h, e.lab.symm_apply_apply _⟩⟩
  rw [this, Finset.card_map]

/-- The count event: every site keeps more than `n_cp e^{−T}/2` open copies at node `n`. -/
def entropyLink_Good {n : ℕ} (T : ℝ) : Set (ClockSpace (Fin 1) n e.m) :=
  {c | ∀ x : Site e.N, (e.ncp : ℝ) * Real.exp (-T) / 2
      < ((entropyLink_Labs e x \ clockRung c n).card : ℝ)}

/-- The count event is measurable. -/
private theorem el_good_meas {n : ℕ} (T : ℝ) : MeasurableSet (entropyLink_Good e (n := n) T) := by
  have h : entropyLink_Good e (n := n) T = ⋂ x : Site e.N,
      ⋃ A ∈ (Finset.univ.filter fun A : Finset (Fin e.m) =>
      (e.ncp : ℝ) * Real.exp (-T) / 2 < ((entropyLink_Labs e x \ A).card : ℝ)),
      {c : ClockSpace (Fin 1) n e.m | clockRung c n = A} := by
    ext c
    simp [entropyLink_Good]
  rw [h]
  exact MeasurableSet.iInter fun x => Finset.measurableSet_biUnion _ fun A _ => el_rung_meas n A

/-- Every site keeps more than `n_cp e^{−T}/2` open copies at every node `k ≤ n` of the count
event. -/
private theorem el_good_count {n : ℕ} {T : ℝ} {c : ClockSpace (Fin 1) n e.m}
    (hc : c ∈ entropyLink_Good e T) {k : ℕ} (hk : k ≤ n) (x : Site e.N) :
    (e.ncp : ℝ) * Real.exp (-T) / 2 < openCount (e.closed (clockRung c k)) x := by
  rw [el_openCount_eq]
  refine (hc x).trans_le ?_
  exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl (clockRung_mono c hk))

/-- `P(Gᶜ) ≤ V e^{−n_cp e^{−T}/8}` at a grid ending at `T`. -/
private theorem el_good_compl {n : ℕ} (g : GridNodes n) (hν : IsProbabilityMeasure e.shift) {T : ℝ}
    (hT : clockTime g n = T) : (clockMeasure (ι := Fin 1) g fun _ => e.shift).real
    (entropyLink_Good e T)ᶜ ≤ (e.N : ℝ) ^ 2 * Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8)) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have hsub : (entropyLink_Good e (n := n) T)ᶜ ⊆ ⋃ x : Site e.N,
      {c : ClockSpace (Fin 1) n e.m | ((entropyLink_Labs e x \ clockRung c n).card : ℝ) ≤
        (entropyLink_Labs e x).card * Real.exp (-clockTime g n) / 2} := by
    intro c hc
    simp only [entropyLink_Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hc
    obtain ⟨x, hx⟩ := hc
    exact Set.mem_iUnion.2 ⟨x, by rw [Set.mem_ofPred_eq, el_labs_card, hT]; exact hx⟩
  rw [measureReal_def]
  have h1 := measure_mono (μ := clockMeasure (ι := Fin 1) g fun _ => e.shift) hsub
  have h2 := measure_iUnion_fintype_le (clockMeasure (ι := Fin 1) g fun _ => e.shift)
    fun x : Site e.N => {c : ClockSpace (Fin 1) n e.m |
        ((entropyLink_Labs e x \ clockRung c n).card : ℝ) ≤
        (entropyLink_Labs e x).card * Real.exp (-clockTime g n) / 2}
  have h3 : ∀ x : Site e.N, (clockMeasure (ι := Fin 1) g fun _ => e.shift)
      {c : ClockSpace (Fin 1) n e.m | ((entropyLink_Labs e x \ clockRung c n).card : ℝ) ≤
        (entropyLink_Labs e x).card * Real.exp (-clockTime g n) / 2} ≤
      ENNReal.ofReal (Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8))) := fun x => by
    have := clock_count_tail (ι := Fin 1) g (fun _ => e.shift) (entropyLink_Labs e x) n
    simp only [el_labs_card, hT] at this ⊢
    exact this
  have h4 := (h1.trans h2).trans (Finset.sum_le_sum fun x _ => h3 x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  have h5 : ((Fintype.card (Site e.N) : ENNReal) *
      ENNReal.ofReal (Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8)))) =
      ENNReal.ofReal ((e.N : ℝ) ^ 2 * Real.exp (-((e.ncp : ℝ) * Real.exp (-T) / 8))) := by
    rw [ENNReal.ofReal_mul (by positivity), ← el_card (N := e.N), ENNReal.ofReal_natCast]
  rw [h5] at h4
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4

/-- On the count event, at a node `k ≤ n`: `p_x ≤ 2e^T/n_cp` and `ω_x ≥ 1/2` at every site. -/
private theorem el_good_rows {n : ℕ} {T : ℝ} (hT : 2 ≤ T) (hτ0 : 0 < e.τ)
    (hτ : e.τ ≤ Real.exp (-(2 * T))) (hncp : 0 < e.ncp) {c : ClockSpace (Fin 1) n e.m}
    (hc : c ∈ entropyLink_Good e T) {k : ℕ} (hk : k ≤ n) (x : Site e.N) :
    copyP e.τ (e.closed (clockRung c k)) x ≤ 2 * Real.exp T / e.ncp ∧
      1 / 2 ≤ copyOmega e.τ (e.closed (clockRung c k)) x := by
  have hcnt := el_good_count e hc hk x
  set nx : ℝ := (openCount (e.closed (clockRung c k)) x : ℝ) with hnx
  have hN : (0 : ℝ) < e.ncp := by exact_mod_cast hncp
  have hE := Real.exp_pos (-T)
  have hnx0 : 0 < nx := lt_trans (by positivity) hcnt
  have he2 : Real.exp (-T) ≤ 1 / 7 := by
    have h1 : Real.exp (-T) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]; norm_num
    have h3 : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
    rw [h2] at h1; refine h1.trans ?_
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hτT : e.τ ≤ Real.exp (-T) ^ 2 := by
    rw [← Real.exp_natCast_mul]; convert hτ using 2; push_cast; ring
  have hτ1 : e.τ < 1 := by nlinarith
  set β := copyBeta e.τ e.ncp with hβ
  have hβ0 : 0 < β := div_pos (by linarith) hN
  have hβn : β * e.ncp = 1 - e.τ := by rw [hβ, copyBeta]; field_simp
  have ht : copyT e.τ (e.closed (clockRung c k)) x = e.τ + β * nx := rfl
  have htp : 0 < e.τ + β * nx := by positivity
  have hbnx : e.τ ≤ β * nx := by
    have h1 : β * (e.ncp * Real.exp (-T) / 2) ≤ β * nx := mul_le_mul_of_nonneg_left hcnt.le hβ0.le
    have h2 : β * (e.ncp * Real.exp (-T) / 2) = (1 - e.τ) * Real.exp (-T) / 2 := by
      rw [← hβn]; ring
    nlinarith
  constructor
  · change β / copyT e.τ (e.closed (clockRung c k)) x ≤ 2 * Real.exp T / e.ncp
    rw [ht, div_le_div_iff₀ htp hN]
    have h1 : e.ncp * Real.exp (-T) < 2 * nx := by linarith
    have h2 : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
    have h3 : (e.ncp : ℝ) < 2 * Real.exp T * nx := by
      have := mul_lt_mul_of_pos_left h1 (Real.exp_pos T); nlinarith
    have h4 : β * e.ncp ≤ β * (2 * Real.exp T * nx) := mul_le_mul_of_nonneg_left h3.le hβ0.le
    nlinarith
  · change 1 / 2 ≤ nx * (β / copyT e.τ (e.closed (clockRung c k)) x)
    rw [ht, mul_div_assoc', le_div_iff₀ htp]; nlinarith

end Count

/-! ### The pathwise inequality -/

/-- Summation of the per-step inequalities along the grid: with `X_{k+1} − X_k` the drift plus the
jump part, `X_J ≥ 0`, `𝓛X ≤ K d⁺ − 𝒫⁺/2 + E`, drift `≤ δ h d`, `𝒫 ≤ 2𝒫⁺`, `d⁺ ≤ 2d`:
`Σ h 𝒫 ≤ 4X_0 + 4R + (8K + 4δ) Σ h d + 4 Σ h E`, with `R = Σ (jump − h 𝓛X)`. -/
private theorem el_path (J : ℕ) (h X jump gen drift P Pp d dp E : ℕ → ℝ) {K δ : ℝ}
    (hX : ∀ k, X (k + 1) - X k = drift k + jump k) (hXJ : 0 ≤ X J)
    (hgen : ∀ k < J, gen k ≤ K * dp k - Pp k / 2 + E k) (hdrift : ∀ k < J, drift k ≤ δ * h k * d k)
    (hP : ∀ k < J, P k ≤ 2 * Pp k) (hd : ∀ k < J, dp k ≤ 2 * d k) (hh : ∀ k, 0 ≤ h k) (hK : 0 ≤ K) :
    ∑ k ∈ Finset.range J, h k * P k ≤ 4 * X 0 + 4 * (∑ k ∈ Finset.range J, (jump k - h k * gen k)) +
    (8 * K + 4 * δ) * (∑ k ∈ Finset.range J, h k * d k) + 4 * ∑ k ∈ Finset.range J, h k * E k := by
  have htel : X J - X 0 = ∑ k ∈ Finset.range J, (drift k + jump k) := by
    rw [← Finset.sum_range_sub X J]; exact Finset.sum_congr rfl fun k _ => hX k
  have hstep : ∀ k ∈ Finset.range J, h k * P k ≤
      4 * (jump k - h k * gen k) - 4 * jump k + 8 * K * (h k * d k) + 4 * (h k * E k) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have h1 : h k * gen k ≤ K * (h k * dp k) - h k * Pp k / 2 + h k * E k := by
      have := mul_le_mul_of_nonneg_left (hgen k hk') (hh k)
      linarith [show h k * (K * dp k - Pp k / 2 + E k) =
        K * (h k * dp k) - h k * Pp k / 2 + h k * E k by ring]
    have h2 : h k * P k ≤ 2 * (h k * Pp k) := by
      have := mul_le_mul_of_nonneg_left (hP k hk') (hh k); linarith
    have h3 : K * (h k * dp k) ≤ 2 * K * (h k * d k) := by
      have := mul_le_mul_of_nonneg_left (hd k hk') (mul_nonneg hK (hh k)); linarith
    linarith
  have hjump : -∑ k ∈ Finset.range J, jump k ≤ X 0 + δ * ∑ k ∈ Finset.range J, h k * d k := by
    have h1 : ∑ k ∈ Finset.range J, jump k =
        X J - X 0 - ∑ k ∈ Finset.range J, drift k := by
      rw [htel, Finset.sum_add_distrib]; ring
    have h2 : ∑ k ∈ Finset.range J, drift k ≤ δ * ∑ k ∈ Finset.range J, h k * d k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by
        have := hdrift k (Finset.mem_range.1 hk); linarith
    linarith
  calc ∑ k ∈ Finset.range J, h k * P k ≤ ∑ k ∈ Finset.range J,
        (4 * (jump k - h k * gen k) - 4 * jump k + 8 * K * (h k * d k) + 4 * (h k * E k)) :=
        Finset.sum_le_sum hstep
    _ = 4 * (∑ k ∈ Finset.range J, (jump k - h k * gen k)) -
          4 * (∑ k ∈ Finset.range J, jump k) +
          8 * K * (∑ k ∈ Finset.range J, h k * d k) +
          4 * ∑ k ∈ Finset.range J, h k * E k := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ _ := by linarith

/-! ### Integration on the centre box and the grid sample -/

section Integ

/-- The clock law of the grid. -/
abbrev entropyLink_Clock (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ}
    (gr : GridNodes n) : Measure (ClockSpace (Fin 1) n e.m) :=
  haveI : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  clockMeasure (ι := Fin 1) gr fun _ => e.shift

/-- The clock law is a probability measure. -/
private theorem el_clock_prob (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ}
    (gr : GridNodes n) : IsProbabilityMeasure (entropyLink_Clock e hν gr) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  exact clockMeasure_isProb (ι := Fin 1) gr fun _ => e.shift

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ} (gr : GridNodes n)

/-- The joint law of the centre and the grid sample. -/
abbrev entropyLink_Joint : Measure ((ℝ × ℝ) × e.GridΩ n) :=
  (volume.restrict (torusBox e.N)).prod (e.gridLaw hν gr)

/-- The grid law is the product of the exposed law and the clock law. -/
private theorem el_gridLaw_eq : e.gridLaw hν gr = e.law.prod (entropyLink_Clock e hν gr) := rfl

/-- The exposed law is finite. -/
private theorem el_law_fin (hmass : e.law Set.univ ≤ 1) : IsFiniteMeasure e.law :=
  ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩

/-- The exposed law is s-finite. -/
private theorem el_law_sfin (hmass : e.law Set.univ ≤ 1) : SFinite e.law := by
  have := el_law_fin e hmass; have : SigmaFinite e.law := IsFiniteMeasure.toSigmaFinite _
  exact instSFiniteOfSigmaFinite

/-- The exposed law has mass at most one. -/
private theorem el_law_real (hmass : e.law Set.univ ≤ 1) : e.law.real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmass)

/-- The grid law is finite. -/
private theorem el_grid_fin (hmass : e.law Set.univ ≤ 1) : IsFiniteMeasure (e.gridLaw hν gr) := by
  have := el_law_fin e hmass; have := el_clock_prob e hν gr; rw [el_gridLaw_eq]; infer_instance

/-- The grid law is s-finite. -/
private theorem el_grid_sfin (hmass : e.law Set.univ ≤ 1) : SFinite (e.gridLaw hν gr) := by
  have := el_grid_fin e hν gr hmass
  have : SigmaFinite (e.gridLaw hν gr) := IsFiniteMeasure.toSigmaFinite _
  exact instSFiniteOfSigmaFinite

/-- The joint law is finite. -/
private theorem el_μ_fin (hmass : e.law Set.univ ≤ 1) :
    IsFiniteMeasure (entropyLink_Joint e hν gr) := by
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  have := el_box_finite e.N
  infer_instance

/-- The grid law has mass at most one. -/
private theorem el_grid_real (hmass : e.law Set.univ ≤ 1) :
    (e.gridLaw hν gr).real Set.univ ≤ 1 := by
  have := el_clock_prob e hν gr
  rw [el_gridLaw_eq, ← Set.univ_prod_univ, measureReal_prod_prod,
    probReal_univ (μ := entropyLink_Clock e hν gr), mul_one]
  exact el_law_real e hmass

/-- The joint law has mass at most `N²`. -/
private theorem el_μ_real (hmass : e.law Set.univ ≤ 1) :
    (entropyLink_Joint e hν gr).real Set.univ ≤ (e.N : ℝ) ^ 2 := by
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  rw [← Set.univ_prod_univ, measureReal_prod_prod, measureReal_restrict_apply_univ, el_box_vol]
  have h := el_grid_real e hν gr hmass
  have h0 : 0 ≤ (e.gridLaw hν gr).real Set.univ := measureReal_nonneg
  nlinarith [sq_nonneg (e.N : ℝ)]

/-- Exposed strengths are nonnegative almost surely. -/
private theorem el_ae_law : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
  filter_upwards [e.law_marks] with w hw x; rcases hw x with h | h <;> rw [h]; unfold markProb
  exact (Real.exp_pos _).le

/-- Strengths are nonnegative almost surely on the grid. -/
private theorem el_ae_grid : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ ω.1.2 x := by
  have := el_clock_prob e hν gr; rw [el_gridLaw_eq]
  exact Measure.quasiMeasurePreserving_fst.ae (el_ae_law e)

/-- Strengths are nonnegative almost surely on the joint law. -/
private theorem el_ae_μ (hmass : e.law Set.univ ≤ 1) :
    ∀ᵐ p ∂entropyLink_Joint e hν gr, ∀ x, 0 ≤ p.2.1.2 x := by
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  exact Measure.quasiMeasurePreserving_snd.ae (el_ae_grid e hν gr)

/-- A measurable function bounded at nonnegative strengths is integrable on the grid law. -/
private theorem el_intG (hmass : e.law Set.univ ≤ 1) {f : e.GridΩ n → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ ω : e.GridΩ n, (∀ x, 0 ≤ ω.1.2 x) → |f ω| ≤ B) : Integrable f (e.gridLaw hν gr) := by
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [el_ae_grid e hν gr] with ω hω
  rw [Real.norm_eq_abs]; exact hb ω hω

/-- A measurable function bounded at nonnegative strengths is integrable on the joint law. -/
private theorem el_intP (hmass : e.law Set.univ ≤ 1) {f : (ℝ × ℝ) × e.GridΩ n → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ p : (ℝ × ℝ) × e.GridΩ n, (∀ x, 0 ≤ p.2.1.2 x) → |f p| ≤ B) :
    Integrable f (entropyLink_Joint e hν gr) := by
  have := el_μ_fin e hν gr hmass
  refine Integrable.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [el_ae_μ e hν gr hmass] with p hp
  rw [Real.norm_eq_abs]; exact hb p hp

/-- Comparison of joint integrals through the centre integrals at each grid sample. -/
private theorem el_mono_y (hmass : e.law Set.univ ≤ 1) {f g : (ℝ × ℝ) × e.GridΩ n → ℝ}
    (hf : Integrable f (entropyLink_Joint e hν gr)) (hg : Integrable g (entropyLink_Joint e hν gr))
    (h : ∀ ω : e.GridΩ n, (∀ x, 0 ≤ ω.1.2 x) → Integrable (fun y => f (y, ω))
    (volume.restrict (torusBox e.N)) → Integrable (fun y => g (y, ω))
    (volume.restrict (torusBox e.N)) → ∫ y in torusBox e.N, f (y, ω) ≤ ∫ y in torusBox e.N, g
    (y, ω)) : ∫ p, f p ∂entropyLink_Joint e hν gr ≤ ∫ p, g p ∂entropyLink_Joint e hν gr := by
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  have := el_box_finite e.N
  rw [integral_prod_symm f hf, integral_prod_symm g hg]
  refine integral_mono_ae hf.integral_prod_right hg.integral_prod_right ?_
  filter_upwards [el_ae_grid e hν gr, hf.prod_left_ae, hg.prod_left_ae] with ω hω h1 h2
  exact h ω hω h1 h2

/-- Comparison of joint integrals through the clock integrals at each centre and sample. -/
private theorem el_mono_c (hmass : e.law Set.univ ≤ 1) {f g : (ℝ × ℝ) × e.GridΩ n → ℝ}
    (hf : Integrable f (entropyLink_Joint e hν gr)) (hg : Integrable g (entropyLink_Joint e hν gr))
    (h : ∀ (y : ℝ × ℝ) (w : e.Sample), (∀ x, 0 ≤ w.2 x) → Integrable (fun ω => f (y, ω))
    (e.gridLaw hν gr) → Integrable (fun ω => g (y, ω)) (e.gridLaw hν gr) → ∫ c, f (y, (w, c))
    ∂entropyLink_Clock e hν gr ≤ ∫ c, g (y, (w, c)) ∂entropyLink_Clock e hν gr) : ∫ p, f p
    ∂entropyLink_Joint e hν gr ≤ ∫ p, g p ∂entropyLink_Joint e hν gr := by
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  have := el_box_finite e.N
  have := el_law_fin e hmass
  have := el_clock_prob e hν gr
  rw [integral_prod f hf, integral_prod g hg]
  refine integral_mono_ae hf.integral_prod_left hg.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with y hfy hgy
  rw [el_gridLaw_eq] at hfy hgy ⊢
  rw [integral_prod _ hfy, integral_prod _ hgy]
  refine integral_mono_ae hfy.integral_prod_left hgy.integral_prod_left ?_
  filter_upwards [el_ae_law e] with w hw
  exact h y w hw (by rw [el_gridLaw_eq]; exact hfy) (by rw [el_gridLaw_eq]; exact hgy)

/-- The joint integral of a function of the grid sample alone. -/
private theorem el_int_snd (hmass : e.law Set.univ ≤ 1) (f : e.GridΩ n → ℝ) :
    ∫ p, f p.2 ∂entropyLink_Joint e hν gr = (e.N : ℝ) ^ 2 * ∫ ω, f ω ∂e.gridLaw hν gr := by
  have := el_grid_sfin e hν gr hmass
  rw [integral_fun_snd, measureReal_restrict_apply_univ, el_box_vol, smul_eq_mul]

/-- The grid integral of a function of the exposed sample alone. -/
private theorem el_int_fst (hmass : e.law Set.univ ≤ 1) (f : e.Sample → ℝ) :
    ∫ ω, f ω.1 ∂e.gridLaw hν gr = ∫ w, f w ∂e.law := by
  have := el_law_sfin e hmass
  have := el_clock_prob e hν gr
  rw [el_gridLaw_eq, integral_fun_fst, probReal_univ, one_smul]

/-- The centre average as a joint integral. -/
private theorem el_cAvg_eq (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ n))
    (H : ℝ × ℝ → e.GridΩ n → ℝ) (hi : Integrable
    (fun p : (ℝ × ℝ) × e.GridΩ n => (𝒜 p.1).indicator (H p.1) p.2) (entropyLink_Joint e hν gr)) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, (𝒜 p.1).indicator (H p.1) p.2 ∂entropyLink_Joint e
    hν gr := by
  have := el_grid_sfin e hν gr hmass
  unfold Experiment.cAvg
  rw [integral_prod _ hi]

/-- The grid integral `cInt` up to node `j` as a joint integral. -/
private theorem el_cInt_eq (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ n))
    (H : ℕ → ℝ × ℝ → e.GridΩ n → ℝ) (j : ℕ)
    (hi : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ n => (𝒜 p.1).indicator (H k p.1) p.2)
    (entropyLink_Joint e hν gr)) : e.cInt hν gr 𝒜 H j = ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, ∑ k ∈ Finset.range
    j, clockStep gr k * (𝒜 p.1).indicator (H k p.1) p.2 ∂entropyLink_Joint e hν gr := by
  unfold Experiment.cInt
  rw [integral_finsetSum _ fun k _ => (hi k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [el_cAvg_eq e hν gr hmass 𝒜 (H k) (hi k), integral_const_mul]
  ring

end Integ

/-! ### The pathwise bound on the grid -/

section Path

variable (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (Al L₀ : ℝ) (ψ b : ℝ → ℝ)
  (G : ℝ × ℝ → Site e.N → ℝ)

/-- The state function `ℋ(v_s(y))(S(A, y'))` of the clock. -/
def entropyLink_F (w : e.Sample) (y : ℝ × ℝ) : Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ → ℝ :=
  fun A y' s => entropyH Al (e.state w A y') (cutWeight ψ b G L₀ s y)

/-- The compensated jump sum `R` up to node `j`. -/
def entropyLink_R (j : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) : ℝ :=
  ∑ k ∈ Finset.range j, (clockJump gr (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2 - clockStep gr k *
    clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y) (clockRung ω.2 k) (clockY ω.2 k)
      (clockTime gr (k + 1)))

/-- The error terms of (43.16) at node `k`, at time `s_{k+1}`, with `√(d M)` replaced by
`(t d + M/t)/2`. -/
def entropyLink_Err (t pm : ℝ) (k : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) : ℝ :=
  cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) y +
    (t * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) +
      entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
          (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) /
        t) / 2 +
    entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
        (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) +
    pm * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)

/-- `ω_x ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem el_omega_nonneg (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (A : Finset (Fin e.m))
    (x : Site e.N) : 0 ≤ copyOmega e.τ (e.closed A) x := by
  have hβ : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
  unfold copyOmega copyP copyT
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hβ (by positivity))

/-- `M_v ≥ 0` and `J_v ≥ 0` for `v ≥ 0`. -/
private theorem el_MJ_nonneg (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (w : e.Sample)
    (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) {v : Site e.N → Site e.N → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) : 0 ≤ entropyLink_M e w A y v ∧ 0 ≤ entropyLink_J e w A y v := by
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hv i k) (sq_nonneg _), Finset.sum_nonneg fun j _ => ?_⟩
  refine mul_nonneg (mul_nonneg (el_omega_nonneg e hτ0 hτ1 A j) (norm_nonneg _)) ?_
  exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (el_W_nonneg _ _ _) (hv j k))
    (mul_nonneg (el_alpha_nonneg _ _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (el_P_nonneg _ _ _) (el_P_nonneg _ _ _)) (hv i k)))

/-- `E_v ≥ 0`. -/
private theorem el_cutErr_nonneg (S : Matrix (Site e.N) (Site e.N) ℂ) (s : ℝ) (y : ℝ × ℝ) :
    0 ≤ cutErr S ψ b G L₀ s y :=
  add_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun k _ => mul_nonneg (el_c_nonneg S j i k) (abs_nonneg _))
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (el_W_nonneg S j i) (abs_nonneg _)))

/-- The pathwise bound of §43.2.5 at one sample, centre and clock path: on the count event the
summed generator bound (43.16) with the Doob split; off it the crude bound. -/
private theorem el_point {β ν K Cg t pm T CG : ℝ} {j₀ : ℕ} (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hAl : 1 ≤ Al) (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel e.N CG L₀ G) (hψ : IsLogLip β ψ)
    (hK : 0 ≤ K) (hCg : 0 ≤ Cg) (ht : 0 < t) (hpm : 0 ≤ pm) (hβν : 0 ≤ β * ν)
    (hstep : ∀ k < j₀, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤
      1 + 2 * β * ν * clockStep gr k)
    (hstep2 : ∀ k < j₀, 1 + 2 * β * ν * clockStep gr k ≤ 2)
    (ω : e.GridΩ ng) (hw : ∀ x, 0 ≤ ω.1.2 x) (y : ℝ × ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hgen : ω.2 ∈ entropyLink_Good e T → ∀ k < j₀,
      clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
          (clockRung ω.2 k) (clockY ω.2 k)
          (clockTime gr (k + 1)) ≤
        K * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) -
        lossP Al (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) / 2 +
        Cg * Real.log (2 + Al) * (cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) y +
          Real.sqrt (wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) *
            entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
              (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)) +
          entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
            (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) +
          pm * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y))) :
    ∑ k ∈ Finset.range j₀, clockStep gr k *
        (a * lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ≤
      (8 * K + 8 * (β * ν) * Real.log (2 + Al)) * (∑ k ∈ Finset.range j₀, clockStep gr k *
        (a * wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))) +
      4 * entropyH Al (e.nodeS ω 0) (cutWeight ψ b G L₀ (clockTime gr 0) y) +
      4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| +
      4 * (Cg * Real.log (2 + Al)) * (∑ k ∈ Finset.range j₀, clockStep gr k *
        ((entropyLink_Good e (n := ng) T).indicator 1 ω.2
            * entropyLink_Err e gr L₀ ψ b G t pm k y ω)) +
      (∑ k ∈ Finset.range j₀, clockStep gr k * lossP Al (e.nodeS ω k)
        (fun i k' => symWeight ψ b G (clockTime gr k) y i k' -
          cutWeight ψ b G L₀ (clockTime gr k) y i k')) +
      (1 - (entropyLink_Good e (n := ng) T).indicator 1 ω.2) *
        (clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * Real.log (2 + Al))) := by
  set ℓ := Real.log (2 + Al) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hAl0 : (0 : ℝ) ≤ Al := by linarith
  set S : ℕ → Matrix (Site e.N) (Site e.N) ℂ := fun k => e.nodeS ω k with hS
  have hSu : ∀ k, S k ∈ unitaryGroup (Site e.N) ℂ := fun k =>
    (e.state_unitary hτ0 hτ1 hw _ _).1
  set sw : ℕ → Site e.N → Site e.N → ℝ := fun k => symWeight ψ b G (clockTime gr k) y with hsw
  set cw : ℕ → Site e.N → Site e.N → ℝ := fun k => cutWeight ψ b G L₀ (clockTime gr k) y
    with hcw
  set cp : ℕ → Site e.N → Site e.N → ℝ := fun k => cutWeight ψ b G L₀ (clockTime gr (k + 1)) y
    with hcp
  have hcw0 : ∀ k i k', 0 ≤ cw k i k' := fun k i k' => (el_cut_bounds hψ hL₀ hG _ y i k').1
  have hcp0 : ∀ k i k', 0 ≤ cp k i k' := fun k i k' => (el_cut_bounds hψ hL₀ hG _ y i k').1
  have hcs : ∀ k i k', cw k i k' ≤ sw k i k' := fun k i k' => (el_cut_bounds hψ hL₀ hG _ y i k').2
  have hsw0 : ∀ k i k', 0 ≤ sw k i k' := fun k i k' => (el_sym_bounds hψ hL₀ hG _ y i k').1
  have hswm : ∀ k i k', sw k i k' ≤ CG * (e.N : ℝ) ^ 2 := fun k i k' =>
    (el_sym_bounds hψ hL₀ hG _ y i k').2
  have hdiff0 : ∀ k i k', 0 ≤ sw k i k' - cw k i k' := fun k i k' => sub_nonneg.2 (hcs k i k')
  -- the split of the symmetric weight
  have hsplit : ∀ k, lossP Al (S k) (sw k) =
      lossP Al (S k) (cw k) + lossP Al (S k) (fun i k' => sw k i k' - cw k i k') := fun k => by
    rw [← el_lossP_add]
    congr 1
    funext i k'
    ring
  have hlossD0 : ∀ k, 0 ≤ lossP Al (S k) (fun i k' => sw k i k' - cw k i k') := fun k =>
    el_lossP_nonneg Al (S k) (hdiff0 k)
  have hdiffsum : 0 ≤ ∑ k ∈ Finset.range j₀, clockStep gr k *
      lossP Al (S k) (fun i k' => sw k i k' - cw k i k') :=
    Finset.sum_nonneg fun k _ => mul_nonneg (el_step_nonneg gr k) (hlossD0 k)
  have hErr0 : ∀ k, 0 ≤ entropyLink_Err e gr L₀ ψ b G t pm k y ω := fun k => by
    have hMJ := el_MJ_nonneg e hτ0 hτ1 ω.1 (clockRung ω.2 k) (clockY ω.2 k) (hcp0 k)
    have hd := el_wEnergy_nonneg (S k) (hcp0 k); unfold entropyLink_Err
    have := el_cutErr_nonneg e L₀ ψ b G (S k) (clockTime gr (k + 1)) y
    have : 0 ≤ (t * wEnergy (S k) (cp k) +
        entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cp k) / t) / 2 := by
      have := div_nonneg hMJ.1 ht.le; positivity
    have := mul_nonneg hpm hd; linarith [hMJ.2]
  have hH0 : 0 ≤ entropyH Al (S 0) (cw 0) :=
    (el_entropyH_bounds hAl0 (hSu 0) (hcw0 0) (fun i k' => (hcs 0 i k').trans (hswm 0 i k'))).1
  have hg := Set.indicator_le_self' (s := entropyLink_Good e (n := ng) T)
    (f := (1 : ClockSpace (Fin 1) ng e.m → ℝ))
    (fun _ _ => zero_le_one) ω.2
  by_cases hc : ω.2 ∈ entropyLink_Good e T
  · rw [Set.indicator_of_mem hc, Pi.one_apply, sub_self, zero_mul, add_zero]
    simp only [one_mul]; have hgen' := hgen hc
    -- the per-step facts
    have hdk : ∀ k < j₀, ∀ i k', cp k i k' ≤ (1 + 2 * β * ν * clockStep gr k) * cw k i k' :=
      fun k hk i k' => (el_cut_time (b := b) hψ hG _ _ y i k').trans
        (mul_le_mul_of_nonneg_right (hstep k hk) (hcw0 k i k'))
    have hdk' : ∀ k < j₀, ∀ i k', cw k i k' ≤ 2 * cp k i k' := fun k hk i k' => by
      have h1 := el_cut_time (b := b) hψ hG (clockTime gr (k + 1)) (clockTime gr k) y i k'
      rw [abs_sub_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((hstep k hk).trans (hstep2 k hk)) (hcp0 k i k'))
    have hpath := el_path j₀ (fun k => clockStep gr k)
      (fun k => a * entropyH Al (S k) (cw k))
      (fun k => a * clockJump gr (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2)
      (fun k => a * clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
          (clockRung ω.2 k)
        (clockY ω.2 k) (clockTime gr (k + 1)))
      (fun k => a * clockDrift gr (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2)
      (fun k => a * lossP Al (S k) (cw k)) (fun k => a * lossP Al (S k) (cp k))
      (fun k => a * wEnergy (S k) (sw k)) (fun k => a * wEnergy (S k) (cp k))
      (fun k => a * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω))
          (K := K) (δ := 2 * (β * ν) * ℓ)
      (fun k => by
        simp only [clockJump, clockDrift, entropyLink_F, hS, Experiment.nodeS]; ring)
      (mul_nonneg ha0 (el_entropyH_bounds hAl0 (hSu _) (hcw0 _)
        (fun i k' => (hcs _ i k').trans (hswm _ i k'))).1)
      (fun k hk => by
        have h1 := hgen' k hk
        have h2 : Real.sqrt (wEnergy (S k) (cp k) *
            entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cp k)) ≤
            (t * wEnergy (S k) (cp k)
                + entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cp k) / t) /
              2 := by
          rw [Real.sqrt_mul (el_wEnergy_nonneg _ (hcp0 k))]
          exact el_amgm (el_wEnergy_nonneg _ (hcp0 k))
            (el_MJ_nonneg e hτ0 hτ1 ω.1 _ _ (hcp0 k)).1 ht
        have h3 : clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y) (clockRung ω.2 k)
            (clockY ω.2 k) (clockTime gr (k + 1)) ≤ K * wEnergy (S k) (cp k) -
              lossP Al (S k) (cp k) / 2 + Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω := by
          refine h1.trans ?_
          have : 0 ≤ Cg * ℓ := mul_nonneg hCg hℓ0
          unfold entropyLink_Err
          nlinarith
        have := mul_le_mul_of_nonneg_left h3 ha0; linarith)
      (fun k hk => by
        have hh0 : 0 ≤ 2 * β * ν * clockStep gr k := by
          have := mul_nonneg hβν (el_step_nonneg gr k); linarith
        have h1 := el_entropyH_step hAl0 (S k) (v' := cp k) hh0
          (hcw0 k) (fun i k' => by have := hdk k hk i k'; linarith)
        have h2 : wEnergy (S k) (cw k) ≤ wEnergy (S k) (sw k) := by
          have := el_wEnergy_mono (S k) (v := sw k) (v' := cw k) (κ := 1)
            (fun i k' => by rw [one_mul]; exact hcs k i k')
          linarith
        have h3 : clockDrift gr (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2 ≤
            2 * (β * ν) * ℓ * clockStep gr k * wEnergy (S k) (sw k) := by
          have e1 : clockDrift gr (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2 =
              entropyH Al (S k) (cp k) - entropyH Al (S k) (cw k) := rfl
          rw [e1]
          refine h1.trans ?_
          have : 0 ≤ 2 * β * ν * clockStep gr k * ℓ := mul_nonneg hh0 hℓ0
          calc 2 * β * ν * clockStep gr k * ℓ * wEnergy (S k) (cw k) ≤
              2 * β * ν * clockStep gr k * ℓ * wEnergy (S k) (sw k) :=
                mul_le_mul_of_nonneg_left h2 this
            _ = _ := by ring
        have := mul_le_mul_of_nonneg_left h3 ha0; linarith)
      (fun k hk => by
        have h1 := el_lossP_mono Al (S k) (v := cw k) (v' := cp k) (κ := 1 / 2)
          (fun i k' => by have := hdk' k hk i k'; linarith)
        have := mul_le_mul_of_nonneg_left h1 ha0; linarith)
      (fun k hk => by
        have h1 := el_wEnergy_mono (S k) (v := sw k) (v' := cp k) (κ := 2)
          (fun i k' => by
            have := hdk' k hk i k'; have h2 := hdk k hk i k'; have h3 := hstep2 k hk
            have h4 := hcs k i k'; have h5 := hcw0 k i k'; nlinarith)
        have := mul_le_mul_of_nonneg_left h1 ha0; linarith)
      (fun k => el_step_nonneg gr k) hK
    -- assemble
    have hL : ∑ k ∈ Finset.range j₀, clockStep gr k * (a * lossP Al (S k) (sw k)) ≤
        (∑ k ∈ Finset.range j₀, clockStep gr k * (a * lossP Al (S k) (cw k))) +
        ∑ k ∈ Finset.range j₀, clockStep gr k *
          lossP Al (S k) (fun i k' => sw k i k' - cw k i k') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hsplit k]
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hlossD0 k) ha1)
        (el_step_nonneg gr k)
      nlinarith [el_step_nonneg gr k]
    have hR : 4 * ∑ k ∈ Finset.range j₀, (a * clockJump gr
        (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2 -
        clockStep gr k * (a * clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
          (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)))) ≤
        4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| := by
      have e1 : ∑ k ∈ Finset.range j₀, (a * clockJump gr (entropyLink_F e Al L₀ ψ b G ω.1 y) k ω.2 -
          clockStep gr k * (a * clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
            (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)))) =
          a * entropyLink_R e gr Al L₀ ψ b G j₀ y ω := by
        unfold entropyLink_R
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [e1]
      have := le_abs_self (entropyLink_R e gr Al L₀ ψ b G j₀ y ω)
      have h2 : a * entropyLink_R e gr Al L₀ ψ b G j₀ y ω
          ≤ |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| := by
        calc a * entropyLink_R e gr Al L₀ ψ b G j₀ y ω
            ≤ a * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| :=
              mul_le_mul_of_nonneg_left this ha0
          _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) ha1
      linarith
    have hE : 4 * ∑ k ∈ Finset.range j₀, clockStep gr k *
        (a * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω)) ≤
        4 * (Cg * ℓ) * ∑ k ∈ Finset.range j₀,
            clockStep gr k * entropyLink_Err e gr L₀ ψ b G t pm k y ω := by
      have h1 : ∑ k ∈ Finset.range j₀, clockStep gr k *
          (a * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω)) ≤
          (Cg * ℓ) * ∑ k ∈ Finset.range j₀,
              clockStep gr k * entropyLink_Err e gr L₀ ψ b G t pm k y ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have h0 : 0 ≤ clockStep gr k * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω) :=
          mul_nonneg (el_step_nonneg gr k) (mul_nonneg (mul_nonneg hCg hℓ0) (hErr0 k))
        calc clockStep gr k * (a * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω)) =
            a * (clockStep gr k * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω)) := by ring
          _ ≤ clockStep gr k * (Cg * ℓ * entropyLink_Err e gr L₀ ψ b G t pm k y ω) :=
            mul_le_of_le_one_left h0 ha1
          _ = _ := by ring
      linarith
    have hX : 4 * (a * entropyH Al (S 0) (cw 0)) ≤ 4 * entropyH Al (S 0) (cw 0) := by
      nlinarith
    have hK8 : 8 * K + 4 * (2 * (β * ν) * ℓ) = 8 * K + 8 * (β * ν) * ℓ := by ring
    rw [hK8] at hpath; simp only [hS, hsw, hcw] at hpath hL hR hE hX ⊢; linarith
  · rw [Set.indicator_of_notMem hc]
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, one_mul, add_zero]
    have hP : ∀ k, lossP Al (S k) (sw k) ≤ 8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ :=
      fun k => el_lossP_le hAl (hSu k) (hsw0 k) (hswm k)
    have h1 : ∑ k ∈ Finset.range j₀, clockStep gr k * (a * lossP Al (S k) (sw k)) ≤
        clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ) := by
      rw [← el_step_sum gr j₀, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (el_step_nonneg gr k)
      have := el_lossP_nonneg Al (S k) (hsw0 k)
      calc a * lossP Al (S k) (sw k) ≤ lossP Al (S k) (sw k) := mul_le_of_le_one_left this ha1
        _ ≤ _ := hP k
    have h2 : 0 ≤ ∑ k ∈ Finset.range j₀, clockStep gr k * (a * wEnergy (S k) (sw k)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (el_step_nonneg gr k)
        (mul_nonneg ha0 (el_wEnergy_nonneg _ (hsw0 k)))
    have h3 : 0 ≤ 8 * K + 8 * (β * ν) * ℓ := by positivity
    have h4 := mul_nonneg h3 h2; have h5 := abs_nonneg (entropyLink_R e gr Al L₀ ψ b G j₀ y ω)
    simp only [hS, hsw, hcw] at h1 h4 hH0 hdiffsum ⊢; linarith

end Path

/-! ### Integrals over the centre -/

section YInt

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {Y : α → Site N → Site N → ℝ}

/-- The link functionals are integrable in a parameter when the weight entries are. -/
private theorem el_yi (hY : ∀ i k, Integrable (fun a => Y a i k) μ) (A : ℝ)
    (S : Matrix (Site N) (Site N) ℂ) : Integrable (fun a => wEnergy S (Y a)) μ ∧ Integrable
    (fun a => twoDraw S (Y a)) μ ∧ Integrable (fun a => entropyH A S (Y a)) μ ∧ Integrable
    (fun a => lossP A S (Y a)) μ ∧ Integrable (fun a => ∑ j, ∑ i, scatW S j i * Y a i j) μ := by
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (hY i k).const_mul _,
    integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ => (hY i k).const_mul _).const_mul _,
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      ((hY i k).const_mul _).mul_const _,
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ =>
        (((hY i k).mul_const _).add ((hY i j).mul_const _)).const_mul _,
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hY i j).const_mul _⟩

/-- `ℋ(v) ≤ ℓ d(v)` for `v ≥ 0`, `A ≥ 0`. -/
private theorem el_entropyH_le {A : ℝ} (hA : 0 ≤ A) (S : Matrix (Site N) (Site N) ℂ)
    {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k) :
    entropyH A S v ≤ Real.log (2 + A) * wEnergy S v := by
  unfold entropyH wEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (el_logL_bounds hA (el_wQ_nonneg S i k)).2
    (mul_nonneg (el_W_nonneg S i k) (hv i k))
  linarith

/-- Integrated over the centre, the omitted part `w − v` costs `∫T_{w−v} ≤ 4C ξ d` and
`∫Σ W_{ji}(w − v)_{ij} ≤ C ξ d` when `∫(w − v)_{ik} ≤ C ξ r_{ik}²`. -/
private theorem el_diff_int (hY : ∀ i k, Integrable (fun a => Y a i k) μ)
    (S : Matrix (Site N) (Site N) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i k, ∫ a, Y a i k ∂μ ≤ c * ‖siteVec N i - siteVec N k‖ ^ 2) : ∫ a, twoDraw S (Y a) ∂μ ≤ 4
    * c * transEnergy S ∧ ∫ a, ∑ j, ∑ i, scatW S j i * Y a i j ∂μ ≤ c * transEnergy S := by
  set r2 : Site N → Site N → ℝ := fun i k => ‖siteVec N i - siteVec N k‖ ^ 2 with hr2
  have hr : ∀ i k, r2 k i = r2 i k := fun i k => by simp only [hr2, norm_sub_rev]
  have hd : transEnergy S = ∑ j, ∑ i, scatW S j i * r2 j i := el_transEnergy_eq S
  have hd' : transEnergy S = ∑ j, ∑ i, scatW S j i * r2 i j := by
    rw [hd]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hr]
  constructor
  · have e1 : ∫ a, twoDraw S (Y a) ∂μ =
        ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * ∫ a, Y a i k ∂μ := by
      simp only [el_twoDraw_eq]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun k _ => (hY i k).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hY i k).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => (hY i k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [e1]
    have hrow : ∀ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (r2 i j + r2 j k) ≤
        2 * ∑ i, scatW S j i * r2 i j := fun j => by
      have h1 : ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * r2 i j ≤
          ∑ i, scatW S j i * r2 i j := Finset.sum_le_sum fun i _ => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, el_alpha_mul_P, mul_comm (scatW S j i), mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (el_W_nonneg S j i) (sq_nonneg _))
          (el_sum_P_le S j)
      have h2 : ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * r2 j k ≤
          ∑ k, scatW S j k * r2 k j := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ => ?_
        have e2 : ∑ i, scatAlpha S j * scatP S j i * scatP S j k * r2 j k =
            scatW S j k * r2 k j * ∑ i, scatP S j i := by
          rw [Finset.mul_sum, ← el_alpha_mul_P S j k, hr k j]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e2]
        exact mul_le_of_le_one_right (mul_nonneg (el_W_nonneg S j k) (sq_nonneg _))
          (el_sum_P_le S j)
      have e3 : ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (r2 i j + r2 j k) =
          (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * r2 i j) +
            ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * r2 j k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; simp only [mul_add]
      rw [e3]
      linarith
    calc ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * ∫ a, Y a i k ∂μ ≤
        ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (2 * c * (r2 i j + r2 j k)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left ((h i k).trans (by
              have := el_r_sq_tri i j k; nlinarith)) (el_c_nonneg S j i k)
      _ = 2 * c * ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (r2 i j + r2 j k) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * c * ∑ j, 2 * ∑ i, scatW S j i * r2 i j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hrow j) (by positivity)
      _ = 4 * c * transEnergy S := by rw [hd', ← Finset.mul_sum]; ring
  · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hY i j).const_mul _,
      hd', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => (hY i j).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_; rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left (h i j) (el_W_nonneg S j i)
    calc _ ≤ scatW S j i * (c * r2 i j) := this
      _ = _ := by ring

end YInt

/-! ### The bound integrated over the centre -/

section Stage1

variable (e : Experiment) {ng : ℕ} (gr : GridNodes ng) (Al L₀ : ℝ) (ψ b : ℝ → ℝ)
  (G : ℝ × ℝ → Site e.N → ℝ)

/-- The weights are integrable over the box. -/
private theorem el_wint {β CG : ℝ} (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀)
    (hG : IsSpreadKernel e.N CG L₀ G) (s : ℝ) (i k : Site e.N) :
    Integrable (fun y => symWeight ψ b G s y i k) (volume.restrict (torusBox e.N)) ∧
      Integrable (fun y => cutWeight ψ b G L₀ s y i k) (volume.restrict (torusBox e.N)) ∧
      Integrable (fun y => G y i) (volume.restrict (torusBox e.N)) := by
  have := el_box_finite e.N
  obtain ⟨h1, h2, -⟩ := el_mWeights e hG.meas L₀ s i k (b := b) (ψ := ψ)
  refine ⟨Integrable.of_bound h1.aestronglyMeasurable (CG * (e.N : ℝ) ^ 2)
      (ae_of_all _ fun y => ?_),
    Integrable.of_bound h2.aestronglyMeasurable (CG * (e.N : ℝ) ^ 2) (ae_of_all _ fun y => ?_),
    Integrable.of_bound (hG.meas i).aestronglyMeasurable (CG / L₀ ^ 2) (ae_of_all _ fun y => ?_)⟩
  · have := el_sym_bounds hψ hL₀ hG s y i k (b := b)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  · have := el_sym_bounds hψ hL₀ hG s y i k (b := b)
    have h := el_cut_bounds hψ hL₀ hG s y i k (b := b)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2.trans this.2
  · rw [Real.norm_eq_abs, abs_of_nonneg (hG.nonneg y i)]; exact hG.le y i

/-- `∫ ℋ(v_s(y)) dy ≤ ℓ Σ_{ik} W_{ik} u_s(r_{ik})`. -/
private theorem el_X0 {β CG : ℝ} (hAl : 0 ≤ Al) (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀)
    (hG : IsSpreadKernel e.N CG L₀ G) (S : Matrix (Site e.N) (Site e.N) ℂ) (s : ℝ) :
    ∫ y in torusBox e.N, entropyH Al S (cutWeight ψ b G L₀ s y) ≤ Real.log (2 + Al) *
      ∑ i, ∑ k, scatW S i k * profU ψ (b s) ‖siteVec e.N i - siteVec e.N k‖ := by
  have hw := fun i k => (el_wint e L₀ ψ b G hψ hL₀ hG s i k)
  have hsym := (el_yi (μ := volume.restrict (torusBox e.N)) (fun i k => (hw i k).1) Al S).1
  have hcut := el_yi (μ := volume.restrict (torusBox e.N)) (fun i k => (hw i k).2.1) Al S
  have hℓ : 0 ≤ Real.log (2 + Al) := Real.log_nonneg (by linarith)
  calc ∫ y in torusBox e.N, entropyH Al S (cutWeight ψ b G L₀ s y) ≤
      ∫ y in torusBox e.N, Real.log (2 + Al) * wEnergy S (symWeight ψ b G s y) := by
        refine integral_mono hcut.2.2.1 (hsym.const_mul _) fun y => ?_
        refine (el_entropyH_le hAl S fun i k => (el_cut_bounds hψ hL₀ hG s y i k).1).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hℓ
        have := el_wEnergy_mono S (v := symWeight ψ b G s y) (v' := cutWeight ψ b G L₀ s y)
          (κ := 1) fun i k => by rw [one_mul]; exact (el_cut_bounds hψ hL₀ hG s y i k).2
        linarith
    _ = _ := by
        rw [integral_const_mul]; congr 1; unfold wEnergy
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          (hw i k).1.const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun k _ => (hw i k).1.const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [integral_const_mul]; congr 1
        unfold symWeight; simp only [mul_add, add_div]
        rw [integral_add ((((hw i k).2.2.const_mul _).div_const _))
          ((((hw k i).2.2.const_mul _).div_const _)), integral_div, integral_div,
          integral_const_mul, integral_const_mul, hG.mass, hG.mass]
        ring

/-- `|ℋ| ≤ F_b = 4N⁴ C_G N² ℓ` for the clock state function at nonnegative strengths. -/
private theorem el_F_bound {β CG : ℝ} (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (hAl : 0 ≤ Al)
    (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel e.N CG L₀ G) {w : e.Sample}
    (hw : ∀ x, 0 ≤ w.2 x) (y : ℝ × ℝ) (A : Finset (Fin e.m)) (y' : Fin e.m → ℝ) (s : ℝ) :
    |entropyLink_F e Al L₀ ψ b G w y A y' s| ≤
      4 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * Real.log (2 + Al) := by
  have h := el_entropyH_bounds hAl (e.state_unitary hτ0 hτ1 hw A y').1
    (v := cutWeight ψ b G L₀ s y) (vm := CG * (e.N : ℝ) ^ 2)
    (fun i k => (el_cut_bounds hψ hL₀ hG s y i k).1)
    (fun i k => (el_cut_bounds hψ hL₀ hG s y i k).2.trans (el_sym_bounds hψ hL₀ hG s y i k).2)
  unfold entropyLink_F
  rw [abs_of_nonneg h.1]; exact h.2

/-- The clock state function is jointly measurable in the centre and the shifts. -/
private theorem el_F_meas (w : e.Sample) (A : Finset (Fin e.m)) (s : ℝ)
    (hG : ∀ i, Measurable fun y => G y i) :
    Measurable fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => entropyLink_F e Al L₀ ψ b G w p.1 A p.2 s := by
  have hX : ∀ i k, Measurable fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => e.state w A p.2 i k :=
    fun i k => el_mState e A (f := fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => (w, p.2))
      (measurable_const.prodMk measurable_snd) i k
  have hY : ∀ i k, Measurable fun p : (ℝ × ℝ) × (Fin e.m → ℝ) => cutWeight ψ b G L₀ s p.1 i k :=
    fun i k => (el_mWeights e hG L₀ s i k (ψ := ψ) (b := b)).2.1.comp measurable_fst
  exact el_mEntropyH Al hX hY

/-- `y ↦ R(y)` is integrable over the box at nonnegative strengths. -/
private theorem el_R_int (hν : IsProbabilityMeasure e.shift) {β CG : ℝ} (hτ0 : 0 ≤ e.τ)
    (hτ1 : e.τ ≤ 1) (hAl : 0 ≤ Al) (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀)
    (hG : IsSpreadKernel e.N CG L₀ G) (j : ℕ) (ω : e.GridΩ ng) (hw : ∀ x, 0 ≤ ω.1.2 x) : Integrable
    (fun y => entropyLink_R e gr Al L₀ ψ b G j y ω) (volume.restrict (torusBox e.N)) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have := el_box_finite e.N
  have hw' := fun s i k => (el_wint e L₀ ψ b G hψ hL₀ hG s i k).2.1
  unfold entropyLink_R
  refine integrable_finsetSum _ fun k _ => Integrable.sub ?_ (Integrable.const_mul ?_ _)
  · exact (el_yi (hw' _) Al _).2.2.1.sub (el_yi (hw' _) Al _).2.2.1
  · refine Integrable.of_bound ?_ (e.m * (2 * (4 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) *
      Real.log (2 + Al)))) (ae_of_all _ fun y => ?_)
    · have h := el_gen_meas (β := ℝ × ℝ) (fun _ => e.shift)
        (F := fun y => entropyLink_F e Al L₀ ψ b G ω.1 y)
        (fun A s => el_F_meas e Al L₀ ψ b G ω.1 A s hG.meas) (clockRung ω.2 k)
        (clockTime gr (k + 1))
      exact (h.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact el_gen_abs (fun _ => e.shift)
        (el_F_bound e Al L₀ ψ b G hτ0 hτ1 hAl hψ hL₀ hG hw y) _ _ _

/-- The error terms are integrable over the box, and on the count event their integral at
node `k` is at most `C_m ξ D + (t C_m D + C_g 𝒥/t)/2 + C_g 𝒥 + p_m C_m D`. -/
private theorem el_err_int {β CG Cg Cm ξ t pm : ℝ} (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hψ : IsLogLip β ψ) (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel e.N CG L₀ G) (ht : 0 < t) (hpm : 0 ≤ pm)
    (k : ℕ) (ω : e.GridΩ ng) : Integrable (fun y => entropyLink_Err e gr L₀ ψ b G t pm k y ω)
    (volume.restrict (torusBox e.N)) ∧
    (∫ y in torusBox e.N, (entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
    (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) + entropyLink_J e ω.1 (clockRung ω.2 k)
    (clockY ω.2 k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)) ≤ Cg * e.feedJ ω.1
    (clockRung ω.2 k) (clockY ω.2 k) → ∫ y in torusBox e.N, cutErr (e.nodeS ω k) ψ b G L₀
    (clockTime gr (k + 1)) y ≤ Cm * ξ * transEnergy (e.nodeS ω k) → ∫ y in torusBox e.N, wEnergy
    (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) ≤ Cm * transEnergy (e.nodeS ω k) → ∫
    y in torusBox e.N, entropyLink_Err e gr L₀ ψ b G t pm k y ω ≤ Cm * ξ * transEnergy (e.nodeS ω k)
    + (t * (Cm * transEnergy (e.nodeS ω k)) + Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) / t)
    / 2 + Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) + pm * (Cm * transEnergy (e.nodeS ω k)))
    := by
  set s := clockTime gr (k + 1)
  have hw' := fun i k' => (el_wint e L₀ ψ b G hψ hL₀ hG s i k')
  have hd := (el_yi (fun i k' => (hw' i k').2.1) 0 (e.nodeS ω k)).1
  have hM : Integrable (fun y => entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      (cutWeight ψ b G L₀ s y)) (volume.restrict (torusBox e.N)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k' _ => (hw' i k').2.1.mul_const _
  have hJ : Integrable (fun y => entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      (cutWeight ψ b G L₀ s y)) (volume.restrict (torusBox e.N)) :=
    integrable_finsetSum _ fun j _ => ((integrable_finsetSum _ fun k' _ =>
      (hw' j k').2.1.const_mul _).add ((integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun k' _ => (hw' i k').2.1.const_mul _).const_mul _)).const_mul _
  have hC : Integrable (fun y => cutErr (e.nodeS ω k) ψ b G L₀ s y)
      (volume.restrict (torusBox e.N)) := by
    unfold cutErr
    refine Integrable.add (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k' _ => (((hw' i k').2.1.sub
        ((hw' j j).2.2.mul_const _)).abs).const_mul _) ((integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun i _ => (((hw' i j).2.1.sub
        ((hw' j j).2.2.mul_const _)).abs).const_mul _).const_mul _)
  have hint : Integrable (fun y => entropyLink_Err e gr L₀ ψ b G t pm k y ω)
      (volume.restrict (torusBox e.N)) :=
    ((hC.add (((hd.const_mul t).add (hM.div_const t)).div_const 2)).add hJ).add (hd.const_mul pm)
  refine ⟨hint, fun hMJ hE hdv => ?_⟩
  have hMJ0 := fun y => el_MJ_nonneg e hτ0 hτ1 ω.1 (clockRung ω.2 k) (clockY ω.2 k)
    (fun i k' => (el_cut_bounds (b := b) hψ hL₀ hG s y i k').1)
  have hMle : ∫ y in torusBox e.N, entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      (cutWeight ψ b G L₀ s y) ≤ Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
    (integral_mono hM (hM.add hJ) fun y => le_add_of_nonneg_right (hMJ0 y).2).trans hMJ
  have hJle : ∫ y in torusBox e.N, entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
      (cutWeight ψ b G L₀ s y) ≤ Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) :=
    (integral_mono hJ (hM.add hJ) fun y => le_add_of_nonneg_left (hMJ0 y).1).trans hMJ
  have i1 : Integrable (fun y => t * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ s y) +
      entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ s y) / t)
      (volume.restrict (torusBox e.N)) := (hd.const_mul t).add (hM.div_const t)
  have i2 : Integrable (fun y => cutErr (e.nodeS ω k) ψ b G L₀ s y +
      (t * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ s y) +
      entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ s y) / t) / 2)
      (volume.restrict (torusBox e.N)) := hC.add (i1.div_const 2)
  have i3 : Integrable (fun y => cutErr (e.nodeS ω k) ψ b G L₀ s y +
      (t * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ s y) +
      entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ s y) / t) / 2 +
      entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ s y))
      (volume.restrict (torusBox e.N)) := i2.add hJ
  change ∫ y in torusBox e.N, (cutErr (e.nodeS ω k) ψ b G L₀ s y +
      (t * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ s y) +
      entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ s y) / t) / 2 +
      entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ s y) +
      pm * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ s y)) ≤ _
  rw [integral_add i3 (hd.const_mul pm), integral_add i2 hJ, integral_add hC (i1.div_const 2),
    integral_div, integral_add (hd.const_mul t) (hM.div_const t), integral_const_mul,
    integral_const_mul, integral_div]
  have h1 : t * ∫ y in torusBox e.N, wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ s y) ≤
      t * (Cm * transEnergy (e.nodeS ω k)) := mul_le_mul_of_nonneg_left hdv ht.le
  have h2 := div_le_div_of_nonneg_right hMle ht.le
  have h3 := mul_le_mul_of_nonneg_left hdv hpm
  linarith

/-- Linearity of the integral for five integrable functions and a constant. -/
private theorem el_split {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (c : ℝ) : ∫ y,
    (f₁ y + f₂ y + f₃ y + f₄ y + f₅ y + c) ∂μ = ∫ y, f₁ y ∂μ + ∫ y, f₂ y ∂μ + ∫ y, f₃ y ∂μ + ∫ y, f₄
    y ∂μ + ∫ y, f₅ y ∂μ + μ.real Set.univ * c := by
  have h12 : Integrable (fun y => f₁ y + f₂ y) μ := h₁.add h₂
  have h13 : Integrable (fun y => f₁ y + f₂ y + f₃ y) μ := h12.add h₃
  have h14 : Integrable (fun y => f₁ y + f₂ y + f₃ y + f₄ y) μ := h13.add h₄
  have h15 : Integrable (fun y => f₁ y + f₂ y + f₃ y + f₄ y + f₅ y) μ := h14.add h₅
  rw [integral_add h15 (integrable_const c), integral_add h14 h₅, integral_add h13 h₄,
    integral_add h12 h₃, integral_add h₁ h₂, integral_const, smul_eq_mul]

/-- Linearity of the integral for two integrable functions and a constant. -/
private theorem el_split3 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (c : ℝ) :
    ∫ y, (f₁ y + f₂ y + c) ∂μ = ∫ y, f₁ y ∂μ + ∫ y, f₂ y ∂μ + μ.real Set.univ * c := by
  have h12 : Integrable (fun y => f₁ y + f₂ y) μ := h₁.add h₂
  rw [integral_add h12 (integrable_const c), integral_add h₁ h₂, integral_const, smul_eq_mul]

/-- `1_Y · f = 1_Y f`. -/
private theorem el_ind {α : Type*} (Y : Set α) (f : α → ℝ) :
    (fun y => Y.indicator 1 y * f y) = Y.indicator f := by
  funext y
  by_cases h : y ∈ Y
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]

/-- The bound of §43.2.5 integrated over the centre, at one grid sample: the loss against the
energy, the boundary term, the martingale and the error terms (43.13)–(43.16). -/
private theorem el_stage1 (hν : IsProbabilityMeasure e.shift) {β ν K Cg Cm Cb ξ t pm T CG : ℝ}
    {j₀ : ℕ} (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (hAl : 1 ≤ Al) (hL₀ : 1 ≤ L₀)
    (hG : IsSpreadKernel e.N CG L₀ G) (hψ : IsLogLip β ψ) (hK : 0 ≤ K) (hCg : 0 ≤ Cg)
    (hCbξ : 0 ≤ Cb * ξ) (ht : 0 < t) (hpm : 0 ≤ pm) (hβν : 0 ≤ β * ν)
    (hstep : ∀ k < j₀, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤
      1 + 2 * β * ν * clockStep gr k)
    (hstep2 : ∀ k < j₀, 1 + 2 * β * ν * clockStep gr k ≤ 2)
    (ω : e.GridΩ ng) (hw : ∀ x, 0 ≤ ω.1.2 x) (Ys : Set (ℝ × ℝ)) (hYs : MeasurableSet Ys)
    (hgen : ω.2 ∈ entropyLink_Good e T → ∀ y, ∀ k < j₀,
      clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
          (clockRung ω.2 k) (clockY ω.2 k)
          (clockTime gr (k + 1)) ≤
        K * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) -
        lossP Al (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) / 2 +
        Cg * Real.log (2 + Al) * (cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) y +
          Real.sqrt (wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) *
            entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
              (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)) +
          entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
            (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) +
          pm * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)))
    (hMJ : ω.2 ∈ entropyLink_Good e T → ∀ k < j₀, ∫ y in torusBox e.N, (entropyLink_M e ω.1
        (clockRung ω.2 k)
        (clockY ω.2 k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) + entropyLink_J e ω.1
        (clockRung ω.2 k) (clockY ω.2 k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)) ≤
      Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (hE : ∀ k < j₀, ∫ y in torusBox e.N, cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) y ≤
      Cm * ξ * transEnergy (e.nodeS ω k))
    (hdv : ∀ k < j₀, ∫ y in torusBox e.N, wEnergy (e.nodeS ω k)
      (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) ≤ Cm * transEnergy (e.nodeS ω k))
    (hdiff : ∀ k < j₀, ∀ i k', ∫ y in torusBox e.N, (symWeight ψ b G (clockTime gr k) y i k' -
      cutWeight ψ b G L₀ (clockTime gr k) y i k') ≤ Cb * ξ * ‖siteVec e.N i - siteVec e.N k'‖ ^ 2) :
    ∫ y in torusBox e.N, ∑ k ∈ Finset.range j₀, clockStep gr k * (Ys.indicator 1 y *
        lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ≤
      ∫ y in torusBox e.N, ((8 * K + 8 * (β * ν) * Real.log (2 + Al)) *
        (∑ k ∈ Finset.range j₀, clockStep gr k * (Ys.indicator 1 y *
          wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))) +
        4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| + ((e.N : ℝ) ^ 2)⁻¹ *
        (4 * Real.log (2 + Al) * (∑ i, ∑ k, scatW (e.nodeS ω 0) i k *
            profU ψ (b (clockTime gr 0)) ‖siteVec e.N i - siteVec e.N k‖) +
          4 * (Cg * Real.log (2 + Al)) * (∑ k ∈ Finset.range j₀, clockStep gr k *
            ((entropyLink_Good e (n := ng) T).indicator 1 ω.2
                * (Cm * ξ * transEnergy (e.nodeS ω k) +
              (t * (Cm * transEnergy (e.nodeS ω k)) +
                Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) / t) / 2 +
              Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) +
              pm * (Cm * transEnergy (e.nodeS ω k))))) +
          5 * (Cb * ξ) * Real.log (2 + Al) * (∑ k ∈ Finset.range j₀, clockStep gr k *
            transEnergy (e.nodeS ω k)) +
          (e.N : ℝ) ^ 2 * ((1 - (entropyLink_Good e (n := ng) T).indicator 1 ω.2)
              * (clockTime gr j₀ *
            (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * Real.log (2 + Al)))))) := by
  have := el_box_finite e.N
  set ℓ := Real.log (2 + Al) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hNpos : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set g : ℝ := (entropyLink_Good e (n := ng) T).indicator 1 ω.2 with hg
  have hwi := fun s i k => el_wint e L₀ ψ b G hψ hL₀ hG s i k
  have hYi := fun k => el_yi (fun i k' => (hwi (clockTime gr k) i k').1) Al (e.nodeS ω k)
  have hDi : ∀ k, Integrable (fun y => lossP Al (e.nodeS ω k) (fun i k' =>
      symWeight ψ b G (clockTime gr k) y i k' - cutWeight ψ b G L₀ (clockTime gr k) y i k'))
      (volume.restrict (torusBox e.N)) := fun k =>
    (el_yi (fun i k' => (hwi (clockTime gr k) i k').1.sub (hwi _ i k').2.1) Al _).2.2.2.1
  have hX0i := (el_yi (fun i k' => (hwi (clockTime gr 0) i k').2.1) Al (e.nodeS ω 0)).2.2.1
  have hRi := (el_R_int e gr Al L₀ ψ b G hν hτ0 hτ1 (by linarith) hψ hL₀ hG j₀ ω hw).abs
  have hEi := fun k => el_err_int e gr L₀ ψ b G (Cg := Cg) (Cm := Cm) (ξ := ξ) hτ0 hτ1 hψ hL₀ hG
    ht hpm k ω
  have hind : ∀ y, 0 ≤ Ys.indicator (1 : ℝ × ℝ → ℝ) y ∧ Ys.indicator (1 : ℝ × ℝ → ℝ) y ≤ 1 :=
    fun y => ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) y,
      Set.indicator_le_self' (fun _ _ => zero_le_one) y⟩
  have hLi : ∀ k, Integrable (fun y => Ys.indicator 1 y *
      lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))
      (volume.restrict (torusBox e.N)) := fun k => by
    rw [el_ind]; exact (hYi k).2.2.2.1.indicator hYs
  have hdi : ∀ k, Integrable (fun y => Ys.indicator 1 y *
      wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))
      (volume.restrict (torusBox e.N)) := fun k => by
    rw [el_ind]; exact (hYi k).1.indicator hYs
  have i₁ := (integrable_finsetSum (Finset.range j₀) fun k _ => (hdi k).const_mul
    (clockStep gr k)).const_mul (8 * K + 8 * (β * ν) * ℓ)
  have i₄ := (integrable_finsetSum (Finset.range j₀) fun k _ => ((hEi k).1.const_mul g).const_mul
    (clockStep gr k)).const_mul (4 * (Cg * ℓ))
  have i₅ := integrable_finsetSum (Finset.range j₀) fun k _ => (hDi k).const_mul (clockStep gr k)
  calc _ ≤ ∫ y in torusBox e.N, ((8 * K + 8 * (β * ν) * ℓ) * (∑ k ∈ Finset.range j₀,
        clockStep gr k * (Ys.indicator 1 y * wEnergy (e.nodeS ω k)
          (symWeight ψ b G (clockTime gr k) y))) +
        4 * entropyH Al (e.nodeS ω 0) (cutWeight ψ b G L₀ (clockTime gr 0) y) +
        4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| +
        4 * (Cg * ℓ) * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (g * entropyLink_Err e gr L₀ ψ b G t pm k y ω)) +
        (∑ k ∈ Finset.range j₀, clockStep gr k * lossP Al (e.nodeS ω k)
          (fun i k' => symWeight ψ b G (clockTime gr k) y i k' -
            cutWeight ψ b G L₀ (clockTime gr k) y i k')) +
        (1 - g) * (clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ))) := by
        refine integral_mono (integrable_finsetSum _ fun k _ => (hLi k).const_mul _)
          (((((i₁.add (hX0i.const_mul 4)).add (hRi.const_mul 4)).add i₄).add i₅).add
            (integrable_const _)) fun y => ?_
        exact el_point e gr Al L₀ ψ b G hτ0 hτ1 hAl hL₀ hG hψ hK hCg ht hpm hβν hstep hstep2 ω hw
          y (hind y).1 (hind y).2 (fun hc k hk => hgen hc y k hk)
    _ = _ := el_split i₁ (hX0i.const_mul 4) (hRi.const_mul 4) i₄ i₅ _
    _ ≤ (∫ y in torusBox e.N, (8 * K + 8 * (β * ν) * ℓ) * ∑ k ∈ Finset.range j₀,
          clockStep gr k * (Ys.indicator 1 y * wEnergy (e.nodeS ω k)
            (symWeight ψ b G (clockTime gr k) y))) +
        (∫ y in torusBox e.N, 4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω|) +
        (volume.restrict (torusBox e.N)).real Set.univ * (((e.N : ℝ) ^ 2)⁻¹ *
        (4 * ℓ * (∑ i, ∑ k, scatW (e.nodeS ω 0) i k *
            profU ψ (b (clockTime gr 0)) ‖siteVec e.N i - siteVec e.N k‖) +
          4 * (Cg * ℓ) * (∑ k ∈ Finset.range j₀, clockStep gr k *
            (g * (Cm * ξ * transEnergy (e.nodeS ω k) +
              (t * (Cm * transEnergy (e.nodeS ω k)) +
                Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) / t) / 2 +
              Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) +
              pm * (Cm * transEnergy (e.nodeS ω k))))) +
          5 * (Cb * ξ) * ℓ * (∑ k ∈ Finset.range j₀, clockStep gr k *
            transEnergy (e.nodeS ω k)) +
          (e.N : ℝ) ^ 2 * ((1 - g) * (clockTime gr j₀ *
            (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ))))) := by
        rw [measureReal_restrict_apply_univ, el_box_vol, mul_inv_cancel_left₀ (by positivity)]
        have h2 : ∫ y in torusBox e.N, 4 * entropyH Al (e.nodeS ω 0)
            (cutWeight ψ b G L₀ (clockTime gr 0) y) ≤ 4 * ℓ * ∑ i, ∑ k, scatW (e.nodeS ω 0) i k *
            profU ψ (b (clockTime gr 0)) ‖siteVec e.N i - siteVec e.N k‖ := by
          rw [integral_const_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (el_X0 e Al L₀ ψ b G (by linarith) hψ hL₀ hG _ _)
            (by norm_num)
        have h4 : ∫ y in torusBox e.N, 4 * (Cg * ℓ) * ∑ k ∈ Finset.range j₀, clockStep gr k *
            (g * entropyLink_Err e gr L₀ ψ b G t pm k y ω) ≤ 4 * (Cg * ℓ) * ∑ k ∈ Finset.range j₀,
            clockStep gr k * (g * (Cm * ξ * transEnergy (e.nodeS ω k) +
              (t * (Cm * transEnergy (e.nodeS ω k)) +
                Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) / t) / 2 +
              Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) +
              pm * (Cm * transEnergy (e.nodeS ω k)))) := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ =>
            ((hEi k).1.const_mul g).const_mul (clockStep gr k)]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
            (by have := mul_nonneg hCg hℓ0; positivity)
          rw [integral_const_mul, integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (el_step_nonneg gr k)
          by_cases hc : ω.2 ∈ entropyLink_Good e T
          · rw [hg, Set.indicator_of_mem hc, Pi.one_apply, one_mul, one_mul]
            have hk' := Finset.mem_range.1 hk; exact (hEi k).2 (hMJ hc k hk') (hE k hk') (hdv k hk')
          · rw [hg, Set.indicator_of_notMem hc, zero_mul, zero_mul]
        have h5 : ∫ y in torusBox e.N, ∑ k ∈ Finset.range j₀, clockStep gr k *
            lossP Al (e.nodeS ω k) (fun i k' => symWeight ψ b G (clockTime gr k) y i k' -
              cutWeight ψ b G L₀ (clockTime gr k) y i k') ≤
            5 * (Cb * ξ) * ℓ * ∑ k ∈ Finset.range j₀, clockStep gr k *
              transEnergy (e.nodeS ω k) := by
          rw [integral_finsetSum _ fun k _ => (hDi k).const_mul _, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [integral_const_mul]
          have hk' := Finset.mem_range.1 hk
          have hY : ∀ i k', Integrable (fun y => symWeight ψ b G (clockTime gr k) y i k' -
              cutWeight ψ b G L₀ (clockTime gr k) y i k') (volume.restrict (torusBox e.N)) :=
            fun i k' => (hwi (clockTime gr k) i k').1.sub (hwi (clockTime gr k) i k').2.1
          obtain ⟨d1, d2⟩ := el_diff_int hY (e.nodeS ω k) hCbξ (hdiff k hk')
          have hy := el_yi hY Al (e.nodeS ω k)
          have hsum : Integrable (fun y => twoDraw (e.nodeS ω k) (fun i k' =>
              symWeight ψ b G (clockTime gr k) y i k' -
                cutWeight ψ b G L₀ (clockTime gr k) y i k') +
              ∑ j, ∑ i, scatW (e.nodeS ω k) j i * (symWeight ψ b G (clockTime gr k) y i j -
                cutWeight ψ b G L₀ (clockTime gr k) y i j)) (volume.restrict (torusBox e.N)) :=
            hy.2.1.add hy.2.2.2.2
          have hle : ∫ y in torusBox e.N, lossP Al (e.nodeS ω k) (fun i k' =>
              symWeight ψ b G (clockTime gr k) y i k' -
                cutWeight ψ b G L₀ (clockTime gr k) y i k') ≤
              ℓ * (4 * (Cb * ξ) * transEnergy (e.nodeS ω k) +
                Cb * ξ * transEnergy (e.nodeS ω k)) := by
            refine (integral_mono (hDi k) (hsum.const_mul ℓ) fun y =>
              el_lossP_le_ell hAl _ fun i k' => sub_nonneg.2
                (el_cut_bounds hψ hL₀ hG _ y i k').2).trans ?_
            rw [integral_const_mul, integral_add hy.2.1 hy.2.2.2.2]
            exact mul_le_mul_of_nonneg_left (add_le_add d1 d2) hℓ0
          have := mul_le_mul_of_nonneg_left hle (el_step_nonneg gr k)
          linarith
        linarith
    _ = _ := by
        rw [el_split3 i₁ (hRi.const_mul 4)]

end Stage1

/-! ### Integration over the joint law -/

/-- `1_{𝒜_y}(ω) H = 1_{Y_ω}(y) H` with `Y_ω = {y : ω ∈ 𝒜_y}`. -/
private theorem el_ind2 {α γ : Type*} (𝒜 : α → Set γ) (H : α → γ → ℝ) (y : α) (ω : γ) :
    (𝒜 y).indicator (H y) ω = {y' | ω ∈ 𝒜 y'}.indicator 1 y * H y ω := by
  by_cases h : ω ∈ 𝒜 y
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ {y' | ω ∈ 𝒜 y'} from h),
      Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ {y' | ω ∈ 𝒜 y'} from h),
      zero_mul]

section Joint

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- A state function at node `k` is measurable on the grid sample. -/
private theorem el_gmeas {H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ ng => H ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have h := el_grid_meas e (n := ng) (β := Unit) (H := fun _ w A y => H w A y)
    (fun A => (hH A).comp (measurable_fst.snd.prodMk measurable_snd)) k
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

/-- A bounded state function at node `k` is integrable on the grid law. -/
private theorem el_gint (hmass : e.law Set.univ ≤ 1)
    {H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) {B : ℝ}
    (hB : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, |H w A y| ≤ B) (k : ℕ) : Integrable
    (fun ω : e.GridΩ ng => H ω.1 (clockRung ω.2 k) (clockY ω.2 k)) (e.gridLaw hν gr) :=
  el_intG e hν gr hmass (el_gmeas e hH k) fun ω hω => hB ω.1 hω _ _

/-- The transport energy at node `k` is integrable on the grid law. -/
private theorem el_dint (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (k : ℕ) :
    Integrable (fun ω : e.GridΩ ng => transEnergy (e.nodeS ω k)) (e.gridLaw hν gr) :=
  el_gint e hν gr hmass (H := fun w A y => transEnergy (e.state w A y))
    (fun A => el_mTrans (el_mState e A (f := fun p : e.Sample × (Fin e.m → ℝ) => p)
      measurable_id)) (B := 4 * (e.N : ℝ) ^ 6) (fun w hw A y => by
        rw [abs_of_nonneg (el_transEnergy_nonneg _)]
        exact el_transEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1) k

/-- `𝒥` at node `k` is integrable on the grid law when `0 ≤ 𝒥 ≤ C_a d`. -/
private theorem el_Jint (hmass : e.law Set.univ ≤ 1) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {Ca : ℝ}
    (hJb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, 0 ≤ e.feedJ w A y ∧ e.feedJ w A y ≤ Ca *
    transEnergy (e.state w A y)) (k : ℕ) : Integrable
    (fun ω : e.GridΩ ng => e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k)) (e.gridLaw hν gr) := by
  have := hν
  refine el_gint e hν gr hmass (H := fun w A y => e.feedJ w A y) (fun A => el_mFeed e A)
    (B := |Ca| * (4 * (e.N : ℝ) ^ 6)) (fun w hw A y => ?_) k
  have h := hJb w hw A y
  rw [abs_of_nonneg h.1]
  exact h.2.trans (mul_le_mul (le_abs_self Ca)
    (el_transEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1) (el_transEnergy_nonneg _)
    (abs_nonneg _))

/-- The indicator of the event `𝒜` times a bounded measurable function is integrable on the
joint law. -/
private theorem el_ind_int (hmass : e.law Set.univ ≤ 1) {𝒜 : ℝ × ℝ → Set (e.GridΩ ng)}
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    {H : ℝ × ℝ → e.GridΩ ng → ℝ} (hm : Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => H p.1 p.2)
    {B : ℝ} (hb : ∀ p : (ℝ × ℝ) × e.GridΩ ng, (∀ x, 0 ≤ p.2.1.2 x) → |H p.1 p.2| ≤ B) :
    Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2)
      (entropyLink_Joint e hν gr) := by
  have h : (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator (H p.1) p.2) =
      {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}.indicator fun p => H p.1 p.2 := by
    funext p
    by_cases hp : p.2 ∈ 𝒜 p.1
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem
        (show p ∈ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem
        (show p ∉ {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} from hp)]
  rw [h]
  exact (el_intP e hν gr hmass hm hb).indicator h𝒜

/-- `0 ≤ 𝖤(1 − 1_G) ≤ V e^{−n_cp e^{−T}/8}` at a grid ending at `T`. -/
private theorem el_bad (hmass : e.law Set.univ ≤ 1) {T : ℝ} (hT : clockTime gr ng = T) : 0 ≤ ∫ ω,
    (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2)
    ∂e.gridLaw hν gr ∧ ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr ≤ (e.N : ℝ) ^ 2 * Real.exp
    (-((e.ncp : ℝ) * Real.exp (-T) / 8)) := by
  have := el_law_sfin e hmass
  have := el_clock_prob e hν gr
  have h1 : (fun ω : e.GridΩ ng => 1 - (entropyLink_Good e (n := ng) T).indicator
      (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) =
      fun ω => (entropyLink_Good e (n := ng) T)ᶜ.indicator
        (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2 := by
    funext ω
    by_cases h : ω.2 ∈ entropyLink_Good e (n := ng) T
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h)]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h)]
      simp
  rw [h1, el_gridLaw_eq, integral_fun_snd, integral_indicator_one ((el_good_meas e T).compl),
    smul_eq_mul]
  have h2 := el_good_compl e gr hν hT
  have h3 := el_law_real e hmass
  have h4 : 0 ≤ e.law.real Set.univ := measureReal_nonneg
  have h5 : 0 ≤ (entropyLink_Clock e hν gr).real (entropyLink_Good e (n := ng) T)ᶜ :=
    measureReal_nonneg
  refine ⟨mul_nonneg h4 h5, ?_⟩
  calc _ ≤ 1 * (entropyLink_Clock e hν gr).real (entropyLink_Good e (n := ng) T)ᶜ :=
        mul_le_mul_of_nonneg_right h3 h5
    _ ≤ _ := by rw [one_mul]; exact h2

/-- The entries of the state are measurable in the centre, the sample and the shifts. -/
private theorem el_stm (A : Finset (Fin e.m)) (i k : Site e.N) :
    Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) => e.state q.1.2 A q.2 i k :=
  el_mState e A (f := fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) => (q.1.2, q.2))
    (measurable_fst.snd.prodMk measurable_snd) i k

variable (Al L₀ : ℝ) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ)

/-- The clock state function is measurable in the centre, the sample and the shifts. -/
private theorem el_Fm (hG : ∀ i, Measurable fun y => G y i) (A : Finset (Fin e.m)) (s : ℝ) :
    Measurable fun p : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
      entropyLink_F e Al L₀ ψ b G p.1.2 p.1.1 A p.2 s :=
  el_mEntropyH Al (el_stm e A)
    (fun i k => (el_mWeights e hG L₀ s i k (ψ := ψ) (b := b)).2.1.comp measurable_fst.fst)

include hν in
/-- The generator of the clock state function at node `k` is measurable on the joint space. -/
private theorem el_genJ (hG : ∀ i, Measurable fun y => G y i) (k : ℕ) (s : ℝ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clockGen (fun _ => e.shift)
      (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k) s := by
  have : ∀ _ : Fin e.m, SFinite e.shift := fun _ => by have := hν; infer_instance
  exact el_grid_meas e (β := ℝ × ℝ)
    (H := fun y w A y' => clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G w y) A y' s)
    (fun A => el_gen_meas (β := (ℝ × ℝ) × e.Sample) (fun _ => e.shift)
      (F := fun q => entropyLink_F e Al L₀ ψ b G q.2 q.1)
      (fun A s => el_Fm e Al L₀ ψ b G hG A s) A s) k

include hν in
/-- The squared-jump rate of the clock state function at node `k` is measurable on the joint
space. -/
private theorem el_sqJ (hG : ∀ i, Measurable fun y => G y i) (k : ℕ) (s : ℝ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => clockSqRate (fun _ => e.shift)
      (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k) s := by
  have : ∀ _ : Fin e.m, SFinite e.shift := fun _ => by have := hν; infer_instance
  exact el_grid_meas e (β := ℝ × ℝ)
    (H := fun y w A y' => clockSqRate (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G w y) A y' s)
    (fun A => el_sq_meas (β := (ℝ × ℝ) × e.Sample) (fun _ => e.shift)
      (F := fun q => entropyLink_F e Al L₀ ψ b G q.2 q.1)
      (fun A s => el_Fm e Al L₀ ψ b G hG A s) A s) k

include hν in
/-- `R` is measurable on the joint space. -/
private theorem el_Rm (hG : ∀ i, Measurable fun y => G y i) (j : ℕ) :
    Measurable fun p : (ℝ × ℝ) × e.GridΩ ng => entropyLink_R e gr Al L₀ ψ b G j p.1 p.2 := by
  have hF : ∀ k s, Measurable fun p : (ℝ × ℝ) × e.GridΩ ng =>
      entropyLink_F e Al L₀ ψ b G p.2.1 p.1 (clockRung p.2.2 k) (clockY p.2.2 k) s := fun k s =>
    el_grid_meas e (β := ℝ × ℝ) (H := fun y w A y' => entropyLink_F e Al L₀ ψ b G w y A y' s)
      (fun A => el_Fm e Al L₀ ψ b G hG A s) k
  unfold entropyLink_R clockJump
  exact Finset.measurable_sum _ fun k _ =>
    ((hF (k + 1) _).sub (hF k _)).sub (measurable_const.mul (el_genJ e hν Al L₀ ψ b G hG k _))

include hν in
/-- `|R| ≤ Σ_k (2F_b + h_k m 2F_b)` at nonnegative strengths. -/
private theorem el_Rb {Fb : ℝ}
    (hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y A y' s, |entropyLink_F e Al L₀ ψ b G w y A y' s| ≤
    Fb) (j : ℕ) (y : ℝ × ℝ) (ω : e.GridΩ ng) (hw : ∀ x, 0 ≤ ω.1.2 x) : |entropyLink_R e gr Al L₀ ψ b
    G j y ω| ≤ ∑ k ∈ Finset.range j, (2 * Fb + clockStep gr k * (e.m * (2 * Fb))) := by
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  unfold entropyLink_R
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold clockJump
    have h1 := hFb ω.1 hw y (clockRung ω.2 (k + 1)) (clockY ω.2 (k + 1)) (clockTime gr (k + 1))
    have h2 := hFb ω.1 hw y (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1))
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · rw [abs_mul, abs_of_nonneg (el_step_nonneg gr k)]
    exact mul_le_mul_of_nonneg_left (el_gen_abs (fun _ => e.shift) (hFb ω.1 hw y) _ _ _)
      (el_step_nonneg gr k)

end Joint

/-! ### The martingale term -/

section Mart

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
  (Al L₀ : ℝ) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ)

/-- `1 − 1_G` is integrable on the grid law. -/
private theorem el_bint (hmass : e.law Set.univ ≤ 1) (T : ℝ) :
    Integrable (fun ω : e.GridΩ ng => 1 - (entropyLink_Good e (n := ng) T).indicator
      (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) (e.gridLaw hν gr) := by
  refine el_intG e hν gr hmass (measurable_const.sub
    ((measurable_const.indicator (el_good_meas e T)).comp measurable_snd)) (B := 1)
    fun ω _ => ?_
  by_cases h : ω.2 ∈ entropyLink_Good e (n := ng) T
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

/-- The martingale term: `V⁻¹ ∫|R| ≤ √(2C_v d̄ + 2m(2F_b)² s_j P̄ + c)` with
`c = 2Σ_k 6m²F_b²h_k² + 2(Σ_k 3m²F_b h_k²)²`, by Jensen, the clock `L²` bound and the
averaged variance bound (43.18) on the count event. -/
private theorem el_mart (hmass : e.law Set.univ ≤ 1) (hG : ∀ i, Measurable fun y => G y i)
    {Fb Cv T : ℝ} {j₀ : ℕ} (hCv : 0 ≤ Cv) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hFb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ y A y' s, |entropyLink_F e Al L₀ ψ b G w y A y' s| ≤
    Fb) (hvar : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ω.2 ∈ entropyLink_Good e T → ∀ k < j₀, ∫ y in
    torusBox e.N, clockSqRate (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
    (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)) ≤ Cv * transEnergy (e.nodeS ω k)) :
    ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2| ∂entropyLink_Joint e hν gr
    ≤ Real.sqrt (2 * Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) + 2 *
    ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * ∫ ω,
    (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2)
    ∂e.gridLaw hν gr + (2 * (∑ k ∈ Finset.range j₀, 6 * (e.m : ℝ) ^ 2 * Fb ^ 2 * clockStep gr k ^ 2)
    + 2 * (∑ k ∈ Finset.range j₀, 3 * (e.m : ℝ) ^ 2 * Fb * clockStep gr k ^ 2) ^ 2)) := by
  have hP : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have := el_μ_fin e hν gr hmass
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  have := el_clock_prob e hν gr
  have := el_box_finite e.N
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by
    have : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hFb0 : 0 ≤ Fb := (abs_nonneg _).trans (hFb (0, 0) (fun _ => le_rfl) 0 ∅ 0 0)
  set c₄ : ℝ := 2 * (∑ k ∈ Finset.range j₀, 6 * (e.m : ℝ) ^ 2 * Fb ^ 2 * clockStep gr k ^ 2) +
    2 * (∑ k ∈ Finset.range j₀, 3 * (e.m : ℝ) ^ 2 * Fb * clockStep gr k ^ 2) ^ 2 with hc₄
  have hc₄0 : 0 ≤ c₄ := by positivity
  set Pb := ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr with hPb
  have hRm := el_Rm e hν gr Al L₀ ψ b G hG j₀
  have hRb := el_Rb e hν gr Al L₀ ψ b G hFb j₀
  have hR2 : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2 ^ 2) (entropyLink_Joint e hν gr) :=
    el_intP e hν gr hmass (hRm.pow_const 2) fun p hp => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRb p.1 p.2 hp) 2
  have hΓm := fun k => el_sqJ e hν (ng := ng) Al L₀ ψ b G hG k (clockTime gr (k + 1))
  have hΓb : ∀ (k : ℕ) (p : (ℝ × ℝ) × e.GridΩ ng), (∀ x, 0 ≤ p.2.1.2 x) →
      |clockSqRate (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k)
        (clockY p.2.2 k) (clockTime gr (k + 1))| ≤ (e.m : ℝ) * (2 * Fb) ^ 2 :=
    fun k p hp => el_sq_abs (fun _ => e.shift) (hFb p.2.1 hp p.1) _ _ _
  have hΓi : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => clockSqRate (fun _ => e.shift)
      (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
        (clockTime gr (k + 1))) (entropyLink_Joint e hν gr) :=
    fun k => el_intP e hν gr hmass (hΓm k) (hΓb k)
  have hg₁ : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => 2 * (∑ k ∈ Finset.range j₀,
      clockStep gr k * clockSqRate (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G p.2.1 p.1)
        (clockRung p.2.2 k) (clockY p.2.2 k) (clockTime gr (k + 1))) + c₄)
      (entropyLink_Joint e hν gr) :=
    ((integrable_finsetSum _ fun k _ => (hΓi k).const_mul _).const_mul 2).add (integrable_const _)
  -- the clock `L²` bound at each centre and sample
  have h1 : ∫ p, entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2 ^ 2 ∂entropyLink_Joint e hν gr ≤
      ∫ p, (2 * (∑ k ∈ Finset.range j₀, clockStep gr k * clockSqRate (fun _ => e.shift)
        (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1))) + c₄) ∂entropyLink_Joint e hν gr := by
    refine el_mono_c e hν gr hmass hR2 hg₁ fun y w hw _ _ => ?_
    have hFm : ∀ A s, Measurable fun y' : Fin e.m → ℝ => entropyLink_F e Al L₀ ψ b G w y A y' s :=
      fun A s => by
        have h := (el_F_meas e Al L₀ ψ b G w A s hG).comp
          ((measurable_const (a := y)).prodMk (measurable_id (α := Fin e.m → ℝ)))
        exact h
    have hc := el_clock_R (ι := Fin 1) gr (fun _ => e.shift)
      (F := entropyLink_F e Al L₀ ψ b G w y) hFm (hFb w hw y) j₀
    have hΓc : ∀ k, Integrable (fun c : ClockSpace (Fin 1) ng e.m => clockSqRate
        (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G w y) (clockRung c k) (clockY c k)
          (clockTime gr (k + 1))) (entropyLink_Clock e hν gr) := fun k =>
      Integrable.of_bound ((hΓm k).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable ((e.m : ℝ) * (2 * Fb) ^ 2)
        (ae_of_all _ fun c => by rw [Real.norm_eq_abs]; exact hΓb k (y, (w, c)) hw)
    have e1 : ∫ c, (2 * (∑ k ∈ Finset.range j₀, clockStep gr k *
        clockSqRate (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G w y) (clockRung c k)
          (clockY c k) (clockTime gr (k + 1))) + c₄) ∂entropyLink_Clock e hν gr =
        2 * ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ c, clockSqRate (fun _ => e.shift)
          (entropyLink_F e Al L₀ ψ b G w y) (clockRung c k) (clockY c k)
            (clockTime gr (k + 1)) ∂entropyLink_Clock e hν gr + c₄ := by
      rw [integral_add ((integrable_finsetSum _ fun k _ => (hΓc k).const_mul _).const_mul 2)
        (integrable_const _), integral_const_mul,
        integral_finsetSum _ fun k _ => (hΓc k).const_mul _, integral_const, probReal_univ,
        one_smul]
      simp only [integral_const_mul]
    refine le_trans hc (le_trans (le_of_eq ?_) (le_of_eq e1.symm))
    rw [hc₄]
    simp only [integral_const_mul, Finset.sum_add_distrib, mul_add]
    ring
  have h2 : ∫ p, (2 * (∑ k ∈ Finset.range j₀, clockStep gr k * clockSqRate (fun _ => e.shift)
        (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1))) + c₄) ∂entropyLink_Joint e hν gr =
      2 * ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ p, clockSqRate (fun _ => e.shift)
        (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1)) ∂entropyLink_Joint e hν gr +
        (entropyLink_Joint e hν gr).real Set.univ * c₄ := by
    rw [integral_add ((integrable_finsetSum _ fun k _ => (hΓi k).const_mul _).const_mul 2)
      (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun k _ => (hΓi k).const_mul _, integral_const, smul_eq_mul]
    simp only [integral_const_mul]
  -- the squared-jump rate on the count event and off it
  have hbi := el_bint e hν gr hmass (ng := ng) T
  have h3 : ∀ k < j₀, ∫ p, clockSqRate (fun _ => e.shift)
      (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
        (clockTime gr (k + 1)) ∂entropyLink_Joint e hν gr ≤
      Cv * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr +
        (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * Pb := by
    intro k hk
    have hdi := el_dint e hν gr hmass hτ0 hτ1 k
    have hφi : Integrable (fun ω : e.GridΩ ng => Cv * transEnergy (e.nodeS ω k) +
        (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) *
          ((e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2))) (e.gridLaw hν gr) :=
      (hdi.const_mul Cv).add (hbi.mul_const _)
    have hφμ := (hφi.comp_snd (volume.restrict (torusBox e.N))).const_mul ((e.N : ℝ) ^ 2)⁻¹
    calc _ ≤ ∫ p : (ℝ × ℝ) × e.GridΩ ng, ((e.N : ℝ) ^ 2)⁻¹ * (Cv * transEnergy (e.nodeS p.2 k) +
          (1 - (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ)
            p.2.2) * ((e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2))) ∂entropyLink_Joint e hν gr := by
          refine el_mono_y e hν gr hmass (hΓi k) hφμ fun ω hω hi _ => ?_
          dsimp only
          rw [setIntegral_const, el_box_vol, smul_eq_mul, mul_inv_cancel_left₀ hV0.ne']
          have hd0 := mul_nonneg hCv (el_transEnergy_nonneg (e.nodeS ω k))
          by_cases hc : ω.2 ∈ entropyLink_Good e (n := ng) T
          · rw [Set.indicator_of_mem hc, Pi.one_apply, sub_self, zero_mul, add_zero]
            exact hvar ω hω hc k hk
          · rw [Set.indicator_of_notMem hc, sub_zero, one_mul]
            calc _ ≤ ∫ _ in torusBox e.N, (e.m : ℝ) * (2 * Fb) ^ 2 :=
                  integral_mono hi (integrable_const _) fun y => (le_abs_self _).trans
                    (hΓb k (y, ω) hω)
              _ = (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) := by
                  rw [setIntegral_const, el_box_vol, smul_eq_mul]
              _ ≤ _ := by linarith
      _ = _ := by
          rw [integral_const_mul, el_int_snd e hν gr hmass
            (fun ω : e.GridΩ ng => Cv * transEnergy (e.nodeS ω k) +
              (1 - (entropyLink_Good e (n := ng) T).indicator
                (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) *
                ((e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2))),
            inv_mul_cancel_left₀ hV0.ne', integral_add (hdi.const_mul Cv) (hbi.mul_const _),
            integral_const_mul, integral_mul_const, hPb]
          ring
  -- the bound `∫R² ≤ V X`
  have hR2le : ∫ p, entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2 ^ 2 ∂entropyLink_Joint e hν gr ≤
      (e.N : ℝ) ^ 2 * (2 * Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
        2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * Pb + c₄) := by
    have hs : ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ p, clockSqRate (fun _ => e.shift)
        (entropyLink_F e Al L₀ ψ b G p.2.1 p.1) (clockRung p.2.2 k) (clockY p.2.2 k)
          (clockTime gr (k + 1)) ∂entropyLink_Joint e hν gr ≤
        ∑ k ∈ Finset.range j₀, clockStep gr k * (Cv * ∫ ω, transEnergy (e.nodeS ω k)
          ∂e.gridLaw hν gr + (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * Pb) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h3 k (Finset.mem_range.1 hk))
        (el_step_nonneg gr k)
    have he : ∑ k ∈ Finset.range j₀, clockStep gr k * (Cv * ∫ ω, transEnergy (e.nodeS ω k)
          ∂e.gridLaw hν gr + (e.N : ℝ) ^ 2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * Pb) =
        (e.N : ℝ) ^ 2 * (Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
          ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * Pb) := by
      rw [← el_step_sum gr j₀]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hN' : (e.N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
      field_simp
    have hμr := el_μ_real e hν gr hmass
    have := mul_le_mul_of_nonneg_right hμr hc₄0
    rw [h2] at h1
    nlinarith
  -- Jensen
  have hJ := el_int_sqrt_le (μ := entropyLink_Joint e hν gr)
    (f := fun p => entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2 ^ 2) (fun p => sq_nonneg _) hR2
    (el_μ_real e hν gr hmass)
  have habs : (fun p : (ℝ × ℝ) × e.GridΩ ng => Real.sqrt
      (entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2 ^ 2)) =
      fun p => |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2| :=
    funext fun p => Real.sqrt_sq_eq_abs _
  rw [habs] at hJ
  set X := 2 * Cv * (∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
    2 * ((e.m : ℝ) * (2 * Fb) ^ 2) * clockTime gr j₀ * Pb + c₄ with hX
  have hs1 : Real.sqrt (∫ p, entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2 ^ 2
      ∂entropyLink_Joint e hν gr) ≤ Real.sqrt ((e.N : ℝ) ^ 2) * Real.sqrt X := by
    rw [← Real.sqrt_mul hV0.le]; exact Real.sqrt_le_sqrt hR2le
  have hsV := Real.mul_self_sqrt hV0.le
  have hsV0 := Real.sqrt_nonneg ((e.N : ℝ) ^ 2)
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2|
        ∂entropyLink_Joint e hν gr ≤ ((e.N : ℝ) ^ 2)⁻¹ * (Real.sqrt ((e.N : ℝ) ^ 2) *
          Real.sqrt X * Real.sqrt ((e.N : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hJ.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hs1 hsV0
    _ = Real.sqrt X := by
        have : ((e.N : ℝ) ^ 2)⁻¹ * (Real.sqrt ((e.N : ℝ) ^ 2) * Real.sqrt X *
            Real.sqrt ((e.N : ℝ) ^ 2)) = ((e.N : ℝ) ^ 2)⁻¹ * (Real.sqrt ((e.N : ℝ) ^ 2) *
            Real.sqrt ((e.N : ℝ) ^ 2)) * Real.sqrt X := by ring
        rw [this, hsV, inv_mul_cancel₀ hV0.ne', one_mul]

end Mart

/-! ### The first conjunct before the bridge to real time -/

section Int1

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)
  (Al L₀ : ℝ) (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ)

/-- The first conjunct of (43.12) on the grid for one free parameter `t > 0` of the AM-GM
step, with the node means `d̄ = Σ_k h_k V⁻¹𝖤 d_k`, `ē = Σ_k h_k V⁻¹𝖤 𝒥_k` and the martingale
term `V⁻¹ ∫|R|` still in place. -/
private theorem el_int1 (hmass : e.law Set.univ ≤ 1) {β ν K Cg Cm Cb Ca ξ t pm T CG : ℝ}
    {j₀ : ℕ} (hncp : 0 < e.ncp) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (hAl : 1 ≤ Al) (hL₀ : 1 ≤ L₀)
    (hG : IsSpreadKernel e.N CG L₀ G) (hψ : IsLogLip β ψ) (hK : 0 ≤ K) (hCg : 0 ≤ Cg)
    (hCm : 0 ≤ Cm) (hξ : 0 ≤ ξ) (hCbξ : 0 ≤ Cb * ξ) (ht : 0 < t) (hpm : 0 ≤ pm) (hβν : 0 ≤ β * ν)
    (hstep : ∀ k < j₀, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤
      1 + 2 * β * ν * clockStep gr k)
    (hstep2 : ∀ k < j₀, 1 + 2 * β * ν * clockStep gr k ≤ 2)
    (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    (hJb : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y,
      0 ≤ e.feedJ w A y ∧ e.feedJ w A y ≤ Ca * transEnergy (e.state w A y))
    (hgen : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ω.2 ∈ entropyLink_Good e T → ∀ y, ∀ k < j₀,
      clockGen (fun _ => e.shift) (entropyLink_F e Al L₀ ψ b G ω.1 y)
          (clockRung ω.2 k) (clockY ω.2 k) (clockTime gr (k + 1)) ≤
        K * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) -
        lossP Al (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) / 2 +
        Cg * Real.log (2 + Al) * (cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) y +
          Real.sqrt (wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) *
            entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
              (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)) +
          entropyLink_J e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
            (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) +
          pm * wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)))
    (hMJ : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ω.2 ∈ entropyLink_Good e T → ∀ k < j₀,
      ∫ y in torusBox e.N, (entropyLink_M e ω.1 (clockRung ω.2 k) (clockY ω.2 k)
        (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) + entropyLink_J e ω.1 (clockRung ω.2 k)
          (clockY ω.2 k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y)) ≤
      Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k))
    (hE : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N,
      cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr (k + 1)) y ≤ Cm * ξ * transEnergy (e.nodeS ω k))
    (hdv : ∀ ω : e.GridΩ ng, (∀ x, 0 ≤ ω.1.2 x) → ∀ k < j₀, ∫ y in torusBox e.N,
      wEnergy (e.nodeS ω k) (cutWeight ψ b G L₀ (clockTime gr (k + 1)) y) ≤
        Cm * transEnergy (e.nodeS ω k))
    (hdiff : ∀ k < j₀, ∀ i k', ∫ y in torusBox e.N, (symWeight ψ b G (clockTime gr k) y i k' -
      cutWeight ψ b G L₀ (clockTime gr k) y i k') ≤ Cb * ξ * ‖siteVec e.N i - siteVec e.N k'‖ ^ 2) :
    e.cInt hν gr 𝒜 (fun k y ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ ≤
      (8 * K + 8 * (β * ν) * Real.log (2 + Al)) * e.cInt hν gr 𝒜 (fun k y ω =>
        wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ +
      4 * (((e.N : ℝ) ^ 2)⁻¹ * ∫ p, |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2|
        ∂entropyLink_Joint e hν gr) +
      4 * Real.log (2 + Al) * e.initB ψ b +
      (4 * (Cg * Real.log (2 + Al)) * (Cm * ξ + t * Cm / 2 + pm * Cm) +
        5 * (Cb * ξ) * Real.log (2 + Al)) * (∑ k ∈ Finset.range j₀, clockStep gr k *
          (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) +
      4 * (Cg * Real.log (2 + Al)) * (Cg / (2 * t) + Cg) * (∑ k ∈ Finset.range j₀,
        clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
          ∫ ω, e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr)) +
      clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * Real.log (2 + Al)) *
        ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
          (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr := by
  have := el_μ_fin e hν gr hmass
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  have := el_box_finite e.N
  have hN' : (e.N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by positivity
  have hAl0 : (0 : ℝ) ≤ Al := by linarith
  set ℓ := Real.log (2 + Al) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  set u : Site e.N → Site e.N → ℝ := fun i k => profU ψ (b (clockTime gr 0))
    ‖siteVec e.N i - siteVec e.N k‖ with hu
  have hsb := fun s y i k => el_sym_bounds (b := b) hψ hL₀ hG s y i k
  have hwy : ∀ s i k, Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
      symWeight ψ b G s q.1.1 i k := fun s i k =>
    (el_mWeights e hG.meas L₀ s i k (ψ := ψ) (b := b)).1.comp measurable_fst.fst
  have hiL : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator
      (fun ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) p.1)) p.2)
      (entropyLink_Joint e hν gr) := fun k =>
    el_ind_int e hν gr hmass h𝒜
      (H := fun y ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))
      (el_grid_meas e (β := ℝ × ℝ) (H := fun y w A y' => lossP Al (e.state w A y')
        (symWeight ψ b G (clockTime gr k) y))
        (fun A => el_mLossP Al (el_stm e A) (hwy _)) k) fun p hp => by
      rw [abs_of_nonneg (el_lossP_nonneg _ _ fun i k' => (hsb _ _ i k').1)]
      exact el_lossP_le hAl (e.state_unitary hτ0 hτ1 hp _ _).1 (fun i k' => (hsb _ _ i k').1)
        (fun i k' => (hsb _ _ i k').2)
  have hiW : ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator
      (fun ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) p.1)) p.2)
      (entropyLink_Joint e hν gr) := fun k =>
    el_ind_int e hν gr hmass h𝒜
      (H := fun y ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))
      (el_grid_meas e (β := ℝ × ℝ) (H := fun y w A y' => wEnergy (e.state w A y')
        (symWeight ψ b G (clockTime gr k) y))
        (fun A => el_mWEnergy (el_stm e A) (hwy _)) k) fun p hp => by
      rw [abs_of_nonneg (el_wEnergy_nonneg _ fun i k' => (hsb _ _ i k').1)]
      exact el_wEnergy_le (e.state_unitary hτ0 hτ1 hp _ _).1 (fun i k' => (hsb _ _ i k').1)
        (fun i k' => (hsb _ _ i k').2)
  rw [el_cInt_eq e hν gr hmass 𝒜 _ j₀ hiL, el_cInt_eq e hν gr hmass 𝒜 _ j₀ hiW]
  -- the grid functionals
  have hdi := el_dint e hν gr hmass hτ0 hτ1
  have hJi := el_Jint e hν gr hmass hτ0 hτ1 hJb
  have hbi := el_bint e hν gr hmass (ng := ng) T
  have hXi : Integrable (fun ω : e.GridΩ ng => wEnergy (e.nodeS ω 0) u) (e.gridLaw hν gr) :=
    el_gint e hν gr hmass (H := fun w A y => wEnergy (e.state w A y) u)
      (fun A => el_mWEnergy (el_mState e A (f := fun p : e.Sample × (Fin e.m → ℝ) => p)
        measurable_id) fun _ _ => measurable_const) (B := 4 * (e.N : ℝ) ^ 4 * (e.N : ℝ) ^ 2)
      (fun w hw A y => by
        have hu' := fun i k => el_profU_bounds hψ (b (clockTime gr 0))
          ‖siteVec e.N i - siteVec e.N k‖
        rw [abs_of_nonneg (el_wEnergy_nonneg _ fun i k => (hu' i k).1)]
        exact el_wEnergy_le (e.state_unitary hτ0 hτ1 hw A y).1 (fun i k => (hu' i k).1)
          fun i k => (hu' i k).2.trans (el_r_sq_le i k)) 0
  have i1 := hXi.const_mul (4 * ℓ)
  have i2 := (integrable_finsetSum (Finset.range j₀) fun k _ =>
    (hdi k).const_mul (clockStep gr k)).const_mul
      (4 * (Cg * ℓ) * (Cm * ξ + t * Cm / 2 + pm * Cm) + 5 * (Cb * ξ) * ℓ)
  have i3 := (integrable_finsetSum (Finset.range j₀) fun k _ =>
    (hJi k).const_mul (clockStep gr k)).const_mul (4 * (Cg * ℓ) * (Cg / (2 * t) + Cg))
  have i4 := hbi.const_mul ((e.N : ℝ) ^ 2 * (clockTime gr j₀ *
    (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ)))
  have i12 : Integrable (fun ω : e.GridΩ ng => 4 * ℓ * wEnergy (e.nodeS ω 0) u +
      (4 * (Cg * ℓ) * (Cm * ξ + t * Cm / 2 + pm * Cm) + 5 * (Cb * ξ) * ℓ) *
        ∑ k ∈ Finset.range j₀, clockStep gr k * transEnergy (e.nodeS ω k)) (e.gridLaw hν gr) :=
    i1.add i2
  have i123 : Integrable (fun ω : e.GridΩ ng => 4 * ℓ * wEnergy (e.nodeS ω 0) u +
      (4 * (Cg * ℓ) * (Cm * ξ + t * Cm / 2 + pm * Cm) + 5 * (Cb * ξ) * ℓ) *
        (∑ k ∈ Finset.range j₀, clockStep gr k * transEnergy (e.nodeS ω k)) +
      4 * (Cg * ℓ) * (Cg / (2 * t) + Cg) * ∑ k ∈ Finset.range j₀,
        clockStep gr k * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k)) (e.gridLaw hν gr) :=
    i12.add i3
  set S' : e.GridΩ ng → ℝ := fun ω => 4 * ℓ * wEnergy (e.nodeS ω 0) u +
    (4 * (Cg * ℓ) * (Cm * ξ + t * Cm / 2 + pm * Cm) + 5 * (Cb * ξ) * ℓ) *
      (∑ k ∈ Finset.range j₀, clockStep gr k * transEnergy (e.nodeS ω k)) +
    4 * (Cg * ℓ) * (Cg / (2 * t) + Cg) * (∑ k ∈ Finset.range j₀,
      clockStep gr k * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k)) +
    (e.N : ℝ) ^ 2 * (clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ)) *
      (1 - (entropyLink_Good e (n := ng) T).indicator
        (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) with hS'
  have hS'i : Integrable S' (e.gridLaw hν gr) := i123.add i4
  have hFb := fun (w : e.Sample) (hw : ∀ x, 0 ≤ w.2 x) y A y' s =>
    el_F_bound e Al L₀ ψ b G hτ0 hτ1 hAl0 hψ hL₀ hG hw y A y' s
  have hRi : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng =>
      |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2|) (entropyLink_Joint e hν gr) :=
    el_intP e hν gr hmass (continuous_abs.measurable.comp
      (el_Rm e hν gr Al L₀ ψ b G hG.meas j₀)) fun p hp => by
      rw [abs_abs]; exact el_Rb e hν gr Al L₀ ψ b G hFb j₀ p.1 p.2 hp
  have iW : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (8 * K + 8 * (β * ν) * ℓ) *
      ∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 p.1).indicator (fun ω => wEnergy (e.nodeS ω k)
        (symWeight ψ b G (clockTime gr k) p.1)) p.2) (entropyLink_Joint e hν gr) :=
    (integrable_finsetSum _ fun k _ => (hiW k).const_mul _).const_mul _
  have iWR : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (8 * K + 8 * (β * ν) * ℓ) *
      (∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 p.1).indicator (fun ω => wEnergy (e.nodeS ω k)
        (symWeight ψ b G (clockTime gr k) p.1)) p.2) +
      4 * |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2|) (entropyLink_Joint e hν gr) :=
    iW.add (hRi.const_mul _)
  have iS : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => ((e.N : ℝ) ^ 2)⁻¹ * S' p.2)
      (entropyLink_Joint e hν gr) := (hS'i.comp_snd _).const_mul _
  -- the bound at each sample
  have hmain : ∫ p, ∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 p.1).indicator
      (fun ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) p.1)) p.2
        ∂entropyLink_Joint e hν gr ≤
      ∫ p, ((8 * K + 8 * (β * ν) * ℓ) * (∑ k ∈ Finset.range j₀, clockStep gr k *
        (𝒜 p.1).indicator (fun ω => wEnergy (e.nodeS ω k)
          (symWeight ψ b G (clockTime gr k) p.1)) p.2) +
        4 * |entropyLink_R e gr Al L₀ ψ b G j₀ p.1 p.2| + ((e.N : ℝ) ^ 2)⁻¹ * S' p.2)
        ∂entropyLink_Joint e hν gr := by
    refine el_mono_y e hν gr hmass (integrable_finsetSum _ fun k _ => (hiL k).const_mul _)
      (iWR.add iS) fun ω hω _ _ => ?_
    dsimp only
    have hYm : MeasurableSet {y' : ℝ × ℝ | ω ∈ 𝒜 y'} := measurable_prodMk_right h𝒜
    have hst := el_stage1 e gr Al L₀ ψ b G hν hτ0 hτ1 hAl hL₀ hG hψ hK hCg hCbξ ht hpm hβν hstep
      hstep2 ω hω {y' | ω ∈ 𝒜 y'} hYm (hgen ω hω) (hMJ ω hω) (hE ω hω) (hdv ω hω) hdiff
    rw [← hℓ] at hst
    have hg1 : 0 ≤ (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ)
        ω.2 ∧ (entropyLink_Good e (n := ng) T).indicator (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2
          ≤ 1 :=
      ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) _,
        Set.indicator_le_self' (fun _ _ => zero_le_one) _⟩
    have hterm : ∀ k ∈ Finset.range j₀, clockStep gr k *
        ((entropyLink_Good e (n := ng) T).indicator 1 ω.2 *
          (Cm * ξ * transEnergy (e.nodeS ω k) + (t * (Cm * transEnergy (e.nodeS ω k)) +
            Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) / t) / 2 +
          Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) +
          pm * (Cm * transEnergy (e.nodeS ω k)))) ≤
        (Cm * ξ + t * Cm / 2 + pm * Cm) * (clockStep gr k * transEnergy (e.nodeS ω k)) +
        (Cg / (2 * t) + Cg) * (clockStep gr k * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k)) := by
      intro k _
      have hd := el_transEnergy_nonneg (e.nodeS ω k)
      have hJ := (hJb ω.1 hω (clockRung ω.2 k) (clockY ω.2 k)).1
      have hEk : 0 ≤ Cm * ξ * transEnergy (e.nodeS ω k) + (t * (Cm * transEnergy (e.nodeS ω k)) +
            Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) / t) / 2 +
          Cg * e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) +
          pm * (Cm * transEnergy (e.nodeS ω k)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hEk hg1.2) (el_step_nonneg gr k)
      refine h1.trans (le_of_eq ?_)
      field_simp
      ring
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have h4 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * (Cg * ℓ))
    have hdi' : ∀ k, Integrable (fun y => {y' | ω ∈ 𝒜 y'}.indicator 1 y *
        wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))
        (volume.restrict (torusBox e.N)) := fun k => by
      rw [el_ind]
      exact (el_yi (fun i k' => (el_wint e L₀ ψ b G hψ hL₀ hG (clockTime gr k) i k').1) Al
        (e.nodeS ω k)).1.indicator hYm
    have hRy := (el_R_int e gr Al L₀ ψ b G hν hτ0 hτ1 hAl0 hψ hL₀ hG j₀ ω hω).abs
    have hY : ∀ c : ℝ, Integrable (fun y => (8 * K + 8 * (β * ν) * ℓ) *
        (∑ k ∈ Finset.range j₀, clockStep gr k * ({y' | ω ∈ 𝒜 y'}.indicator 1 y *
          wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))) +
        4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| + c) (volume.restrict (torusBox e.N)) :=
      fun c => (((integrable_finsetSum _ fun k _ => (hdi' k).const_mul _).const_mul _).add
        (hRy.const_mul 4)).add (integrable_const c)
    calc ∫ y in torusBox e.N, ∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 y).indicator
          (fun ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ω =
        ∫ y in torusBox e.N, ∑ k ∈ Finset.range j₀, clockStep gr k *
          ({y' | ω ∈ 𝒜 y'}.indicator 1 y *
            lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) :=
          integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ =>
            congrArg (clockStep gr k * ·) (el_ind2 𝒜
              (fun y ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) y ω))
      _ ≤ _ := hst
      _ ≤ ∫ y in torusBox e.N, ((8 * K + 8 * (β * ν) * ℓ) *
          (∑ k ∈ Finset.range j₀, clockStep gr k * ({y' | ω ∈ 𝒜 y'}.indicator 1 y *
            wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y))) +
          4 * |entropyLink_R e gr Al L₀ ψ b G j₀ y ω| + ((e.N : ℝ) ^ 2)⁻¹ * S' ω) := by
          refine integral_mono (hY _) (hY _) fun y => add_le_add le_rfl
            (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV0.le))
          simp only [hS']
          have hX : ∑ i, ∑ k, scatW (e.nodeS ω 0) i k * profU ψ (b (clockTime gr 0))
              ‖siteVec e.N i - siteVec e.N k‖ = wEnergy (e.nodeS ω 0) u := rfl
          rw [hX]
          linear_combination h4
      _ = _ := integral_congr_ae (ae_of_all _ fun y => by
          have : ∑ k ∈ Finset.range j₀, clockStep gr k * ({y' | ω ∈ 𝒜 y'}.indicator 1 y *
              wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) =
              ∑ k ∈ Finset.range j₀, clockStep gr k * (𝒜 y).indicator
                (fun ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ω :=
            Finset.sum_congr rfl fun k _ => congrArg (clockStep gr k * ·) (el_ind2 𝒜
              (fun y ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) y ω).symm
          dsimp only; rw [this])
  -- the joint integral of the right side
  have hX0 : ∫ ω, wEnergy (e.nodeS ω 0) u ∂e.gridLaw hν gr = (e.N : ℝ) ^ 2 * e.initB ψ b := by
    have h1 : (fun ω : e.GridΩ ng => wEnergy (e.nodeS ω 0) u) = fun ω => (fun w : e.Sample =>
        ∑ i, ∑ k, scatW (e.initial w) i k * profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖) ω.1 := by
      funext ω
      rw [e.nodeS_zero hncp ω, hu, el_time_zero]
      rfl
    rw [h1, el_int_fst e hν gr hmass (fun w : e.Sample => ∑ i, ∑ k, scatW (e.initial w) i k *
      profU ψ (b 0) ‖siteVec e.N i - siteVec e.N k‖), Experiment.initB,
      mul_inv_cancel_left₀ hV0.ne']
  have hS'v : ∫ ω, S' ω ∂e.gridLaw hν gr = 4 * ℓ * ((e.N : ℝ) ^ 2 * e.initB ψ b) +
      (4 * (Cg * ℓ) * (Cm * ξ + t * Cm / 2 + pm * Cm) + 5 * (Cb * ξ) * ℓ) *
        ∑ k ∈ Finset.range j₀, clockStep gr k * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr +
      4 * (Cg * ℓ) * (Cg / (2 * t) + Cg) * ∑ k ∈ Finset.range j₀, clockStep gr k *
        ∫ ω, e.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr +
      (e.N : ℝ) ^ 2 * (clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ)) *
        ∫ ω, (1 - (entropyLink_Good e (n := ng) T).indicator
          (1 : ClockSpace (Fin 1) ng e.m → ℝ) ω.2) ∂e.gridLaw hν gr := by
    simp only [hS']
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (hdi k).const_mul _,
      integral_finsetSum _ fun k _ => (hJi k).const_mul _, hX0]
    simp only [integral_const_mul]
  rw [integral_add iWR iS, integral_add iW (hRi.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, el_int_snd e hν gr hmass S',
    inv_mul_cancel_left₀ hV0.ne', hS'v] at hmain
  refine (mul_le_mul_of_nonneg_left hmain (inv_nonneg.2 hV0.le)).trans (le_of_eq ?_)
  have hsum : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ * f k) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range j₀, clockStep gr k * f k := fun f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hsum]
  have ht' : t ≠ 0 := ht.ne'
  field_simp
  ring

end Int1

section Final

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- `m = V n_cp`. -/
private theorem el_m_eq : (e.m : ℝ) = (e.N : ℝ) ^ 2 * e.ncp := by
  change ((Fintype.card (Site e.N × Fin e.ncp) : ℕ) : ℝ) = _
  rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [el_card]

/-- For a state function `0 ≤ H ≤ VB`: `0 ≤ Σ_k h_k V⁻¹𝖤H_k ≤ B s_j`, `0 ≤ ∫₀^{s_j} V⁻¹𝖤H`,
and the two differ by at most `2 n_cp V B s_j h₀`. -/
private theorem el_bridge (hmass : e.law Set.univ ≤ 1)
    {H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hH : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) {B h₀ : ℝ}
    (h0 : ∀ w A y, 0 ≤ H w A y)
    (hB : ∀ w : e.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y, H w A y ≤ (e.N : ℝ) ^ 2 * B) {j : ℕ}
    (hj : j ≤ ng) (hh : ∀ k < j, clockStep gr k ≤ h₀) :
    0 ≤ ∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr) ∧
    ∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr) ≤ B * clockTime gr j ∧
    0 ≤ ∫ s in (0 : ℝ)..clockTime gr j, ((e.N : ℝ) ^ 2)⁻¹ * e.mean H s ∧
    |(∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr)) -
      ∫ s in (0 : ℝ)..clockTime gr j, ((e.N : ℝ) ^ 2)⁻¹ * e.mean H s| ≤
      2 * e.ncp * (e.N : ℝ) ^ 2 * B * clockTime gr j * h₀ := by
  have := el_grid_fin e hν gr hmass
  have hV : 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  have hN : (0 : ℝ) < (e.N : ℝ) ^ 2 :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) 2
  have hB0 : 0 ≤ (e.N : ℝ) ^ 2 * B := (h0 (0, 0) ∅ 0).trans (hB (0, 0) (fun _ => le_rfl) ∅ 0)
  have hGb : ∀ᵐ w ∂e.law, ∀ A y, |H w A y| ≤ (e.N : ℝ) ^ 2 * B := by
    filter_upwards [el_ae_law e] with w hw A y; rw [abs_of_nonneg (h0 w A y)]; exact hB w hw A y
  have hI : ∀ k, 0 ≤ ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr ∧
      ∫ ω, H ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂e.gridLaw hν gr ≤ (e.N : ℝ) ^ 2 * B :=
    fun k => by
    refine ⟨integral_nonneg fun ω => h0 _ _ _, ?_⟩
    refine (integral_mono_ae (el_gint e hν gr hmass hH (fun w hw A y => by
      rw [abs_of_nonneg (h0 w A y)]; exact hB w hw A y) k)
      (integrable_const ((e.N : ℝ) ^ 2 * B)) ?_).trans ?_
    · filter_upwards [el_ae_grid e hν gr] with ω hω using hB _ hω _ _
    · rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left hB0 (el_grid_real e hν gr hmass)
  have hS := fun k => mul_nonneg (el_step_nonneg gr k) (mul_nonneg hV (hI k).1)
  refine ⟨Finset.sum_nonneg fun k _ => hS k, ?_, ?_, ?_⟩
  · rw [← el_step_sum gr j, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_; rw [mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (el_step_nonneg gr k)
    rw [inv_mul_le_iff₀ hN]; exact (hI k).2
  · refine intervalIntegral.integral_nonneg (el_time_nonneg gr j) fun s hs => mul_nonneg hV
      (integral_nonneg fun w => Finset.sum_nonneg fun A _ => mul_nonneg ?_
        (integral_nonneg fun y => h0 _ _ _))
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Real.exp_pos _).le _)
  · have := hν
    have hr := e.riemann_mean hmass gr hH hGb hB0 j hj hh
    have hn := fun k => e.node_mean hmass hν gr hH hGb k
    simp only [hn, intervalIntegral.integral_const_mul]
    rw [show (∑ k ∈ Finset.range j, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
        e.mean H (clockTime gr k))) - ((e.N : ℝ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..clockTime gr j,
        e.mean H s = ((e.N : ℝ) ^ 2)⁻¹ * ((∑ k ∈ Finset.range j, clockStep gr k *
        e.mean H (clockTime gr k)) - ∫ s in (0 : ℝ)..clockTime gr j, e.mean H s) by
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring,
      abs_mul, abs_of_nonneg hV]
    refine (mul_le_mul_of_nonneg_left hr hV).trans_eq ?_; rw [el_m_eq]; field_simp

/-- `(fun y ↦ 1_{𝒜(y)}(H y)(ω)) = 1_{{y : ω ∈ 𝒜(y)}}(fun y ↦ H y ω)`. -/
private theorem el_ind3 {α γ : Type*} (𝒜 : α → Set γ) (H : α → γ → ℝ) (ω : γ) :
    (fun y => (𝒜 y).indicator (H y) ω) = {y | ω ∈ 𝒜 y}.indicator fun y => H y ω := by
  funext y
  by_cases h : ω ∈ 𝒜 y
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ {y | ω ∈ 𝒜 y} from h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ {y | ω ∈ 𝒜 y} from h)]

/-- `0 ≤ g_i u_s(r_{ik}) ≤ 2 w_sym,ik`. -/
private theorem el_one_le {N : ℕ} [NeZero N] {β CG L₀ : ℝ} {ψ : ℝ → ℝ} (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hψ : IsLogLip β ψ) (hG : IsSpreadKernel N CG L₀ G) (s : ℝ)
    (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ oneWeight ψ b G s y i k ∧ oneWeight ψ b G s y i k ≤ 2 * symWeight ψ b G s y i k := by
  have hu := (el_profU_bounds hψ (b s) ‖siteVec N i - siteVec N k‖).1
  have := hG.nonneg y i
  have := hG.nonneg y k
  unfold oneWeight symWeight
  constructor <;> nlinarith

/-- `𝒫_max(v) ≥ 0` for `v ≥ 0`. -/
private theorem el_lossPmax_nonneg {N : ℕ} [NeZero N] (A : ℝ) (S : Matrix (Site N) (Site N) ℂ)
    {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k) : 0 ≤ lossPmax A S v :=
  Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (el_c_nonneg S j i k) (add_nonneg (mul_nonneg (hv i k) Real.posLog_nonneg)
      (mul_nonneg (hv i j) Real.posLog_nonneg))

/-- The max-clipped loss of the one-sided weight against the symmetric weight at one state:
`𝒫_max(w) ≤ 2𝒫(w_sym) + 2 log 4 ((C+1) d(w_sym) + C E_v + T_{w_sym − v})`, given the bound
`T_v ≤ C(d(v) + E_v)` of (43.13). -/
private theorem el_max_point {N : ℕ} [NeZero N] {Al L₀ β CG Cm s : ℝ} {ψ b : ℝ → ℝ}
    {G : ℝ × ℝ → Site N → ℝ} (hAl : 1 ≤ Al) (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel N CG L₀ G)
    (hψ : IsLogLip β ψ) (hCm : 0 ≤ Cm) (S : Matrix (Site N) (Site N) ℂ) (y : ℝ × ℝ)
    (hTD : twoDraw S (cutWeight ψ b G L₀ s y) ≤
      Cm * (wEnergy S (cutWeight ψ b G L₀ s y) + cutErr S ψ b G L₀ s y)) :
    lossPmax Al S (oneWeight ψ b G s y) ≤ 2 * lossP Al S (symWeight ψ b G s y) +
      2 * Real.log 4 * ((Cm + 1) * wEnergy S (symWeight ψ b G s y) + Cm * cutErr S ψ b G L₀ s y +
        twoDraw S fun i k => symWeight ψ b G s y i k - cutWeight ψ b G L₀ s y i k) := by
  have h1w := fun i k => (el_one_le b hψ hG s y i k).2
  have h1 := lossPmax_le (by linarith : (0 : ℝ) < Al) S fun i k => (el_one_le b hψ hG s y i k).1
  have h2 := lossP_oneWeight_le Al S (fun v => hψ.pos v |>.le) b hG.nonneg s y
  have h3 := el_twoDraw_mono S h1w
  have h4 := el_twoDraw_add S (cutWeight ψ b G L₀ s y)
    fun i k => symWeight ψ b G s y i k - cutWeight ψ b G L₀ s y i k
  simp only [add_sub_cancel] at h4
  have h6 := el_wEnergy_mono S (v := symWeight ψ b G s y) (v' := cutWeight ψ b G L₀ s y) (κ := 1)
    fun i k => by rw [one_mul]; exact (el_cut_bounds hψ hL₀ hG s y i k).2
  have h7 : ∑ j, ∑ i, scatW S j i * oneWeight ψ b G s y i j ≤
      2 * wEnergy S (symWeight ψ b G s y) := by
    rw [wEnergy, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [el_sym_symm (b := b) (G := G) s y i j]
    nlinarith [h1w i j, el_W_nonneg S j i]
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h8 := mul_le_mul_of_nonneg_left (show twoDraw S (oneWeight ψ b G s y) +
    ∑ j, ∑ i, scatW S j i * oneWeight ψ b G s y i j ≤ 2 * ((Cm + 1) * wEnergy S
      (symWeight ψ b G s y) + Cm * cutErr S ψ b G L₀ s y + twoDraw S fun i k =>
        symWeight ψ b G s y i k - cutWeight ψ b G L₀ s y i k) by nlinarith) hl
  linarith

/-- The second and third conjuncts of (43.12) on the grid: `⟨⟨𝒫(w)⟩⟩ ≤ 2⟨⟨𝒫(w_sym)⟩⟩` and
`⟨⟨𝒫_max(w)⟩⟩ ≤ 2⟨⟨𝒫(w_sym)⟩⟩ + 2 log 4 ((C+1)⟨⟨d(w_sym)⟩⟩ + (C²ξ + 4C_bξ) d̄)`. -/
private theorem el_conj (hmass : e.law Set.univ ≤ 1) {Al L₀ β CG Cm Cb ξ : ℝ} {ψ b : ℝ → ℝ}
    {G : ℝ × ℝ → Site e.N → ℝ} {j₀ : ℕ} (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) (hAl : 1 ≤ Al)
    (hL₀ : 1 ≤ L₀) (hG : IsSpreadKernel e.N CG L₀ G) (hψ : IsLogLip β ψ) (hCm : 0 ≤ Cm)
    (hCbξ : 0 ≤ Cb * ξ) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    (hTD : ∀ k < j₀, ∀ S ∈ unitaryGroup (Site e.N) ℂ, ∀ y, twoDraw S
    (cutWeight ψ b G L₀ (clockTime gr k) y) ≤ Cm *
    (wEnergy S (cutWeight ψ b G L₀ (clockTime gr k) y) + cutErr S ψ b G L₀ (clockTime gr k) y))
    (hE : ∀ k < j₀, ∀ S ∈ unitaryGroup (Site e.N) ℂ, ∫ y in torusBox e.N, cutErr S ψ b G L₀
    (clockTime gr k) y ≤ Cm * ξ * transEnergy S)
    (hdiff : ∀ k < j₀, ∀ i k', ∫ y in torusBox e.N,
    (symWeight ψ b G (clockTime gr k) y i k' - cutWeight ψ b G L₀ (clockTime gr k) y i k') ≤ Cb * ξ
    * ‖siteVec e.N i - siteVec e.N k'‖ ^ 2) : e.cInt hν gr 𝒜
    (fun k y ω => lossP Al (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ ≤ 2 * e.cInt hν gr
    𝒜 (fun k y ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ ∧ e.cInt hν gr 𝒜
    (fun k y ω => lossPmax Al (e.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ ≤ 2 * e.cInt hν
    gr 𝒜 (fun k y ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ + 2 *
    Real.log 4 * ((Cm + 1) * e.cInt hν gr 𝒜
    (fun k y ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ +
    (Cm * Cm * ξ + 4 * (Cb * ξ)) * ∑ k ∈ Finset.range j₀, clockStep gr k *
    (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) := by
  have := el_μ_fin e hν gr hmass
  have := el_grid_fin e hν gr hmass
  have := el_grid_sfin e hν gr hmass
  have := el_box_finite e.N
  have hN' : (e.N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  have hV0 : (0 : ℝ) < (e.N : ℝ) ^ 2 := by positivity
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsb := fun s y i k => el_sym_bounds (b := b) hψ hL₀ hG s y i k
  have h1w := fun s y i k => el_one_le b hψ hG s y i k
  have hob : ∀ s y i k, oneWeight ψ b G s y i k ≤ 2 * (CG * (e.N : ℝ) ^ 2) := fun s y i k =>
    (h1w s y i k).2.trans (by linarith [(hsb s y i k).2])
  have hmw := fun s i k => el_mWeights e hG.meas L₀ s i k (ψ := ψ) (b := b)
  have hU := fun (w : e.Sample) (hw : ∀ x, 0 ≤ w.2 x) A y' => (e.state_unitary hτ0 hτ1 hw A y').1
  have hiF : ∀ (F : Matrix (Site e.N) (Site e.N) ℂ → (Site e.N → Site e.N → ℝ) → ℝ)
      (Wt : ℝ → ℝ × ℝ → Site e.N → Site e.N → ℝ) (B : ℝ),
      (∀ s A, Measurable fun q : ((ℝ × ℝ) × e.Sample) × (Fin e.m → ℝ) =>
        F (e.state q.1.2 A q.2) (Wt s q.1.1)) →
      (∀ s y (w : e.Sample), (∀ x, 0 ≤ w.2 x) → ∀ A y', |F (e.state w A y') (Wt s y)| ≤ B) →
      ∀ k, Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => (𝒜 p.1).indicator
        (fun ω => F (e.nodeS ω k) (Wt (clockTime gr k) p.1)) p.2) (entropyLink_Joint e hν gr) :=
    fun F Wt B hm hb k => el_ind_int e hν gr hmass h𝒜
      (H := fun y ω => F (e.nodeS ω k) (Wt (clockTime gr k) y))
      (el_grid_meas e (β := ℝ × ℝ) (H := fun y w A y' => F (e.state w A y')
        (Wt (clockTime gr k) y)) (fun A => hm _ A) k) fun p hp => hb _ _ _ hp _ _
  have iLo := hiF (fun S v => lossP Al S v) (oneWeight ψ b G)
    (8 * (e.N : ℝ) ^ 4 * (2 * (CG * (e.N : ℝ) ^ 2)) * Real.log (2 + Al))
    (fun s A => el_mLossP Al (el_stm e A) fun i k => (hmw s i k).2.2.comp measurable_fst.fst)
    fun s y w hw A y' => by
      rw [abs_of_nonneg (el_lossP_nonneg _ _ fun i k => (h1w s y i k).1)]
      exact el_lossP_le hAl (hU w hw A y') (fun i k => (h1w s y i k).1) (hob s y)
  have iLs := hiF (fun S v => lossP Al S v) (symWeight ψ b G)
    (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * Real.log (2 + Al))
    (fun s A => el_mLossP Al (el_stm e A) fun i k => (hmw s i k).1.comp measurable_fst.fst)
    fun s y w hw A y' => by
      rw [abs_of_nonneg (el_lossP_nonneg _ _ fun i k => (hsb s y i k).1)]
      exact el_lossP_le hAl (hU w hw A y') (fun i k => (hsb s y i k).1) fun i k => (hsb s y i k).2
  have iW := hiF (fun S v => wEnergy S v) (symWeight ψ b G)
    (4 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2))
    (fun s A => el_mWEnergy (el_stm e A) fun i k => (hmw s i k).1.comp measurable_fst.fst)
    fun s y w hw A y' => by
      rw [abs_of_nonneg (el_wEnergy_nonneg _ fun i k => (hsb s y i k).1)]
      exact el_wEnergy_le (hU w hw A y') (fun i k => (hsb s y i k).1) fun i k => (hsb s y i k).2
  have iLx := hiF (fun S v => lossPmax Al S v) (oneWeight ψ b G)
    (8 * (e.N : ℝ) ^ 4 * (2 * (CG * (e.N : ℝ) ^ 2)) * Real.log (2 + Al) + Real.log 4 *
      (4 * (e.N : ℝ) ^ 4 * (2 * (CG * (e.N : ℝ) ^ 2)) +
        4 * (e.N : ℝ) ^ 4 * (2 * (CG * (e.N : ℝ) ^ 2))))
    (fun s A => el_mLossPmax Al (el_stm e A) fun i k => (hmw s i k).2.2.comp measurable_fst.fst)
    fun s y w hw A y' => by
      have h0 := fun i k => (h1w s y i k).1; rw [abs_of_nonneg (el_lossPmax_nonneg _ _ h0)]
      have := mul_le_mul_of_nonneg_left (add_le_add (el_twoDraw_le (hU w hw A y') h0 (hob s y))
        (el_sumW_le (hU w hw A y') h0 (hob s y))) hl
      linarith [lossPmax_le (by linarith : (0 : ℝ) < Al) (e.state w A y') h0,
        el_lossP_le hAl (hU w hw A y') h0 (hob s y)]
  have hk : ∀ k < j₀, e.cAvg hν gr 𝒜 (fun y ω => lossP Al (e.nodeS ω k)
      (oneWeight ψ b G (clockTime gr k) y)) ≤ 2 * e.cAvg hν gr 𝒜 (fun y ω => lossP Al
        (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ∧
      e.cAvg hν gr 𝒜 (fun y ω => lossPmax Al (e.nodeS ω k)
        (oneWeight ψ b G (clockTime gr k) y)) ≤ 2 * e.cAvg hν gr 𝒜 (fun y ω => lossP Al
          (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) +
        2 * Real.log 4 * ((Cm + 1) * e.cAvg hν gr 𝒜 (fun y ω => wEnergy (e.nodeS ω k)
          (symWeight ψ b G (clockTime gr k) y)) + (Cm * Cm * ξ + 4 * (Cb * ξ)) *
            (((e.N : ℝ) ^ 2)⁻¹ * ∫ ω, transEnergy (e.nodeS ω k) ∂e.gridLaw hν gr)) := by
    intro k hk
    rw [el_cAvg_eq e hν gr hmass 𝒜 _ (iLo k), el_cAvg_eq e hν gr hmass 𝒜 _ (iLs k),
      el_cAvg_eq e hν gr hmass 𝒜 _ (iLx k), el_cAvg_eq e hν gr hmass 𝒜 _ (iW k)]
    constructor
    · rw [mul_left_comm (2 : ℝ), ← integral_const_mul (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left (integral_mono (iLo k) ((iLs k).const_mul 2)
        fun p => ?_) (inv_nonneg.2 hV0.le)
      by_cases h : p.2 ∈ 𝒜 p.1
      · simp only [Set.indicator_of_mem h]
        exact lossP_oneWeight_le Al _ (fun v => (hψ.pos v).le) b hG.nonneg _ _
      · simp only [Set.indicator_of_notMem h]; norm_num
    have iT := (el_dint e hν gr hmass hτ0 hτ1 k).comp_snd (volume.restrict (torusBox e.N))
    have iA : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => 2 * (𝒜 p.1).indicator (fun ω => lossP Al
        (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) p.1)) p.2 + 2 * Real.log 4 * (Cm + 1) *
        (𝒜 p.1).indicator (fun ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) p.1))
          p.2) (entropyLink_Joint e hν gr) := ((iLs k).const_mul 2).add ((iW k).const_mul _)
    have iT' : Integrable (fun p : (ℝ × ℝ) × e.GridΩ ng => ((e.N : ℝ) ^ 2)⁻¹ *
        (2 * Real.log 4 * (Cm * Cm * ξ + 4 * (Cb * ξ))) * transEnergy (e.nodeS p.2 k))
        (entropyLink_Joint e hν gr) := iT.const_mul _
    have hm := el_mono_y e hν gr hmass (iLx k) (iA.add iT') fun ω hω _ _ => ?_
    · simp only [Pi.add_apply] at hm
      rw [integral_add iA iT', integral_add ((iLs k).const_mul 2) ((iW k).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        el_int_snd e hν gr hmass fun ω => transEnergy (e.nodeS ω k)] at hm
      refine (mul_le_mul_of_nonneg_left hm (inv_nonneg.2 hV0.le)).trans (le_of_eq ?_); field_simp
      ring
    simp only [Pi.add_apply]
    have hYm : MeasurableSet {y' : ℝ × ℝ | ω ∈ 𝒜 y'} := measurable_prodMk_right h𝒜
    have hS := hU _ hω (clockRung ω.2 k) (clockY ω.2 k)
    have hw' := fun i k' => el_wint e L₀ ψ b G hψ hL₀ hG (clockTime gr k) i k'
    have iE : Integrable (fun y => cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr k) y)
        (volume.restrict (torusBox e.N)) := by
      unfold cutErr
      exact Integrable.add (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun k' _ => (((hw' i k').2.1.sub
          ((hw' j j).2.2.mul_const _)).abs).const_mul _) ((integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun i _ => (((hw' i j).2.1.sub
          ((hw' j j).2.2.mul_const _)).abs).const_mul _).const_mul _)
    have hd' : ∀ i k', Integrable (fun y => symWeight ψ b G (clockTime gr k) y i k' -
        cutWeight ψ b G L₀ (clockTime gr k) y i k') (volume.restrict (torusBox e.N)) :=
      fun i k' => (hw' i k').1.sub (hw' i k').2.1
    have iD : Integrable (fun y => twoDraw (e.nodeS ω k) fun i k' =>
        symWeight ψ b G (clockTime gr k) y i k' - cutWeight ψ b G L₀ (clockTime gr k) y i k')
        (volume.restrict (torusBox e.N)) := (el_yi hd' 0 (e.nodeS ω k)).2.1
    have iL1 : Integrable (fun y => (𝒜 y).indicator (fun ω => lossP Al (e.nodeS ω k)
        (symWeight ψ b G (clockTime gr k) y)) ω) (volume.restrict (torusBox e.N)) := by
      rw [el_ind3 𝒜 (fun y ω => lossP Al (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ω]
      exact (el_yi (fun i k' => (hw' i k').1) Al (e.nodeS ω k)).2.2.2.1.indicator hYm
    have iW1 : Integrable (fun y => (𝒜 y).indicator (fun ω => wEnergy (e.nodeS ω k)
        (symWeight ψ b G (clockTime gr k) y)) ω) (volume.restrict (torusBox e.N)) := by
      rw [el_ind3 𝒜 (fun y ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ω]
      exact (el_yi (fun i k' => (hw' i k').1) Al (e.nodeS ω k)).1.indicator hYm
    have i2 : Integrable (fun y => 2 * (𝒜 y).indicator (fun ω => lossP Al (e.nodeS ω k)
        (symWeight ψ b G (clockTime gr k) y)) ω + 2 * Real.log 4 * (Cm + 1) * (𝒜 y).indicator
          (fun ω => wEnergy (e.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) ω)
        (volume.restrict (torusBox e.N)) := (iL1.const_mul 2).add (iW1.const_mul _)
    have i3 : Integrable (fun y => Cm * cutErr (e.nodeS ω k) ψ b G L₀ (clockTime gr k) y +
        twoDraw (e.nodeS ω k) fun i k' => symWeight ψ b G (clockTime gr k) y i k' -
          cutWeight ψ b G L₀ (clockTime gr k) y i k') (volume.restrict (torusBox e.N)) :=
      (iE.const_mul Cm).add iD
    have hD := (el_diff_int hd' (e.nodeS ω k) hCbξ (hdiff k hk)).1
    have hE' := mul_le_mul_of_nonneg_left (hE k hk (e.nodeS ω k) hS) hCm
    refine (integral_mono (by assumption) (i2.add (i3.const_mul (2 * Real.log 4)))
      fun y => ?_).trans ?_
    · have hmp := el_max_point hAl hL₀ hG hψ hCm (e.nodeS ω k) y (hTD k hk _ hS y)
      have hE0 := el_cutErr_nonneg e L₀ ψ b G (e.nodeS ω k) (clockTime gr k) y
      have hD0 := el_twoDraw_nonneg (e.nodeS ω k) fun i k' =>
        sub_nonneg.2 (el_cut_bounds (b := b) hψ hL₀ hG (clockTime gr k) y i k').2
      have := mul_nonneg (mul_nonneg zero_le_two hl) (add_nonneg (mul_nonneg hCm hE0) hD0)
      by_cases h : ω ∈ 𝒜 y
      · simp only [Pi.add_apply, Set.indicator_of_mem h]; linarith
      · simp only [Pi.add_apply, Set.indicator_of_notMem h]; linarith
    simp only [Pi.add_apply]
    rw [integral_add i2 (i3.const_mul _), integral_add i2 (integrable_const _), integral_const_mul,
      integral_add (iE.const_mul Cm) iD, integral_const_mul, integral_const,
      measureReal_restrict_apply_univ, el_box_vol, smul_eq_mul, mul_assoc _ _ (transEnergy _),
      mul_inv_cancel_left₀ hV0.ne']
    have := mul_le_mul_of_nonneg_left (show Cm * (∫ y in torusBox e.N, cutErr (e.nodeS ω k) ψ b G
      L₀ (clockTime gr k) y) + ∫ y in torusBox e.N, (twoDraw (e.nodeS ω k) fun i k' =>
        symWeight ψ b G (clockTime gr k) y i k' - cutWeight ψ b G L₀ (clockTime gr k) y i k') ≤
      (Cm * Cm * ξ + 4 * (Cb * ξ)) * transEnergy (e.nodeS ω k) by linarith)
      (mul_nonneg zero_le_two hl)
    linarith
  refine ⟨?_, ?_⟩
  · simp only [Experiment.cInt, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk' => by
      have := mul_le_mul_of_nonneg_left (hk k (Finset.mem_range.1 hk')).1 (el_step_nonneg gr k)
      linarith
  · have hsum := Finset.sum_le_sum fun k (hk' : k ∈ Finset.range j₀) =>
      mul_le_mul_of_nonneg_left (hk k (Finset.mem_range.1 hk')).2 (el_step_nonneg gr k)
    refine hsum.trans (le_of_eq ?_)
    simp only [Experiment.cInt, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

end Final

/-- The step condition of (43.16) on the grid from `|b'| ≤ ν`, `β ≤ log 2/2` and `ν h₀ ≤ 1`:
`e^{β|b(s_{k+1}) − b(s_k)|} ≤ 1 + 2βνh_k ≤ 2`. -/
private theorem el_step_exp {n : ℕ} (gr : GridNodes n) {b : ℝ → ℝ} {β ν h₀ : ℝ} {j : ℕ}
    (hβ : 0 < β) (hβ2 : β ≤ Real.log 2 / 2) (hν0 : 0 ≤ ν) (hb : LipschitzWith ν.toNNReal b)
    (hh : ∀ k < j, clockStep gr k ≤ h₀) (hνh₀ : ν * h₀ ≤ 1) :
    ∀ k < j, Real.exp (β * |b (clockTime gr (k + 1)) - b (clockTime gr k)|) ≤
      1 + 2 * β * ν * clockStep gr k ∧ 1 + 2 * β * ν * clockStep gr k ≤ 2 := fun k hk => by
  have hl : |b (clockTime gr (k + 1)) - b (clockTime gr k)| ≤ ν * clockStep gr k := by
    have := hb.dist_le_mul (clockTime gr (k + 1)) (clockTime gr k)
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hν0,
      abs_of_nonneg (sub_nonneg.2 (el_time_mono gr k.le_succ))] at this
  have hs := el_step_nonneg gr k
  have hνh := (mul_le_mul_of_nonneg_left (hh k hk) hν0).trans hνh₀
  have h2 := Real.log_two_lt_d9; norm_num at h2
  have hy0 : 0 ≤ β * (ν * clockStep gr k) := mul_nonneg hβ.le (mul_nonneg hν0 hs)
  have hx : β * (ν * clockStep gr k) ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hνh hβ.le]
  have he1 := Real.abs_exp_sub_one_le (x := β * (ν * clockStep gr k))
    (by rw [abs_of_nonneg hy0]; linarith)
  rw [abs_of_nonneg hy0] at he1
  have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hl hβ.le)
  constructor <;> nlinarith [le_abs_self (Real.exp (β * (ν * clockStep gr k)) - 1)]

set_option maxHeartbeats 1000000 in
-- the combined bound unfolds the experiment `e.withNcp n_cp` in every sum and integral of (43.12)
/-- (43.12) on the clock grid of the experiment, for the symmetric and the one-sided
weight, and for the one-sided weight with the loss clipped by maxima. -/
theorem entropy_link {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CG : ℝ) (hCG : 0 < CG) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → e.law Set.univ ≤ 1 →
    ∀ T A ν : ℝ, 2 ≤ T → 1 ≤ A → 0 ≤ ν → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ ncp, n₀ ≤ ncp →
      let e' := e.withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (j₀ : ℕ), j₀ ≤ ng →
      ∀ (L₀ β : ℝ) (b ψ : ℝ → ℝ) (G : ℝ × ℝ → Site e'.N → ℝ),
        1 ≤ L₀ → L₀ ≤ e'.N → IsSpreadKernel e'.N CG L₀ G →
        LipschitzWith ν.toNNReal b → (∀ s ∈ Set.Icc 0 (clockTime gr j₀), b s ≤ Real.logb 2 L₀) →
        0 < β → β ≤ Real.log 2 / 2 → IsLogLip β ψ →
        ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
        MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let t₀ := clockTime gr j₀
        let ℓ := Real.log (2 + A)
        let ξ := profTail ψ b L₀ t₀
        let 𝒟 := ∫ s in (0 : ℝ)..t₀, e'.energy s
        let ℰ := ∫ s in (0 : ℝ)..t₀, ((e'.N : ℝ) ^ 2)⁻¹ * e'.mean e'.feedJ s
        let rhs := C * (1 + ℓ * β * (1 + ν)) * e'.cInt hν gr 𝒜 (fun k y ω =>
            wEnergy (e'.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ +
          C * ℓ * (e'.initB ψ b + ξ * 𝒟 + Real.sqrt (𝒟 * ℰ) + Real.sqrt (ξ * 𝒟)) + η
        e'.cInt hν gr 𝒜 (fun k y ω =>
            lossP A (e'.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ ≤ rhs ∧
        e'.cInt hν gr 𝒜 (fun k y ω =>
            lossP A (e'.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ ≤ rhs ∧
        e'.cInt hν gr 𝒜 (fun k y ω =>
            lossPmax A (e'.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ ≤ rhs := by
  obtain ⟨c₁, Cg, hc₁, hCg, hgen⟩ := entropy_gen hχ CG hCG
  obtain ⟨c₂, Cv, hc₂, hCv, hvar⟩ := entropy_var_avg hχ CG hCG
  obtain ⟨Cb, hCb, hcb⟩ := cut_bounds CG hCG
  obtain ⟨Cm, hCm, hcm⟩ := cut_moments CG hCG
  obtain ⟨c₃, Cμ, hc₃, hCμ, hang⟩ := angular_moments hχ
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hq := Real.sqrt_nonneg
  set K₁ := 8 * Cg + 12 + 4 * Cg * Cm + 5 * Cb + 4 * √(2 * Cv) + 4 * Cg * Cg * √Cμ +
    4 * Cg * √(Cm * Cg) with hK₁
  have hK₁0 : 8 * Cg + 8 ≤ K₁ ∧ 4 ≤ K₁ ∧ 4 * Cg * Cm + 5 * Cb ≤ K₁ ∧ 4 * √(2 * Cv) ≤ K₁ ∧
      4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg) ≤ K₁ := by
    have := hq (2 * Cv); have := hq Cμ; have := hq (Cm * Cg)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos hCg hCm,
      mul_nonneg (mul_nonneg hCg.le hCg.le) (hq Cμ), mul_nonneg hCg.le (hq (Cm * Cg))]
  refine ⟨2 * K₁ + 2 * Real.log 4 * (Cm + 1) + 4 * (Cm * Cm + 4 * Cb), by positivity,
    fun e he hM hmass T A ν hT hA hν0 hτ0 hτe η hη => ?_⟩
  have hτ1 : e.τ ≤ 1 := hτe.trans (Real.exp_le_one_iff.2 (by linarith))
  have hτ1' : e.τ < 1 := hτe.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  set ℓ := Real.log (2 + A) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hL4 : Real.log 4 ≤ 2 * ℓ := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + A by linarith)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; linarith
  set Λ := shiftCut e.M / markProb e.M with hΛ
  have hΛ0 : 0 < Λ := div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hN0 : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set Fb := 4 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ with hFb
  set W₁ := 2 + 4 * √(2 * Cv * ℓ ^ 2 + 2) + (4 * Cg * Cm + 5 * Cb) * ℓ +
    (4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg)) * ℓ with hW₁
  have hW₁0 : 0 ≤ W₁ := by positivity
  set ε := min 1 (η / (4 * (W₁ + 2 * Real.log 4 * (Cm * Cm + 4 * Cb) + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεW : (W₁ + 2 * Real.log 4 * (Cm * Cm + 4 * Cb)) * ε ≤ η / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hl4 (by positivity : (0 : ℝ) < Cm * Cm + 4 * Cb + 1)]
  obtain ⟨n₁, hn₁⟩ := el_exp_small (c := Real.exp (-T) / 8) (K := 8 * (e.N : ℝ) ^ 4 * Fb ^ 2 * T +
    8 * T * (e.N : ℝ) ^ 8 * CG * ℓ) (by positivity) (pow_pos hε0 2)
  set X := 1 + 64 * Real.exp T + 1 / (c₁ * Λ) + 1 / (c₂ * Λ) + 1 / (c₃ * Λ) +
    32 * Cg * ℓ * Cm * Real.exp T * (e.N : ℝ) ^ 4 * T / ε with hX
  obtain ⟨hX0, hX1, hX2, hX3⟩ : 0 < 1 / (c₁ * Λ) ∧ 0 < 1 / (c₂ * Λ) ∧ 0 < 1 / (c₃ * Λ) ∧
    0 ≤ 32 * Cg * ℓ * Cm * Real.exp T * (e.N : ℝ) ^ 4 * T / ε := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  refine ⟨max n₁ ⌈X⌉₊, fun ncp hn => ?_⟩
  have hXn : X ≤ ncp := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hT0 := Real.exp_pos T
  have hn0 : (1 : ℝ) ≤ ncp := by linarith
  have hrat : ∀ c : ℝ, 0 < c → 1 / (c * Λ) ≤ ncp → copyBeta e.τ ncp / Λ ≤ c := fun c hc h => by
    rw [copyBeta, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    nlinarith
  intro E
  have hncp : 0 < E.ncp := by exact_mod_cast (show (0 : ℝ) < ncp by linarith)
  have hν' : IsProbabilityMeasure E.shift := E.shift_isProb (by rw [show E.χ = χ from he]; exact hχ)
  have hang' : ∀ z : ℂ, ‖z‖ < 1 → ‖closeMean E.shift (copyBeta E.τ E.ncp) z‖ ≤ Cμ := fun z hz => by
    have h := (hang _ Λ (show 0 < copyBeta e.τ ncp from div_pos (by linarith) (by linarith)) hΛ0
      (hrat c₃ hc₃ (by linarith))
      z hz).2.1
    rw [← he] at h; exact h
  have hse : ∀ S i, 0 ≤ siteEnergy (N := E.N) S i := fun S i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (el_W_nonneg _ _ _) (by rw [← siteVec_dist_sq]; positivity)
  have hJ0 : ∀ w A y, 0 ≤ E.feedJ w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (el_omega_nonneg E hτ0.le hτ1 A i) (norm_nonneg _)) (hse _ i)
  have hJb : ∀ w : E.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y,
      0 ≤ E.feedJ w A y ∧ E.feedJ w A y ≤ Cμ * transEnergy (E.state w A y) := fun w hw A y => by
    refine ⟨hJ0 w A y, (E.feedJ_le hτ0.le hτ1 w A y).trans ?_⟩
    rw [show transEnergy (E.state w A y) = ∑ i, siteEnergy (E.state w A y) i from rfl,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (el_copyMean_le E hτ0.le hCμ.le hang' hw hτ1 A y i) (hse _ i)
  set D₀ := 8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) +
    12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T + 18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2
    with hD₀
  set B := 4 * (e.N : ℝ) ^ 4 * T * (1 + Cμ) + 1 with hB
  set h₀ := min (min 1 (1 / (1 + ν))) (ε ^ 2 / ((D₀ + 1) * (2 * B + 1))) with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀1 : h₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hh₀ν : ν * h₀ ≤ 1 := by
    have h : h₀ ≤ 1 / (1 + ν) := by rw [hh₀]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h; nlinarith
  have hDh : D₀ * h₀ * (2 * B + 1) ≤ ε ^ 2 := by
    have h : h₀ ≤ _ := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [mul_nonneg hh₀0.le (by positivity : 0 ≤ 2 * B + 1)]
  refine ⟨hν', h₀, hh₀0, fun ng gr hfit j₀ hj₀ L₀ β b ψ G hL₀ hL₀N hG hb hbL hβ hβ2 hψ 𝒜 h𝒜 => ?_⟩
  dsimp only
  simp only [Experiment.energy]
  have ht₀ := el_time_nonneg gr j₀
  have ht₀T : clockTime gr j₀ ≤ T := hfit.2 ▸ el_time_mono gr hj₀
  have hh : ∀ k < j₀, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (by omega)
  have hξ := el_xi_bounds hψ b (L₀ := L₀) ht₀
  have hI : ∀ k ≤ j₀, clockTime gr k ∈ Set.Icc 0 (clockTime gr j₀) := fun k hk =>
    ⟨el_time_nonneg gr k, el_time_mono gr hk⟩
  have hU := fun (w : E.Sample) (hw : ∀ x, 0 ≤ w.2 x) A y => (E.state_unitary hτ0.le hτ1 hw A y).1
  have hcb' := fun k hk => hcb E.N L₀ β _ b ψ G hL₀ hL₀N hG hβ hβ2 hψ hbL _ (hI k hk)
  have hcm' := fun k hk => hcm E.N L₀ β _ b ψ G hL₀ hL₀N hG hβ hβ2 hψ hbL _ (hI k hk)
  have hpm : 2 * Real.exp T / ncp ≤ 1 / 32 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hrw := fun (ω : E.GridΩ ng) (hc : ω.2 ∈ entropyLink_Good E T) k (hk : k < j₀) x =>
    el_good_rows E hT hτ0 hτe hncp hc (k := k) (by omega) x
  have hst := el_step_exp gr hβ hβ2 hν0 hb hh hh₀ν
  have hg := fun (ω : E.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (hc : ω.2 ∈ entropyLink_Good E T) k
      (hk : k < j₀) => hgen E he hM hτ0.le hτ1 (hrat c₁ hc₁ (by linarith)) ω.1 hω (clockRung ω.2 k)
    (clockY ω.2 k) _ hpm
    (fun x => (hrw ω hc k hk x).1) (fun x => (hrw ω hc k hk x).2) A L₀ β _ b ψ G hA hL₀ hL₀N hG hβ
    hβ2 hψ hbL _ (hI (k + 1) hk)
  have h1 := fun t (ht : 0 < t) => el_int1 E hν' gr A L₀ ψ b G hmass hncp hτ0.le hτ1 hA hL₀ hG
    hψ (K := Cg * (1 + ℓ * β)) (Ca := Cμ) (pm := 2 * Real.exp T / ncp)
    (mul_nonneg hCg.le (add_nonneg zero_le_one (mul_nonneg hℓ0 hβ.le))) hCg.le hCm.le hξ.1
    (mul_nonneg hCb.le hξ.1) ht (by positivity) (mul_nonneg hβ.le hν0) (fun k hk => (hst k hk).1)
    (fun k hk => (hst k hk).2) 𝒜 h𝒜 hJb
    (fun ω hω hc y k hk => (hg ω hω hc k hk).1 y) (fun ω hω hc k hk => (hg ω hω hc k hk).2)
    (fun ω hω k hk => (hcm' (k + 1) hk _ (hU ω.1 hω _ _)).1) (fun ω hω k hk => by
      have hY := fun i k' => (el_wint E L₀ ψ b G hψ hL₀ hG (clockTime gr (k + 1)) i k').2.1
      exact (integral_mono (el_yi hY 0 _).1 ((el_yi hY 0 _).2.1.add (el_yi hY 0 _).1) fun y =>
        le_add_of_nonneg_left (el_twoDraw_nonneg _ fun i k' => (el_cut_bounds (b := b) hψ hL₀ hG
          _ y i k').1)).trans (hcm' (k + 1) hk _ (hU ω.1 hω _ _)).2.2)
    fun k hk => (hcb' k hk.le).2.2.1
  have hMR := el_mart E hν' gr A L₀ ψ b G hmass hG.meas
    (Cv := Cv * ℓ ^ 2 * profTail ψ b L₀ (clockTime gr j₀)) (T := T)
    (mul_nonneg (mul_nonneg hCv.le (sq_nonneg ℓ)) hξ.1) hτ0.le hτ1
    (fun w hw y A' y' s => el_F_bound E A L₀ ψ b G hτ0.le hτ1 (by linarith) hψ hL₀ hG hw y A' y' s)
    fun ω hω hc k hk => by
      have h := hvar E he hM hτ0.le hτ1 (hrat c₂ hc₂ (by linarith)) ω.1 hω (clockRung ω.2 k)
        (clockY ω.2 k)
        (fun x => (hrw ω hc k hk x).1.trans hpm) A L₀ β _ b ψ G hA hL₀ hL₀N hG hβ hβ2 hψ hbL _
        (hI (k + 1) hk)
      rw [← hℓ] at h
      exact le_of_mul_le_mul_left (h.trans_eq (by simp only [Experiment.nodeS]; ring))
        (inv_pos.2 (pow_pos hN0 2))
  have hbad := el_bad E hν' gr hmass hfit.2
  have hbT := el_bridge E hν' gr hmass (H := fun w A y => transEnergy (E.state w A y))
    (B := 4 * (E.N : ℝ) ^ 4) (fun A => el_mTrans (el_mState E A
      (f := fun p : E.Sample × (Fin E.m → ℝ) => p) measurable_id))
    (fun _ _ _ => el_transEnergy_nonneg _)
    (fun w hw A y => (el_transEnergy_le (hU w hw A y)).trans_eq (by ring)) hj₀ hh
  have hbJ := el_bridge E hν' gr hmass (H := E.feedJ) (B := Cμ * (4 * (E.N : ℝ) ^ 4))
    (fun A => el_mFeed E A) hJ0 (fun w hw A y => (hJb w hw A y).2.trans ((mul_le_mul_of_nonneg_left
      (el_transEnergy_le (hU w hw A y)) hCμ.le).trans_eq (by ring))) hj₀ hh
  simp only [show ∀ (ω : E.GridΩ ng) k, E.state ω.1 (clockRung ω.2 k) (clockY ω.2 k) =
    E.nodeS ω k from fun _ _ => rfl] at hbT
  have hen : ∑ k ∈ Finset.range j₀, clockStep gr k * (((E.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, E.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂E.gridLaw hν' gr) ≤
      Cμ * ∑ k ∈ Finset.range j₀, clockStep gr k * (((E.N : ℝ) ^ 2)⁻¹ *
        ∫ ω, transEnergy (E.nodeS ω k) ∂E.gridLaw hν' gr) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := integral_mono_ae (el_Jint E hν' gr hmass hτ0.le hτ1 hJb k)
      ((el_dint E hν' gr hmass hτ0.le hτ1 k).const_mul Cμ)
      (by filter_upwards [el_ae_grid E hν' gr] with ω hω using (hJb ω.1 hω _ _).2)
    rw [integral_const_mul] at h
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_nonneg.2
      (sq_nonneg (E.N : ℝ)))) (el_step_nonneg gr k)
    linarith only [this]
  have hc := el_conj E hν' gr hmass hτ0.le hτ1 hA hL₀ hG hψ hCm.le
    (mul_nonneg hCb.le hξ.1) 𝒜 h𝒜
    (fun k hk S hS y => (hcm' k hk.le S hS).2.1 y) (fun k hk S hS => (hcm' k hk.le S hS).1)
    fun k hk => (hcb' k hk.le).2.2.1
  have hI0 : 0 ≤ E.cInt hν' gr 𝒜 (fun k y ω =>
      wEnergy (E.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (el_step_nonneg gr k) (mul_nonneg
      (inv_nonneg.2 (sq_nonneg _))
      (integral_nonneg fun y => integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ =>
        el_wEnergy_nonneg _ fun i k' => (el_sym_bounds (b := b) hψ hL₀ hG _ y i k').1) _))
  have hB0 : 0 ≤ E.initB ψ b := mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (integral_nonneg fun w => el_wEnergy_nonneg _ fun i k => (el_profU_bounds hψ _ _).1)
  have hS2 := (el_step_sq_sum gr hh).trans (mul_le_mul_of_nonneg_right ht₀T hh₀0.le)
  simp only [show (E.N : ℝ) = e.N from rfl, show (E.ncp : ℝ) = ncp from rfl, el_m_eq E, ← hℓ,
    ← hFb, ← Finset.mul_sum] at h1 hMR hbad hbT hbJ hen hc hI0 ⊢
  rw [show (ncp : ℝ) * Real.exp (-T) / 8 = Real.exp (-T) / 8 * ncp by ring] at hbad
  set ξ := profTail ψ b L₀ (clockTime gr j₀)
  set dn := ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, transEnergy (E.nodeS ω k) ∂E.gridLaw hν' gr)
  set en := ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, E.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂E.gridLaw hν' gr)
  set 𝒟 := ∫ s in (0 : ℝ)..clockTime gr j₀, ((e.N : ℝ) ^ 2)⁻¹ *
    E.mean (fun w A y => transEnergy (E.state w A y)) s
  set ℰ := ∫ s in (0 : ℝ)..clockTime gr j₀, ((e.N : ℝ) ^ 2)⁻¹ * E.mean E.feedJ s
  set I := E.cInt hν' gr 𝒜 (fun k y ω =>
    wEnergy (E.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀
  set Lp := E.cInt hν' gr 𝒜 (fun k y ω =>
    lossP A (E.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀
  set MR := ((e.N : ℝ) ^ 2)⁻¹ *
    ∫ p, |entropyLink_R E gr A L₀ ψ b G j₀ p.1 p.2| ∂entropyLink_Joint E hν' gr
  set S2 := ∑ k ∈ Finset.range j₀, clockStep gr k ^ 2
  set Bad := ∫ ω, (1 - (entropyLink_Good E (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng E.m → ℝ) ω.2) ∂E.gridLaw hν' gr
  obtain ⟨hdn0, hdnB, h𝒟0, hd𝒟⟩ := hbT
  obtain ⟨hen0, -, hℰ0, heℰ⟩ := hbJ
  rw [abs_le] at hd𝒟 heℰ
  have hu0 : 0 ≤ D₀ * h₀ := mul_nonneg (by positivity) hh₀0.le
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have hu1 : D₀ * h₀ ≤ ε ^ 2 := by nlinarith only [hDh, hu0, hB1]
  have hS0 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 : (0 : ℝ) ≤ 8 * (e.N : ℝ) ^ 6 * ncp * (1 + Cμ) * h₀ := by positivity
  have hp2 : (0 : ℝ) ≤ (12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T +
    18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2) * h₀ := by positivity
  have hDt : 8 * (e.N : ℝ) ^ 6 * ncp * (1 + Cμ) * clockTime gr j₀ * h₀ ≤ D₀ * h₀ := by
    rw [hD₀]; linarith only [mul_le_mul_of_nonneg_left ht₀T hp1, hp2]
  have hNT : 0 ≤ 8 * (e.N : ℝ) ^ 6 * ncp * clockTime gr j₀ * h₀ := by positivity
  have hdu : dn ≤ 𝒟 + D₀ * h₀ ∧ 𝒟 ≤ dn + D₀ * h₀ ∧ en ≤ ℰ + D₀ * h₀ ∧ ℰ ≤ en + D₀ * h₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [mul_nonneg hNT hCμ.le, hDt, hd𝒟.1, hd𝒟.2, heℰ.1, heℰ.2]
  have h4T := mul_le_mul_of_nonneg_left ht₀T (by positivity : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4)
  have hp3 : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4 * T * Cμ := by positivity
  have h𝒟B : 𝒟 ≤ B := by linarith only [hdu.2.1, hdnB, h4T, hp3, hu1, hε2, hε1, hB]
  have hℰB : ℰ ≤ B := by
    linarith only [hdu.2.2.2, hen, mul_le_mul_of_nonneg_left (hdnB.trans h4T) hCμ.le, hu1, hε2,
      hε1, hB, (by positivity : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4 * T)]
  have hsq : √(dn * en) ≤ √(𝒟 * ℰ) + ε := by
    refine (Real.sqrt_le_sqrt (mul_le_mul hdu.1 hdu.2.2.1 hen0 (by linarith only [h𝒟0, hu0]))).trans
      ((el_sqrt_shift h𝒟0 hℰ0 hu0 hu0 h𝒟B hℰB).trans (add_le_add le_rfl ?_))
    rw [Real.sqrt_le_left hε0.le]
    nlinarith only [mul_le_mul_of_nonneg_left ((hu1.trans hε2).trans hε1) hu0, hDh]
  have hen' : en ≤ √Cμ * √(dn * en) := by
    rw [← Real.sqrt_mul hCμ.le, Real.le_sqrt hen0 (mul_nonneg hCμ.le (mul_nonneg hdn0 hen0))]
    nlinarith only [mul_le_mul_of_nonneg_right hen hen0]
  have hc4 : 0 ≤ 4 * (Cg * ℓ) := mul_nonneg zero_le_four (mul_nonneg hCg.le hℓ0)
  have hab : √(4 * (Cg * ℓ) * Cm * dn) * √(4 * (Cg * ℓ) * Cg * en) =
      4 * (Cg * ℓ) * √(Cm * Cg) * √(dn * en) := by
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hc4 hCm.le) hdn0), show 4 * (Cg * ℓ) * Cm * dn *
      (4 * (Cg * ℓ) * Cg * en) = (4 * (Cg * ℓ)) ^ 2 * (Cm * Cg * (dn * en)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc4, Real.sqrt_mul (mul_nonneg hCm.le hCg.le)]; ring
  have hA := el_sqrt_of_amgm (X := Lp - ((8 * (Cg * (1 + ℓ * β)) + 8 * (β * ν) * ℓ) * I + 4 * MR +
    4 * ℓ * E.initB ψ b + (4 * (Cg * ℓ) * (Cm * ξ + 2 * Real.exp T / ncp * Cm) + 5 * (Cb * ξ) * ℓ) *
      dn + 4 * (Cg * ℓ) * Cg * en +
        clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ) * Bad))
    (mul_nonneg (mul_nonneg hc4 hCm.le) hdn0) (mul_nonneg (mul_nonneg hc4 hCg.le) hen0)
    fun t ht => by
      have := ht.ne'; rw [sub_le_iff_le_add']; refine (h1 t ht).trans_eq ?_; field_simp; ring
  have hξ𝒟 := mul_nonneg hξ.1 h𝒟0
  have hξd : ξ * dn ≤ ξ * 𝒟 + ε ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hdu.1 hξ.1, mul_le_mul_of_nonneg_right hξ.2 hu0, hu1]
  have hn₂ := hn₁ ncp ((le_max_left _ _).trans hn)
  set ex := Real.exp (-(Real.exp (-T) / 8 * ncp))
  have hex : 0 ≤ ex := (Real.exp_pos _).le
  have htB : clockTime gr j₀ * Bad ≤ T * ((e.N : ℝ) ^ 2 * ex) :=
    mul_le_mul ht₀T hbad.2 hbad.1 (by linarith)
  have hS2q : S2 ^ 2 ≤ T ^ 2 * h₀ := by
    nlinarith only [pow_le_pow_left₀ hS0 hS2 2, mul_le_mul_of_nonneg_left hh₀1
      (by positivity : 0 ≤ T ^ 2 * h₀)]
  have hDe : D₀ * h₀ = (8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) +
    12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T + 18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2) *
      h₀ := by rw [hD₀]
  have hZ : 0 ≤ ncp * (8 * T * (e.N : ℝ) ^ 8 * CG * ℓ) * ex ∧
      0 ≤ ncp * (8 * (e.N : ℝ) ^ 4 * Fb ^ 2 * T) * ex ∧
      0 ≤ 8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) * h₀ := by
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  have hMR' : MR ≤ √(2 * Cv) * ℓ * √(ξ * 𝒟) + √(2 * Cv * ℓ ^ 2 + 2) * ε := by
    refine hMR.trans ((Real.sqrt_le_sqrt (y := 2 * Cv * ℓ ^ 2 * (ξ * 𝒟) + (2 * Cv * ℓ ^ 2 + 2) *
      ε ^ 2) ?_).trans ((el_sqrt_add_le (mul_nonneg (by positivity) hξ𝒟) (by positivity)).trans_eq
        ?_))
    · linarith only [mul_le_mul_of_nonneg_left hξd (by positivity : 0 ≤ Cv * ℓ ^ 2),
        mul_le_mul_of_nonneg_left htB (by positivity : (0 : ℝ) ≤ (e.N : ℝ) ^ 2 * ncp * Fb ^ 2),
        mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2),
        mul_le_mul_of_nonneg_left hS2q (by positivity : 0 ≤ ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2),
        hDe, hu1, hn₂, hZ.1, hZ.2.2]
    · rw [Real.sqrt_mul' _ (sq_nonneg ε), Real.sqrt_sq hε0.le, show 2 * Cv * ℓ ^ 2 * (ξ * 𝒟) =
        2 * Cv * (ξ * 𝒟) * ℓ ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg ℓ), Real.sqrt_sq hℓ0,
        Real.sqrt_mul (by positivity)]; ring
  have hX4 : 32 * Cg * ℓ * Cm * Real.exp T * (e.N : ℝ) ^ 4 * T ≤ ncp * ε := by
    rw [← div_le_iff₀ hε0]; linarith only [hXn, hX, hX0, hX1, hX2, hT0]
  have hpmd : 4 * (Cg * ℓ) * (2 * Real.exp T / ncp * Cm) * dn ≤ ε := by
    rw [show 4 * (Cg * ℓ) * (2 * Real.exp T / ncp * Cm) * dn = 8 * Cg * ℓ * Cm * Real.exp T *
      dn / ncp by ring, div_le_iff₀ (by linarith), mul_comm ε]
    linarith only [hX4, mul_le_mul_of_nonneg_left (hdnB.trans h4T) (by positivity :
      0 ≤ 8 * Cg * ℓ * Cm * Real.exp T)]
  have hWe : W₁ * ε = (2 + 4 * √(2 * Cv * ℓ ^ 2 + 2) + (4 * Cg * Cm + 5 * Cb) * ℓ +
    (4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg)) * ℓ) * ε := by rw [hW₁]
  have hq1 := hq (𝒟 * ℰ); have hq2 := hq (ξ * 𝒟); have hq3 := hq Cμ; have hq4 := hq (Cm * Cg)
  have hP := mul_nonneg (by positivity : 0 ≤ 1 + ℓ * β * (1 + ν)) hI0
  have hQ : 0 ≤ ℓ * (E.initB ψ b + ξ * 𝒟 + √(𝒟 * ℰ) + √(ξ * 𝒟)) :=
    mul_nonneg hℓ0 (by linarith only [hB0, hξ𝒟, hq1, hq2])
  have hR : Lp ≤ (8 * Cg + 8) * ((1 + ℓ * β * (1 + ν)) * I) +
      K₁ * (ℓ * (E.initB ψ b + ξ * 𝒟 + √(𝒟 * ℰ) + √(ξ * 𝒟))) + W₁ * ε := by
    have hC4 : 0 ≤ 4 * Cg * Cm + 5 * Cb := by positivity
    have hC5 : 0 ≤ 4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg) := by positivity
    linarith only [hA, hab, hpmd, hMR', hWe, hε2, hn₂, hZ.2.1, hI0,
      mul_le_mul_of_nonneg_left hen' (by positivity : 0 ≤ 4 * (Cg * ℓ) * Cg),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hC5 hℓ0),
      mul_le_mul_of_nonneg_left hξd (mul_nonneg hC4 hℓ0),
      mul_le_mul_of_nonneg_left hε2 (mul_nonneg hC4 hℓ0),
      mul_le_mul_of_nonneg_left htB
        (by positivity : 0 ≤ 8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ),
      mul_le_mul_of_nonneg_right hn0 (by positivity : 0 ≤ 8 * T * (e.N : ℝ) ^ 8 * CG * ℓ * ex),
      mul_le_mul_of_nonneg_right hK₁0.2.1 (mul_nonneg hℓ0 hB0),
      mul_le_mul_of_nonneg_right hK₁0.2.2.1 (mul_nonneg hℓ0 hξ𝒟),
      mul_le_mul_of_nonneg_right hK₁0.2.2.2.1 (mul_nonneg hℓ0 hq2),
      mul_le_mul_of_nonneg_right hK₁0.2.2.2.2 (mul_nonneg hℓ0 hq1),
      mul_nonneg (mul_nonneg hℓ0 hβ.le) hI0, mul_nonneg (by positivity : 0 ≤ Cg * ℓ * β * ν) hI0]
  obtain ⟨hc2, hc3⟩ := hc
  have hCK : 0 ≤ Real.log 4 * (Cm + 1) ∧ 0 ≤ Cm * Cm + 4 * Cb ∧
      0 ≤ 2 * Real.log 4 * ε * (Cm * Cm + 4 * Cb) := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  have hK0 : 0 ≤ K₁ := by linarith only [hK₁0.2.1]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hR, hεW, hη, hCK.2.2, mul_le_mul_of_nonneg_right hK₁0.1 hP, mul_nonneg hCK.1 hP,
      mul_nonneg hCK.2.1 hP, mul_nonneg hCK.1 hQ, mul_nonneg hCK.2.1 hQ, mul_nonneg hK0 hP,
      mul_nonneg hK0 hQ]
  · linarith only [hc2, hR, hεW, hη, hCK.2.2, mul_nonneg hK0 hP, mul_nonneg hK0 hQ,
      mul_le_mul_of_nonneg_right hK₁0.1 hP, mul_nonneg hCK.1 hP, mul_nonneg hCK.2.1 hP,
      mul_nonneg hCK.1 hQ, mul_nonneg hCK.2.1 hQ]
  · linarith only [hc3, hR, hεW, hη, hCK.2.2, mul_nonneg hK0 hP, mul_nonneg hK0 hQ,
      mul_le_mul_of_nonneg_right hK₁0.1 hP, mul_nonneg hCK.1 hP, mul_nonneg hCK.2.1 hP,
      mul_nonneg hCK.1 hQ, mul_nonneg hCK.2.1 hQ,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξd hCK.2.1)
        (by positivity : 0 ≤ 2 * Real.log 4), mul_le_mul_of_nonneg_right hL4
        (mul_nonneg hCK.2.1 hξ𝒟), mul_le_mul_of_nonneg_left hε2 (by positivity :
        0 ≤ 2 * Real.log 4 * (Cm * Cm + 4 * Cb)),
      mul_nonneg (by positivity : 0 ≤ 2 * Real.log 4 * (Cm + 1)) (mul_nonneg (by positivity :
        0 ≤ ℓ * β * (1 + ν)) hI0), mul_nonneg hCK.2.1 (mul_nonneg hℓ0 hB0),
      mul_nonneg hCK.2.1 (mul_nonneg hℓ0 hq1), mul_nonneg hCK.2.1 (mul_nonneg hℓ0 hq2)]

/-! ### Checks -/

set_option maxHeartbeats 1000000 in
-- the combined bound unfolds the experiment `(e.withCell cc').withNcp n_cp` in every sum and
-- integral of (43.12)
/-- `entropy_link` with the copy-count threshold `n₀` fixed before the cell choice `cc'`; the
premises that read the law are taken at `e.withCell cc'`. -/
theorem entropy_link' {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CG : ℝ) (hCG : 0 < CG) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M →
    ∀ T A ν : ℝ, 2 ≤ T → 1 ≤ A → 0 ≤ ν → 0 < e.τ → e.τ ≤ Real.exp (-(2 * T)) →
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ cc' : CellChoice (cellSide e.M),
      (e.withCell cc').law Set.univ ≤ 1 →
      ∀ ncp, n₀ ≤ ncp →
      let e' := (e.withCell cc').withNcp ncp
      ∃ hν : IsProbabilityMeasure e'.shift, ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (ng : ℕ) (gr : GridNodes ng),
      GridFits gr h₀ T → ∀ (j₀ : ℕ), j₀ ≤ ng →
      ∀ (L₀ β : ℝ) (b ψ : ℝ → ℝ) (G : ℝ × ℝ → Site e'.N → ℝ),
        1 ≤ L₀ → L₀ ≤ e'.N → IsSpreadKernel e'.N CG L₀ G →
        LipschitzWith ν.toNNReal b → (∀ s ∈ Set.Icc 0 (clockTime gr j₀), b s ≤ Real.logb 2 L₀) →
        0 < β → β ≤ Real.log 2 / 2 → IsLogLip β ψ →
        ∀ (𝒜 : ℝ × ℝ → Set (e'.GridΩ ng)),
        MeasurableSet {p : (ℝ × ℝ) × e'.GridΩ ng | p.2 ∈ 𝒜 p.1} →
        let t₀ := clockTime gr j₀
        let ℓ := Real.log (2 + A)
        let ξ := profTail ψ b L₀ t₀
        let 𝒟 := ∫ s in (0 : ℝ)..t₀, e'.energy s
        let ℰ := ∫ s in (0 : ℝ)..t₀, ((e'.N : ℝ) ^ 2)⁻¹ * e'.mean e'.feedJ s
        let rhs := C * (1 + ℓ * β * (1 + ν)) * e'.cInt hν gr 𝒜 (fun k y ω =>
            wEnergy (e'.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ +
          C * ℓ * (e'.initB ψ b + ξ * 𝒟 + Real.sqrt (𝒟 * ℰ) + Real.sqrt (ξ * 𝒟)) + η
        e'.cInt hν gr 𝒜 (fun k y ω =>
            lossP A (e'.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ ≤ rhs ∧
        e'.cInt hν gr 𝒜 (fun k y ω =>
            lossP A (e'.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ ≤ rhs ∧
        e'.cInt hν gr 𝒜 (fun k y ω =>
            lossPmax A (e'.nodeS ω k) (oneWeight ψ b G (clockTime gr k) y)) j₀ ≤ rhs := by
  obtain ⟨c₁, Cg, hc₁, hCg, hgen⟩ := entropy_gen hχ CG hCG
  obtain ⟨c₂, Cv, hc₂, hCv, hvar⟩ := entropy_var_avg hχ CG hCG
  obtain ⟨Cb, hCb, hcb⟩ := cut_bounds CG hCG
  obtain ⟨Cm, hCm, hcm⟩ := cut_moments CG hCG
  obtain ⟨c₃, Cμ, hc₃, hCμ, hang⟩ := angular_moments hχ
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hq := Real.sqrt_nonneg
  set K₁ := 8 * Cg + 12 + 4 * Cg * Cm + 5 * Cb + 4 * √(2 * Cv) + 4 * Cg * Cg * √Cμ +
    4 * Cg * √(Cm * Cg) with hK₁
  have hK₁0 : 8 * Cg + 8 ≤ K₁ ∧ 4 ≤ K₁ ∧ 4 * Cg * Cm + 5 * Cb ≤ K₁ ∧ 4 * √(2 * Cv) ≤ K₁ ∧
      4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg) ≤ K₁ := by
    have := hq (2 * Cv); have := hq Cμ; have := hq (Cm * Cg)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos hCg hCm,
      mul_nonneg (mul_nonneg hCg.le hCg.le) (hq Cμ), mul_nonneg hCg.le (hq (Cm * Cg))]
  refine ⟨2 * K₁ + 2 * Real.log 4 * (Cm + 1) + 4 * (Cm * Cm + 4 * Cb), by positivity,
    fun e he hM T A ν hT hA hν0 hτ0 hτe η hη => ?_⟩
  have hτ1 : e.τ ≤ 1 := hτe.trans (Real.exp_le_one_iff.2 (by linarith))
  have hτ1' : e.τ < 1 := hτe.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  set ℓ := Real.log (2 + A) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hL4 : Real.log 4 ≤ 2 * ℓ := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + A by linarith)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; linarith
  set Λ := shiftCut e.M / markProb e.M with hΛ
  have hΛ0 : 0 < Λ := div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hN0 : (0 : ℝ) < e.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set Fb := 4 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ with hFb
  set W₁ := 2 + 4 * √(2 * Cv * ℓ ^ 2 + 2) + (4 * Cg * Cm + 5 * Cb) * ℓ +
    (4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg)) * ℓ with hW₁
  have hW₁0 : 0 ≤ W₁ := by positivity
  set ε := min 1 (η / (4 * (W₁ + 2 * Real.log 4 * (Cm * Cm + 4 * Cb) + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεW : (W₁ + 2 * Real.log 4 * (Cm * Cm + 4 * Cb)) * ε ≤ η / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hl4 (by positivity : (0 : ℝ) < Cm * Cm + 4 * Cb + 1)]
  obtain ⟨n₁, hn₁⟩ := el_exp_small (c := Real.exp (-T) / 8) (K := 8 * (e.N : ℝ) ^ 4 * Fb ^ 2 * T +
    8 * T * (e.N : ℝ) ^ 8 * CG * ℓ) (by positivity) (pow_pos hε0 2)
  set X := 1 + 64 * Real.exp T + 1 / (c₁ * Λ) + 1 / (c₂ * Λ) + 1 / (c₃ * Λ) +
    32 * Cg * ℓ * Cm * Real.exp T * (e.N : ℝ) ^ 4 * T / ε with hX
  obtain ⟨hX0, hX1, hX2, hX3⟩ : 0 < 1 / (c₁ * Λ) ∧ 0 < 1 / (c₂ * Λ) ∧ 0 < 1 / (c₃ * Λ) ∧
    0 ≤ 32 * Cg * ℓ * Cm * Real.exp T * (e.N : ℝ) ^ 4 * T / ε := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  refine ⟨max n₁ ⌈X⌉₊, fun cc' hmass ncp hn => ?_⟩
  have hXn : X ≤ ncp := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hT0 := Real.exp_pos T
  have hn0 : (1 : ℝ) ≤ ncp := by linarith
  have hrat : ∀ c : ℝ, 0 < c → 1 / (c * Λ) ≤ ncp → copyBeta e.τ ncp / Λ ≤ c := fun c hc h => by
    rw [copyBeta, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    nlinarith
  intro E
  have hncp : 0 < E.ncp := by exact_mod_cast (show (0 : ℝ) < ncp by linarith)
  have hν' : IsProbabilityMeasure E.shift := E.shift_isProb (by rw [show E.χ = χ from he]; exact hχ)
  have hang' : ∀ z : ℂ, ‖z‖ < 1 → ‖closeMean E.shift (copyBeta E.τ E.ncp) z‖ ≤ Cμ := fun z hz => by
    have h := (hang _ Λ (show 0 < copyBeta e.τ ncp from div_pos (by linarith) (by linarith)) hΛ0
      (hrat c₃ hc₃ (by linarith))
      z hz).2.1
    rw [← he] at h; exact h
  have hse : ∀ S i, 0 ≤ siteEnergy (N := E.N) S i := fun S i => Finset.sum_nonneg fun j _ =>
    mul_nonneg (el_W_nonneg _ _ _) (by rw [← siteVec_dist_sq]; positivity)
  have hJ0 : ∀ w A y, 0 ≤ E.feedJ w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (el_omega_nonneg E hτ0.le hτ1 A i) (norm_nonneg _)) (hse _ i)
  have hJb : ∀ w : E.Sample, (∀ x, 0 ≤ w.2 x) → ∀ A y,
      0 ≤ E.feedJ w A y ∧ E.feedJ w A y ≤ Cμ * transEnergy (E.state w A y) := fun w hw A y => by
    refine ⟨hJ0 w A y, (E.feedJ_le hτ0.le hτ1 w A y).trans ?_⟩
    rw [show transEnergy (E.state w A y) = ∑ i, siteEnergy (E.state w A y) i from rfl,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (el_copyMean_le E hτ0.le hCμ.le hang' hw hτ1 A y i) (hse _ i)
  set D₀ := 8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) +
    12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T + 18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2
    with hD₀
  set B := 4 * (e.N : ℝ) ^ 4 * T * (1 + Cμ) + 1 with hB
  set h₀ := min (min 1 (1 / (1 + ν))) (ε ^ 2 / ((D₀ + 1) * (2 * B + 1))) with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have hh₀1 : h₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hh₀ν : ν * h₀ ≤ 1 := by
    have h : h₀ ≤ 1 / (1 + ν) := by rw [hh₀]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h; nlinarith
  have hDh : D₀ * h₀ * (2 * B + 1) ≤ ε ^ 2 := by
    have h : h₀ ≤ _ := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [mul_nonneg hh₀0.le (by positivity : 0 ≤ 2 * B + 1)]
  refine ⟨hν', h₀, hh₀0, fun ng gr hfit j₀ hj₀ L₀ β b ψ G hL₀ hL₀N hG hb hbL hβ hβ2 hψ 𝒜 h𝒜 => ?_⟩
  dsimp only
  simp only [Experiment.energy]
  have ht₀ := el_time_nonneg gr j₀
  have ht₀T : clockTime gr j₀ ≤ T := hfit.2 ▸ el_time_mono gr hj₀
  have hh : ∀ k < j₀, clockStep gr k ≤ h₀ := fun k hk => hfit.1 k (by omega)
  have hξ := el_xi_bounds hψ b (L₀ := L₀) ht₀
  have hI : ∀ k ≤ j₀, clockTime gr k ∈ Set.Icc 0 (clockTime gr j₀) := fun k hk =>
    ⟨el_time_nonneg gr k, el_time_mono gr hk⟩
  have hU := fun (w : E.Sample) (hw : ∀ x, 0 ≤ w.2 x) A y => (E.state_unitary hτ0.le hτ1 hw A y).1
  have hcb' := fun k hk => hcb E.N L₀ β _ b ψ G hL₀ hL₀N hG hβ hβ2 hψ hbL _ (hI k hk)
  have hcm' := fun k hk => hcm E.N L₀ β _ b ψ G hL₀ hL₀N hG hβ hβ2 hψ hbL _ (hI k hk)
  have hpm : 2 * Real.exp T / ncp ≤ 1 / 32 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hrw := fun (ω : E.GridΩ ng) (hc : ω.2 ∈ entropyLink_Good E T) k (hk : k < j₀) x =>
    el_good_rows E hT hτ0 hτe hncp hc (k := k) (by omega) x
  have hst := el_step_exp gr hβ hβ2 hν0 hb hh hh₀ν
  have hg := fun (ω : E.GridΩ ng) (hω : ∀ x, 0 ≤ ω.1.2 x) (hc : ω.2 ∈ entropyLink_Good E T) k
      (hk : k < j₀) => hgen E he hM hτ0.le hτ1 (hrat c₁ hc₁ (by linarith)) ω.1 hω (clockRung ω.2 k)
    (clockY ω.2 k) _ hpm
    (fun x => (hrw ω hc k hk x).1) (fun x => (hrw ω hc k hk x).2) A L₀ β _ b ψ G hA hL₀ hL₀N hG hβ
    hβ2 hψ hbL _ (hI (k + 1) hk)
  have h1 := fun t (ht : 0 < t) => el_int1 E hν' gr A L₀ ψ b G hmass hncp hτ0.le hτ1 hA hL₀ hG
    hψ (K := Cg * (1 + ℓ * β)) (Ca := Cμ) (pm := 2 * Real.exp T / ncp)
    (mul_nonneg hCg.le (add_nonneg zero_le_one (mul_nonneg hℓ0 hβ.le))) hCg.le hCm.le hξ.1
    (mul_nonneg hCb.le hξ.1) ht (by positivity) (mul_nonneg hβ.le hν0) (fun k hk => (hst k hk).1)
    (fun k hk => (hst k hk).2) 𝒜 h𝒜 hJb
    (fun ω hω hc y k hk => (hg ω hω hc k hk).1 y) (fun ω hω hc k hk => (hg ω hω hc k hk).2)
    (fun ω hω k hk => (hcm' (k + 1) hk _ (hU ω.1 hω _ _)).1) (fun ω hω k hk => by
      have hY := fun i k' => (el_wint E L₀ ψ b G hψ hL₀ hG (clockTime gr (k + 1)) i k').2.1
      exact (integral_mono (el_yi hY 0 _).1 ((el_yi hY 0 _).2.1.add (el_yi hY 0 _).1) fun y =>
        le_add_of_nonneg_left (el_twoDraw_nonneg _ fun i k' => (el_cut_bounds (b := b) hψ hL₀ hG
          _ y i k').1)).trans (hcm' (k + 1) hk _ (hU ω.1 hω _ _)).2.2)
    fun k hk => (hcb' k hk.le).2.2.1
  have hMR := el_mart E hν' gr A L₀ ψ b G hmass hG.meas
    (Cv := Cv * ℓ ^ 2 * profTail ψ b L₀ (clockTime gr j₀)) (T := T)
    (mul_nonneg (mul_nonneg hCv.le (sq_nonneg ℓ)) hξ.1) hτ0.le hτ1
    (fun w hw y A' y' s => el_F_bound E A L₀ ψ b G hτ0.le hτ1 (by linarith) hψ hL₀ hG hw y A' y' s)
    fun ω hω hc k hk => by
      have h := hvar E he hM hτ0.le hτ1 (hrat c₂ hc₂ (by linarith)) ω.1 hω (clockRung ω.2 k)
        (clockY ω.2 k)
        (fun x => (hrw ω hc k hk x).1.trans hpm) A L₀ β _ b ψ G hA hL₀ hL₀N hG hβ hβ2 hψ hbL _
        (hI (k + 1) hk)
      rw [← hℓ] at h
      exact le_of_mul_le_mul_left (h.trans_eq (by simp only [Experiment.nodeS]; ring))
        (inv_pos.2 (pow_pos hN0 2))
  have hbad := el_bad E hν' gr hmass hfit.2
  have hbT := el_bridge E hν' gr hmass (H := fun w A y => transEnergy (E.state w A y))
    (B := 4 * (E.N : ℝ) ^ 4) (fun A => el_mTrans (el_mState E A
      (f := fun p : E.Sample × (Fin E.m → ℝ) => p) measurable_id))
    (fun _ _ _ => el_transEnergy_nonneg _)
    (fun w hw A y => (el_transEnergy_le (hU w hw A y)).trans_eq (by ring)) hj₀ hh
  have hbJ := el_bridge E hν' gr hmass (H := E.feedJ) (B := Cμ * (4 * (E.N : ℝ) ^ 4))
    (fun A => el_mFeed E A) hJ0 (fun w hw A y => (hJb w hw A y).2.trans ((mul_le_mul_of_nonneg_left
      (el_transEnergy_le (hU w hw A y)) hCμ.le).trans_eq (by ring))) hj₀ hh
  simp only [show ∀ (ω : E.GridΩ ng) k, E.state ω.1 (clockRung ω.2 k) (clockY ω.2 k) =
    E.nodeS ω k from fun _ _ => rfl] at hbT
  have hen : ∑ k ∈ Finset.range j₀, clockStep gr k * (((E.N : ℝ) ^ 2)⁻¹ *
      ∫ ω, E.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂E.gridLaw hν' gr) ≤
      Cμ * ∑ k ∈ Finset.range j₀, clockStep gr k * (((E.N : ℝ) ^ 2)⁻¹ *
        ∫ ω, transEnergy (E.nodeS ω k) ∂E.gridLaw hν' gr) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := integral_mono_ae (el_Jint E hν' gr hmass hτ0.le hτ1 hJb k)
      ((el_dint E hν' gr hmass hτ0.le hτ1 k).const_mul Cμ)
      (by filter_upwards [el_ae_grid E hν' gr] with ω hω using (hJb ω.1 hω _ _).2)
    rw [integral_const_mul] at h
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (inv_nonneg.2
      (sq_nonneg (E.N : ℝ)))) (el_step_nonneg gr k)
    linarith only [this]
  have hc := el_conj E hν' gr hmass hτ0.le hτ1 hA hL₀ hG hψ hCm.le
    (mul_nonneg hCb.le hξ.1) 𝒜 h𝒜
    (fun k hk S hS y => (hcm' k hk.le S hS).2.1 y) (fun k hk S hS => (hcm' k hk.le S hS).1)
    fun k hk => (hcb' k hk.le).2.2.1
  have hI0 : 0 ≤ E.cInt hν' gr 𝒜 (fun k y ω =>
      wEnergy (E.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (el_step_nonneg gr k) (mul_nonneg
      (inv_nonneg.2 (sq_nonneg _))
      (integral_nonneg fun y => integral_nonneg fun ω => Set.indicator_nonneg (fun ω _ =>
        el_wEnergy_nonneg _ fun i k' => (el_sym_bounds (b := b) hψ hL₀ hG _ y i k').1) _))
  have hB0 : 0 ≤ E.initB ψ b := mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (integral_nonneg fun w => el_wEnergy_nonneg _ fun i k => (el_profU_bounds hψ _ _).1)
  have hS2 := (el_step_sq_sum gr hh).trans (mul_le_mul_of_nonneg_right ht₀T hh₀0.le)
  simp only [show (E.N : ℝ) = e.N from rfl, show (E.ncp : ℝ) = ncp from rfl, el_m_eq E, ← hℓ,
    ← hFb, ← Finset.mul_sum] at h1 hMR hbad hbT hbJ hen hc hI0 ⊢
  rw [show (ncp : ℝ) * Real.exp (-T) / 8 = Real.exp (-T) / 8 * ncp by ring] at hbad
  set ξ := profTail ψ b L₀ (clockTime gr j₀)
  set dn := ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, transEnergy (E.nodeS ω k) ∂E.gridLaw hν' gr)
  set en := ∑ k ∈ Finset.range j₀, clockStep gr k * (((e.N : ℝ) ^ 2)⁻¹ *
    ∫ ω, E.feedJ ω.1 (clockRung ω.2 k) (clockY ω.2 k) ∂E.gridLaw hν' gr)
  set 𝒟 := ∫ s in (0 : ℝ)..clockTime gr j₀, ((e.N : ℝ) ^ 2)⁻¹ *
    E.mean (fun w A y => transEnergy (E.state w A y)) s
  set ℰ := ∫ s in (0 : ℝ)..clockTime gr j₀, ((e.N : ℝ) ^ 2)⁻¹ * E.mean E.feedJ s
  set I := E.cInt hν' gr 𝒜 (fun k y ω =>
    wEnergy (E.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀
  set Lp := E.cInt hν' gr 𝒜 (fun k y ω =>
    lossP A (E.nodeS ω k) (symWeight ψ b G (clockTime gr k) y)) j₀
  set MR := ((e.N : ℝ) ^ 2)⁻¹ *
    ∫ p, |entropyLink_R E gr A L₀ ψ b G j₀ p.1 p.2| ∂entropyLink_Joint E hν' gr
  set S2 := ∑ k ∈ Finset.range j₀, clockStep gr k ^ 2
  set Bad := ∫ ω, (1 - (entropyLink_Good E (n := ng) T).indicator
    (1 : ClockSpace (Fin 1) ng E.m → ℝ) ω.2) ∂E.gridLaw hν' gr
  obtain ⟨hdn0, hdnB, h𝒟0, hd𝒟⟩ := hbT
  obtain ⟨hen0, -, hℰ0, heℰ⟩ := hbJ
  rw [abs_le] at hd𝒟 heℰ
  have hu0 : 0 ≤ D₀ * h₀ := mul_nonneg (by positivity) hh₀0.le
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hε2 : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
  have hu1 : D₀ * h₀ ≤ ε ^ 2 := by nlinarith only [hDh, hu0, hB1]
  have hS0 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp1 : (0 : ℝ) ≤ 8 * (e.N : ℝ) ^ 6 * ncp * (1 + Cμ) * h₀ := by positivity
  have hp2 : (0 : ℝ) ≤ (12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T +
    18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2) * h₀ := by positivity
  have hDt : 8 * (e.N : ℝ) ^ 6 * ncp * (1 + Cμ) * clockTime gr j₀ * h₀ ≤ D₀ * h₀ := by
    rw [hD₀]; linarith only [mul_le_mul_of_nonneg_left ht₀T hp1, hp2]
  have hNT : 0 ≤ 8 * (e.N : ℝ) ^ 6 * ncp * clockTime gr j₀ * h₀ := by positivity
  have hdu : dn ≤ 𝒟 + D₀ * h₀ ∧ 𝒟 ≤ dn + D₀ * h₀ ∧ en ≤ ℰ + D₀ * h₀ ∧ ℰ ≤ en + D₀ * h₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith only [mul_nonneg hNT hCμ.le, hDt, hd𝒟.1, hd𝒟.2, heℰ.1, heℰ.2]
  have h4T := mul_le_mul_of_nonneg_left ht₀T (by positivity : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4)
  have hp3 : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4 * T * Cμ := by positivity
  have h𝒟B : 𝒟 ≤ B := by linarith only [hdu.2.1, hdnB, h4T, hp3, hu1, hε2, hε1, hB]
  have hℰB : ℰ ≤ B := by
    linarith only [hdu.2.2.2, hen, mul_le_mul_of_nonneg_left (hdnB.trans h4T) hCμ.le, hu1, hε2,
      hε1, hB, (by positivity : (0 : ℝ) ≤ 4 * (e.N : ℝ) ^ 4 * T)]
  have hsq : √(dn * en) ≤ √(𝒟 * ℰ) + ε := by
    refine (Real.sqrt_le_sqrt (mul_le_mul hdu.1 hdu.2.2.1 hen0 (by linarith only [h𝒟0, hu0]))).trans
      ((el_sqrt_shift h𝒟0 hℰ0 hu0 hu0 h𝒟B hℰB).trans (add_le_add le_rfl ?_))
    rw [Real.sqrt_le_left hε0.le]
    nlinarith only [mul_le_mul_of_nonneg_left ((hu1.trans hε2).trans hε1) hu0, hDh]
  have hen' : en ≤ √Cμ * √(dn * en) := by
    rw [← Real.sqrt_mul hCμ.le, Real.le_sqrt hen0 (mul_nonneg hCμ.le (mul_nonneg hdn0 hen0))]
    nlinarith only [mul_le_mul_of_nonneg_right hen hen0]
  have hc4 : 0 ≤ 4 * (Cg * ℓ) := mul_nonneg zero_le_four (mul_nonneg hCg.le hℓ0)
  have hab : √(4 * (Cg * ℓ) * Cm * dn) * √(4 * (Cg * ℓ) * Cg * en) =
      4 * (Cg * ℓ) * √(Cm * Cg) * √(dn * en) := by
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hc4 hCm.le) hdn0), show 4 * (Cg * ℓ) * Cm * dn *
      (4 * (Cg * ℓ) * Cg * en) = (4 * (Cg * ℓ)) ^ 2 * (Cm * Cg * (dn * en)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc4, Real.sqrt_mul (mul_nonneg hCm.le hCg.le)]; ring
  have hA := el_sqrt_of_amgm (X := Lp - ((8 * (Cg * (1 + ℓ * β)) + 8 * (β * ν) * ℓ) * I + 4 * MR +
    4 * ℓ * E.initB ψ b + (4 * (Cg * ℓ) * (Cm * ξ + 2 * Real.exp T / ncp * Cm) + 5 * (Cb * ξ) * ℓ) *
      dn + 4 * (Cg * ℓ) * Cg * en +
        clockTime gr j₀ * (8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ) * Bad))
    (mul_nonneg (mul_nonneg hc4 hCm.le) hdn0) (mul_nonneg (mul_nonneg hc4 hCg.le) hen0)
    fun t ht => by
      have := ht.ne'; rw [sub_le_iff_le_add']; refine (h1 t ht).trans_eq ?_; field_simp; ring
  have hξ𝒟 := mul_nonneg hξ.1 h𝒟0
  have hξd : ξ * dn ≤ ξ * 𝒟 + ε ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hdu.1 hξ.1, mul_le_mul_of_nonneg_right hξ.2 hu0, hu1]
  have hn₂ := hn₁ ncp ((le_max_left _ _).trans hn)
  set ex := Real.exp (-(Real.exp (-T) / 8 * ncp))
  have hex : 0 ≤ ex := (Real.exp_pos _).le
  have htB : clockTime gr j₀ * Bad ≤ T * ((e.N : ℝ) ^ 2 * ex) :=
    mul_le_mul ht₀T hbad.2 hbad.1 (by linarith)
  have hS2q : S2 ^ 2 ≤ T ^ 2 * h₀ := by
    nlinarith only [pow_le_pow_left₀ hS0 hS2 2, mul_le_mul_of_nonneg_left hh₀1
      (by positivity : 0 ≤ T ^ 2 * h₀)]
  have hDe : D₀ * h₀ = (8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) +
    12 * ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2 * T + 18 * ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2 * T ^ 2) *
      h₀ := by rw [hD₀]
  have hZ : 0 ≤ ncp * (8 * T * (e.N : ℝ) ^ 8 * CG * ℓ) * ex ∧
      0 ≤ ncp * (8 * (e.N : ℝ) ^ 4 * Fb ^ 2 * T) * ex ∧
      0 ≤ 8 * ((e.N : ℝ) ^ 2 * ncp) * (e.N : ℝ) ^ 4 * T * (1 + Cμ) * h₀ := by
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  have hMR' : MR ≤ √(2 * Cv) * ℓ * √(ξ * 𝒟) + √(2 * Cv * ℓ ^ 2 + 2) * ε := by
    refine hMR.trans ((Real.sqrt_le_sqrt (y := 2 * Cv * ℓ ^ 2 * (ξ * 𝒟) + (2 * Cv * ℓ ^ 2 + 2) *
      ε ^ 2) ?_).trans ((el_sqrt_add_le (mul_nonneg (by positivity) hξ𝒟) (by positivity)).trans_eq
        ?_))
    · linarith only [mul_le_mul_of_nonneg_left hξd (by positivity : 0 ≤ Cv * ℓ ^ 2),
        mul_le_mul_of_nonneg_left htB (by positivity : (0 : ℝ) ≤ (e.N : ℝ) ^ 2 * ncp * Fb ^ 2),
        mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ ((e.N : ℝ) ^ 2 * ncp) ^ 2 * Fb ^ 2),
        mul_le_mul_of_nonneg_left hS2q (by positivity : 0 ≤ ((e.N : ℝ) ^ 2 * ncp) ^ 4 * Fb ^ 2),
        hDe, hu1, hn₂, hZ.1, hZ.2.2]
    · rw [Real.sqrt_mul' _ (sq_nonneg ε), Real.sqrt_sq hε0.le, show 2 * Cv * ℓ ^ 2 * (ξ * 𝒟) =
        2 * Cv * (ξ * 𝒟) * ℓ ^ 2 by ring, Real.sqrt_mul' _ (sq_nonneg ℓ), Real.sqrt_sq hℓ0,
        Real.sqrt_mul (by positivity)]; ring
  have hX4 : 32 * Cg * ℓ * Cm * Real.exp T * (e.N : ℝ) ^ 4 * T ≤ ncp * ε := by
    rw [← div_le_iff₀ hε0]; linarith only [hXn, hX, hX0, hX1, hX2, hT0]
  have hpmd : 4 * (Cg * ℓ) * (2 * Real.exp T / ncp * Cm) * dn ≤ ε := by
    rw [show 4 * (Cg * ℓ) * (2 * Real.exp T / ncp * Cm) * dn = 8 * Cg * ℓ * Cm * Real.exp T *
      dn / ncp by ring, div_le_iff₀ (by linarith), mul_comm ε]
    linarith only [hX4, mul_le_mul_of_nonneg_left (hdnB.trans h4T) (by positivity :
      0 ≤ 8 * Cg * ℓ * Cm * Real.exp T)]
  have hWe : W₁ * ε = (2 + 4 * √(2 * Cv * ℓ ^ 2 + 2) + (4 * Cg * Cm + 5 * Cb) * ℓ +
    (4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg)) * ℓ) * ε := by rw [hW₁]
  have hq1 := hq (𝒟 * ℰ); have hq2 := hq (ξ * 𝒟); have hq3 := hq Cμ; have hq4 := hq (Cm * Cg)
  have hP := mul_nonneg (by positivity : 0 ≤ 1 + ℓ * β * (1 + ν)) hI0
  have hQ : 0 ≤ ℓ * (E.initB ψ b + ξ * 𝒟 + √(𝒟 * ℰ) + √(ξ * 𝒟)) :=
    mul_nonneg hℓ0 (by linarith only [hB0, hξ𝒟, hq1, hq2])
  have hR : Lp ≤ (8 * Cg + 8) * ((1 + ℓ * β * (1 + ν)) * I) +
      K₁ * (ℓ * (E.initB ψ b + ξ * 𝒟 + √(𝒟 * ℰ) + √(ξ * 𝒟))) + W₁ * ε := by
    have hC4 : 0 ≤ 4 * Cg * Cm + 5 * Cb := by positivity
    have hC5 : 0 ≤ 4 * Cg * Cg * √Cμ + 4 * Cg * √(Cm * Cg) := by positivity
    linarith only [hA, hab, hpmd, hMR', hWe, hε2, hn₂, hZ.2.1, hI0,
      mul_le_mul_of_nonneg_left hen' (by positivity : 0 ≤ 4 * (Cg * ℓ) * Cg),
      mul_le_mul_of_nonneg_left hsq (mul_nonneg hC5 hℓ0),
      mul_le_mul_of_nonneg_left hξd (mul_nonneg hC4 hℓ0),
      mul_le_mul_of_nonneg_left hε2 (mul_nonneg hC4 hℓ0),
      mul_le_mul_of_nonneg_left htB
        (by positivity : 0 ≤ 8 * (e.N : ℝ) ^ 4 * (CG * (e.N : ℝ) ^ 2) * ℓ),
      mul_le_mul_of_nonneg_right hn0 (by positivity : 0 ≤ 8 * T * (e.N : ℝ) ^ 8 * CG * ℓ * ex),
      mul_le_mul_of_nonneg_right hK₁0.2.1 (mul_nonneg hℓ0 hB0),
      mul_le_mul_of_nonneg_right hK₁0.2.2.1 (mul_nonneg hℓ0 hξ𝒟),
      mul_le_mul_of_nonneg_right hK₁0.2.2.2.1 (mul_nonneg hℓ0 hq2),
      mul_le_mul_of_nonneg_right hK₁0.2.2.2.2 (mul_nonneg hℓ0 hq1),
      mul_nonneg (mul_nonneg hℓ0 hβ.le) hI0, mul_nonneg (by positivity : 0 ≤ Cg * ℓ * β * ν) hI0]
  obtain ⟨hc2, hc3⟩ := hc
  have hCK : 0 ≤ Real.log 4 * (Cm + 1) ∧ 0 ≤ Cm * Cm + 4 * Cb ∧
      0 ≤ 2 * Real.log 4 * ε * (Cm * Cm + 4 * Cb) := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  have hK0 : 0 ≤ K₁ := by linarith only [hK₁0.2.1]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hR, hεW, hη, hCK.2.2, mul_le_mul_of_nonneg_right hK₁0.1 hP, mul_nonneg hCK.1 hP,
      mul_nonneg hCK.2.1 hP, mul_nonneg hCK.1 hQ, mul_nonneg hCK.2.1 hQ, mul_nonneg hK0 hP,
      mul_nonneg hK0 hQ]
  · linarith only [hc2, hR, hεW, hη, hCK.2.2, mul_nonneg hK0 hP, mul_nonneg hK0 hQ,
      mul_le_mul_of_nonneg_right hK₁0.1 hP, mul_nonneg hCK.1 hP, mul_nonneg hCK.2.1 hP,
      mul_nonneg hCK.1 hQ, mul_nonneg hCK.2.1 hQ]
  · linarith only [hc3, hR, hεW, hη, hCK.2.2, mul_nonneg hK0 hP, mul_nonneg hK0 hQ,
      mul_le_mul_of_nonneg_right hK₁0.1 hP, mul_nonneg hCK.1 hP, mul_nonneg hCK.2.1 hP,
      mul_nonneg hCK.1 hQ, mul_nonneg hCK.2.1 hQ,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξd hCK.2.1)
        (by positivity : 0 ≤ 2 * Real.log 4), mul_le_mul_of_nonneg_right hL4
        (mul_nonneg hCK.2.1 hξ𝒟), mul_le_mul_of_nonneg_left hε2 (by positivity :
        0 ≤ 2 * Real.log 4 * (Cm * Cm + 4 * Cb)),
      mul_nonneg (by positivity : 0 ≤ 2 * Real.log 4 * (Cm + 1)) (mul_nonneg (by positivity :
        0 ≤ ℓ * β * (1 + ν)) hI0), mul_nonneg hCK.2.1 (mul_nonneg hℓ0 hB0),
      mul_nonneg hCK.2.1 (mul_nonneg hℓ0 hq1), mul_nonneg hCK.2.1 (mul_nonneg hℓ0 hq2)]

end Anderson2D.Variation
