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

/-!
# The entropy generator at a fixed state, (43.16)

The generator of the entropy `ℋ(v)` with frozen weights at a fixed state of the experiment, for
the cut weight, and the bound of the integrated feeding terms, (43.16).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

section TriangleCopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `q log₊(a/h(q)) ≤ a` for `q > 0` and `0 ≤ a ≤ 1`, with `h(q) = q/(1+q)`: the single-entry
bound `q_ij log₊(h_ik/h_ij) ≤ C h_ik` of (41.7) [eq:H-ratio], with `C = 1`. -/
private theorem egt_key {q a : ℝ} (hq : 0 < q) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    q * Real.posLog (a / (q / (1 + q))) ≤ a := by
  have h1 : a / (q / (1 + q)) = a * (1 + q) / q := by field_simp
  rw [h1]
  have hy0 : 0 ≤ a * (1 + q) / q := by positivity
  by_cases hy : a * (1 + q) / q ≤ 1
  · have h0 : Real.posLog (a * (1 + q) / q) = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg hy0]; exact hy)
    rw [h0, mul_zero]; exact ha0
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

omit [DecidableEq ι] in
private theorem egt_alpha_nonneg (hW : ∀ i k, 0 ≤ W i k) (i : ι) : 0 ≤ wAlpha W i :=
  Finset.sum_nonneg fun k _ => hW i k

omit [DecidableEq ι] in
private theorem egt_le_alpha (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : W i k ≤ wAlpha W i :=
  Finset.single_le_sum (f := fun k => W i k) (fun k _ => hW i k) (Finset.mem_univ k)

omit [DecidableEq ι] in
private theorem egt_q_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wQ W i k :=
  div_nonneg (hW i k) (mul_nonneg (egt_alpha_nonneg hW i) (egt_alpha_nonneg hW k))

omit [DecidableEq ι] in
private theorem egt_h_nonneg (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : 0 ≤ wH W i k :=
  div_nonneg (egt_q_nonneg hW i k) (by linarith [egt_q_nonneg hW i k])

omit [DecidableEq ι] in
private theorem egt_h_le_one (hW : ∀ i k, 0 ≤ W i k) (i k : ι) : wH W i k ≤ 1 := by
  have h0 := egt_q_nonneg hW i k
  unfold wH; rw [div_le_one (by linarith)]; linarith

omit [DecidableEq ι] in
/-- `α_i α_k h_ik ≤ W_ik`, used in (41.7). -/
private theorem egt_alpha_h_le (hW : ∀ i k, 0 ≤ W i k) (i k : ι) :
    wAlpha W i * wAlpha W k * wH W i k ≤ W i k := by
  have h0 := egt_q_nonneg hW i k
  have hh : wH W i k ≤ wQ W i k := by
    unfold wH; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hA := egt_alpha_nonneg hW i
  have hB := egt_alpha_nonneg hW k
  have hq : wAlpha W i * wAlpha W k * wQ W i k ≤ W i k := by
    by_cases hz : wAlpha W i * wAlpha W k = 0
    · rw [hz, zero_mul]; exact hW i k
    · unfold wQ
      rw [mul_div_cancel₀ _ hz]
  calc wAlpha W i * wAlpha W k * wH W i k ≤ wAlpha W i * wAlpha W k * wQ W i k :=
        mul_le_mul_of_nonneg_left hh (mul_nonneg hA hB)
    _ ≤ W i k := hq

omit [DecidableEq ι] in
/-- `Σ_j α_j q_jk ≤ 1` for a symmetric nonnegative array (the identity `Σ_j α_j q_jk = 1`
of (41.7) [eq:H-ratio] when `α_k > 0`). -/
private theorem egt_sum_alpha_q (hW : ∀ i k, 0 ≤ W i k) (hsym : ∀ i k, W i k = W k i) (k : ι) :
    ∑ j, wAlpha W j * wQ W j k ≤ 1 := by
  have hterm : ∀ j, wAlpha W j * wQ W j k = W j k / wAlpha W k := fun j => by
    by_cases hj : wAlpha W j = 0
    · have : W j k = 0 :=
        le_antisymm (hj ▸ egt_le_alpha hW j k) (hW j k)
      rw [hj, this]; simp
    · unfold wQ
      rw [← mul_div_assoc, mul_div_mul_left _ _ hj]
  simp_rw [hterm]; rw [← Finset.sum_div]
  have hs : ∑ j, W j k = wAlpha W k := by
    unfold wAlpha; exact Finset.sum_congr rfl fun j _ => hsym j k
  rw [hs]
  by_cases hk : wAlpha W k = 0
  · rw [hk]; simp
  · rw [div_self hk]

omit [DecidableEq ι] in
private theorem egt_q_symm (hsym : ∀ i k, W i k = W k i) (i k : ι) : wQ W i k = wQ W k i := by
  unfold wQ; rw [hsym i k, mul_comm]

omit [DecidableEq ι] in
/-- The pointwise bound behind (41.7) [eq:H-ratio] for one triple `(j, i, k)`. -/
private theorem egt_term (hW : ∀ i k, 0 ≤ W i k) (hsym : ∀ i k, W i k = W k i)
    {w : ι → ι → ℝ} (hw : ∀ i k, 0 ≤ w i k) (j i k : ι) :
    wAlpha W j * wP W j i * wP W j k * w i k *
        (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) ≤
      w i k * (wAlpha W i * wAlpha W k * wH W i k) *
        (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) := by
  have hAi := egt_alpha_nonneg hW i
  have hAj := egt_alpha_nonneg hW j
  have hAk := egt_alpha_nonneg hW k
  have hrhs : 0 ≤ w i k * (wAlpha W i * wAlpha W k * wH W i k) *
      (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) := by
    have := egt_h_nonneg hW i k; have := egt_q_nonneg hW j k
    have := egt_q_nonneg hW i j; have := hw i k; positivity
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
    have hAj' : 0 < wAlpha W j := lt_of_lt_of_le hji (egt_le_alpha hW j i)
    have hAi' : 0 < wAlpha W i := lt_of_lt_of_le (by rw [hsym i j]; exact hji)
      (egt_le_alpha hW i j)
    have hAk' : 0 < wAlpha W k := lt_of_lt_of_le (by rw [hsym k j]; exact hjk)
      (egt_le_alpha hW k j)
    have hqij : 0 < wQ W i j := by
      unfold wQ
      exact div_pos (by rw [hsym i j]; exact hji) (mul_pos hAi' hAj')
    have hqjk : 0 < wQ W j k := by
      unfold wQ; exact div_pos hjk (mul_pos hAj' hAk')
    have hcoef : wAlpha W j * wP W j i * wP W j k =
        wAlpha W i * wAlpha W j * wAlpha W k * wQ W i j * wQ W j k := by
      unfold wP wQ; rw [hsym j i]; field_simp
    have e1 := egt_key hqij (egt_h_nonneg hW i k) (egt_h_le_one hW i k)
    have e2 := egt_key hqjk (egt_h_nonneg hW i k) (egt_h_le_one hW i k)
    have hH1 : wH W i j = wQ W i j / (1 + wQ W i j) := rfl
    have hH2 : wH W j k = wQ W j k / (1 + wQ W j k) := rfl
    rw [← hH1] at e1; rw [← hH2] at e2
    have hL1 := Real.posLog_nonneg (x := wH W i k / wH W i j)
    have hL2 := Real.posLog_nonneg (x := wH W i k / wH W j k)
    have hh := egt_h_nonneg hW i k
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
          have := mul_le_mul_of_nonneg_left e2 hqij.le; linarith
      _ = _ := by ring

end Rows

omit [DecidableEq ι] in
/-- (41.7) with the constant `C = 2`: for any symmetric `W ≥ 0` and any `w ≥ 0`,
`Σ_{jik} α_j P_ji P_jk w_ik (log₊(h_ik/h_ij) + log₊(h_ik/h_jk)) ≤ 2 Σ_ik W_ik w_ik`. -/
private theorem egt_excess (W w : ι → ι → ℝ) (hW : ∀ i k, 0 ≤ W i k)
    (hsym : ∀ i k, W i k = W k i) (hw : ∀ i k, 0 ≤ w i k) :
    ∑ j, ∑ i, ∑ k, wAlpha W j * wP W j i * wP W j k * w i k *
        (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k)) ≤
      2 * ∑ i, ∑ k, W i k * w i k := by
  have hs1 := egt_sum_alpha_q hW hsym
  have hs2 : ∀ i, ∑ j, wAlpha W j * wQ W i j ≤ 1 := fun i => by
    simp_rw [egt_q_symm hsym i]; exact hs1 i
  calc ∑ j, ∑ i, ∑ k, wAlpha W j * wP W j i * wP W j k * w i k *
          (Real.posLog (wH W i k / wH W i j) + Real.posLog (wH W i k / wH W j k))
      ≤ ∑ j, ∑ i, ∑ k, w i k * (wAlpha W i * wAlpha W k * wH W i k) *
          (wAlpha W j * wQ W j k + wAlpha W j * wQ W i j) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          egt_term hW hsym hw j i k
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
        have hh := egt_alpha_h_le hW i k
        have hA : 0 ≤ w i k * (wAlpha W i * wAlpha W k * wH W i k) :=
          mul_nonneg hwk (mul_nonneg (mul_nonneg (egt_alpha_nonneg hW i) (egt_alpha_nonneg hW k))
            (egt_h_nonneg hW i k))
        calc w i k * (wAlpha W i * wAlpha W k * wH W i k) *
              ((∑ j, wAlpha W j * wQ W j k) + (∑ j, wAlpha W j * wQ W i j))
            ≤ (w i k * (wAlpha W i * wAlpha W k * wH W i k)) * 2 :=
              mul_le_mul_of_nonneg_left (by linarith) hA
          _ ≤ (w i k * W i k) * 2 := by
              have := mul_le_mul_of_nonneg_left hh hwk; linarith
          _ = W i k * w i k * 2 := by ring
    _ = 2 * ∑ i, ∑ k, W i k * w i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Unitarity preserves the squared `ℓ²` norm of a vector. -/
private theorem egt_unitary_norm {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (a : ι → ℂ) :
    ∑ k, ‖(S *ᵥ a) k‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  have hSS : star S * S = 1 := Matrix.mem_unitaryGroup_iff'.1 hS
  have key : ∀ z : ι → ℂ, ((∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := fun z => by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul']; simp
  apply Complex.ofReal_injective
  rw [key, key]; simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  have : (star S : Matrix ι ι ℂ) = Sᴴ := rfl
  rw [← this, hSS, vecMul_one]

/-- `‖(S − 1) a‖² ≤ 4 ‖a‖²` for unitary `S`, i.e. `‖B‖ ≤ 2` of §41.1.5 [step:SH3]. -/
private theorem egt_B_bound {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (a : ι → ℂ) :
    ∑ k, ‖((S - 1) *ᵥ a) k‖ ^ 2 ≤ 4 * ∑ j, ‖a j‖ ^ 2 := by
  have e : ∀ k, ((S - 1) *ᵥ a) k = (S *ᵥ a) k - a k := fun k => by
    simp [Matrix.sub_mulVec]
  have h : ∀ k, ‖((S - 1) *ᵥ a) k‖ ^ 2 ≤ 2 * ‖(S *ᵥ a) k‖ ^ 2 + 2 * ‖a k‖ ^ 2 := fun k => by
    rw [e]
    have h3 := norm_sub_le ((S *ᵥ a) k) (a k)
    nlinarith [sq_nonneg (‖(S *ᵥ a) k‖ - ‖a k‖), norm_nonneg ((S *ᵥ a) k - a k),
      norm_nonneg ((S *ᵥ a) k), norm_nonneg (a k)]
  calc ∑ k, ‖((S - 1) *ᵥ a) k‖ ^ 2 ≤ ∑ k, (2 * ‖(S *ᵥ a) k‖ ^ 2 + 2 * ‖a k‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => h k
    _ = 2 * (∑ k, ‖(S *ᵥ a) k‖ ^ 2) + 2 * (∑ k, ‖a k‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ j, ‖a j‖ ^ 2 := by rw [egt_unitary_norm hS]; ring

/-- The commutator bound of §41.1.5 [step:SH3]: for a symmetric `B` with `‖B a‖² ≤ 4 ‖a‖²`,
`Σ_ik (x_i − x_k)² |(B diag(δ) B)_ik|² ≤ 16 Σ_j |δ_j|² Σ_k |B_jk|² (x_j − x_k)²`. -/
private theorem egt_core (B : Matrix ι ι ℂ)
    (hB : ∀ a : ι → ℂ, ∑ k, ‖(B *ᵥ a) k‖ ^ 2 ≤ 4 * ∑ j, ‖a j‖ ^ 2)
    (hsym : ∀ i j, B i j = B j i) (δ : ι → ℂ) (x : ι → ℝ) :
    ∑ i, ∑ k, (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2 ≤
      16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
  -- entries of `B diag(δ) B`
  have hU : ∀ i k, (B * Matrix.diagonal δ * B) i k = ∑ j, B i j * δ j * B j k := fun i k => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
  set P : ι → ι → ℂ := fun i k => ∑ j, ((x i - x j : ℝ) : ℂ) * B i j * δ j * B j k with hP
  set Q : ι → ι → ℂ := fun i k => ∑ j, B i j * δ j * ((x j - x k : ℝ) : ℂ) * B j k with hQ
  have hPQ : ∀ i k, (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2 ≤
      2 * ‖P i k‖ ^ 2 + 2 * ‖Q i k‖ ^ 2 := fun i k => by
    have h1 : ((x i - x k : ℝ) : ℂ) * (B * Matrix.diagonal δ * B) i k = P i k + Q i k := by
      rw [hU, Finset.mul_sum, hP, hQ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have h2 : (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2 =
        ‖P i k + Q i k‖ ^ 2 := by
      rw [← h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h2]
    have h3 := norm_add_le (P i k) (Q i k)
    have h4 : 0 ≤ ‖P i k + Q i k‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖P i k‖ - ‖Q i k‖), norm_nonneg (P i k), norm_nonneg (Q i k)]
  -- first part
  have hPsum : ∀ i, ∑ k, ‖P i k‖ ^ 2 ≤
      4 * ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2) := fun i => by
    set a : ι → ℂ := fun j => ((x i - x j : ℝ) : ℂ) * B i j * δ j with ha
    have e : ∀ k, P i k = (B *ᵥ a) k := fun k => by
      simp only [hP, Matrix.mulVec, dotProduct, ha]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j k]; ring
    simp_rw [e]
    refine (hB a).trans ?_
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs]; ring
  have hQsum : ∀ k, ∑ i, ‖Q i k‖ ^ 2 ≤
      4 * ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2) := fun k => by
    set b : ι → ℂ := fun j => δ j * ((x j - x k : ℝ) : ℂ) * B j k with hb
    have e : ∀ i, Q i k = (B *ᵥ b) i := fun i => by
      simp only [hQ, Matrix.mulVec, dotProduct, hb]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [e]
    refine (hB b).trans ?_
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs]; ring
  have hsym' : ∀ i j, ‖B i j‖ = ‖B j i‖ := fun i j => by rw [hsym i j]
  calc ∑ i, ∑ k, (x i - x k) ^ 2 * ‖(B * Matrix.diagonal δ * B) i k‖ ^ 2
      ≤ ∑ i, ∑ k, (2 * ‖P i k‖ ^ 2 + 2 * ‖Q i k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hPQ i k
    _ = 2 * (∑ i, ∑ k, ‖P i k‖ ^ 2) + 2 * (∑ k, ∑ i, ‖Q i k‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i k => ‖Q i k‖ ^ 2)]
    _ ≤ 2 * (4 * ∑ i, ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2)) +
        2 * (4 * ∑ k, ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2)) := by
        have h1 : ∑ i, ∑ k, ‖P i k‖ ^ 2 ≤
            4 * ∑ i, ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hPsum i
        have h2 : ∑ k, ∑ i, ‖Q i k‖ ^ 2 ≤
            4 * ∑ k, ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hQsum k
        linarith
    _ = 16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
        have h1 : ∑ i, ∑ j, ‖δ j‖ ^ 2 * (‖B i j‖ ^ 2 * (x i - x j) ^ 2) =
            ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsym' i j]; ring
        have h2 : ∑ k, ∑ j, ‖δ j‖ ^ 2 * (‖B j k‖ ^ 2 * (x j - x k) ^ 2) =
            ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖B j k‖ ^ 2 * (x j - x k) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
        rw [h1, h2]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- Real coordinates of vector data: `|X_i − X_k|² = Σ_c (x^c_i − x^c_k)²`. -/
private theorem egt_coords [Finite ι] (X : ι → F) :
    ∃ (n : ℕ) (x : Fin n → ι → ℝ), ∀ i k, ‖X i - X k‖ ^ 2 = ∑ c, (x c i - x c k) ^ 2 := by
  let E : Submodule ℝ F := Submodule.span ℝ (Set.range X)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  let b := stdOrthonormalBasis ℝ E
  have hX : ∀ i, X i ∈ E := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℝ E, fun c i => inner ℝ (b c : F) (X i), fun i k => ?_⟩
  have h := b.sum_sq_norm_inner_right (⟨X i - X k, E.sub_mem (hX i) (hX k)⟩ : E)
  rw [← Submodule.norm_coe] at h
  simp only [Submodule.coe_inner, Real.norm_eq_abs, sq_abs, inner_sub_right] at h
  exact h.symm

/-- §41.1.5 with the constant `16(|C₀| + 1)`: with `U₀ = B[ωμ]B`,
`Σ_ik r_ik² |(U₀)_ik|² ≤ 16(|C₀| + 1) Σ_j ω_j |μ_j| d_j` for `0 ≤ ω ≤ 1`, `|μ| ≤ C₀`. -/
private theorem egt_signed (C₀ : ℝ) (S : Matrix ι ι ℂ) (hS : S ∈ unitaryGroup ι ℂ)
    (hsym : Sᵀ = S) (ω : ι → ℝ) (μ : ι → ℂ) (hω : ∀ j, 0 ≤ ω j ∧ ω j ≤ 1)
    (hμ : ∀ j, ‖μ j‖ ≤ C₀) (X : ι → F) :
    ∑ i, ∑ k, ‖X i - X k‖ ^ 2 *
        ‖((S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)) i k‖ ^ 2 ≤
      16 * (|C₀| + 1) * ∑ j, ω j * ‖μ j‖ * rowEn (scatW S) X j := by
  set δ : ι → ℂ := fun j => (ω j : ℂ) * μ j with hδ
  have hBt : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hsym, Matrix.transpose_one]
  have hBsym : ∀ i j, (S - 1) i j = (S - 1) j i := fun i j => by
    have := congrFun (congrFun hBt j) i; simpa using this
  have hscal : ∀ x : ι → ℝ, ∑ i, ∑ k, (x i - x k) ^ 2 *
      ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2 ≤
        16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖(S - 1) j k‖ ^ 2 * (x j - x k) ^ 2 :=
    fun x => egt_core (S - 1) (egt_B_bound hS) hBsym δ x
  obtain ⟨n, x, hx⟩ := egt_coords X
  have hrow : ∀ j, ∑ c, ∑ k, ‖(S - 1) j k‖ ^ 2 * (x c j - x c k) ^ 2 =
      rowEn (scatW S) X j := fun j => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← hx j k]; rfl
  have hδ2 : ∀ j, ‖δ j‖ ^ 2 ≤ (|C₀| + 1) * (ω j * ‖μ j‖) := fun j => by
    have h0 := hω j
    have hm := hμ j
    have hm0 : 0 ≤ ‖μ j‖ := norm_nonneg _
    have e : ‖δ j‖ ^ 2 = ω j ^ 2 * ‖μ j‖ ^ 2 := by
      simp only [hδ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0.1]
      ring
    rw [e]
    have h1 : ‖μ j‖ ≤ |C₀| + 1 := by linarith [le_abs_self C₀]
    have h2 : ω j ^ 2 ≤ ω j := by nlinarith [h0.1, h0.2]
    have h3 : ‖μ j‖ ^ 2 ≤ (|C₀| + 1) * ‖μ j‖ := by nlinarith
    calc ω j ^ 2 * ‖μ j‖ ^ 2 ≤ ω j * ((|C₀| + 1) * ‖μ j‖) :=
          mul_le_mul h2 h3 (sq_nonneg _) h0.1
      _ = (|C₀| + 1) * (ω j * ‖μ j‖) := by ring
  have hd0 : ∀ j, 0 ≤ rowEn (scatW S) X j := fun j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∑ i, ∑ k, ‖X i - X k‖ ^ 2 *
          ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2
      = ∑ c, ∑ i, ∑ k, (x c i - x c k) ^ 2 *
          ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2 := by
        simp_rw [hx, Finset.sum_mul]
        calc _ = ∑ i, ∑ c, ∑ k, (x c i - x c k) ^ 2 *
              ‖((S - 1) * Matrix.diagonal δ * (S - 1)) i k‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ ≤ ∑ c, 16 * ∑ j, ‖δ j‖ ^ 2 * ∑ k, ‖(S - 1) j k‖ ^ 2 * (x c j - x c k) ^ 2 :=
        Finset.sum_le_sum fun c _ => hscal (x c)
    _ = 16 * ∑ j, ‖δ j‖ ^ 2 * rowEn (scatW S) X j := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, hrow j]
    _ ≤ 16 * ∑ j, (|C₀| + 1) * (ω j * ‖μ j‖) * rowEn (scatW S) X j := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ2 j) (hd0 j)
    _ = 16 * (|C₀| + 1) * ∑ j, ω j * ‖μ j‖ * rowEn (scatW S) X j := by
        rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

end TriangleCopy

/-! ### The logarithmic weight `L` and the derivative of `F_H` (§41.1.3) -/

section Reals

/-- `L(q) = log(1 + A h(q))` with `h(q) = q/(1 + q)`. -/
private theorem eg_logL_h (A q : ℝ) : logL A q = Real.log (1 + A * (q / (1 + q))) := by
  unfold logL; rw [mul_div_assoc]

/-- `L ≥ 0` on `[0, ∞)`. -/
private theorem eg_logL_nonneg {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) : 0 ≤ logL A q := by
  unfold logL
  have : 0 ≤ A * q / (1 + q) := by positivity
  exact Real.log_nonneg (by linarith)

/-- `L ≤ log(1 + A)` on `[0, ∞)`. -/
private theorem eg_logL_le {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) : logL A q ≤ Real.log (1 + A) := by
  rw [eg_logL_h]
  have h1 : q / (1 + q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h0 : 0 ≤ q / (1 + q) := by positivity
  exact Real.log_le_log (by nlinarith) (by nlinarith)

/-- `ℓ = log(2 + A) ≥ 1` for `A ≥ 1`. -/
private theorem eg_ell_ge {A : ℝ} (hA : 1 ≤ A) : 1 ≤ Real.log (2 + A) := by
  rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9
  linarith

/-- `log(1 + A) ≤ ℓ`. -/
private theorem eg_log_le_ell {A : ℝ} (hA : 0 ≤ A) : Real.log (1 + A) ≤ Real.log (2 + A) :=
  Real.log_le_log (by linarith) (by linarith)

/-- `0 ≤ F_H'(x) ≤ log(1 + A) + 1` for `x ≥ 0`, `H ≥ 0`: `F_H'(x) = L(x/H) + λ₁(x/H)` with
`0 ≤ λ₁ < 1`, and `F_0 ≡ 0`. -/
private theorem eg_deriv_entryF {A H x : ℝ} (hA : 0 < A) (hH : 0 ≤ H) (hx : 0 ≤ x) :
    0 ≤ deriv (entryF A H) x ∧ deriv (entryF A H) x ≤ Real.log (1 + A) + 1 := by
  have hl0 : 0 ≤ Real.log (1 + A) := Real.log_nonneg (by linarith)
  rcases hH.eq_or_lt with rfl | hH
  · have h0 : entryF A 0 = fun _ => 0 := by
      funext t; simp [entryF, logL]
    rw [h0, deriv_const]; exact ⟨le_rfl, by linarith⟩
  · set q := x / H with hqdef
    have hq : 0 ≤ q := div_nonneg hx hH.le
    have hq1 : 0 < 1 + q := by linarith
    set g : ℝ → ℝ := fun t => 1 + A * (t / H) / (1 + t / H) with hgdef
    have hgx : g x = 1 + A * q / (1 + q) := rfl
    have hgpos : 0 < g x := by rw [hgx]; positivity
    have hden : (1 + x / H) ≠ 0 := by rw [← hqdef]; linarith
    have hd1 : HasDerivAt (fun t => A * (t / H)) (A * (1 / H)) x :=
      ((hasDerivAt_id x).div_const H).const_mul A
    have hd2 : HasDerivAt (fun t => 1 + t / H) (1 / H) x :=
      ((hasDerivAt_id x).div_const H).const_add 1
    have hg : HasDerivAt g ((A * (1 / H) * (1 + x / H) - A * (x / H) * (1 / H)) /
        (1 + x / H) ^ 2) x := (hd1.div hd2 hden).const_add 1
    have hF : entryF A H = fun t => t * Real.log (g t) := by
      funext t; simp only [entryF, logL, hgdef]
    have hD := (hasDerivAt_id' x).mul (hg.log hgpos.ne')
    rw [hF, show (fun t => t * Real.log (g t)) = ((fun x => x) * fun y => Real.log (g y)) from rfl,
      hD.deriv]
    have hlog : Real.log (g x) = logL A q := rfl
    have hL0 := eg_logL_nonneg hA.le hq
    have hL1 := eg_logL_le hA.le hq
    have e : x * ((A * (1 / H) * (1 + x / H) - A * (x / H) * (1 / H)) / (1 + x / H) ^ 2 / g x) =
        A * q / ((1 + q) * (1 + q + A * q)) := by
      rw [hgx, ← hqdef]
      have hx' : x = q * H := by rw [hqdef]; field_simp
      rw [hx']; field_simp; ring
    rw [hlog, one_mul, e]
    have h2 : 0 ≤ A * q / ((1 + q) * (1 + q + A * q)) := by positivity
    have h3 : A * q / ((1 + q) * (1 + q + A * q)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [mul_nonneg hA.le hq]
    exact ⟨by linarith, by linarith⟩

/-- `0 ≤ F_H' ≤ 2ℓ` for `A ≥ 1`. -/
private theorem eg_deriv_entryF_le {A H x : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H) (hx : 0 ≤ x) :
    0 ≤ deriv (entryF A H) x ∧ deriv (entryF A H) x ≤ 2 * Real.log (2 + A) := by
  obtain ⟨h0, h1⟩ := eg_deriv_entryF (A := A) (H := H) (x := x) (by linarith) hH hx
  have h2 := eg_ell_ge hA
  have h3 := eg_log_le_ell (by linarith : (0 : ℝ) ≤ A)
  exact ⟨h0, by linarith⟩

end Reals

/-! ### Entries of a symmetric unitary matrix -/

section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem eg_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

private theorem eg_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => eg_W_nonneg S i k

private theorem eg_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => eg_W_nonneg S i k)
    (Finset.mem_univ k)

private theorem eg_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (eg_W_nonneg S i k) (eg_alpha_nonneg S i)

private theorem eg_Q_nonneg (S : Matrix ι ι ℂ) (j i k : ι) :
    0 ≤ scatAlpha S j * scatP S j i * scatP S j k :=
  mul_nonneg (mul_nonneg (eg_alpha_nonneg S j) (eg_P_nonneg S j i)) (eg_P_nonneg S j k)

/-- `α_j P_ji = W_ji`, also when `α_j = 0`. -/
private theorem eg_alphaP (S : Matrix ι ι ℂ) (j i : ι) :
    scatAlpha S j * scatP S j i = scatW S j i := by
  by_cases h : scatAlpha S j = 0
  · have : scatW S j i = 0 := le_antisymm (h ▸ eg_W_le_alpha S j i) (eg_W_nonneg S j i)
    rw [h, this, zero_mul]
  · unfold scatP; field_simp

/-- `Σ_k P_jk = 1` when `α_j ≠ 0`. -/
private theorem eg_sumP (S : Matrix ι ι ℂ) {j : ι} (h : scatAlpha S j ≠ 0) :
    ∑ k, scatP S j k = 1 := by
  unfold scatP; rw [← Finset.sum_div]; exact div_self h

/-- A vanishing `α_j` kills the row `j` of `B`. -/
private theorem eg_row_zero {S : Matrix ι ι ℂ} {j : ι} (h : scatAlpha S j = 0) (k : ι) :
    (S - 1) j k = 0 := by
  have h1 := eg_W_le_alpha S j k
  have h0 := eg_W_nonneg S j k
  have h2 : scatW S j k = 0 := by linarith
  unfold scatW at h2
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

omit [Fintype ι] in
/-- `B` is symmetric for symmetric `S`. -/
private theorem eg_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) i k = (S - 1) k i := by
  have hBt : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hsym, Matrix.transpose_one]
  have := congrFun (congrFun hBt k) i; simpa using this

omit [Fintype ι] in
private theorem eg_W_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW; rw [eg_B_symm hsym i k]

/-- `‖B_ik‖ ≤ 2` for unitary `S`. -/
private theorem eg_B_le_two {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    ‖(S - 1) i k‖ ≤ 2 := by
  classical
  have h1 := entry_norm_bound_of_unitary hS i k
  rw [Matrix.sub_apply]
  have h2 : ‖(1 : Matrix ι ι ℂ) i k‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  linarith [norm_sub_le (S i k) ((1 : Matrix ι ι ℂ) i k)]

/-- `W_ik ≤ 4` for unitary `S`. -/
private theorem eg_W_le_four {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    scatW S i k ≤ 4 := by
  unfold scatW; have := eg_B_le_two hS i k
  have := norm_nonneg ((S - 1) i k); nlinarith

private theorem eg_q_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k :=
  div_nonneg (eg_W_nonneg S i k) (mul_nonneg (eg_alpha_nonneg S i) (eg_alpha_nonneg S k))

private theorem eg_h_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wH (scatW S) i k :=
  div_nonneg (eg_q_nonneg S i k) (by linarith [eg_q_nonneg S i k])

private theorem eg_h_le_one (S : Matrix ι ι ℂ) (i k : ι) : wH (scatW S) i k ≤ 1 :=
  egt_h_le_one (eg_W_nonneg S) i k

omit [Fintype ι] in
private theorem eg_q_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) [Fintype ι] :
    wQ (scatW S) i k = wQ (scatW S) k i := by
  unfold wQ; rw [eg_W_symm hsym i k, mul_comm]

omit [Fintype ι] in
private theorem eg_h_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) [Fintype ι] :
    wH (scatW S) i k = wH (scatW S) k i := by
  unfold wH; rw [eg_q_symm hsym i k]

/-- `h_ik > 0` when `W_ik > 0`. -/
private theorem eg_h_pos {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {i k : ι} (h : 0 < scatW S i k) :
    0 < wH (scatW S) i k := by
  have hi : 0 < scatAlpha S i := lt_of_lt_of_le h (eg_W_le_alpha S i k)
  have hk : 0 < scatAlpha S k :=
    lt_of_lt_of_le (by rw [eg_W_symm hsym]; exact h) (eg_W_le_alpha S k i)
  have hq : 0 < wQ (scatW S) i k := div_pos h (mul_pos hi hk)
  exact div_pos hq (by linarith)

/-- `Σ_j α_j q_ij ≤ 1` for symmetric `S`. -/
private theorem eg_sum_alpha_q {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i : ι) :
    ∑ j, scatAlpha S j * wQ (scatW S) i j ≤ 1 := by
  simp only [eg_q_symm hsym i]
  exact egt_sum_alpha_q (eg_W_nonneg S) (fun a b => eg_W_symm hsym a b) i

/-- `ϖ = 1 − |b₀|² = p σ_row` for unitary `S`. -/
private theorem eg_aperture {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (p : ℝ) (j : ι) :
    closeAperture (closeB0 S p j) = p * closeRowSigma S p j := by
  have hα := scatAlpha_eq hS j
  unfold closeAperture closeB0 closeRowSigma scatW
  rw [hα, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

/-- `(1 − p) α_j ≤ σ_row ≤ α_j` for `p ≥ 0`. -/
private theorem eg_sigma_bounds (S : Matrix ι ι ℂ) {p : ℝ} (hp0 : 0 ≤ p) (j : ι) :
    (1 - p) * scatAlpha S j ≤ closeRowSigma S p j ∧ closeRowSigma S p j ≤ scatAlpha S j := by
  have h1 := eg_W_le_alpha S j j
  have h0 := eg_W_nonneg S j j
  unfold closeRowSigma
  constructor <;> nlinarith [mul_nonneg hp0 h0, mul_nonneg hp0 (sub_nonneg.2 h1)]

omit [Fintype ι] in
/-- With row and column `j` of `B` zero the closure at `j` changes nothing: `B' = B`. -/
private theorem eg_closeNew_zero {S : Matrix ι ι ℂ} {j : ι} (hr : ∀ k, (S - 1) j k = 0)
    (hc : ∀ k, (S - 1) k j = 0) (p : ℝ) (z : ℂ) : closeNew S p j z = S - 1 := by
  ext k l; unfold closeNew closeAggregate; rw [hr l, mul_zero, add_zero]
  by_cases hk : k = j
  · subst hk; rw [hr l]; simp
  · by_cases hl : l = j
    · subst hl; rw [hc k]; simp
    · simp [hk, hl]

end Entries
/-! ### The closure identity (37.4) for `τ ≥ 0` -/

section Closing

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- Closing the copy `(i, k₀)` leaves `n_x` unchanged at every `x ≠ i`. -/
private theorem eg_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount; congr 1; ext k; simp [h]

omit [NeZero N] in
/-- Closing the open copy `(i, k₀)` lowers `n_i` by one. -/
private theorem eg_openCount_self {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]; exact Finset.card_erase_add_one (by simpa using ha)

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem eg_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT; rw [eg_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- `t_i` drops by `β` at the closure of the open copy `(i, k₀)`. -/
private theorem eg_copyT_self {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) :
    copyT τ (insert (i, k₀) A) i = copyT τ A i - copyBeta τ ncp := by
  unfold copyT
  have h : (openCount A i : ℝ) = (openCount (insert (i, k₀) A) i : ℝ) + 1 := by
    exact_mod_cast (eg_openCount_self ha).symm
  rw [h]; ring

omit [NeZero N] in
/-- The shift sum at `x` gains the term `σ_i y_{(i,k₀)}` exactly at `x = i`. -/
private theorem eg_shift_insert {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (x : Site N) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if x = i then σ i * y (i, k₀) else 0 := by
  have hk : ∀ k : Fin ncp, (if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if k = k₀ then (if x = i then σ x * y (x, k) else 0) else 0 := fun k => by
    by_cases hx : x = i
    · subst hx
      by_cases hkk : k = k₀
      · subst hkk
        simp [ha]
      · simp [hkk]
    · simp [hx]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

omit [NeZero N] in
/-- The argument after the closure of `(i, k₀)` is the argument before it plus `w e_i e_iᵀ`,
`w = σ_i y + iσ_iβ`: the removal of the strength `σ_iβ` and the shift at `i`
(Section 37.2.1, below (37.4)). -/
private theorem eg_scatArg_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 =
      scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
        ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
          Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0) := by
  ext x x'
  by_cases hxx : x = x'
  · subst hxx
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      eg_shift_insert (σ := σ) ha y x]
    by_cases hx : x = i
    · subst hx
      rw [eg_copyT_self ha]; simp only [ite_true]; push_cast; ring
    · rw [eg_copyT_of_ne k₀ hx]
      simp only [hx, ite_false]; push_cast; ring
  · simp [scatArg, physHam, hxx]

/-- The entries of `S − I = 2i U G U`. -/
private theorem eg_scatMatrix_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The entries of `S = I + 2i U G U`. -/
private theorem eg_scatMatrix_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    scatMatrix H a E 0 k l = (1 : Matrix (Site N) (Site N) ℂ) k l +
      2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) * scatResolvent H a E 0 k l *
        ((Real.sqrt (a l) : ℝ) : ℂ) := by
  rw [← eg_scatMatrix_sub_one, Matrix.sub_apply]; ring

/-- The phase identity below (37.4), `1 − (1 + 2ib_0G_ii)z = −2ib_0(1 + wG_ii)/(y_0 − ib_0)`
in units of `σ_i`, and the resulting form `γ = iw/(2b_0(1 + wG_ii))` of `γ = z/(1 − bz)`. -/
private theorem eg_gamma (s β y g : ℂ) (hy : y - β * Complex.I ≠ 0)
    (hd : 1 - (y + β * Complex.I) / (y - β * Complex.I) * (1 + 2 * Complex.I * (s * β) * g) ≠ 0) :
    1 + (s * y + s * β * Complex.I) * g ≠ 0 ∧
      4 * (s * β) * closeGamma (1 + 2 * Complex.I * (s * β) * g)
          ((y + β * Complex.I) / (y - β * Complex.I)) * (1 + (s * y + s * β * Complex.I) * g) =
        2 * Complex.I * (s * y + s * β * Complex.I) := by
  have hz : (y + β * Complex.I) / (y - β * Complex.I) * (y - β * Complex.I) =
      y + β * Complex.I := div_mul_cancel₀ _ hy
  have hkey : (1 - (y + β * Complex.I) / (y - β * Complex.I) *
      (1 + 2 * Complex.I * (s * β) * g)) * (y - β * Complex.I) =
      -2 * Complex.I * β * (1 + (s * y + s * β * Complex.I) * g) := by
    linear_combination (-(1 + 2 * Complex.I * (s * β) * g)) * hz
  have hw : 1 + (s * y + s * β * Complex.I) * g ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hkey; exact mul_ne_zero hd hy hkey
  refine ⟨hw, ?_⟩
  have hd' : 1 - (1 + 2 * Complex.I * (s * β) * g) * ((y + β * Complex.I) / (y - β * Complex.I))
      ≠ 0 := by rwa [mul_comm]
  unfold closeGamma
  set z := (y + β * Complex.I) / (y - β * Complex.I) with hzdef
  set D := 1 - (1 + 2 * Complex.I * (s * β) * g) * z with hDdef
  set W := 1 + (s * y + s * β * Complex.I) * g with hWdef
  have hDK : D * (y - β * Complex.I) = -2 * Complex.I * β * W := by
    rw [← hkey, hDdef]; ring
  have hγK : z / D * (-2 * Complex.I * β * W) = y + β * Complex.I := by
    rw [← hDK, ← mul_assoc, div_mul_cancel₀ _ hd', hz]
  linear_combination (2 * Complex.I * s) * hγK + (4 * s * β * (z / D) * W) * Complex.I_mul_I

/-- The physical identity of (37.4) for `τ ≥ 0`: removing strength `σ_iβ` and adding the shift
`σ_i y` is the aggregate update with `p = p_i` and `γ = z/(1 − bz)`. -/
private theorem eg_insert {H : Matrix (Site N) (Site N) ℝ}
    {σ : Site N → ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hβ : 0 < copyBeta τ ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (hσi : 0 < σ i)
    (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (E : ℝ)
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det)
    (hd : 1 - closePhase (copyBeta τ ncp) (y (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0) :
    IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
        (physAbsorb σ τ (insert (i, k₀) A)) E 0).det ∧
      physCopyState H σ τ (insert (i, k₀) A) y E =
        1 + closeAggregate (physCopyState H σ τ A y E) (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)
            (closePhase (copyBeta τ ncp) (y (i, k₀)))) := by
  have ht : 0 < copyT τ A i := by
    have hn : (1 : ℝ) ≤ openCount A i := by
      have := eg_openCount_self ha
      exact_mod_cast (by omega : 1 ≤ openCount A i)
    unfold copyT; nlinarith
  -- the strengths before and after the closure
  have hai : 0 < physAbsorb σ τ A i := mul_pos hσi ht
  have hpa : copyP τ A i * physAbsorb σ τ A i = σ i * copyBeta τ ncp := by
    unfold copyP physAbsorb; field_simp
  have ha'i : physAbsorb σ τ (insert (i, k₀) A) i = physAbsorb σ τ A i * (1 - copyP τ A i) := by
    unfold physAbsorb copyP; rw [eg_copyT_self ha]; field_simp
  have hsq : ∀ k, Real.sqrt (physAbsorb σ τ (insert (i, k₀) A) k) =
      (if k = i then Real.sqrt (1 - copyP τ A i) else 1) * Real.sqrt (physAbsorb σ τ A k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      rw [ha'i, Real.sqrt_mul hai.le, mul_comm]; simp
    · simp only [hk, ite_false, one_mul]
      unfold physAbsorb; rw [eg_copyT_of_ne k₀ hk]
  have hu : ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)
      = (physAbsorb σ τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hai.le]
  have hpa' : (copyP τ A i : ℂ) * (physAbsorb σ τ A i : ℂ) = (σ i : ℂ) * (copyBeta τ ncp : ℂ) := by
    exact_mod_cast hpa
  -- the resolvent before the closure
  set M := scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 with hMdef
  set G := M⁻¹ with hGdef
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv M hinv
  set g := G i i with hgdef
  have hB : ∀ k l, (physCopyState H σ τ A y E - 1) k l = 2 * Complex.I *
      ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) * G k l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) := fun k l => by
    rw [physCopyState, eg_scatMatrix_sub_one, scatResolvent_eq]
  have hb : 1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i =
      1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g := by
    rw [hB]
    linear_combination (2 * Complex.I * g * (copyP τ A i : ℂ)) * hu + (2 * Complex.I * g) * hpa'
  have hy : ((y (i, k₀) : ℝ) : ℂ) - (copyBeta τ ncp : ℂ) * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [hb] at hd ⊢
  obtain ⟨hw, hγ⟩ := eg_gamma (σ i : ℂ) (copyBeta τ ncp : ℂ) (y (i, k₀) : ℂ) g hy hd
  -- the resolvent after the closure, by the rank-one formula
  set w : ℂ := (σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I
    with hwdef
  set c : ℂ := w / (1 + w * g) with hcdef
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)
    with hPdef
  have hPG : ∀ X : Matrix (Site N) (Site N) ℂ, ∀ k l, (P * X) k l = if k = i then X k l else 0 := by
    intro X k l
    rw [hPdef, Matrix.diagonal_mul]
    split_ifs <;> simp
  have hGPG : ∀ k l, (G * (P * G)) k l = G k i * G i l := fun k l => by
    rw [Matrix.mul_apply]; simp only [hPG, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  have hPGPG : P * (G * (P * G)) = g • (P * G) := by
    ext k l; rw [hPG, hGPG, Matrix.smul_apply, hPG, smul_eq_mul]
    split_ifs with hk
    · subst hk; rfl
    · simp
  have hc : w - c - w * c * g = 0 := by
    rw [hcdef]; field_simp; ring
  set G' := G - c • (G * (P * G)) with hG'def
  have hM'G' : scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 *
      G' = 1 := by
    rw [eg_scatArg_insert ha y E, ← hMdef, ← hwdef, ← hPdef, hG'def]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc M G (P * G), hMG, Matrix.one_mul, hPGPG]
    calc _ = 1 + (w - c - w * c * g) • (P * G) := by module
      _ = 1 := by rw [hc, zero_smul, add_zero]
  have hres : scatResolvent (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A))
      E 0 = G' := by
    rw [scatResolvent_eq]; exact Matrix.inv_eq_right_inv hM'G'
  have hG' : ∀ k l, G' k l = G k l - c * G k i * G i l := fun k l => by
    rw [hG'def, Matrix.sub_apply, Matrix.smul_apply, hGPG, smul_eq_mul]
    ring
  refine ⟨Matrix.isUnit_det_of_right_inverse hM'G', ?_⟩
  -- the entries of the state after the closure
  set γ := closeGamma (1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g)
    (closePhase (copyBeta τ ncp) (y (i, k₀))) with hγdef
  have hcγ : 2 * Complex.I * c = 4 * (copyP τ A i : ℂ) * γ *
      (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) *
        ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)) := by
    refine mul_right_cancel₀ hw ?_
    rw [hu, hcdef, mul_div_assoc', div_mul_cancel₀ _ hw]
    have h1 : 4 * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * γ * (1 + w * g) = 2 * Complex.I * w := hγ
    linear_combination (-1 : ℂ) * h1 + (-(4 * γ * (1 + w * g))) * hpa'
  ext k l
  rw [physCopyState, eg_scatMatrix_apply, hres, hG', Matrix.add_apply]
  simp only [closeAggregate]
  rw [hB, hB, hB, hsq k, hsq l, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize ((if k = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ek
  generalize ((if l = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = El
  generalize ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) = uk at hcγ ⊢
  linear_combination (-(Ek * El * uk * G k i * G i l * ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ)))
      * hcγ + (-(4 * (copyP τ A i : ℂ) * γ * Ek * El * uk * G k i * G i l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) *
        (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ))))
      * Complex.I_mul_I

end Closing
/-! ### Singular arguments and decoupled sites under a closure -/

section Singular

variable {N : ℕ} [NeZero N] {ncp : ℕ}

/-- The torus Hamiltonian after closures is symmetric (§37.2.1). -/
private theorem eg_physHam_symm (v σ' : Site N → ℝ)
    (A : Finset (Site N × Fin ncp)) (y : Site N × Fin ncp → ℝ) :
    (physHam (torusHam N v) σ' A y)ᵀ = physHam (torusHam N v) σ' A y := by
  have hhop : ((hopping N).map Complex.re)ᵀ = (hopping N).map Complex.re := by
    ext x y
    have h₁ : ∀ e : Site N, (x = y + e) ↔ (y = x - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site N, (x = y - e) ↔ (y = x + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [Matrix.transpose_apply, Matrix.map_apply, hopping, Matrix.of_apply, h₁, h₂]
    ring_nf
  simp only [physHam, torusHam, Matrix.transpose_add, hhop, Matrix.diagonal_transpose]

/-- A singular argument gives `S = 1`. -/
private theorem eg_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

/-- A kernel vector `φ` of a singular argument with real symmetric `H` and `a ≥ 0` has
`a_x |φ_x|² = 0` at every site (the imaginary part of `⟨φ, Mφ⟩`). -/
private theorem eg_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ φ : Site N → ℂ, φ ≠ 0 ∧ scatArg H a E 0 *ᵥ φ = 0 ∧ ∀ x, a x * ‖φ x‖ ^ 2 = 0 := by
  have hdet : (scatArg H a E 0).det = 0 := by
    by_contra hne; exact h (isUnit_iff_ne_zero.2 hne)
  obtain ⟨φ, hφ, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨φ, hφ, hM, ?_⟩
  have hMeq : scatArg H a E 0 = H.map (fun t => (t : ℂ)) -
      Matrix.diagonal (fun x => (E : ℂ) + Complex.I * (a x : ℂ)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [scatArg]; ring
    · simp [scatArg, hxy]
  rw [hMeq, Matrix.sub_mulVec, sub_eq_zero] at hM
  set T : ℂ := ∑ x, ∑ y, (H x y : ℂ) * (starRingEnd ℂ (φ x) * φ y) with hT
  have hTr : starRingEnd ℂ T = T := by
    simp only [hT, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have : H v u = H u v := by
      have := congrFun (congrFun hH u) v; simpa using this
    rw [this]; ring
  have hTim : T.im = 0 := Complex.conj_eq_iff_im.1 hTr
  have hsum : T = ∑ x, ((E : ℂ) + Complex.I * (a x : ℂ)) * ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hT]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := congrFun hM x
    rw [Matrix.mulVec_diagonal] at hx
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hx
    have e1 : ∑ y, (H x y : ℂ) * (starRingEnd ℂ (φ x) * φ y) =
        starRingEnd ℂ (φ x) * ∑ y, (H x y : ℂ) * φ y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [e1, hx, Complex.ofReal_pow, ← Complex.conj_mul']; ring
  have him : ∑ x, a x * ‖φ x‖ ^ 2 = 0 := by
    have h1 := congrArg Complex.im hsum
    rw [hTim, Complex.im_sum] at h1; rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; simp
  intro x
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)).1 him x
    (Finset.mem_univ x)

omit [NeZero N] in
/-- The shifts of the open copies do not enter `Ĥ`. -/
private theorem eg_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    (A : Finset (Site N × Fin ncp)) {y y' : Site N × Fin ncp → ℝ} (h : ∀ l ∈ A, y l = y' l) :
    physHam H σ A y = physHam H σ A y' := by
  unfold physHam; congr 1; congr 1; funext x
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [h _ hk]
  · rfl

/-- A closure at a site of zero strength changes neither `Ĥ` nor the absorption. -/
private theorem eg_close_decoupled {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (hσ : σ i = 0) (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) y E = physCopyState H σ τ A y E := by
  have h1 : physHam H σ (insert (i, k₀) A) y = physHam H σ A y := by
    unfold physHam; congr 1; congr 1; funext x; rw [eg_shift_insert ha y x]
    split_ifs with hx
    · subst hx; rw [hσ]; simp
    · simp
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x; unfold physAbsorb
    by_cases hx : x = i
    · subst hx; rw [hσ]; simp
    · rw [eg_copyT_of_ne k₀ hx]
  unfold physCopyState; rw [h1, h2]

/-- A singular argument stays singular after the closure of an open copy at a site with
`t_i > 0`, for real symmetric `Ĥ` and nonnegative strengths. -/
private theorem eg_singular_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) (hH : (physHam H σ A y)ᵀ = physHam H σ A y)
    (hσ : ∀ x, 0 ≤ σ x) (hT : ∀ x, 0 ≤ copyT τ A x) (hti : 0 < copyT τ A i)
    (h : ¬ IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
      (physAbsorb σ τ (insert (i, k₀) A)) E 0).det := by
  obtain ⟨φ, hφ, hM, ha0⟩ := eg_kernel (a := physAbsorb σ τ A) hH
    (fun x => mul_nonneg (hσ x) (hT x)) E h
  have hci : (σ i : ℂ) * φ i = 0 := by
    have h1 := ha0 i
    unfold physAbsorb at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [h3]; simp
      · exact absurd h3 hti.ne'
    · have : φ i = 0 := by
        have := (pow_eq_zero_iff two_ne_zero).1 h2
        exact norm_eq_zero.1 this
      rw [this, mul_zero]
  rw [eg_scatArg_insert ha y E]
  intro hu
  have hdet : (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
      ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
        Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨φ, hφ, ?_⟩
    rw [Matrix.add_mulVec, hM, zero_add, Matrix.smul_mulVec]; funext x
    rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, Pi.zero_apply]
    split_ifs with hx
    · subst hx
      linear_combination ((y (x, k₀) : ℂ) + (copyBeta τ ncp : ℂ) * Complex.I) * hci
    · simp
  rw [hdet] at hu; exact not_isUnit_zero hu

end Singular

/-! ### One closure of the experiment (37.4) -/

section ExperimentClosure

/-- The closed labels of `A ∪ {a}`. -/
private theorem eg_closed_insert (e : Experiment) (A : Finset (Fin e.m)) (a : Fin e.m) :
    e.closed (insert a A) = insert (e.lab.symm a) (e.closed A) := by
  unfold Experiment.closed; rw [Finset.map_insert]; rfl

/-- A label is closed iff its clock index is in `A`. -/
private theorem eg_mem_closed (e : Experiment) (A : Finset (Fin e.m)) (l : e.Lab) :
    l ∈ e.closed A ↔ e.lab l ∈ A := by
  unfold Experiment.closed; rw [Finset.mem_map_equiv]; simp

/-- `t_x ≥ 0` for `0 ≤ τ ≤ 1`. -/
private theorem eg_copyT_nonneg {ι : Type*} [DecidableEq ι] {ncp : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (ι × Fin ncp)) (x : ι) : 0 ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) * openCount A x :=
    mul_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- `closePhase β y ≠ 1` for `β > 0`. -/
private theorem eg_phase_ne_one {β : ℝ} (hβ : 0 < β) (y : ℝ) : closePhase β y ≠ 1 := by
  unfold closePhase
  have hne : ((y : ℂ) - β * Complex.I) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [Ne, div_eq_one_iff_eq hne]
  intro h
  have := congrArg Complex.im h; simp at this; linarith

/-- (37.4) at the open copy `a` with shift `z`, in every case: the state after the closure is
`1 + B'` with `B'` the aggregate update at `x = a.1`, `p = p_x`, phase `closePhase β z`. On a
singular argument both states are `1`; at a site of zero strength or zero row nothing changes. -/
private theorem eg_state_close (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    {A : Finset (Fin e.m)} (y : Fin e.m → ℝ) {a : Fin e.m} (ha : a ∉ A)
    (hp0 : 0 < copyP e.τ (e.closed A) (e.lab.symm a).1)
    (hp1 : copyP e.τ (e.closed A) (e.lab.symm a).1 < 1) (z : ℝ) :
    e.state w (insert a A) (Function.update y a z) =
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) (e.lab.symm a).1) (e.lab.symm a).1
        (closePhase (copyBeta e.τ e.ncp) z) := by
  set l := e.lab.symm a with hl
  set x := l.1 with hx
  have hlA : (x, l.2) ∉ e.closed A := by
    rw [eg_mem_closed, hl, Equiv.apply_symm_apply]; exact ha
  set yy : e.Lab → ℝ := Function.update y a z ∘ e.lab with hyy
  have hyyl : yy (x, l.2) = z := by
    change Function.update y a z (e.lab (x, l.2)) = z
    rw [show (x, l.2) = l from rfl, hl, Equiv.apply_symm_apply, Function.update_self]
  have hold : e.state w A y = physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) yy e.cc.E := by
    unfold Experiment.state physCopyState
    rw [eg_physHam_congr _ _ _ (y := y ∘ e.lab) (y' := yy)]
    intro l' hl'
    have hne : e.lab l' ≠ a := by
      intro h; rw [eg_mem_closed, h] at hl'; exact ha hl'
    simp [hyy, Function.update_of_ne hne]
  have hnew : e.state w (insert a A) (Function.update y a z) =
      physCopyState (torusHam e.N w.1) w.2 e.τ (insert (x, l.2) (e.closed A)) yy e.cc.E := by
    unfold Experiment.state; rw [eg_closed_insert]
  have hT := eg_copyT_nonneg hτ0 hτ1 (e.closed A)
  have htx : 0 < copyT e.τ (e.closed A) x := by
    have hn : (1 : ℝ) ≤ openCount (e.closed A) x := by
      have := eg_openCount_self hlA
      exact_mod_cast (by omega : 1 ≤ openCount (e.closed A) x)
    unfold copyT; nlinarith
  have hHs := eg_physHam_symm (ncp := e.ncp) w.1 w.2 (e.closed A) yy
  rw [hnew, hold]
  set S := physCopyState (torusHam e.N w.1) w.2 e.τ (e.closed A) yy e.cc.E with hSdef
  set p := copyP e.τ (e.closed A) x with hp
  by_cases hinv : IsUnit (scatArg (physHam (torusHam e.N w.1) w.2 (e.closed A) yy)
      (physAbsorb w.2 e.τ (e.closed A)) e.cc.E 0).det
  · -- the state before the closure is a symmetric unitary
    have hSu : S ∈ unitaryGroup (Site e.N) ℂ := by
      have := (Experiment.state_unitary e hτ0 hτ1 hw A y).1
      rwa [hold] at this
    rcases (hw x).eq_or_lt with hσ | hσ
    · -- zero strength: nothing changes, and row and column `x` of `B` vanish
      rw [eg_close_decoupled hlA hσ.symm]
      have hax : physAbsorb w.2 e.τ (e.closed A) x = 0 := by
        unfold physAbsorb; rw [← hσ, zero_mul]
      have hr : ∀ k, (S - 1) x k = 0 := fun k => by
        rw [hSdef, physCopyState, eg_scatMatrix_sub_one, hax]; simp
      have hc : ∀ k, (S - 1) k x = 0 := fun k => by
        rw [hSdef, physCopyState, eg_scatMatrix_sub_one, hax]; simp
      rw [eg_closeNew_zero hr hc]; abel
    · have hd : 1 - closePhase (copyBeta e.τ e.ncp) (yy (x, l.2)) *
          (1 + (copyP e.τ (e.closed A) x : ℂ) * (S - 1) x x) ≠ 0 := by
        rw [hyyl]
        have hap := eg_aperture hSu p x
        obtain ⟨hs1, -⟩ := eg_sigma_bounds S hp0.le x
        have hα0 := eg_alpha_nonneg S x
        by_cases hα : scatAlpha S x = 0
        · have hB : (S - 1) x x = 0 := eg_row_zero hα x
          rw [hB, mul_zero, add_zero, mul_one, sub_ne_zero]
          exact (eg_phase_ne_one hβ z).symm
        · have hσr : 0 < closeRowSigma S p x := by
            have : 0 < (1 - p) * scatAlpha S x :=
              mul_pos (by linarith) (lt_of_le_of_ne hα0 (Ne.symm hα))
            linarith
          have hb : ‖closeB0 S p x‖ < 1 := by
            have h1 : 0 < closeAperture (closeB0 S p x) := by rw [hap]; positivity
            unfold closeAperture at h1
            nlinarith [norm_nonneg (closeB0 S p x)]
          intro h0
          have h2 : closePhase (copyBeta e.τ e.ncp) z * closeB0 S p x = 1 := by
            rw [sub_eq_zero] at h0; exact h0.symm
          have h3 := congrArg norm h2
          rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h3
          linarith
      obtain ⟨-, hS'⟩ := eg_insert hτ0 hβ hσ hlA yy e.cc.E hinv hd
      rw [hS', hyyl]; rfl
  · -- singular: both states are `1`, and `B = 0`
    have hS1 : S = 1 := eg_scat_singular _ _ _ hinv
    have hnew1 := eg_scat_singular _ _ _ (eg_singular_insert hlA yy e.cc.E hHs hw hT htx hinv)
    change scatMatrix _ _ _ 0 = _; rw [hnew1]
    have hB : ∀ k k', (S - 1) k k' = 0 := fun k k' => by rw [hS1]; simp
    rw [eg_closeNew_zero (fun k => hB x k) (fun k => hB k x), hS1, sub_self, add_zero]

end ExperimentClosure
/-! ### The generator as a sum over the closing sites -/

section Generator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The terms `W'_ik L(q'_ik)` of a measurable family of unitary states are integrable
under a finite law: they lie in `[0, 4 log(1 + A)]`. -/
private theorem eg_term_integrable {A : ℝ} (hA : 0 ≤ A) {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ → Matrix ι ι ℂ} (hm : ∀ i k, Measurable fun z => M z i k)
    (hu : ∀ z, M z ∈ unitaryGroup ι ℂ) (i k : ι) :
    Integrable (fun z => scatW (M z) i k * logL A (wQ (scatW (M z)) i k)) ν := by
  have hW : ∀ i k, Measurable fun z => scatW (M z) i k := fun i k => by
    unfold scatW; simp only [Matrix.sub_apply]
    exact ((hm i k).sub measurable_const).norm.pow_const 2
  have hα : ∀ i, Measurable fun z => wAlpha (scatW (M z)) i := fun i =>
    Finset.measurable_sum _ fun k _ => hW i k
  have hq : Measurable fun z => wQ (scatW (M z)) i k :=
    (hW i k).div ((hα i).mul (hα k))
  have hL : Measurable fun z => logL A (wQ (scatW (M z)) i k) := by
    unfold logL
    exact Real.measurable_log.comp
      (measurable_const.add ((measurable_const.mul hq).div (measurable_const.add hq)))
  refine Integrable.of_bound ((hW i k).mul hL).aestronglyMeasurable (4 * Real.log (1 + A))
    (ae_of_all _ fun z => ?_)
  have h0 := eg_W_nonneg (M z) i k
  have h4 := eg_W_le_four (hu z) i k
  have hq0 := eg_q_nonneg (M z) i k
  have hL0 := eg_logL_nonneg hA hq0
  have hL1 := eg_logL_le hA hq0
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hL0)]
  exact mul_le_mul h4 hL1 hL0 (by norm_num)

/-- `∫ ℋ(S'(z)) = Σ_ik v_ik ∫ W'_ik L(q'_ik)`. -/
private theorem eg_int_entropy {A : ℝ} {ν : Measure ℝ} {M : ℝ → Matrix ι ι ℂ}
    (hint : ∀ i k, Integrable (fun z => scatW (M z) i k * logL A (wQ (scatW (M z)) i k)) ν)
    (V : ι → ι → ℝ) :
    ∫ z, entropyH A (M z) V ∂ν =
      ∑ i, ∑ k, V i k * ∫ z, scatW (M z) i k * logL A (wQ (scatW (M z)) i k) ∂ν := by
  have e : ∀ z, entropyH A (M z) V =
      ∑ i, ∑ k, V i k * (scatW (M z) i k * logL A (wQ (scatW (M z)) i k)) := fun z => by
    unfold entropyH
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint i k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- `ℋ` of a family whose terms are integrable is integrable. -/
private theorem eg_entropy_integrable {A : ℝ} {ν : Measure ℝ} {M : ℝ → Matrix ι ι ℂ}
    (hint : ∀ i k, Integrable (fun z => scatW (M z) i k * logL A (wQ (scatW (M z)) i k)) ν)
    (V : ι → ι → ℝ) : Integrable (fun z => entropyH A (M z) V) ν := by
  have e : (fun z => entropyH A (M z) V) =
      fun z => ∑ i, ∑ k, V i k * (scatW (M z) i k * logL A (wQ (scatW (M z)) i k)) := by
    funext z; unfold entropyH
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (hint i k).const_mul _

end Generator

section GeneratorExp

/-- Summing over the open copies: `Σ_{a ∉ A} f(x_a) = Σ_x n_x f(x)`. -/
private theorem eg_sum_open (e : Experiment) (A : Finset (Fin e.m)) (f : Site e.N → ℝ) :
    ∑ a ∈ Aᶜ, f (e.lab.symm a).1 = ∑ x, (openCount (e.closed A) x : ℝ) * f x := by
  have hc : Aᶜ = Finset.univ.filter (fun a => a ∉ A) := by ext; simp
  rw [hc, Finset.sum_filter, ← Equiv.sum_comp e.lab]
  simp only [Equiv.symm_apply_apply, ← eg_mem_closed]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The state after the closure of an open copy at `x` is measurable in the shift and unitary. -/
private theorem eg_close_meas (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    {A : Finset (Fin e.m)} (y : Fin e.m → ℝ) {a : Fin e.m} (ha : a ∉ A)
    (hp0 : 0 < copyP e.τ (e.closed A) (e.lab.symm a).1)
    (hp1 : copyP e.τ (e.closed A) (e.lab.symm a).1 < 1) :
    (∀ i k, Measurable fun z => (1 + closeNew (e.state w A y)
        (copyP e.τ (e.closed A) (e.lab.symm a).1) (e.lab.symm a).1
        (closePhase (copyBeta e.τ e.ncp) z)) i k) ∧
      ∀ z, 1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) (e.lab.symm a).1)
        (e.lab.symm a).1 (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ := by
  have h := eg_state_close e hτ0 hτ1 hβ hw y ha hp0 hp1
  refine ⟨fun i k => ?_, fun z => ?_⟩
  · have e2 : (fun z => (1 + closeNew (e.state w A y)
        (copyP e.τ (e.closed A) (e.lab.symm a).1) (e.lab.symm a).1
        (closePhase (copyBeta e.τ e.ncp) z)) i k) =
        fun z => e.state w (insert a A) (Function.update y a z) i k := funext fun z => by rw [h]
    rw [e2]
    have hmz : Measurable fun z : ℝ => ((w, Function.update y a z) : e.Sample × (Fin e.m → ℝ)) :=
      measurable_const.prodMk (measurable_update (a := a) y)
    have h2 := (Experiment.state_measurable e (insert a A) i k).comp hmz
    simpa only [Function.comp_def] using h2
  · rw [← h]
    exact (Experiment.state_unitary e hτ0 hτ1 hw _ _).1

/-- The generator of `ℋ(v)` with frozen weights is `Σ_x n_x (𝖤 ℋ(S'_x) − ℋ(S))`, with `S'_x`
the state after one closure at `x`. -/
private theorem eg_gen (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    [IsProbabilityMeasure e.shift] (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (hp : ∀ x, 0 < copyP e.τ (e.closed A) x ∧ copyP e.τ (e.closed A) x < 1)
    {Aₗ : ℝ} (hA : 0 ≤ Aₗ) (V : Site e.N → Site e.N → ℝ) :
    clockGen (fun _ => e.shift) (fun A' y' _ => entropyH Aₗ (e.state w A' y') V) A y 0 =
      ∑ x, (openCount (e.closed A) x : ℝ) *
        ((∫ z, entropyH Aₗ (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) x) x
            (closePhase (copyBeta e.τ e.ncp) z)) V ∂e.shift) - entropyH Aₗ (e.state w A y) V) := by
  unfold clockGen
  rw [← eg_sum_open e A (fun x => (∫ z, entropyH Aₗ (1 + closeNew (e.state w A y)
      (copyP e.τ (e.closed A) x) x (closePhase (copyBeta e.τ e.ncp) z)) V ∂e.shift) -
      entropyH Aₗ (e.state w A y) V)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_compl] at ha
  obtain ⟨hp0, hp1⟩ := hp (e.lab.symm a).1
  have h := eg_state_close e hτ0 hτ1 hβ hw y ha hp0 hp1
  obtain ⟨hm, hu⟩ := eg_close_meas e hτ0 hτ1 hβ hw y ha hp0 hp1
  simp_rw [h]
  rw [integral_sub (eg_entropy_integrable (eg_term_integrable hA hm hu) V) (integrable_const _),
    integral_const, probReal_univ, one_smul]

end GeneratorExp
/-! ### One closing site: (41.6) multiplied by `n_j v_ik` and summed (§43.2.3) -/

section Site

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L⁺ = log(1 + A(h_ik + h_ij h_jk)) ∈ [0, 2ℓ]` for `A ≥ 1`. -/
private theorem eg_Lp_bounds (S : Matrix ι ι ℂ) {A : ℝ} (hA : 1 ≤ A) (i j k : ι) :
    0 ≤ Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) ∧
      Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) ≤
        2 * Real.log (2 + A) := by
  have h1 := eg_h_nonneg S i k
  have h2 := eg_h_nonneg S i j
  have h3 := eg_h_nonneg S j k
  have h1' := eg_h_le_one S i k
  have h2' := eg_h_le_one S i j
  have h3' := eg_h_le_one S j k
  have hs0 : 0 ≤ wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k := by positivity
  have hs1 : wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k ≤ 2 := by nlinarith
  refine ⟨Real.log_nonneg (by nlinarith), ?_⟩
  rw [← Real.log_rpow (by linarith), Real.rpow_two]
  exact Real.log_le_log (by nlinarith) (by nlinarith)

/-- `|ν_iν_k − 1| |B_ik||B_ij||B_jk| ≤ 2p(1_{i=j}W_jk + 1_{k=j}W_ij)`. -/
private theorem eg_nu_corr {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j i k : ι) :
    |closeNu p j i * closeNu p j k - 1| *
        (‖(S - 1) i k‖ * ‖(S - 1) i j‖ * ‖(S - 1) j k‖) ≤
      2 * p * ((if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0)) := by
  have hjj := eg_B_le_two hS j j
  have n0 := norm_nonneg ((S - 1) j j)
  have nu_eq : ∀ x, closeNu p j x = if x = j then 1 - p else 1 := fun x => by
    unfold closeNu; split_ifs <;> ring
  rw [nu_eq i, nu_eq k]; unfold scatW
  by_cases hi : i = j <;> by_cases hk : k = j
  · rw [ite_eq_left hi, ite_eq_left hk, ite_eq_left hi, ite_eq_left hk, hi, hk]
    have e : |(1 - p) * (1 - p) - 1| = 2 * p - p ^ 2 := by
      rw [abs_of_nonpos (by nlinarith)]; ring
    rw [e]
    have h3 : ‖(S - 1) j j‖ * ‖(S - 1) j j‖ * ‖(S - 1) j j‖ ≤ 2 * ‖(S - 1) j j‖ ^ 2 := by
      nlinarith [sq_nonneg ‖(S - 1) j j‖]
    have h4 : 0 ≤ 2 * p - p ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    nlinarith [sq_nonneg ‖(S - 1) j j‖, mul_nonneg hp0 hp0,
      mul_nonneg (mul_nonneg hp0 hp0) (sq_nonneg ‖(S - 1) j j‖)]
  · rw [ite_eq_left hi, ite_eq_right hk, ite_eq_left hi, ite_eq_right hk, hi, mul_one, add_zero]
    rw [show 1 - p - 1 = -p by ring, abs_neg, abs_of_nonneg hp0]
    have n1 := norm_nonneg ((S - 1) j k)
    nlinarith [mul_le_mul_of_nonneg_left hjj (mul_nonneg hp0 (sq_nonneg ‖(S - 1) j k‖))]
  · rw [ite_eq_right hi, ite_eq_left hk, ite_eq_right hi, ite_eq_left hk, hk, one_mul, zero_add]
    rw [show 1 - p - 1 = -p by ring, abs_neg, abs_of_nonneg hp0]
    have n1 := norm_nonneg ((S - 1) i j)
    nlinarith [mul_le_mul_of_nonneg_left hjj (mul_nonneg hp0 (sq_nonneg ‖(S - 1) i j‖))]
  · rw [ite_eq_right hi, ite_eq_right hk, ite_eq_right hi, ite_eq_right hk]; simp

/-- The rescaled entropy term: `n v_ik (ν_iν_k − 1) W_ik L_ik =
−ω(1_{i=j} W_jk v_jk L_jk + 1_{k=j} W_ij v_ij L_ij)`
when `v_jj = 0`. -/
private theorem eg_old_term (S : Matrix ι ι ℂ) {V : ι → ι → ℝ} (hVd : ∀ i, V i i = 0)
    (A p n : ℝ) (j i k : ι) :
    n * (V i k * ((closeNu p j i * closeNu p j k - 1) * (scatW S i k *
        logL A (wQ (scatW S) i k)))) =
      -(n * p) * ((if i = j then scatW S j k * V j k * logL A (wQ (scatW S) j k) else 0) +
        (if k = j then scatW S i j * V i j * logL A (wQ (scatW S) i j) else 0)) := by
  unfold closeNu
  by_cases hi : i = j <;> by_cases hk : k = j
  · subst hi; subst hk; simp [hVd]
  · subst hi; simp [hk]; ring
  · subst hk; simp [hi]; ring
  · simp [hi, hk]

/-- The signed linear term: `ν_iν_k X ≤ X + 8 p_m ℓ ω |μ| v D` with
`X = 2F'v Re(B̄_ik B_ij ωμ B_jk)`, from `|F'| ≤ 2ℓ` and the correction bound. -/
private theorem eg_lin_part {p pm ℓ ω νν nϖ Fd V D : ℝ} {μ c Bik Bij Bjk : ℂ}
    (hnc : ((nϖ : ℝ) : ℂ) * c = (ω : ℂ) * (Bij * Bjk)) (hF0 : 0 ≤ Fd) (hF1 : Fd ≤ 2 * ℓ)
    (hV : 0 ≤ V) (hω0 : 0 ≤ ω) (hp : p ≤ pm) (hD0 : 0 ≤ D)
    (hcorr : |νν - 1| * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖) ≤ 2 * p * D) :
    νν * (2 * Fd * V * (starRingEnd ℂ Bik * μ * ((nϖ : ℂ) * c)).re) ≤
      2 * Fd * V * (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re +
        8 * pm * ℓ * ω * ‖μ‖ * (V * D) := by
  rw [hnc]
  have hXe : 2 * Fd * V * (starRingEnd ℂ Bik * μ * ((ω : ℂ) * (Bij * Bjk))).re =
      2 * Fd * V * (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re := by
    congr 2; ring
  rw [hXe]
  set X := 2 * Fd * V * (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re with hX
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hXabs : |X| ≤ 4 * ℓ * V * ω * ‖μ‖ * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖) := by
    rw [hX, abs_mul]
    have h1 := Complex.abs_re_le_norm (starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk))
    have h2 : ‖starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)‖ =
        ω * ‖μ‖ * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖) := by
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hω0]
      ring
    rw [h2] at h1
    have h3 : |2 * Fd * V| ≤ 4 * ℓ * V := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    calc |2 * Fd * V| * |(starRingEnd ℂ Bik * (Bij * ((ω : ℂ) * μ) * Bjk)).re|
        ≤ (4 * ℓ * V) * (ω * ‖μ‖ * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖)) :=
          mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hκ : 0 ≤ 4 * ℓ * V * ω * ‖μ‖ := by positivity
  have hT : 0 ≤ ℓ * ω * ‖μ‖ * V * D := by positivity
  have h6 := mul_le_mul_of_nonneg_right hp hT
  have h7 := mul_le_mul_of_nonneg_left hcorr hκ
  have h8 : (νν - 1) * X ≤ |νν - 1| * |X| := by
    have := le_abs_self ((νν - 1) * X); rw [abs_mul] at this; exact this
  have h9 := mul_le_mul_of_nonneg_left hXabs (abs_nonneg (νν - 1))
  have e1 : |νν - 1| * (4 * ℓ * V * ω * ‖μ‖ * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖)) =
      4 * ℓ * V * ω * ‖μ‖ * (|νν - 1| * (‖Bik‖ * ‖Bij‖ * ‖Bjk‖)) := by ring
  have e2 : 4 * ℓ * V * ω * ‖μ‖ * (2 * p * D) = 8 * (p * (ℓ * ω * ‖μ‖ * V * D)) := by ring
  have e3 : 8 * pm * ℓ * ω * ‖μ‖ * (V * D) = 8 * (pm * (ℓ * ω * ‖μ‖ * V * D)) := by ring
  have e4 : νν * X = X + (νν - 1) * X := by ring
  linarith

/-- The new positive terms: `ν_iν_k v (ω r Q)(L⁺ + C + Cℓ|μ|) ≤ ωQvL⁺ + (32/31)(2ℓp_m + C)Qv
+ (32/31)Cℓω|μ|Qv` with `r = α_j/σ_row ∈ [1, 32/31]`, `r − 1 ≤ (32/31)p`. -/
private theorem eg_pos_part {νν V Q ω r Lp C ℓ p pm m : ℝ} (hνν1 : νν ≤ 1)
    (hV : 0 ≤ V) (hQ : 0 ≤ Q) (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hr0 : 1 ≤ r) (hr1 : r ≤ 32 / 31)
    (hrp : r - 1 ≤ 32 / 31 * p) (hp : p ≤ pm) (hLp0 : 0 ≤ Lp) (hLp1 : Lp ≤ 2 * ℓ) (hC : 0 ≤ C)
    (hm : 0 ≤ m) :
    νν * V * (ω * r * Q) * (Lp + C + C * ℓ * m) ≤
      ω * Q * V * Lp + 32 / 31 * (2 * ℓ * pm + C) * (Q * V) +
        32 / 31 * C * ℓ * ω * m * (Q * V) := by
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hK : 0 ≤ Lp + C + C * ℓ * m := by positivity
  have hQV : 0 ≤ Q * V := mul_nonneg hQ hV
  have step1 : νν * V * (ω * r * Q) * (Lp + C + C * ℓ * m) ≤
      (Q * V) * (ω * r * (Lp + C + C * ℓ * m)) := by
    have h0 : 0 ≤ V * (ω * r * Q) * (Lp + C + C * ℓ * m) := by
      have : 0 ≤ r := by linarith
      positivity
    have := mul_le_mul_of_nonneg_right hνν1 h0; nlinarith
  have a1 : ω * (r - 1) * Lp ≤ 32 / 31 * p * (2 * ℓ) := by
    have h0 : 0 ≤ r - 1 := by linarith
    calc ω * (r - 1) * Lp ≤ 1 * (32 / 31 * p) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul hω1 hrp h0 zero_le_one) hLp1 hLp0 (by nlinarith)
      _ = 32 / 31 * p * (2 * ℓ) := by ring
  have hωr : ω * r ≤ 32 / 31 := by nlinarith
  have a2 : ω * r * C ≤ 32 / 31 * C := mul_le_mul_of_nonneg_right hωr hC
  have a3 : ω * r * (C * ℓ * m) ≤ 32 / 31 * (C * ℓ * m * ω) := by
    have h0 : 0 ≤ C * ℓ * m * ω := by positivity
    have : r * (C * ℓ * m * ω) ≤ 32 / 31 * (C * ℓ * m * ω) := mul_le_mul_of_nonneg_right hr1 h0
    nlinarith
  have a4 : 32 / 31 * p * (2 * ℓ) ≤ 32 / 31 * (2 * ℓ * pm) := by nlinarith
  have step2 : ω * r * (Lp + C + C * ℓ * m) ≤
      ω * Lp + 32 / 31 * (2 * ℓ * pm + C) + 32 / 31 * C * ℓ * ω * m := by nlinarith
  calc νν * V * (ω * r * Q) * (Lp + C + C * ℓ * m)
      ≤ (Q * V) * (ω * r * (Lp + C + C * ℓ * m)) := step1
    _ ≤ (Q * V) * (ω * Lp + 32 / 31 * (2 * ℓ * pm + C) + 32 / 31 * C * ℓ * ω * m) :=
        mul_le_mul_of_nonneg_left step2 hQV
    _ = _ := by ring

/-- The error term: `ν_iν_k (nϖ) C W(q + q′)v ≤ C α W(q + q′)v` for `nϖ ≤ α`. -/
private theorem eg_err_part {νν nϖ α C Y : ℝ} (hνν1 : νν ≤ 1) (hn0 : 0 ≤ nϖ)
    (hnα : nϖ ≤ α) (hY : 0 ≤ Y) : νν * nϖ * C * Y ≤ C * (α * Y) ∨ C < 0 := by
  by_cases hC : 0 ≤ C
  · left
    have h1 : νν * nϖ ≤ α := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hC hY); nlinarith
  · right; linarith

/-- The pointwise bound behind §43.2.3 at one closing site `j` with `α_j ≠ 0`, `p = p_j`,
`n = n_j`, `ω = n p ≤ 1`: `n v_ik ((41.6) − W_ik L_ik)` is at most the seven terms on the
right. -/
private theorem eg_site_pt {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {V : ι → ι → ℝ} (hV0 : ∀ i k, 0 ≤ V i k) (hVd : ∀ i, V i i = 0) {A : ℝ} (hA : 1 ≤ A)
    {p pm n C : ℝ} (hp0 : 0 < p) (hp : p ≤ pm) (hpm : pm ≤ 1 / 32) (hn : 0 ≤ n)
    (hω : n * p ≤ 1) (hC : 0 ≤ C) {j : ι} (hα : scatAlpha S j ≠ 0) (μ : ℂ) (i k : ι) :
    n * (V i k * (closeNu p j i * closeNu p j k *
        (scatW S i k * logL A (wQ (scatW S) i k) +
          2 * closeAperture (closeB0 S p j) *
              deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) *
            (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re +
          closeAperture (closeB0 S p j) * ‖closeC S p j i k‖ ^ 2 *
            (Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) + C +
              C * Real.log (2 + A) * ‖μ‖) +
          C * closeAperture (closeB0 S p j) * scatW S i k *
            (wQ (scatW S) i j + wQ (scatW S) k j)) -
        scatW S i k * logL A (wQ (scatW S) i k))) ≤
      -(n * p) * ((if i = j then scatW S j k * V j k * logL A (wQ (scatW S) j k) else 0) +
          (if k = j then scatW S i j * V i j * logL A (wQ (scatW S) i j) else 0)) +
        2 * deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) * V i k *
          (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) * (S - 1) j k)).re +
        8 * pm * Real.log (2 + A) * (n * p) * ‖μ‖ * (V i k *
          ((if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0))) +
        n * p * (scatAlpha S j * scatP S j i * scatP S j k) * V i k *
          Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) +
        32 / 31 * (2 * Real.log (2 + A) * pm + C) *
          (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
        32 / 31 * C * Real.log (2 + A) * (n * p) * ‖μ‖ *
          (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
        C * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) * V i k)) := by
  have hℓ1 : 1 ≤ Real.log (2 + A) := eg_ell_ge hA
  have hω0 : 0 ≤ n * p := mul_nonneg hn hp0.le
  have hα0 : 0 < scatAlpha S j := lt_of_le_of_ne (eg_alpha_nonneg S j) (Ne.symm hα)
  obtain ⟨hσ1, hσ2⟩ := eg_sigma_bounds S hp0.le j
  have hp1 : p ≤ 1 / 32 := hp.trans hpm
  have hσ0 : 0 < closeRowSigma S p j := by nlinarith
  have hϖ : closeAperture (closeB0 S p j) = p * closeRowSigma S p j := eg_aperture hS p j
  have hWjj := eg_W_le_alpha S j j
  have hWjj0 := eg_W_nonneg S j j
  have hr1 : scatAlpha S j / closeRowSigma S p j ≤ 32 / 31 := by
    rw [div_le_iff₀ hσ0]; nlinarith
  have hr0 : 1 ≤ scatAlpha S j / closeRowSigma S p j := by rw [le_div_iff₀ hσ0]; linarith
  have hrp : scatAlpha S j / closeRowSigma S p j - 1 ≤ 32 / 31 * p := by
    have e : scatAlpha S j / closeRowSigma S p j - 1 = p * scatW S j j / closeRowSigma S p j := by
      rw [div_sub_one hσ0.ne']; congr 1; rw [closeRowSigma]; ring
    rw [e, div_le_iff₀ hσ0]
    nlinarith [mul_le_mul_of_nonneg_left hWjj hp0.le]
  have hν : ∀ x, 1 - p ≤ closeNu p j x ∧ closeNu p j x ≤ 1 := fun x => by
    unfold closeNu; split_ifs <;> constructor <;> linarith
  have hνν0 : 0 ≤ closeNu p j i * closeNu p j k :=
    mul_nonneg (by linarith [(hν i).1]) (by linarith [(hν k).1])
  have hνν1 : closeNu p j i * closeNu p j k ≤ 1 := by
    have := (hν i).2; have := (hν k).2; nlinarith [(hν i).1, (hν k).1]
  obtain ⟨hF0, hF1⟩ := eg_deriv_entryF_le (A := A) (H := scatAlpha S i * scatAlpha S k)
    (x := scatW S i k) hA (mul_nonneg (eg_alpha_nonneg S i) (eg_alpha_nonneg S k))
    (eg_W_nonneg S i k)
  obtain ⟨hLp0, hLp1⟩ := eg_Lp_bounds S hA i j k
  have hV := hV0 i k
  -- `n ϖ c = ω B_ij B_jk`
  have hnc : ((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) * closeC S p j i k =
      ((n * p : ℝ) : ℂ) * ((S - 1) i j * (S - 1) j k) := by
    rw [hϖ, closeC]
    have : ((closeRowSigma S p j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    push_cast; field_simp
  -- `n ϖ |c|² = ω (α/σ) α P_ji P_jk`
  have hQ : scatAlpha S j * scatP S j i * scatP S j k =
      scatW S i j * scatW S j k / scatAlpha S j := by
    unfold scatP; rw [eg_W_symm hsym j i]; field_simp
  have hnc2 : n * closeAperture (closeB0 S p j) * ‖closeC S p j i k‖ ^ 2 =
      n * p * (scatAlpha S j / closeRowSigma S p j) *
        (scatAlpha S j * scatP S j i * scatP S j k) := by
    rw [hQ, hϖ, closeC, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0,
      norm_mul]
    unfold scatW; field_simp
  have hQ0 := eg_Q_nonneg S j i k
  have hD0 : 0 ≤ (if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0) := by
    have := eg_W_nonneg S j k; have := eg_W_nonneg S i j
    split_ifs <;> linarith
  have hlin := eg_lin_part (μ := μ) (Bik := (S - 1) i k) (p := p) (pm := pm)
    (νν := closeNu p j i * closeNu p j k) hnc hF0 hF1 hV hω0 hp hD0
    (eg_nu_corr hS hp0.le (by linarith) j i k)
  have hpos := eg_pos_part (V := V i k) (C := C) (m := ‖μ‖) hνν1 hV hQ0 hω0 hω hr0 hr1
    hrp hp hLp0 hLp1 hC (norm_nonneg μ)
  have hnα : n * closeAperture (closeB0 S p j) ≤ scatAlpha S j := by
    rw [hϖ]
    calc n * (p * closeRowSigma S p j) = (n * p) * closeRowSigma S p j := by ring
      _ ≤ 1 * closeRowSigma S p j := mul_le_mul_of_nonneg_right hω hσ0.le
      _ ≤ scatAlpha S j := by linarith
  have hnϖ0 : 0 ≤ n * closeAperture (closeB0 S p j) := by rw [hϖ]; positivity
  have hY : 0 ≤ scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) * V i k := by
    have := eg_W_nonneg S i k; have := eg_q_nonneg S i j; have := eg_q_nonneg S k j
    positivity
  have herr := eg_err_part hνν1 hnϖ0 hnα hY (C := C)
  rcases herr with herr | herr
  swap; · linarith
  have hold := eg_old_term S hVd A p n j i k
  have hre : (starRingEnd ℂ ((S - 1) i k) * μ *
      (((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) * closeC S p j i k)).re =
      (n * closeAperture (closeB0 S p j)) *
        (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k).re := by
    rw [show starRingEnd ℂ ((S - 1) i k) * μ *
        (((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) * closeC S p j i k) =
      ((n * closeAperture (closeB0 S p j) : ℝ) : ℂ) *
        (starRingEnd ℂ ((S - 1) i k) * μ * closeC S p j i k) by ring, Complex.re_ofReal_mul]
  rw [hre] at hlin; rw [← hnc2] at hpos; linarith [hlin, hpos, herr, hold]

end Site
/-! ### Summing the site bounds over `i, k` and over the closing sites -/

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_ik α_j P_ji P_jk F_i = Σ_i W_ji F_i`. -/
private theorem eg_sum_PP_left (S : Matrix ι ι ℂ) (j : ι) (F : ι → ℝ) :
    ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * F i = ∑ i, scatW S j i * F i := by
  by_cases h : scatAlpha S j = 0
  · have hW : ∀ i, scatW S j i = 0 := fun i =>
      le_antisymm (h ▸ eg_W_le_alpha S j i) (eg_W_nonneg S j i)
    simp [h, hW]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∑ k, scatAlpha S j * scatP S j i * scatP S j k * F i =
        scatAlpha S j * scatP S j i * F i * ∑ k, scatP S j k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, eg_sumP S h, mul_one, eg_alphaP]

/-- `Σ_ik α_j P_ji P_jk G_k = Σ_k W_jk G_k`. -/
private theorem eg_sum_PP_right (S : Matrix ι ι ℂ) (j : ι) (G : ι → ℝ) :
    ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * G k = ∑ k, scatW S j k * G k := by
  rw [Finset.sum_comm]; have := eg_sum_PP_left S j G; rw [← this]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem eg_sum_ite_out (j : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ k, (if i = j then f i k else 0) = ∑ k, f j k := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

private theorem eg_sum_ite_in (j : ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ k, (if k = j then f i k else 0) = ∑ i, f i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The sum over `i, k` of the seven terms of `eg_site_pt` at the closing site `j`. -/
private theorem eg_sum_site {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {V : ι → ι → ℝ}
    (hVs : ∀ i k, V i k = V k i) (A p pm n C : ℝ) (j : ι) (μ : ℂ) :
    ∑ i, ∑ k, (-(n * p) * ((if i = j then scatW S j k * V j k * logL A (wQ (scatW S) j k)
            else 0) + (if k = j then scatW S i j * V i j * logL A (wQ (scatW S) i j) else 0)) +
        2 * deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) * V i k *
          (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) * (S - 1) j k)).re +
        8 * pm * Real.log (2 + A) * (n * p) * ‖μ‖ * (V i k *
          ((if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0))) +
        n * p * (scatAlpha S j * scatP S j i * scatP S j k) * V i k *
          Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) +
        32 / 31 * (2 * Real.log (2 + A) * pm + C) *
          (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
        32 / 31 * C * Real.log (2 + A) * (n * p) * ‖μ‖ *
          (scatAlpha S j * scatP S j i * scatP S j k * V i k) +
        C * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) * V i k))) =
      n * p * (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
          (V i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
            V i j * logL A (wQ (scatW S) i j) - V j k * logL A (wQ (scatW S) j k))) +
        (∑ i, ∑ k, 2 * deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) * V i k *
          (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) * (S - 1) j k)).re) +
        16 * pm * Real.log (2 + A) * (n * p) * ‖μ‖ * (∑ k, scatW S j k * V j k) +
        32 / 31 * (2 * Real.log (2 + A) * pm + C) *
          (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * V i k) +
        32 / 31 * C * Real.log (2 + A) * (n * p) * ‖μ‖ *
          (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * V i k) +
        C * (scatAlpha S j * ∑ i, ∑ k, scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) *
          V i k) := by
  simp only [Finset.sum_add_distrib]
  -- the indicator sums
  have h1 : ∑ i, ∑ k, -(n * p) * ((if i = j then scatW S j k * V j k *
        logL A (wQ (scatW S) j k) else 0) +
        (if k = j then scatW S i j * V i j * logL A (wQ (scatW S) i j) else 0)) =
      -(n * p) * ((∑ k, scatW S j k * V j k * logL A (wQ (scatW S) j k)) +
        ∑ i, scatW S i j * V i j * logL A (wQ (scatW S) i j)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [eg_sum_ite_out j (fun _ k => scatW S j k * V j k * logL A (wQ (scatW S) j k)),
      eg_sum_ite_in j (fun i _ => scatW S i j * V i j * logL A (wQ (scatW S) i j))]
  have h3 : ∑ i, ∑ k, 8 * pm * Real.log (2 + A) * (n * p) * ‖μ‖ * (V i k *
        ((if i = j then scatW S j k else 0) + (if k = j then scatW S i j else 0))) =
      16 * pm * Real.log (2 + A) * (n * p) * ‖μ‖ * ∑ k, scatW S j k * V j k := by
    have ea : ∀ i k, V i k * ((if i = j then scatW S j k else 0) +
        (if k = j then scatW S i j else 0)) =
        (if i = j then V j k * scatW S j k else 0) + (if k = j then V i j * scatW S i j else 0) :=
      fun i k => by split_ifs with h1 h2 h2 <;> subst_vars <;> ring
    simp only [ea, ← Finset.mul_sum, Finset.sum_add_distrib]
    have eb : ∑ i, ∑ k, (if i = j then V j k * scatW S j k else 0) =
        ∑ k, scatW S j k * V j k := by
      rw [eg_sum_ite_out j (fun _ k => V j k * scatW S j k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have ec : ∑ i, ∑ k, (if k = j then V i j * scatW S i j else 0) =
        ∑ k, scatW S j k * V j k := by
      rw [eg_sum_ite_in j (fun i _ => V i j * scatW S i j)]
      exact Finset.sum_congr rfl fun i _ => by rw [hVs, eg_W_symm hsym]; ring
    rw [eb, ec]; ring
  have hL : ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        (V i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
          V i j * logL A (wQ (scatW S) i j) - V j k * logL A (wQ (scatW S) j k)) =
      (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (V i k *
          Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)))) -
        (∑ i, scatW S j i * (V i j * logL A (wQ (scatW S) i j))) -
        ∑ k, scatW S j k * (V j k * logL A (wQ (scatW S) j k)) := by
    rw [← eg_sum_PP_left S j (fun i => V i j * logL A (wQ (scatW S) i j)),
      ← eg_sum_PP_right S j (fun k => V j k * logL A (wQ (scatW S) j k)),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hL' : ∑ i, scatW S j i * (V i j * logL A (wQ (scatW S) i j)) =
      ∑ i, scatW S i j * V i j * logL A (wQ (scatW S) i j) :=
    Finset.sum_congr rfl fun i _ => by rw [eg_W_symm hsym]; ring
  have h4 : ∑ i, ∑ k, n * p * (scatAlpha S j * scatP S j i * scatP S j k) * V i k *
        Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) =
      n * p * ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (V i k *
          Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have h5 : ∀ c : ℝ, ∑ i, ∑ k, c * (scatAlpha S j * scatP S j i * scatP S j k * V i k) =
      c * (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * V i k) := fun c => by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h7 : ∑ i, ∑ k, C * (scatAlpha S j * (scatW S i k * (wQ (scatW S) i j +
        wQ (scatW S) k j) * V i k)) =
      C * (scatAlpha S j * ∑ i, ∑ k, scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) *
        V i k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [h1, h3, h4, h5, h5, h7, hL, hL']
  generalize (∑ i, ∑ k, 2 * deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) *
    V i k * (starRingEnd ℂ ((S - 1) i k) *
      ((S - 1) i j * (((n * p : ℝ) : ℂ) * μ) * (S - 1) j k)).re) = X
  ring_nf

/-- `Σ_j Σ_ik 2F'v Re(B̄_ik B_ij ω_jμ_j B_jk) = Σ_ik 2F'v Re(B̄_ik (U₀)_ik)` with
`U₀ = B diag(ωμ) B`. -/
private theorem eg_sum_lin (S : Matrix ι ι ℂ) (F V : ι → ι → ℝ) (ω : ι → ℝ) (μ : ι → ℂ) :
    ∑ j, ∑ i, ∑ k, 2 * F i k * V i k *
        (starRingEnd ℂ ((S - 1) i k) * ((S - 1) i j * ((ω j : ℂ) * μ j) * (S - 1) j k)).re =
      ∑ i, ∑ k, 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) *
        ((S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)) i k).re := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, Matrix.mul_apply]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]

/-- Cauchy–Schwarz for the signed linear term: `Σ_ik 2F'v Re(B̄U) ≤ 4ℓ √(d(v) M_v)` for
`0 ≤ F' ≤ 2ℓ`, `v ≥ 0`. -/
private theorem eg_cs (S U : Matrix ι ι ℂ) {F V : ι → ι → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hF0 : ∀ i k, 0 ≤ F i k) (hF1 : ∀ i k, F i k ≤ 2 * ℓ) (hV0 : ∀ i k, 0 ≤ V i k) :
    ∑ i, ∑ k, 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re ≤
      4 * ℓ * Real.sqrt (wEnergy S V * ∑ i, ∑ k, V i k * ‖U i k‖ ^ 2) := by
  have hpt : ∀ i k, 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re ≤
      4 * ℓ * (Real.sqrt (scatW S i k * V i k) * Real.sqrt (V i k * ‖U i k‖ ^ 2)) := fun i k => by
    have hV := hV0 i k
    have h1 : (starRingEnd ℂ ((S - 1) i k) * U i k).re ≤ ‖(S - 1) i k‖ * ‖U i k‖ := by
      have := Complex.re_le_norm (starRingEnd ℂ ((S - 1) i k) * U i k)
      rwa [norm_mul, Complex.norm_conj] at this
    have h2 : Real.sqrt (scatW S i k * V i k) * Real.sqrt (V i k * ‖U i k‖ ^ 2) =
        V i k * (‖(S - 1) i k‖ * ‖U i k‖) := by
      rw [← Real.sqrt_mul (mul_nonneg (eg_W_nonneg S i k) hV)]
      rw [show scatW S i k * V i k * (V i k * ‖U i k‖ ^ 2) =
        (V i k * (‖(S - 1) i k‖ * ‖U i k‖)) ^ 2 by unfold scatW; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h2]
    have h3 : 0 ≤ 2 * F i k * V i k := by have := hF0 i k; positivity
    have h4 : 0 ≤ V i k * (‖(S - 1) i k‖ * ‖U i k‖) := by positivity
    calc 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re
        ≤ 2 * F i k * V i k * (‖(S - 1) i k‖ * ‖U i k‖) := mul_le_mul_of_nonneg_left h1 h3
      _ = 2 * F i k * (V i k * (‖(S - 1) i k‖ * ‖U i k‖)) := by ring
      _ ≤ 4 * ℓ * (V i k * (‖(S - 1) i k‖ * ‖U i k‖)) := by
          have := mul_le_mul_of_nonneg_right (hF1 i k) h4; linarith
  calc ∑ i, ∑ k, 2 * F i k * V i k * (starRingEnd ℂ ((S - 1) i k) * U i k).re
      ≤ ∑ i, ∑ k, 4 * ℓ * (Real.sqrt (scatW S i k * V i k) *
          Real.sqrt (V i k * ‖U i k‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = 4 * ℓ * ∑ p ∈ Finset.univ ×ˢ Finset.univ, Real.sqrt (scatW S p.1 p.2 * V p.1 p.2) *
          Real.sqrt (V p.1 p.2 * ‖U p.1 p.2‖ ^ 2) := by
        rw [Finset.sum_product, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ 4 * ℓ * (Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ, scatW S p.1 p.2 * V p.1 p.2) *
          Real.sqrt (∑ p ∈ Finset.univ ×ˢ Finset.univ, V p.1 p.2 * ‖U p.1 p.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _
          (fun p => mul_nonneg (eg_W_nonneg S _ _) (hV0 _ _))
          (fun p => mul_nonneg (hV0 _ _) (sq_nonneg _))) (by positivity)
    _ = 4 * ℓ * Real.sqrt (wEnergy S V * ∑ i, ∑ k, V i k * ‖U i k‖ ^ 2) := by
        rw [Finset.sum_product, Finset.sum_product, ← Real.sqrt_mul]
        · rfl
        · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (eg_W_nonneg S _ _) (hV0 _ _)

end Sums
/-! ### The logarithmic algebra of (43.17) -/

section LogAlgebra

/-- With `N = A⁻¹ + h_ik + h_ijh_jk`, `m = min(a_ij, a_jk)` and `a = h + A⁻¹`:
`log(N/m) ≤ log 2 + log₊(h_ik/h_ij) + log₊(h_ik/h_jk) − log₊(m/(a_ik + a_ija_jk))`,
the split of `L⁺ − min(L_i, L_k)` in §43.2.3. -/
private theorem eg_logratio {A hij hjk hik : ℝ} (hA : 0 < A) (hij0 : 0 < hij) (hjk0 : 0 < hjk)
    (hik0 : 0 ≤ hik) (hij1 : hij ≤ 1) (hjk1 : hjk ≤ 1) :
    Real.log ((A⁻¹ + hik + hij * hjk) / min (hij + A⁻¹) (hjk + A⁻¹)) ≤
      Real.log 2 + Real.posLog (hik / hij) + Real.posLog (hik / hjk) -
        Real.posLog (min (hij + A⁻¹) (hjk + A⁻¹) / (hik + A⁻¹ + (hij + A⁻¹) * (hjk + A⁻¹))) := by
  have he : 0 < A⁻¹ := inv_pos.2 hA
  set e := A⁻¹
  set m := min (hij + e) (hjk + e) with hm
  set N := e + hik + hij * hjk with hN
  set X := hik + e + (hij + e) * (hjk + e) with hX
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hN0 : 0 < N := by positivity
  have hNX : N ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have p1 := Real.posLog_nonneg (x := hik / hij)
  have p2 := Real.posLog_nonneg (x := hik / hjk)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.log_div hN0.ne' hm0.ne']
  by_cases hmX : m ≤ X
  · have h0 : Real.posLog (m / X) = 0 :=
      (Real.posLog_eq_zero_iff _).2 (by
        rw [abs_of_nonneg (div_nonneg hm0.le hX0.le)]; exact (div_le_one hX0).2 hmX)
    rw [h0, sub_zero]
    have hNm : N ≤ m + hik := by
      have : e + hij * hjk ≤ m := le_min (by nlinarith) (by nlinarith)
      linarith
    by_cases hkm : hik ≤ m
    · have : Real.log N ≤ Real.log 2 + Real.log m := by
        rw [← Real.log_mul two_ne_zero hm0.ne']; exact Real.log_le_log hN0 (by linarith)
      linarith
    · push Not at hkm
      have hik' : 0 < hik := hm0.trans hkm
      have h1 : Real.log N ≤ Real.log 2 + Real.log hik := by
        rw [← Real.log_mul two_ne_zero hik'.ne']; exact Real.log_le_log hN0 (by linarith)
      rcases le_total hij hjk with hh | hh
      · have hmh : hij ≤ m := le_min (by linarith) (by linarith)
        have : Real.log hik - Real.log m ≤ Real.posLog (hik / hij) := by
          rw [Real.posLog_apply]
          refine le_max_of_le_right ?_
          rw [Real.log_div hik'.ne' hij0.ne']
          have := Real.log_le_log hij0 hmh; linarith
        linarith
      · have hmh : hjk ≤ m := le_min (by linarith) (by linarith)
        have : Real.log hik - Real.log m ≤ Real.posLog (hik / hjk) := by
          rw [Real.posLog_apply]
          refine le_max_of_le_right ?_
          rw [Real.log_div hik'.ne' hjk0.ne']
          have := Real.log_le_log hjk0 hmh; linarith
        linarith
  · push Not at hmX
    have hp : Real.posLog (m / X) = Real.log (m / X) :=
      Real.posLog_eq_log (by
        rw [abs_of_pos (div_pos hm0 hX0)]; exact (one_le_div hX0).2 hmX.le)
    rw [hp, Real.log_div hm0.ne' hX0.ne']; have := Real.log_le_log hN0 hNX
    linarith

/-- The bracket of (43.17) at one triple, with `L_i = log(1 + Ah_ij)`, `L_k = log(1 + Ah_jk)`,
`L⁺ = log(1 + A(h_ik + h_ijh_jk))`: it is at most the minimum term, the positive part and minus
the two losses. -/
private theorem eg_bracket {A hij hjk hik vik vij vjk : ℝ} (hA : 0 < A) (hij0 : 0 < hij)
    (hjk0 : 0 < hjk) (hik0 : 0 ≤ hik) (hij1 : hij ≤ 1) (hjk1 : hjk ≤ 1) (hv : 0 ≤ vik) :
    vik * Real.log (1 + A * (hik + hij * hjk)) - vij * Real.log (1 + A * hij) -
        vjk * Real.log (1 + A * hjk) ≤
      (vik - vij - vjk) * min (Real.log (1 + A * hij)) (Real.log (1 + A * hjk)) +
        vik * (Real.log 2 + Real.posLog (hik / hij) + Real.posLog (hik / hjk)) -
        (vik * Real.posLog (min (hij + A⁻¹) (hjk + A⁻¹) /
            (hik + A⁻¹ + (hij + A⁻¹) * (hjk + A⁻¹))) +
          vij * Real.posLog ((hij + A⁻¹) / (hjk + A⁻¹)) +
          vjk * Real.posLog ((hjk + A⁻¹) / (hij + A⁻¹))) := by
  have he : 0 < A⁻¹ := inv_pos.2 hA
  have hr := eg_logratio hA hij0 hjk0 hik0 hij1 hjk1
  have ha : ∀ h : ℝ, 0 ≤ h → Real.log (1 + A * h) = Real.log A + Real.log (h + A⁻¹) := by
    intro h hh
    rw [← Real.log_mul hA.ne' (by positivity)]; congr 1; field_simp; ring
  have hN : Real.log (1 + A * (hik + hij * hjk)) =
      Real.log A + Real.log (A⁻¹ + hik + hij * hjk) := by
    rw [ha _ (by positivity)]; ring_nf
  have hai : 0 < hij + A⁻¹ := by linarith
  have hak : 0 < hjk + A⁻¹ := by linarith
  have hN0 : 0 < A⁻¹ + hik + hij * hjk := by positivity
  rw [Real.log_div hN0.ne' (lt_min hai hak).ne'] at hr
  rw [hN, ha hij hij0.le, ha hjk hjk0.le]
  rw [show Real.posLog ((hij + A⁻¹) / (hjk + A⁻¹)) =
      max 0 (Real.log ((hij + A⁻¹) / (hjk + A⁻¹))) from rfl,
    show Real.posLog ((hjk + A⁻¹) / (hij + A⁻¹)) =
      max 0 (Real.log ((hjk + A⁻¹) / (hij + A⁻¹))) from rfl,
    Real.log_div hai.ne' hak.ne', Real.log_div hak.ne' hai.ne']
  rcases le_total (hij + A⁻¹) (hjk + A⁻¹) with h | h
  · rw [min_eq_left h] at hr ⊢
    rw [min_eq_left (by linarith [Real.log_le_log hai h])]
    have hl := Real.log_le_log hai h
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hr hv]
  · rw [min_eq_right h] at hr ⊢
    rw [min_eq_right (by linarith [Real.log_le_log hak h])]
    have hl := Real.log_le_log hak h
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hr hv]

end LogAlgebra

/-! ### The row sums of (43.17) -/

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (43.17) at the row `j`, before the replacement of `v`:
`Σ_ik α_jP_jiP_jk(v_ikL⁺ − v_ijL_i − v_jkL_k) ≤ Σ_ik α_jP_jiP_jk((v_ik − v_ij − v_kj)min(L_i, L_k)
+ v_ik(log 2 + log₊ + log₊)) − Σ_ik α_jP_jiP_jk(first loss + second loss)`, with
`L_x = L(q_xj)`. -/
private theorem eg_row {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ}
    (hv0 : ∀ i k, 0 ≤ v i k) (hvs : ∀ i k, v i k = v k i) {A : ℝ} (hA : 0 < A) (j : ι) :
    ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        (v i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
          v i j * logL A (wQ (scatW S) i j) - v j k * logL A (wQ (scatW S) j k)) ≤
      (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
          ((v i k - v i j - v k j) *
              min (logL A (wQ (scatW S) i j)) (logL A (wQ (scatW S) k j)) +
            v i k * (Real.log 2 + Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
              Real.posLog (wH (scatW S) i k / wH (scatW S) j k)))) -
        ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * (v i k *
          Real.posLog (min (clipA A S i j) (clipA A S j k) /
          (clipA A S i k + clipA A S i j * clipA A S j k)) +
        v i j * Real.posLog (clipA A S i j / clipA A S j k)) := by
  have hc : ∀ i k, wH (scatW S) i k + A⁻¹ = clipA A S i k := fun i k => rfl
  -- pointwise, including the swapped second loss
  have hpt : ∀ i k, scatAlpha S j * scatP S j i * scatP S j k *
      (v i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
        v i j * logL A (wQ (scatW S) i j) - v j k * logL A (wQ (scatW S) j k)) ≤
      scatAlpha S j * scatP S j i * scatP S j k *
        ((v i k - v i j - v k j) *
            min (logL A (wQ (scatW S) i j)) (logL A (wQ (scatW S) k j)) +
          v i k * (Real.log 2 + Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
              Real.posLog (wH (scatW S) i k / wH (scatW S) j k))) -
      scatAlpha S j * scatP S j i * scatP S j k * (v i k *
          Real.posLog (min (clipA A S i j) (clipA A S j k) /
          (clipA A S i k + clipA A S i j * clipA A S j k)) +
        v i j * Real.posLog (clipA A S i j / clipA A S j k)) := fun i k => by
    have hP0 := eg_Q_nonneg S j i k
    rcases hP0.eq_or_lt with h0 | hP
    · rw [← h0]; simp
    have hWi : 0 < scatW S j i := by
      by_contra hc'
      have : scatW S j i = 0 := le_antisymm (not_lt.1 hc') (eg_W_nonneg S j i)
      simp [scatP, this] at hP
    have hWk : 0 < scatW S j k := by
      by_contra hc'
      have : scatW S j k = 0 := le_antisymm (not_lt.1 hc') (eg_W_nonneg S j k)
      simp [scatP, this] at hP
    have hij0 : 0 < wH (scatW S) i j := by
      rw [eg_h_symm hsym]; exact eg_h_pos hsym hWi
    have hjk0 : 0 < wH (scatW S) j k := eg_h_pos hsym hWk
    have hb := eg_bracket (vij := v i j) (vjk := v j k) hA hij0 hjk0 (eg_h_nonneg S i k)
      (eg_h_le_one S i j) (eg_h_le_one S j k) (hv0 i k)
    have hL : ∀ x y, logL A (wQ (scatW S) x y) = Real.log (1 + A * wH (scatW S) x y) :=
      fun x y => eg_logL_h A _
    rw [hL i j, hL j k, hL k j, ← eg_h_symm hsym j k, ← hvs j k]
    simp only [← hc]; have := mul_le_mul_of_nonneg_left hb hP.le
    have := mul_nonneg hP.le (mul_nonneg (hv0 j k)
      (Real.posLog_nonneg (x := (wH (scatW S) j k + A⁻¹) / (wH (scatW S) i j + A⁻¹))))
    linarith
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k).trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib]

end Rows
/-! ### The replacement of `v` by `g_ju` and the layer cake (§43.2.3) -/

section Replace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `|z_x|² = u(r_xj)` for `z_x = √ψ(log₂ r_xj − c)(X_x − X_j)`, (43.14). -/
private theorem eg_z_sq {ψ : ℝ → ℝ} (hψ : ∀ v, 0 < ψ v) (c : ℝ)
    (Xx Xj : EuclideanSpace ℝ (Fin 4)) :
    ‖Real.sqrt (ψ (Real.logb 2 (dist Xx Xj) - c)) • (Xx - Xj)‖ ^ 2 = profU ψ c ‖Xx - Xj‖ := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hψ _).le, dist_eq_norm]
  unfold profU
  split_ifs with h
  · ring
  · have : ‖Xx - Xj‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this]; ring

/-- The minimum term of (43.17) at the row `j`, after replacing `v` by `g_ju` (cost `ℓE_v`) and
`u_ik − u_ij − u_jk` by `|z_i − z_k|² − |z_i|² − |z_k|²` (cost `C_tβℓ g_j(u_ij + u_jk)`, (43.14));
the main part is `≤ 0` by the layer cake. -/
private theorem eg_rowC {S : Matrix ι ι ℂ} {v : ι → ι → ℝ} {ψ : ℝ → ℝ} (hψ : ∀ v, 0 < ψ v)
    (hu0 : ∀ c r, 0 ≤ profU ψ c r) {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ}
    (hℓ : Real.log (1 + A) ≤ ℓ) {Ct β c ω g : ℝ} (hCt : 0 ≤ Ct) (hβ : 0 ≤ β)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hg : 0 ≤ g) (X : ι → EuclideanSpace ℝ (Fin 4))
    (htl : ∀ Xi Xj Xk : EuclideanSpace ℝ (Fin 4),
      |profU ψ c (dist Xi Xk) -
          ‖Real.sqrt (ψ (Real.logb 2 (dist Xi Xj) - c)) • (Xi - Xj) -
            Real.sqrt (ψ (Real.logb 2 (dist Xk Xj) - c)) • (Xk - Xj)‖ ^ 2| ≤
        Ct * β * (profU ψ c (dist Xi Xj) + profU ψ c (dist Xj Xk))) (j : ι) :
    ω * ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        ((v i k - v i j - v k j) *
          min (logL A (wQ (scatW S) i j)) (logL A (wQ (scatW S) k j))) ≤
      ℓ * ((∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            |v i k - g * profU ψ c ‖X i - X k‖|) +
          2 * ∑ i, scatW S j i * |v i j - g * profU ψ c ‖X i - X j‖|) +
        2 * Ct * β * ℓ * (g * ∑ i, scatW S j i * profU ψ c ‖X i - X j‖) := by
  set L : ι → ℝ := fun x => logL A (wQ (scatW S) x j) with hLdef
  have hL0 : ∀ x, 0 ≤ L x := fun x => eg_logL_nonneg hA (eg_q_nonneg S x j)
  have hL1 : ∀ x, L x ≤ ℓ := fun x => (eg_logL_le hA (eg_q_nonneg S x j)).trans hℓ
  set u : ι → ι → ℝ := fun x y => profU ψ c ‖X x - X y‖ with hudef
  set z : ι → EuclideanSpace ℝ (Fin 4) :=
    fun x => Real.sqrt (ψ (Real.logb 2 (dist (X x) (X j)) - c)) • (X x - X j) with hzdef
  have hz : ∀ x, ‖z x‖ ^ 2 = u x j := fun x => eg_z_sq hψ c (X x) (X j)
  set E : ι → ι → ℝ := fun i k => |v i k - g * u i k| + |v i j - g * u i j| +
    |v k j - g * u k j| with hEdef
  have hE0 : ∀ i k, 0 ≤ E i k := fun i k => by simp only [hEdef]; positivity
  set Q : ι → ι → ℝ := fun i k => scatAlpha S j * scatP S j i * scatP S j k with hQdef
  have hQ0 : ∀ i k, 0 ≤ Q i k := eg_Q_nonneg S j
  -- pointwise
  have hpt : ∀ i k, (v i k - v i j - v k j) * min (L i) (L k) ≤
      g * ((‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) * min (L i) (L k)) + ℓ * E i k +
        Ct * β * ℓ * (g * (u i j + u k j)) := fun i k => by
    have hm0 : 0 ≤ min (L i) (L k) := le_min (hL0 i) (hL0 k)
    have hm1 : min (L i) (L k) ≤ ℓ := (min_le_left _ _).trans (hL1 i)
    have h2 := htl (X i) (X j) (X k)
    simp only [dist_eq_norm] at h2; rw [norm_sub_rev (X j) (X k)] at h2
    have h2' : u i k ≤ ‖z i - z k‖ ^ 2 + Ct * β * (u i j + u k j) := by
      have := le_abs_self (profU ψ c ‖X i - X k‖ -
        ‖Real.sqrt (ψ (Real.logb 2 ‖X i - X j‖ - c)) • (X i - X j) -
          Real.sqrt (ψ (Real.logb 2 ‖X k - X j‖ - c)) • (X k - X j)‖ ^ 2)
      simp only [hudef, hzdef, dist_eq_norm]; linarith
    have hD : (v i k - v i j - v k j) - g * (u i k - u i j - u k j) ≤ E i k := by
      simp only [hEdef]; have := le_abs_self (v i k - g * u i k)
      have := neg_abs_le (v i j - g * u i j)
      have := neg_abs_le (v k j - g * u k j); linarith
    have hDm : ((v i k - v i j - v k j) - g * (u i k - u i j - u k j)) * min (L i) (L k) ≤
        ℓ * E i k := by
      calc _ ≤ E i k * min (L i) (L k) := mul_le_mul_of_nonneg_right hD hm0
        _ ≤ E i k * ℓ := mul_le_mul_of_nonneg_left hm1 (hE0 i k)
        _ = ℓ * E i k := by ring
    have hgu : g * (u i k - u i j - u k j) * min (L i) (L k) ≤
        g * ((‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) * min (L i) (L k)) +
          Ct * β * ℓ * (g * (u i j + u k j)) := by
      rw [hz i, hz k]
      have hs : 0 ≤ u i j + u k j := add_nonneg (hu0 _ _) (hu0 _ _)
      have h3 : (u i k - u i j - u k j) * min (L i) (L k) ≤
          (‖z i - z k‖ ^ 2 - u i j - u k j) * min (L i) (L k) +
            Ct * β * (u i j + u k j) * ℓ := by
        have h4 : Ct * β * (u i j + u k j) * min (L i) (L k) ≤
            Ct * β * (u i j + u k j) * ℓ :=
          mul_le_mul_of_nonneg_left hm1 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h2' hm0]
      have := mul_le_mul_of_nonneg_left h3 hg; linarith
    linarith
  -- the layer cake
  have hlc := layer_cake (fun x => scatP S j x) z L hL0
  have hmain : ∑ i, ∑ k, Q i k * (g * ((‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) *
      min (L i) (L k))) ≤ 0 := by
    have e : ∑ i, ∑ k, Q i k * (g * ((‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) *
        min (L i) (L k))) = (scatAlpha S j * g) * ∑ i, ∑ k, scatP S j i * scatP S j k *
          (‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) * min (L i) (L k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [hQdef]; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (eg_alpha_nonneg S j) hg) hlc
  -- the error sums
  have hEs : ∑ i, ∑ k, Q i k * E i k =
      (∑ i, ∑ k, Q i k * |v i k - g * u i k|) +
        2 * ∑ i, scatW S j i * |v i j - g * u i j| := by
    have e1 := eg_sum_PP_left S j (fun i => |v i j - g * u i j|)
    have e2 := eg_sum_PP_right S j (fun k => |v k j - g * u k j|)
    have e3 : ∑ i, ∑ k, Q i k * E i k = (∑ i, ∑ k, Q i k * |v i k - g * u i k|) +
        (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * |v i j - g * u i j|) +
        (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * |v k j - g * u k j|) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        simp only [hQdef, hEdef]; ring
    rw [e3, e1, e2]; ring
  have hUs : ∑ i, ∑ k, Q i k * (Ct * β * ℓ * (g * (u i j + u k j))) =
      2 * Ct * β * ℓ * (g * ∑ i, scatW S j i * u i j) := by
    have e1 := eg_sum_PP_left S j (fun i => u i j)
    have e2 := eg_sum_PP_right S j (fun k => u k j)
    have e3 : ∑ i, ∑ k, Q i k * (Ct * β * ℓ * (g * (u i j + u k j))) =
        (Ct * β * ℓ * g) * ((∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * u i j) +
          (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k * u k j)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp only [hQdef]; ring
    rw [e3, e1, e2]; ring
  have hℓ0 : 0 ≤ ℓ := (hL0 j).trans (hL1 j)
  have hEsum0 : 0 ≤ ∑ i, ∑ k, Q i k * E i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (hQ0 i k) (hE0 i k)
  have hsum : ∑ i, ∑ k, Q i k * ((v i k - v i j - v k j) * min (L i) (L k)) ≤
      (∑ i, ∑ k, Q i k * (g * ((‖z i - z k‖ ^ 2 - ‖z i‖ ^ 2 - ‖z k‖ ^ 2) *
        min (L i) (L k)))) + ℓ * (∑ i, ∑ k, Q i k * E i k) +
        ∑ i, ∑ k, Q i k * (Ct * β * ℓ * (g * (u i j + u k j))) := by
    rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (hpt i k) (hQ0 i k); linarith
  rw [hEs, hUs] at hsum
  have hUs0 : 0 ≤ 2 * Ct * β * ℓ * (g * ∑ i, scatW S j i * u i j) := by
    have : 0 ≤ ∑ i, scatW S j i * u i j :=
      Finset.sum_nonneg fun i _ => mul_nonneg (eg_W_nonneg S j i) (hu0 _ _)
    positivity
  have hEs0 : 0 ≤ (∑ i, ∑ k, Q i k * |v i k - g * u i k|) +
      2 * ∑ i, scatW S j i * |v i j - g * u i j| := by rw [← hEs]; exact hEsum0
  change ω * ∑ i, ∑ k, Q i k * ((v i k - v i j - v k j) * min (L i) (L k)) ≤ _
  have := mul_nonneg hℓ0 hEs0
  rcases le_or_gt (∑ i, ∑ k, Q i k * ((v i k - v i j - v k j) * min (L i) (L k))) 0 with h | h <;>
    nlinarith

end Replace
/-! ### Collecting the rows: (43.17) summed over `j` -/

section Collect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_j α_j Σ_ik P_jiP_jk v_ik(log 2 + log₊ + log₊) ≤ log 2·T_v + 2d(v)`, by (41.7). -/
private theorem eg_pos_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ}
    (hv0 : ∀ i k, 0 ≤ v i k) :
    ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        (v i k * (Real.log 2 + Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
          Real.posLog (wH (scatW S) i k / wH (scatW S) j k))) ≤
      Real.log 2 * twoDraw S v + 2 * wEnergy S v := by
  have ht := egt_excess (scatW S) v (eg_W_nonneg S) (fun i k => eg_W_symm hsym i k) hv0
  have e : ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
      (v i k * (Real.log 2 + Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
        Real.posLog (wH (scatW S) i k / wH (scatW S) j k))) =
      Real.log 2 * twoDraw S v + ∑ j, ∑ i, ∑ k, wAlpha (scatW S) j * wP (scatW S) j i *
        wP (scatW S) j k * v i k *
        (Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
          Real.posLog (wH (scatW S) i k / wH (scatW S) j k)) := by
    simp only [twoDraw, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by
        change _ = _ + scatAlpha S j * scatP S j i * scatP S j k * v i k * _; ring
  rw [e]; unfold wEnergy; linarith

/-- `Σ_j g_j Σ_i W_ji u_ij ≤ d(v) + Σ_j Σ_i W_ji |v_ij − g_ju_ij|`. -/
private theorem eg_gu_sum (S : Matrix ι ι ℂ) (hsym : Sᵀ = S) (v : ι → ι → ℝ) (g : ι → ℝ)
    (u : ι → ι → ℝ) :
    ∑ j, g j * ∑ i, scatW S j i * u i j ≤
      wEnergy S v + ∑ j, ∑ i, scatW S j i * |v i j - g j * u i j| := by
  unfold wEnergy
  have e : ∑ i, ∑ k, scatW S i k * v i k = ∑ j, ∑ i, scatW S j i * v i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [eg_W_symm hsym]
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hW := eg_W_nonneg S j i
  have h1 : g j * u i j ≤ v i j + |v i j - g j * u i j| := by
    have := neg_abs_le (v i j - g j * u i j); linarith
  have := mul_le_mul_of_nonneg_left h1 hW; linarith

/-- (43.17) summed over the rows with weights `ω_j ∈ [1/2, 1]`:
`Σ_j ω_j Σ_ik α_jP_jiP_jk(v_ikL⁺ − v_ijL_i − v_jkL_k)
≤ −𝒫(v)/2 + log 2·T_v + 2d(v) + ℓE_v + 2C_tβℓ(d(v) + E_v/2)`. -/
private theorem eg_bracket_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ}
    (hv0 : ∀ i k, 0 ≤ v i k) (hvs : ∀ i k, v i k = v k i) {ψ : ℝ → ℝ} (hψ : ∀ v, 0 < ψ v)
    (hu0 : ∀ c r, 0 ≤ profU ψ c r) {A : ℝ} (hA : 1 ≤ A) {Ct β c : ℝ} (hCt : 0 ≤ Ct)
    (hβ : 0 ≤ β) {ω g : ι → ℝ} (hω0 : ∀ j, 1 / 2 ≤ ω j) (hω1 : ∀ j, ω j ≤ 1)
    (hg : ∀ j, 0 ≤ g j) (X : ι → EuclideanSpace ℝ (Fin 4))
    (htl : ∀ Xi Xj Xk : EuclideanSpace ℝ (Fin 4),
      |profU ψ c (dist Xi Xk) -
          ‖Real.sqrt (ψ (Real.logb 2 (dist Xi Xj) - c)) • (Xi - Xj) -
            Real.sqrt (ψ (Real.logb 2 (dist Xk Xj) - c)) • (Xk - Xj)‖ ^ 2| ≤
        Ct * β * (profU ψ c (dist Xi Xj) + profU ψ c (dist Xj Xk))) :
    ∑ j, ω j * ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        (v i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
          v i j * logL A (wQ (scatW S) i j) - v j k * logL A (wQ (scatW S) j k)) ≤
      -(lossP A S v / 2) + Real.log 2 * twoDraw S v + 2 * wEnergy S v +
        Real.log (2 + A) * ((∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            |v i k - g j * profU ψ c ‖X i - X k‖|) +
          2 * ∑ j, ∑ i, scatW S j i * |v i j - g j * profU ψ c ‖X i - X j‖|) +
        2 * Ct * β * Real.log (2 + A) * (wEnergy S v +
          ∑ j, ∑ i, scatW S j i * |v i j - g j * profU ψ c ‖X i - X j‖|) := by
  have hA0 : (0 : ℝ) < A := by linarith
  set ℓ := Real.log (2 + A) with hℓdef
  have hℓ : Real.log (1 + A) ≤ ℓ := eg_log_le_ell hA0.le
  have hℓ0 : 0 ≤ ℓ := by linarith [eg_ell_ge hA]
  -- the row pieces
  set MinT : ι → ℝ := fun j => ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
      ((v i k - v i j - v k j) * min (logL A (wQ (scatW S) i j)) (logL A (wQ (scatW S) k j)))
    with hMin
  set PosT : ι → ℝ := fun j => ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
      (v i k * (Real.log 2 + Real.posLog (wH (scatW S) i k / wH (scatW S) i j) +
        Real.posLog (wH (scatW S) i k / wH (scatW S) j k))) with hPos
  set LossT : ι → ℝ := fun j => ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
      (v i k * Real.posLog (min (clipA A S i j) (clipA A S j k) /
          (clipA A S i k + clipA A S i j * clipA A S j k)) +
        v i j * Real.posLog (clipA A S i j / clipA A S j k)) with hLoss
  have hQ0 := eg_Q_nonneg S
  have hPos0 : ∀ j, 0 ≤ PosT j := fun j => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hQ0 j i k) (mul_nonneg (hv0 i k) (by
      have := Real.log_pos (one_lt_two : (1 : ℝ) < 2)
      have := Real.posLog_nonneg (x := wH (scatW S) i k / wH (scatW S) i j)
      have := Real.posLog_nonneg (x := wH (scatW S) i k / wH (scatW S) j k)
      linarith))
  have hLoss0 : ∀ j, 0 ≤ LossT j := fun j => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hQ0 j i k) (by
      have := hv0 i k; have := hv0 i j
      have := Real.posLog_nonneg (x := min (clipA A S i j) (clipA A S j k) /
          (clipA A S i k + clipA A S i j * clipA A S j k))
      have := Real.posLog_nonneg (x := clipA A S i j / clipA A S j k)
      positivity)
  have hrow : ∀ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        (v i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
          v i j * logL A (wQ (scatW S) i j) - v j k * logL A (wQ (scatW S) j k)) ≤
      MinT j + PosT j - LossT j := fun j => by
    refine (eg_row hsym hv0 hvs hA0 j).trans (le_of_eq ?_)
    congr 1; simp only [hMin, hPos, ← Finset.sum_add_distrib, mul_add]
  have hrowC : ∀ j, ω j * MinT j ≤
      ℓ * ((∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            |v i k - g j * profU ψ c ‖X i - X k‖|) +
          2 * ∑ i, scatW S j i * |v i j - g j * profU ψ c ‖X i - X j‖|) +
        2 * Ct * β * ℓ * (g j * ∑ i, scatW S j i * profU ψ c ‖X i - X j‖) := fun j =>
    eg_rowC hψ hu0 hA0.le hℓ hCt hβ (by linarith [hω0 j]) (hω1 j) (hg j) X htl j
  have hstep : ∀ j, ω j * ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
        (v i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
          v i j * logL A (wQ (scatW S) i j) - v j k * logL A (wQ (scatW S) j k)) ≤
      (ℓ * ((∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            |v i k - g j * profU ψ c ‖X i - X k‖|) +
          2 * ∑ i, scatW S j i * |v i j - g j * profU ψ c ‖X i - X j‖|) +
        2 * Ct * β * ℓ * (g j * ∑ i, scatW S j i * profU ψ c ‖X i - X j‖)) +
      PosT j - LossT j / 2 := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (hrow j) (by linarith [hω0 j] : 0 ≤ ω j)
    have h2 := hrowC j
    have h3 : ω j * PosT j ≤ PosT j := by nlinarith [hPos0 j, hω1 j]
    have h4 : LossT j / 2 ≤ ω j * LossT j := by nlinarith [hLoss0 j, hω0 j]
    have e : ω j * (MinT j + PosT j - LossT j) = ω j * MinT j + ω j * PosT j -
      ω j * LossT j := by ring
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j
  refine hsum.trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hP := eg_pos_sum hsym hv0
  have hL : ∑ j, LossT j / 2 = lossP A S v / 2 := by
    rw [← Finset.sum_div]; rfl
  have hG := eg_gu_sum S hsym v g (fun i j => profU ψ c ‖X i - X j‖)
  have hE1 : 0 ≤ ∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
      |v i k - g j * profU ψ c ‖X i - X k‖| :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hQ0 j i k) (abs_nonneg _)
  have hK : 0 ≤ 2 * Ct * β * ℓ := by positivity
  have := mul_le_mul_of_nonneg_left hG hK; rw [hL]
  have hPs : ∑ x, PosT x ≤ Real.log 2 * twoDraw S v + 2 * wEnergy S v := hP
  linarith

end Collect
/-! ### The generator bound at the matrix level (§43.2.3) -/

section Full

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Σ_j α_j Σ_ik W_ik(q_ij + q_kj)v_ik ≤ 2d(v)`. -/
private theorem eg_qsum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ}
    (hv0 : ∀ i k, 0 ≤ v i k) :
    ∑ j, scatAlpha S j * ∑ i, ∑ k, scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) * v i k ≤
      2 * wEnergy S v := by
  have e : ∑ j, scatAlpha S j * ∑ i, ∑ k, scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) *
      v i k = ∑ i, ∑ k, scatW S i k * v i k *
        ((∑ j, scatAlpha S j * wQ (scatW S) i j) + ∑ j, scatAlpha S j * wQ (scatW S) k j) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]; unfold wEnergy; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := eg_sum_alpha_q hsym i
  have h2 := eg_sum_alpha_q hsym k
  have h0 : 0 ≤ scatW S i k * v i k := mul_nonneg (eg_W_nonneg S i k) (hv0 i k)
  have := mul_le_mul_of_nonneg_left (by linarith : (∑ j, scatAlpha S j * wQ (scatW S) i j) +
    ∑ j, scatAlpha S j * wQ (scatW S) k j ≤ 2) h0
  linarith

/-- The generator bound of §43.2.3 at the matrix level: if every closing site `j` with
`α_j ≠ 0` contributes at most the right side of (41.6) multiplied by `v_ik` and summed, then
`Σ_j n_jΔ_j` is at most `−𝒫(v)/2` plus the collected costs of (43.16). -/
private theorem eg_matrix {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p n : ι → ℝ} {pm : ℝ} (hp0 : ∀ j, 0 < p j) (hp : ∀ j, p j ≤ pm) (hpm : pm ≤ 1 / 32)
    (hn : ∀ j, 0 ≤ n j) (hω0 : ∀ j, 1 / 2 ≤ n j * p j) (hω1 : ∀ j, n j * p j ≤ 1)
    (μ : ι → ℂ) {A Ce : ℝ} (hA : 1 ≤ A) (hCe : 0 ≤ Ce) {v : ι → ι → ℝ}
    (hv0 : ∀ i k, 0 ≤ v i k) (hvs : ∀ i k, v i k = v k i) (hvd : ∀ i, v i i = 0)
    {ψ : ℝ → ℝ} (hψ : ∀ v, 0 < ψ v) (hu0 : ∀ c r, 0 ≤ profU ψ c r) {Ct β c : ℝ}
    (hCt : 0 ≤ Ct) (hβ : 0 ≤ β) {g : ι → ℝ} (hg : ∀ j, 0 ≤ g j)
    (X : ι → EuclideanSpace ℝ (Fin 4))
    (htl : ∀ Xi Xj Xk : EuclideanSpace ℝ (Fin 4),
      |profU ψ c (dist Xi Xk) -
          ‖Real.sqrt (ψ (Real.logb 2 (dist Xi Xj) - c)) • (Xi - Xj) -
            Real.sqrt (ψ (Real.logb 2 (dist Xk Xj) - c)) • (Xk - Xj)‖ ^ 2| ≤
        Ct * β * (profU ψ c (dist Xi Xj) + profU ψ c (dist Xj Xk)))
    (Δ : ι → ℝ)
    (hΔ : ∀ j, scatAlpha S j ≠ 0 → Δ j ≤ ∑ i, ∑ k, v i k *
      (closeNu (p j) j i * closeNu (p j) j k *
        (scatW S i k * logL A (wQ (scatW S) i k) +
          2 * closeAperture (closeB0 S (p j) j) *
              deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) *
            (starRingEnd ℂ ((S - 1) i k) * μ j * closeC S (p j) j i k).re +
          closeAperture (closeB0 S (p j) j) * ‖closeC S (p j) j i k‖ ^ 2 *
            (Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) + Ce +
              Ce * Real.log (2 + A) * ‖μ j‖) +
          Ce * closeAperture (closeB0 S (p j) j) * scatW S i k *
            (wQ (scatW S) i j + wQ (scatW S) k j)) -
        scatW S i k * logL A (wQ (scatW S) i k)))
    (hΔ0 : ∀ j, scatAlpha S j = 0 → Δ j ≤ 0) :
    ∑ j, n j * Δ j ≤
      -(lossP A S v / 2) + Real.log 2 * twoDraw S v + 2 * wEnergy S v +
        Real.log (2 + A) * ((∑ j, ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            |v i k - g j * profU ψ c ‖X i - X k‖|) +
          2 * ∑ j, ∑ i, scatW S j i * |v i j - g j * profU ψ c ‖X i - X j‖|) +
        2 * Ct * β * Real.log (2 + A) * (wEnergy S v +
          ∑ j, ∑ i, scatW S j i * |v i j - g j * profU ψ c ‖X i - X j‖|) +
        4 * Real.log (2 + A) * Real.sqrt (wEnergy S v * ∑ i, ∑ k, v i k *
          ‖((S - 1) * Matrix.diagonal (fun j => ((n j * p j : ℝ) : ℂ) * μ j) * (S - 1)) i k‖ ^ 2) +
        16 * pm * Real.log (2 + A) * (∑ j, n j * p j * ‖μ j‖ * ∑ k, scatW S j k * v j k) +
        32 / 31 * (2 * Real.log (2 + A) * pm + Ce) * twoDraw S v +
        32 / 31 * Ce * Real.log (2 + A) * (∑ j, n j * p j * ‖μ j‖ *
          (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k)) +
        2 * Ce * wEnergy S v := by
  set ℓ := Real.log (2 + A) with hℓdef
  have hℓ1 : 1 ≤ ℓ := eg_ell_ge hA
  have hstep : ∀ j, n j * Δ j ≤
      n j * p j * (∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
          (v i k * Real.log (1 + A * (wH (scatW S) i k + wH (scatW S) i j * wH (scatW S) j k)) -
            v i j * logL A (wQ (scatW S) i j) - v j k * logL A (wQ (scatW S) j k))) +
        (∑ i, ∑ k, 2 * deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k) * v i k *
          (starRingEnd ℂ ((S - 1) i k) *
            ((S - 1) i j * (((n j * p j : ℝ) : ℂ) * μ j) * (S - 1) j k)).re) +
        16 * pm * ℓ * (n j * p j) * ‖μ j‖ * (∑ k, scatW S j k * v j k) +
        32 / 31 * (2 * ℓ * pm + Ce) *
          (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) +
        32 / 31 * Ce * ℓ * (n j * p j) * ‖μ j‖ *
          (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) +
        Ce * (scatAlpha S j * ∑ i, ∑ k, scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) *
          v i k) := fun j => by
    by_cases hα : scatAlpha S j = 0
    · have hr : ∀ k, (S - 1) j k = 0 := eg_row_zero hα
      have hW : ∀ k, scatW S j k = 0 := fun k => by unfold scatW; rw [hr k]; simp
      refine (mul_nonpos_of_nonneg_of_nonpos (hn j) (hΔ0 j hα)).trans (le_of_eq ?_)
      simp [hα, hr, hW, scatP]
    · rw [← eg_sum_site hsym hvs A (p j) pm (n j) Ce j (μ j)]
      have h1 := mul_le_mul_of_nonneg_left (hΔ j hα) (hn j)
      refine h1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact eg_site_pt hS hsym hv0 hvd hA (hp0 j) (hp j) hpm (hn j) (hω1 j) hCe hα (μ j) i k
  refine (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep j).trans ?_
  simp only [Finset.sum_add_distrib]
  -- the six sums
  have hB := eg_bracket_sum hsym hv0 hvs hψ hu0 hA hCt hβ (ω := fun j => n j * p j) hω0 hω1 hg
    X htl
  have hLin : ∑ j, ∑ i, ∑ k, 2 * deriv (entryF A (scatAlpha S i * scatAlpha S k))
        (scatW S i k) * v i k * (starRingEnd ℂ ((S - 1) i k) *
          ((S - 1) i j * (((n j * p j : ℝ) : ℂ) * μ j) * (S - 1) j k)).re ≤
      4 * ℓ * Real.sqrt (wEnergy S v * ∑ i, ∑ k, v i k *
          ‖((S - 1) * Matrix.diagonal (fun j => ((n j * p j : ℝ) : ℂ) * μ j) * (S - 1)) i k‖ ^ 2) :=
        by
    rw [eg_sum_lin S (fun i k => deriv (entryF A (scatAlpha S i * scatAlpha S k)) (scatW S i k))
      v (fun j => n j * p j) μ]
    exact eg_cs S _ (by linarith) (fun i k => (eg_deriv_entryF_le hA
      (mul_nonneg (eg_alpha_nonneg S i) (eg_alpha_nonneg S k)) (eg_W_nonneg S i k)).1)
      (fun i k => (eg_deriv_entryF_le hA
      (mul_nonneg (eg_alpha_nonneg S i) (eg_alpha_nonneg S k)) (eg_W_nonneg S i k)).2) hv0
  have e3 : ∑ j, 16 * pm * ℓ * (n j * p j) * ‖μ j‖ * ∑ k, scatW S j k * v j k =
      16 * pm * ℓ * ∑ j, n j * p j * ‖μ j‖ * ∑ k, scatW S j k * v j k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ j, 32 / 31 * (2 * ℓ * pm + Ce) *
      (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) =
      32 / 31 * (2 * ℓ * pm + Ce) * twoDraw S v := by
    rw [twoDraw, Finset.mul_sum]
  have e5 : ∑ j, 32 / 31 * Ce * ℓ * (n j * p j) * ‖μ j‖ *
      (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) =
      32 / 31 * Ce * ℓ * ∑ j, n j * p j * ‖μ j‖ *
        (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h6 : ∑ j, Ce * (scatAlpha S j * ∑ i, ∑ k, scatW S i k *
      (wQ (scatW S) i j + wQ (scatW S) k j) * v i k) ≤ 2 * Ce * wEnergy S v := by
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (eg_qsum hsym hv0) hCe; linarith
  rw [e3, e4, e5]; linarith

end Full
/-! ### The integrated feeding terms: second line of (43.16) -/

section Second

variable {κ α : Type*} [Fintype κ] [MeasurableSpace α] {ρ : Measure α}

/-- Linearity of the integral for a double sum. -/
private theorem eg_int2 (c : κ → κ → ℝ) (f : κ → κ → α → ℝ)
    (hf : ∀ i k, Integrable (f i k) ρ) :
    Integrable (fun y => ∑ i, ∑ k, c i k * f i k y) ρ ∧
      ∫ y, ∑ i, ∑ k, c i k * f i k y ∂ρ = ∑ i, ∑ k, c i k * ∫ y, f i k y ∂ρ := by
  have h1 : ∀ i, Integrable (fun y => ∑ k, c i k * f i k y) ρ := fun i =>
    integrable_finsetSum _ fun k _ => (hf i k).const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hf i k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- Linearity of the integral for a triple sum. -/
private theorem eg_int3 (c : κ → κ → κ → ℝ) (f : κ → κ → κ → α → ℝ)
    (hf : ∀ j i k, Integrable (f j i k) ρ) :
    Integrable (fun y => ∑ j, ∑ i, ∑ k, c j i k * f j i k y) ρ ∧
      ∫ y, ∑ j, ∑ i, ∑ k, c j i k * f j i k y ∂ρ =
        ∑ j, ∑ i, ∑ k, c j i k * ∫ y, f j i k y ∂ρ := by
  have h1 : ∀ j, Integrable (fun y => ∑ i, ∑ k, c j i k * f j i k y) ρ ∧
      ∫ y, ∑ i, ∑ k, c j i k * f j i k y ∂ρ = ∑ i, ∑ k, c j i k * ∫ y, f j i k y ∂ρ :=
    fun j => eg_int2 (c j) (f j) (hf j)
  refine ⟨integrable_finsetSum _ fun j _ => (h1 j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ => (h1 j).1]
  exact Finset.sum_congr rfl fun j _ => (h1 j).2

variable {N : ℕ}

/-- `r_ik² ≤ 2(r_ij² + r_jk²)`. -/
private theorem eg_r_tri (X : Site N → EuclideanSpace ℝ (Fin 4)) (i j k : Site N) :
    ‖X i - X k‖ ^ 2 ≤ 2 * (‖X i - X j‖ ^ 2 + ‖X j - X k‖ ^ 2) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (X i) (X j) (X k)
  nlinarith [norm_nonneg (X i - X k), norm_nonneg (X i - X j), norm_nonneg (X j - X k),
    sq_nonneg (‖X i - X j‖ - ‖X j - X k‖)]

variable [NeZero N]

/-- The second line of (43.16) at a fixed state: `∫(M_v + J_v) ≤ (16(|C₀| + 1) + 5)𝒥`, from
`∫v_ik ≤ r_ik²` and §41.1.5. -/
private theorem eg_second {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (hsym : Sᵀ = S) (ω : Site N → ℝ) (μ : Site N → ℂ) (hω : ∀ j, 0 ≤ ω j ∧ ω j ≤ 1) {C₀ : ℝ}
    (hμ : ∀ j, ‖μ j‖ ≤ C₀) (v : ℝ × ℝ → Site N → Site N → ℝ)
    (hint : ∀ i k, Integrable (fun y => v y i k) (volume.restrict (torusBox N)))
    (hbd : ∀ i k, ∫ y in torusBox N, v y i k ≤ ‖siteVec N i - siteVec N k‖ ^ 2) :
    ∫ y in torusBox N, ((∑ i, ∑ k, v y i k *
          ‖((S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)) i k‖ ^ 2) +
        ∑ j, ω j * ‖μ j‖ * ((∑ k, scatW S j k * v y j k) +
          scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v y i k)) ≤
      (16 * (|C₀| + 1) + 5) * ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
  set X := siteVec N
  set U := (S - 1) * Matrix.diagonal (fun j => (ω j : ℂ) * μ j) * (S - 1)
  set ρ' : Measure (ℝ × ℝ) := volume.restrict (torusBox N)
  obtain ⟨hi1, he1⟩ := eg_int2 (fun i k => ‖U i k‖ ^ 2) (fun i k y => v y i k) hint
  obtain ⟨hi2, he2⟩ := eg_int2 (fun j k => ω j * ‖μ j‖ * scatW S j k) (fun j k y => v y j k)
    hint
  obtain ⟨hi3, he3⟩ := eg_int3
    (fun j i k => ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)))
    (fun j i k y => v y i k) (fun j => hint)
  have hpt : ∀ y, (∑ i, ∑ k, v y i k * ‖U i k‖ ^ 2) +
      ∑ j, ω j * ‖μ j‖ * ((∑ k, scatW S j k * v y j k) +
        scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v y i k) =
      (∑ i, ∑ k, ‖U i k‖ ^ 2 * v y i k) +
        ((∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * v y j k) +
          ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
            v y i k) := fun y => by
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hpt]
  change ∫ y, ((∑ i, ∑ k, ‖U i k‖ ^ 2 * v y i k) +
        ((∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * v y j k) +
          ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
            v y i k)) ∂ρ' ≤ _
  have hi23 : Integrable (fun y => (∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * v y j k) +
      ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
        v y i k) ρ' := hi2.add hi3
  rw [integral_add hi1 hi23, integral_add hi2 hi3, he1, he2, he3]
  -- bounds
  have hW0 := eg_W_nonneg S
  have hμ0 : ∀ j, 0 ≤ ω j * ‖μ j‖ := fun j => mul_nonneg (hω j).1 (norm_nonneg _)
  have hrow : ∀ j, siteEnergy S j = ∑ k, scatW S j k * ‖X j - X k‖ ^ 2 := fun j => by
    rw [siteEnergy_eq_rowEn]; rfl
  have b1 : ∑ i, ∑ k, ‖U i k‖ ^ 2 * ∫ y, v y i k ∂ρ' ≤
      16 * (|C₀| + 1) * ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
    have hs := egt_signed C₀ S hS hsym ω μ hω hμ X
    rw [show ∑ j, ω j * ‖μ j‖ * siteEnergy S j = ∑ j, ω j * ‖μ j‖ * rowEn (scatW S) X j from
      Finset.sum_congr rfl fun j _ => by rw [siteEnergy_eq_rowEn]]
    refine le_trans ?_ hs
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hbd i k) (sq_nonneg _)
  have b2 : ∑ j, ∑ k, ω j * ‖μ j‖ * scatW S j k * ∫ y, v y j k ∂ρ' ≤
      ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hrow, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbd j k) (mul_nonneg (hμ0 j) (hW0 j k))
  have b3 : ∑ j, ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
      ∫ y, v y i k ∂ρ' ≤ 4 * ∑ j, ω j * ‖μ j‖ * siteEnergy S j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hQ0 : ∀ i k, 0 ≤ scatAlpha S j * (scatP S j i * scatP S j k) := fun i k => by
      rw [← mul_assoc]; exact eg_Q_nonneg S j i k
    calc ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
          ∫ y, v y i k ∂ρ'
        ≤ ∑ i, ∑ k, ω j * ‖μ j‖ * (scatAlpha S j * (scatP S j i * scatP S j k)) *
            (2 * (‖X i - X j‖ ^ 2 + ‖X j - X k‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left ((hbd i k).trans (eg_r_tri X i j k))
              (mul_nonneg (hμ0 j) (hQ0 i k))
      _ = 2 * (ω j * ‖μ j‖) * ((∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            ‖X i - X j‖ ^ 2) + ∑ i, ∑ k, scatAlpha S j * scatP S j i * scatP S j k *
            ‖X j - X k‖ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 4 * (ω j * ‖μ j‖ * siteEnergy S j) := by
          rw [eg_sum_PP_left S j (fun i => ‖X i - X j‖ ^ 2),
            eg_sum_PP_right S j (fun k => ‖X j - X k‖ ^ 2), hrow]
          have : ∑ i, scatW S j i * ‖X i - X j‖ ^ 2 = ∑ k, scatW S j k * ‖X j - X k‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
          rw [this]; ring
  have hd0 : ∀ j, 0 ≤ siteEnergy S j := fun j => by
    rw [hrow]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hW0 j k) (sq_nonneg _)
  have hJ0 : 0 ≤ ∑ j, ω j * ‖μ j‖ * siteEnergy S j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hμ0 j) (hd0 j)
  linarith

end Second
/-! ### The cut weight and the closing sites of the experiment -/

section CutWeight

variable {N : ℕ}

/-- `u ≥ 0` for a positive profile. -/
private theorem eg_u_nonneg {ψ : ℝ → ℝ} (hψ : ∀ v, 0 < ψ v) (c r : ℝ) : 0 ≤ profU ψ c r := by
  unfold profU
  split_ifs
  · exact mul_nonneg (sq_nonneg _) (hψ _).le
  · exact le_rfl

/-- `v ≥ 0`. -/
private theorem eg_cw_nonneg {ψ : ℝ → ℝ} (hψ : ∀ v, 0 < ψ v) (b : ℝ → ℝ)
    {G : ℝ × ℝ → Site N → ℝ} (hG : ∀ y i, 0 ≤ G y i) (L₀ s : ℝ) (y : ℝ × ℝ) (i k : Site N) :
    0 ≤ cutWeight ψ b G L₀ s y i k := by
  unfold cutWeight symWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (eg_u_nonneg hψ _ _) (add_nonneg (hG y i) (hG y k)))
      zero_le_two
  · exact le_rfl

/-- `v_ki = v_ik`. -/
private theorem eg_cw_symm (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i k : Site N) : cutWeight ψ b G L₀ s y i k = cutWeight ψ b G L₀ s y k i := by
  simp only [cutWeight, symWeight, norm_sub_rev (siteVec N k), add_comm (G y k)]

/-- `v_ii = 0`. -/
private theorem eg_cw_diag (ψ b : ℝ → ℝ) (G : ℝ × ℝ → Site N → ℝ) (L₀ s : ℝ) (y : ℝ × ℝ)
    (i : Site N) : cutWeight ψ b G L₀ s y i i = 0 := by
  simp [cutWeight, symWeight, profU]

/-- `y ↦ v_ik` is integrable on `[0, N)²`. -/
private theorem eg_cw_int {CG L₀ : ℝ} {G : ℝ × ℝ → Site N → ℝ} (hG : IsSpreadKernel N CG L₀ G)
    (ψ b : ℝ → ℝ) (s : ℝ) (i k : Site N) :
    Integrable (fun y => cutWeight ψ b G L₀ s y i k) (volume.restrict (torusBox N)) := by
  have hGi : ∀ i, Integrable (fun y => G y i) (volume.restrict (torusBox N)) := fun i =>
    Integrable.of_integral_ne_zero (by rw [hG.mass i]; exact one_ne_zero)
  simp only [cutWeight, symWeight]
  split_ifs
  · exact (((hGi i).add (hGi k)).const_mul _).div_const 2
  · exact integrable_zero _ _ _

end CutWeight

/-- The collection of the costs of (43.16): every coefficient is at most
`K = 10 + 4C_e + 4C_t + 4C_m + 4C_eC_m` (`log 2 < 1`, `p_m ≤ 1/32`, `β ≤ 1`, `ℓ ≥ 1`). -/
private theorem eg_arith {d E E1 E2 T R J J1 J2 ℓ β pm Ce Ct Cm Lo K : ℝ}
    (hE : E = E1 + 2 * E2) (hJ : J = J1 + J2) (hd : 0 ≤ d) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hT0 : 0 ≤ T) (hT : T ≤ Cm * (d + E)) (hR : 0 ≤ R) (hJ1 : 0 ≤ J1) (hJ2 : 0 ≤ J2)
    (hℓ : 1 ≤ ℓ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hpm0 : 0 ≤ pm) (hpm : pm ≤ 1 / 32)
    (hCe : 0 ≤ Ce) (hCt : 0 ≤ Ct) (hCm : 0 ≤ Cm)
    (hK : 10 + 4 * Ce + 4 * Ct + 4 * Cm + 4 * Ce * Cm ≤ K) :
    -(Lo / 2) + Real.log 2 * T + 2 * d + ℓ * (E1 + 2 * E2) + 2 * Ct * β * ℓ * (d + E2) +
        4 * ℓ * R + 16 * pm * ℓ * J1 + 32 / 31 * (2 * ℓ * pm + Ce) * T +
        32 / 31 * Ce * ℓ * J2 + 2 * Ce * d ≤
      K * (1 + ℓ * β) * d - Lo / 2 + K * ℓ * (E + R + J + pm * d) := by
  subst hE hJ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hE0 : 0 ≤ E1 + 2 * E2 := by linarith
  have hlog : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have t1 : Real.log 2 * T ≤ T := mul_le_of_le_one_left hT0 hlog.le
  have t2 : T ≤ Cm * d + Cm * (E1 + 2 * E2) := by linarith
  have p1 := mul_le_mul_of_nonneg_left t2 hCe
  have p2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg hℓ0 hpm0)
  have e1 : Cm * (E1 + 2 * E2) ≤ Cm * (ℓ * (E1 + 2 * E2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE0 hℓ) hCm
  have e2 : Ce * (Cm * (E1 + 2 * E2)) ≤ Ce * (Cm * (ℓ * (E1 + 2 * E2))) :=
    mul_le_mul_of_nonneg_left e1 hCe
  have e3 : ℓ * pm * (Cm * (E1 + 2 * E2)) ≤ 1 / 32 * (Cm * (ℓ * (E1 + 2 * E2))) := by
    have : 0 ≤ Cm * (ℓ * (E1 + 2 * E2)) := by positivity
    nlinarith
  have e4 : Ct * β * ℓ * E2 ≤ Ct * ℓ * E2 := by
    have : 0 ≤ Ct * ℓ * E2 := by positivity
    nlinarith
  have j1 : pm * ℓ * J1 ≤ 1 / 32 * (ℓ * J1) := by
    have : 0 ≤ ℓ * J1 := by positivity
    nlinarith
  have hCeCm : 0 ≤ Ce * Cm := mul_nonneg hCe hCm
  have g_d : (2 + 2 * Ce + Cm + 2 * Ce * Cm) * d ≤ K * d :=
    mul_le_mul_of_nonneg_right (by linarith) hd
  have g_b : 2 * Ct * (ℓ * β * d) ≤ K * (ℓ * β * d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g_E : (1 + 2 * Cm + 2 * Ce * Cm + Ct) * (ℓ * (E1 + 2 * E2)) ≤
      K * (ℓ * (E1 + 2 * E2)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g_R : 4 * (ℓ * R) ≤ K * (ℓ * R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g_J : (1 + 2 * Ce) * (ℓ * (J1 + J2)) ≤ K * (ℓ * (J1 + J2)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have g_p : 3 * Cm * (ℓ * pm * d) ≤ K * (ℓ * pm * d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have n1 : 0 ≤ Ce * Cm * d := by positivity
  have n2 : 0 ≤ Ce * Cm * (ℓ * (E1 + 2 * E2)) := by positivity
  have n3 : 0 ≤ Cm * (ℓ * (E1 + 2 * E2)) := by positivity
  have n4 : 0 ≤ Ce * T := by positivity
  have n5 : 0 ≤ ℓ * pm * T := by positivity
  have n6 : 0 ≤ ℓ * J1 := by positivity
  have n7 : 0 ≤ Ce * (ℓ * J1) := by positivity
  have n8 : 0 ≤ Ce * (ℓ * J2) := by positivity
  have n9 : 0 ≤ ℓ * J2 := by positivity
  have n10 : 0 ≤ Ct * ℓ * E2 := by positivity
  have n11 : 0 ≤ Ct * ℓ * E1 := by positivity
  have n12 : 0 ≤ Cm * (ℓ * pm * d) := by positivity
  have n13 : 0 ≤ ℓ * pm * Cm * (E1 + 2 * E2) := by positivity
  nlinarith

section ExperimentSites

/-- At a site with an open copy and `0 < p_x < 1`, the state after one closure at `x` is
measurable in the shift and unitary. -/
private theorem eg_site_meas (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1)
    (hβ : 0 < copyBeta e.τ e.ncp) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x)
    {A : Finset (Fin e.m)} (y : Fin e.m → ℝ) {x : Site e.N}
    (hn : 0 < openCount (e.closed A) x)
    (hp0 : 0 < copyP e.τ (e.closed A) x) (hp1 : copyP e.τ (e.closed A) x < 1) :
    (∀ i k, Measurable fun z => (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) x) x
        (closePhase (copyBeta e.τ e.ncp) z)) i k) ∧
      ∀ z, 1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) x) x
        (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ := by
  unfold openCount at hn
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hn
  rw [Finset.mem_filter] at hk
  have ha : e.lab (x, k) ∉ A := by rw [← eg_mem_closed]; exact hk.2
  have hl : (e.lab.symm (e.lab (x, k))).1 = x := by rw [Equiv.symm_apply_apply]
  have h := eg_close_meas e hτ0 hτ1 hβ hw y ha (by rw [hl]; exact hp0) (by rw [hl]; exact hp1)
  rw [hl] at h; exact h

end ExperimentSites
/-- (43.16) at a fixed state of the experiment with `max p_j ≤ p_m ≤ 1/32` and
`min ω_j ≥ 1/2`: the generator of `ℋ(v)` with frozen weights, and `∫(M_v + J_v) ≤ C𝒥`. -/
theorem entropy_gen {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (CG : ℝ) (hCG : 0 < CG) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Experiment), e.χ = χ → 0 < e.M → 0 ≤ e.τ →
      e.τ ≤ 1 → copyBeta e.τ e.ncp / (shiftCut e.M / markProb e.M) ≤ c₀ →
    ∀ (w : e.Sample), (∀ x, 0 ≤ w.2 x) → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ) (pm : ℝ),
      pm ≤ 1 / 32 → (∀ i, copyP e.τ (e.closed A) i ≤ pm) →
      (∀ i, 1 / 2 ≤ copyOmega e.τ (e.closed A) i) →
    ∀ (Aₗ L₀ β t₀ : ℝ) (b ψ : ℝ → ℝ) (G : ℝ × ℝ → Site e.N → ℝ),
      1 ≤ Aₗ → 1 ≤ L₀ → L₀ ≤ e.N → IsSpreadKernel e.N CG L₀ G → 0 < β →
      β ≤ Real.log 2 / 2 → IsLogLip β ψ → (∀ s ∈ Set.Icc 0 t₀, b s ≤ Real.logb 2 L₀) →
    ∀ s ∈ Set.Icc 0 t₀,
      let S := e.state w A y
      let ℓ := Real.log (2 + Aₗ)
      let ωc : Site e.N → ℝ := fun i => copyOmega e.τ (e.closed A) i
      let μ := e.copyMean w A y
      let U₀ := (S - 1) * Matrix.diagonal (fun j => (ωc j : ℂ) * μ j) * (S - 1)
      let v : ℝ × ℝ → Site e.N → Site e.N → ℝ := fun yc => cutWeight ψ b G L₀ s yc
      let Mv : ℝ × ℝ → ℝ := fun yc => ∑ i, ∑ k, v yc i k * ‖U₀ i k‖ ^ 2
      let Jv : ℝ × ℝ → ℝ := fun yc => ∑ j, ωc j * ‖μ j‖ *
        ((∑ k, scatW S j k * v yc j k) +
          scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v yc i k)
      (∀ yc, clockGen (fun _ => e.shift) (fun A' y' _ => entropyH Aₗ (e.state w A' y') (v yc))
          A y 0 ≤
        C * (1 + ℓ * β) * wEnergy S (v yc) - lossP Aₗ S (v yc) / 2 +
          C * ℓ * (cutErr S ψ b G L₀ s yc + Real.sqrt (wEnergy S (v yc) * Mv yc) + Jv yc +
            pm * wEnergy S (v yc))) ∧
      ∫ yc in torusBox e.N, (Mv yc + Jv yc) ≤ C * e.feedJ w A y := by
  obtain ⟨c₁, Ce, hc₁, hCe, hEM⟩ := entry_mean hχ
  obtain ⟨c₂, Ca, hc₂, hCa, hAM⟩ := angular_moments hχ
  obtain ⟨Ct, hCt, hTL⟩ := two_leg
  obtain ⟨Cm, hCm, hCM⟩ := cut_moments CG hCG
  obtain ⟨Cb, -, hCB⟩ := cut_bounds CG hCG
  refine ⟨min c₁ c₂, 10 + 4 * Ce + 4 * Ct + 4 * Cm + 4 * Ce * Cm + (16 * (|Ca| + 1) + 5),
    lt_min hc₁ hc₂, by positivity, ?_⟩
  intro e hχe hM hτ0 hτ1 hc w hw A y pm hpm hp hω Aₗ L₀ β t₀ b ψ G hA hL1 hLN hG hβ hβ2 hψ hb
    s hs
  dsimp only
  have hχ' : IsShiftCutoff e.χ := hχe ▸ hχ
  have := Experiment.shift_isProb e hχ'
  obtain ⟨hSu, hSs⟩ := Experiment.state_unitary e hτ0 hτ1 hw A y
  set S := e.state w A y with hSdef
  set βc := copyBeta e.τ e.ncp with hβc
  set Λ := shiftCut e.M / markProb e.M with hΛ
  have hΛ0 : 0 < Λ := div_pos (Real.rpow_pos_of_pos hM _) (Real.exp_pos _)
  have hsh : e.shift = shiftLaw χ Λ βc.toNNReal := by rw [← hχe]; rfl
  set n : Site e.N → ℝ := fun x => (openCount (e.closed A) x : ℝ) with hndef
  set p : Site e.N → ℝ := fun x => copyP e.τ (e.closed A) x with hpdef
  have hωe : ∀ x, copyOmega e.τ (e.closed A) x = n x * p x := fun x => rfl
  have hβc0 : 0 ≤ βc := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hnp : ∀ x, 0 < n x * p x := fun x => by have := hω x; rw [hωe] at this; linarith
  have hn0 : ∀ x, 0 ≤ n x := fun x => Nat.cast_nonneg _
  have hp0 : ∀ x, 0 < p x := fun x => by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (hn0 x) (not_lt.1 h)
    linarith [hnp x]
  have hnpos : ∀ x, 0 < openCount (e.closed A) x := fun x => by
    by_contra h
    have h0 : n x = 0 := by simp only [hndef, Nat.eq_zero_of_not_pos h, Nat.cast_zero]
    have := hnp x; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hβpos : 0 < βc := by
    rcases hβc0.eq_or_lt with h | h
    · have := hp0 0
      simp only [hpdef, copyP, ← hβc, ← h, zero_div] at this
      exact absurd this (lt_irrefl 0)
    · exact h
  have hp1 : ∀ x, p x ≤ 1 / 32 := fun x => (hp x).trans hpm
  have hω1 : ∀ x, n x * p x ≤ 1 := fun x => by
    have ht : copyT e.τ (e.closed A) x = e.τ + βc * n x := rfl
    have hnx : (1 : ℝ) ≤ n x := Nat.one_le_cast.2 (hnpos x)
    have ht0 : 0 < copyT e.τ (e.closed A) x := by rw [ht]; nlinarith
    change n x * (βc / copyT e.τ (e.closed A) x) ≤ 1
    rw [mul_div_assoc', div_le_one ht0, ht]; linarith
  have hω0 : ∀ x, 1 / 2 ≤ n x * p x := fun x => by have := hω x; rwa [hωe] at this
  have hpm0 : 0 ≤ pm := (hp0 0).le.trans (hp 0)
  -- the angular mean
  have hμ : ∀ x, e.copyMean w A y x = closeMean e.shift βc (closeB0 S (p x) x) := fun x => by
    unfold Experiment.copyMean; rw [ite_eq_left (hnpos x)]; rfl
  have hμb : ∀ x, ‖e.copyMean w A y x‖ ≤ Ca := fun x => by
    rw [hμ x]
    have hap : closeAperture (closeB0 S (p x) x) = p x * closeRowSigma S (p x) x :=
      eg_aperture hSu (p x) x
    obtain ⟨hσ1, -⟩ := eg_sigma_bounds S (hp0 x).le x
    have hσ0 : 0 ≤ closeRowSigma S (p x) x := by
      have := eg_alpha_nonneg S x
      have : 0 ≤ (1 - p x) * scatAlpha S x := mul_nonneg (by linarith [hp1 x]) this
      linarith
    have hb1 : ‖closeB0 S (p x) x‖ ≤ 1 := by
      have h1 : 0 ≤ 1 - ‖closeB0 S (p x) x‖ ^ 2 := by
        have := mul_nonneg (hp0 x).le hσ0; rw [← hap] at this; exact this
      nlinarith [norm_nonneg (closeB0 S (p x) x)]
    unfold closeMean
    split_ifs with h
    · rw [norm_zero]; exact hCa.le
    · have hlt : ‖closeB0 S (p x) x‖ < 1 := lt_of_le_of_ne hb1 h
      have := (hAM βc Λ hβpos hΛ0 (hc.trans (min_le_right _ _)) _ hlt).2.1
      unfold closeMean at this; rw [ite_eq_right h] at this
      rw [hsh]; exact this
  -- the cut weight
  have hψp : ∀ v, 0 < ψ v := hψ.pos
  have hu0 : ∀ c r, 0 ≤ profU ψ c r := eg_u_nonneg hψp
  simp only [hωe]
  refine ⟨fun yc => ?_, ?_⟩
  · set v := cutWeight ψ b G L₀ s yc with hvdef
    have hv0 : ∀ i k, 0 ≤ v i k := fun i k => eg_cw_nonneg hψp b hG.nonneg L₀ s yc i k
    have hvs : ∀ i k, v i k = v k i := fun i k => eg_cw_symm ψ b G L₀ s yc i k
    have hvd : ∀ i, v i i = 0 := fun i => eg_cw_diag ψ b G L₀ s yc i
    -- the generator as a sum over the closing sites
    rw [eg_gen e hτ0 hτ1 hβpos hw A y (fun x => ⟨hp0 x, by linarith [hp1 x]⟩)
      (by linarith : (0 : ℝ) ≤ Aₗ) v]
    have hmat := eg_matrix hSu hSs (p := p) (n := n) hp0 hp hpm hn0 hω0 hω1
      (e.copyMean w A y) hA hCe.le hv0 hvs hvd hψp hu0 hCt.le hβ.le (g := G yc)
      (fun j => hG.nonneg yc j) (siteVec e.N) (hTL β ψ hβ hβ2 hψ (b s) 4)
      (fun x => (∫ z, entropyH Aₗ (1 + closeNew S (p x) x (closePhase βc z)) v ∂e.shift) -
        entropyH Aₗ S v) ?_ ?_
    · refine hmat.trans ?_
      have hT := (hCM e.N L₀ β t₀ b ψ G hL1 hLN hG hβ hβ2 hψ hb s hs S hSu).2.1 yc
      have hd0 : 0 ≤ wEnergy S v := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (eg_W_nonneg S i k) (hv0 i k)
      have hJe : ∑ j, n j * p j * ‖e.copyMean w A y j‖ * ((∑ k, scatW S j k * v j k) +
          scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) =
          (∑ j, n j * p j * ‖e.copyMean w A y j‖ * ∑ k, scatW S j k * v j k) +
            ∑ j, n j * p j * ‖e.copyMean w A y j‖ *
              (scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hβ1 : β ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have hPP := fun j => Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
        fun k (_ : k ∈ Finset.univ) =>
          mul_nonneg (mul_nonneg (eg_P_nonneg S j i) (eg_P_nonneg S j k)) (hv0 i k)
      refine eg_arith (E := cutErr S ψ b G L₀ s yc) rfl hJe hd0 ?_ ?_
        (Finset.sum_nonneg fun j _ => mul_nonneg (eg_alpha_nonneg S j) (hPP j)) hT
        (Real.sqrt_nonneg _) ?_ ?_ (eg_ell_ge hA) hβ.le hβ1 hpm0 hpm hCe.le hCt.le hCm.le
        (by linarith [abs_nonneg Ca])
      · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg
          fun k _ => mul_nonneg (eg_Q_nonneg S j i k) (abs_nonneg _)
      · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
          mul_nonneg (eg_W_nonneg S j i) (abs_nonneg _)
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hnp j).le (norm_nonneg _))
          (Finset.sum_nonneg fun k _ => mul_nonneg (eg_W_nonneg S j k) (hv0 j k))
      · exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hnp j).le (norm_nonneg _))
          (mul_nonneg (eg_alpha_nonneg S j) (hPP j))
    · -- sites with `α_j ≠ 0`: (41.6)
      intro x hα
      have hσ : closeRowSigma S (p x) x ≠ 0 := by
        obtain ⟨hσ1, -⟩ := eg_sigma_bounds S (hp0 x).le x
        have := lt_of_le_of_ne (eg_alpha_nonneg S x) (Ne.symm hα)
        have : 0 < (1 - p x) * scatAlpha S x := mul_pos (by linarith [hp1 x]) this
        linarith
      obtain ⟨hmeas, hunit⟩ := eg_site_meas e hτ0 hτ1 hβpos hw y (hnpos x) (hp0 x)
        (by linarith [hp1 x])
      have hint := eg_term_integrable (A := Aₗ) (by linarith) (ν := e.shift) hmeas hunit
      rw [eg_int_entropy hint v]
      have hW' : ∀ z, scatW (1 + closeNew S (p x) x (closePhase βc z)) =
          fun a d => ‖closeNew S (p x) x (closePhase βc z) a d‖ ^ 2 := fun z => by
        funext a d; unfold scatW; rw [add_sub_cancel_left]
      have hH : entropyH Aₗ S v = ∑ i, ∑ k, v i k * (scatW S i k * logL Aₗ (wQ (scatW S) i k)) := by
        unfold entropyH
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hH, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (hv0 i k)
      have h := hEM βc Λ hβpos hΛ0 (hc.trans (min_le_left _ _)) Aₗ hA S hSu hSs (p x) (hp0 x)
        (hp1 x) x hσ i k
      dsimp only at h
      have hL : (∫ z, scatW (1 + closeNew S (p x) x (closePhase βc z)) i k *
          logL Aₗ (wQ (scatW (1 + closeNew S (p x) x (closePhase βc z))) i k) ∂e.shift) =
          ∫ z, ‖closeNew S (p x) x (closePhase βc z) i k‖ ^ 2 *
            logL Aₗ (wQ (fun a d => ‖closeNew S (p x) x (closePhase βc z) a d‖ ^ 2) i k)
              ∂e.shift := by
        simp_rw [hW']
      refine (le_of_eq hL).trans ?_
      rw [hsh, hμ x, hsh]; exact h
    · -- sites with `α_j = 0`: the closure does not move the state
      intro x hα
      have hr : ∀ k, (S - 1) x k = 0 := eg_row_zero hα
      have hcz : ∀ k, (S - 1) k x = 0 := fun k => by rw [eg_B_symm hSs]; exact hr k
      have h1 : ∀ z, 1 + closeNew S (p x) x (closePhase βc z) = S := fun z => by
        rw [eg_closeNew_zero hr hcz]; abel
      simp_rw [h1]; rw [integral_const, probReal_univ, one_smul, sub_self]
  · -- the second line of (43.16)
    obtain ⟨-, hc2, -, -⟩ := hCB e.N L₀ β t₀ b ψ G hL1 hLN hG hβ hβ2 hψ hb s hs
    have h2 := eg_second hSu hSs (fun j => n j * p j) (e.copyMean w A y)
      (fun j => ⟨(hnp j).le, hω1 j⟩) hμb (fun yc => cutWeight ψ b G L₀ s yc)
      (fun i k => eg_cw_int hG ψ b s i k) hc2
    refine h2.trans ?_
    have hF : 0 ≤ ∑ j, n j * p j * ‖e.copyMean w A y j‖ * siteEnergy S j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hnp j).le (norm_nonneg _)) (by
        rw [siteEnergy_eq_rowEn]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (eg_W_nonneg S j k) (sq_nonneg _))
    have hfe : e.feedJ w A y = ∑ j, n j * p j * ‖e.copyMean w A y j‖ * siteEnergy S j := rfl
    rw [hfe]
    have hK : 16 * (|Ca| + 1) + 5 ≤
        10 + 4 * Ce + 4 * Ct + 4 * Cm + 4 * Ce * Cm + (16 * (|Ca| + 1) + 5) := by
      have := mul_nonneg hCe.le hCm.le; linarith
    exact mul_le_mul_of_nonneg_right hK hF

end Anderson2D.Variation
