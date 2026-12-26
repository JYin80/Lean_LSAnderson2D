module

public import AndersonEdge.Warm.EdgeDefs
public import AndersonEdge.Warm.FreeKernel
public import AndersonEdge.Warm.FreeDensity

/-!
# The free root at the edge (§17.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The variance and the parameter relations -/

/-- For `T ≥ 1` the product `γM = (1 − e^{−T})^{−1}` lies in `[1, 8/5]` (§17.1). -/
private lemma freeRoot_var {M T : ℝ} (hM : 0 < M) (hT : 1 ≤ T) :
    0 < edgeVar M T ∧ 1 ≤ edgeVar M T * M ∧ edgeVar M T * M ≤ 8 / 5 := by
  have h1 : Real.exp (-T) ≤ 0.3678794412 :=
    (Real.exp_le_exp.2 (neg_le_neg hT)).trans Real.exp_neg_one_lt_d9.le
  have h0 := Real.exp_pos (-T)
  have hk : 0 < 1 - Real.exp (-T) := by
    have : (0.3678794412 : ℝ) < 1 := by norm_num
    linarith
  have e : edgeVar M T * M = (1 - Real.exp (-T))⁻¹ := by
    unfold edgeVar
    field_simp
  refine ⟨one_div_pos.2 (mul_pos hM hk), ?_, ?_⟩
  · rw [e]
    exact (one_le_inv₀ hk).2 (by linarith)
  · rw [e, inv_le_comm₀ hk (by norm_num)]
    refine le_trans (by norm_num) (sub_le_sub_left h1 1)

/-- The parameter relations of §17.1 at one point with `u ≥ 1` and `d₀ ≤ 1/8`, in terms of the
mesh `h² = u/M`. -/
private lemma freeRoot_params {B d₀ u M T d : ℝ} (hd₀ : d₀ ≤ 1 / 8) (hu : 1 ≤ u)
    (h : EdgeParams B d₀ u M T d) :
    1 ≤ M ∧ u ≤ M ∧ 0 < edgeVar M T ∧ u / M ≤ edgeVar M T * u ∧
      edgeVar M T * u ≤ 8 / 5 * (u / M) ∧ u / M = d + Real.log M / (4 * π * M) ∧
      (edgeVar M T)⁻¹ ≤ 4 * u ^ (4 * B + 1) := by
  obtain ⟨hM, -, hdd, hT, hu', hMu⟩ := h
  have hπ := Real.pi_gt_three
  have hdd8 : d ≤ 1 / 8 := hdd.trans hd₀
  have hM1 : 1 ≤ M := by
    by_contra hc
    rw [not_le] at hc
    have h1 : Real.log M / (4 * π) < 0 :=
      div_neg_of_neg_of_pos (Real.log_neg hM hc) (by positivity)
    have h2 : M * d ≤ M * (1 / 8) := mul_le_mul_of_nonneg_left hdd8 hM.le
    linarith
  have huM : u ≤ M := by
    have h1 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM).trans (by linarith)
    have h2 : Real.log M / (4 * π) ≤ M / 12 :=
      div_le_div₀ hM.le h1 (by norm_num) (by linarith)
    have h3 : M * d ≤ M * (1 / 8) := mul_le_mul_of_nonneg_left hdd8 hM.le
    linarith
  obtain ⟨hγ, hγ1, hγ2⟩ := freeRoot_var hM hT
  have hh : 0 ≤ u / M := div_nonneg (by linarith) hM.le
  have e : edgeVar M T * u = edgeVar M T * M * (u / M) := by
    field_simp
  refine ⟨hM1, huM, hγ, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact le_mul_of_one_le_left hh hγ1
  · rw [e]
    exact mul_le_mul_of_nonneg_right hγ2 hh
  · rw [div_eq_iff hM.ne']
    refine hu'.trans ?_
    field_simp
  · exact le_trans (inv_le_of_inv_le₀ hM (by rwa [inv_eq_one_div, div_le_iff₀ hM])) hMu

/-- The parameter relations of §17.1 for `d ≤ 1/8` and large `u`: `1 ≤ M`, `0 < γ`, `γu ≤ 1`,
`d ≤ γu` and `1/γ ≤ 4u^{4B+1}`. -/
theorem edgeParams_facts (B : ℝ) (hB : 0 < B) : ∀ᶠ u : ℝ in atTop, ∀ M T d : ℝ,
    EdgeParams B (1 / 8) u M T d → 1 ≤ M ∧ 0 < edgeVar M T ∧ edgeVar M T * u ≤ 1 ∧
      d ≤ edgeVar M T * u ∧ (edgeVar M T)⁻¹ ≤ 4 * u ^ (4 * B + 1) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu M T d h
  obtain ⟨hM1, -, hγ, hlo, hhi, hh, hinv⟩ := freeRoot_params le_rfl hu h
  have hM : 0 < M := by linarith
  have hπ := Real.pi_gt_three
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog : Real.log M / (4 * π * M) ≤ 1 / 12 := by
    have h1 : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM).trans (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have h2 : 12 * M ≤ 4 * π * M := mul_le_mul_of_nonneg_right (by linarith) hM.le
    linarith
  have hlog' : 0 ≤ Real.log M / (4 * π * M) := div_nonneg hlog0 (by positivity)
  have hdd : d ≤ 1 / 8 := h.2.2.1
  refine ⟨hM1, hγ, ?_, ?_, hinv⟩
  · linarith
  · linarith

/-! ### The grid average and two elementary bounds -/

/-- The derivative of the free average on the grid: `F_n′(z) = n^{−2}∑_k (e(k) − z)^{−2}`
(§17.2). -/
private lemma freeRoot_hasDerivAt (l : ℕ) [NeZero l] {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (freeGreenAvg l)
      (((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, (((dispersion l k : ℂ) - z)⁻¹) ^ 2) z := by
  have hne : ∀ k : Site l, (dispersion l k : ℂ) - z ≠ 0 := fun k h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at this
    exact hz.ne' this
  have h : ∀ k : Site l, HasDerivAt (fun w : ℂ => ((dispersion l k : ℂ) - w)⁻¹)
      ((((dispersion l k : ℂ) - z)⁻¹) ^ 2) z := fun k => by
    refine (((hasDerivAt_id z).const_sub (dispersion l k : ℂ)).fun_inv (hne k)).congr_deriv ?_
    rw [inv_pow, neg_neg, one_div, id]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k).const_mul (((l : ℂ) ^ 2)⁻¹)

/-- `t(1 + log(1/t)) ≤ 2√t` for `0 < t`. -/
private lemma freeRoot_mul_log {t : ℝ} (ht : 0 < t) :
    t * (1 + Real.log (1 / t)) ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv, Real.log_sqrt ht.le] at h1
  have h2 : t * (Real.sqrt t)⁻¹ = Real.sqrt t := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  rw [one_div, Real.log_inv]
  have h3 := mul_le_mul_of_nonneg_left h1 ht.le
  rw [mul_sub, mul_one, h2] at h3
  linarith

/-- The grid ratio `n Im z/|4 − z|^{1/2}` is at least `u` once `u^{63} ≤ γn²`, `Im z ≥ γ/8` and
`|4 − z| ≤ 4γu` (§17.2). -/
private lemma freeRoot_ratio {u γ s W : ℝ} {l : ℕ} (hu : 2 ≤ u) (hγ : 0 < γ)
    (hl : u ^ 63 ≤ γ * (l : ℝ) ^ 2) (hs : γ / 8 ≤ s) (hW : 0 < W) (hW4 : W ≤ 4 * (γ * u)) :
    u ≤ (l : ℝ) * (s / Real.sqrt W) := by
  have hu0 : 0 ≤ u := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h256 : (256 : ℝ) ≤ u ^ 60 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu 60)
  have h1 : 256 * u ^ 3 ≤ γ * (l : ℝ) ^ 2 := by
    refine le_trans ?_ hl
    rw [show u ^ 63 = u ^ 60 * u ^ 3 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right h256 (pow_nonneg hu0 3)
  rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hW)]
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hW.le]
  calc u ^ 2 * W ≤ u ^ 2 * (4 * (γ * u)) := mul_le_mul_of_nonneg_left hW4 (by positivity)
    _ = γ / 64 * (256 * u ^ 3) := by ring
    _ ≤ γ / 64 * (γ * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (l : ℝ) ^ 2 * (γ / 8) ^ 2 := by ring
    _ ≤ (l : ℝ) ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)

/-- `A u^k e^{−cu}` is eventually at most `ε`. -/
private lemma freeRoot_eventually_exp (A k : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, A * u ^ k * Real.exp (-(c * u)) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k c hc).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const hε] with u hu
  rwa [mul_assoc, ← neg_mul]

/-- `A (log u)/u` is eventually at most `ε`. -/
private lemma freeRoot_eventually_log {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, A * (Real.log u / u) ≤ ε := by
  filter_upwards [Real.isLittleO_log_id_atTop.def (div_pos hε hA), eventually_gt_atTop 0]
    with u h hu
  have h1 : Real.log u ≤ ε / A * u := by
    have := (Real.le_norm_self _).trans h
    rwa [id, Real.norm_of_nonneg hu.le] at this
  rw [← le_div_iff₀' hA, div_le_iff₀ hu]
  exact h1

/-! ### The disk around the leading value of the root -/

/-- On the disk around `(4π)^{−1} log(h²/32) + i/4` one has `4 − E − γm = h²(1 + O((log u)/u))`,
with `h² = u/M` and `E = 4 − d` (§17.2). -/
private lemma freeRoot_disk {B u M T d : ℝ} (hB : 0 < B) (hu : 3 ≤ u) (hM : 0 < M) (hT : 1 ≤ T)
    (hlogM : 0 ≤ Real.log M) (hlog : Real.log M ≤ Real.log 4 + (4 * B + 1) * Real.log u)
    (hh : u / M = d + Real.log M / (4 * π * M)) {m : ℂ}
    (hre : |m.re - Real.log (u / M / 32) / (4 * π)| ≤ 1 / 8) (him : 1 / 8 ≤ m.im)
    (him' : m.im ≤ 3 / 8) :
    ‖((d : ℂ) - (edgeVar M T : ℂ) * m) / ((u / M : ℝ) : ℂ) - 1‖ ≤
      (B + 3) * (Real.log u / u) := by
  obtain ⟨hγ, hσ1, hσ2⟩ := freeRoot_var hM hT
  have hπ := Real.pi_gt_three
  have hu0 : 0 < u := by linarith
  have hlu : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact le_trans (by linarith [Real.exp_one_lt_d9]) hu
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = edgeVar M T * M := ⟨_, rfl⟩
  rw [← hσ] at hσ1 hσ2
  have hγσ : edgeVar M T = σ / M := by rw [hσ, mul_div_cancel_right₀ _ hM.ne']
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = m.re - Real.log (u / M / 32) / (4 * π) := ⟨_, rfl⟩
  rw [← hδ] at hre
  have hmre : m.re = (Real.log u - Real.log M - Real.log 32) / (4 * π) + δ := by
    rw [hδ, Real.log_div (div_pos hu0 hM).ne' (by norm_num), Real.log_div hu0.ne' hM.ne']
    ring
  have hd : d = u / M - Real.log M / (4 * π * M) := by linarith
  have eq : ((d : ℂ) - (edgeVar M T : ℂ) * m) / ((u / M : ℝ) : ℂ) - 1 =
      ((((σ - 1) * Real.log M - σ * Real.log u + σ * Real.log 32) / (4 * π * u) -
        σ * δ / u : ℝ) : ℂ) - ((σ * m.im / u : ℝ) : ℂ) * Complex.I := by
    have hm : m = (m.re : ℂ) + (m.im : ℂ) * Complex.I := (Complex.re_add_im m).symm
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0.ne'
    have hπc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    conv_lhs => rw [hm, hmre, hγσ, hd]
    push_cast
    field_simp
    ring
  have hl4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hl32 : Real.log 32 ≤ 3.5 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hl32' : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hnum : |(σ - 1) * Real.log M - σ * Real.log u + σ * Real.log 32| ≤
      (2.4 * B + 9) * Real.log u := by
    have h1 : (σ - 1) * Real.log M ≤ 3 / 5 * (1.4 + (4 * B + 1) * Real.log u) :=
      mul_le_mul (by linarith) (hlog.trans (by linarith)) hlogM (by norm_num)
    have h2 : σ * Real.log u ≤ 8 / 5 * Real.log u :=
      mul_le_mul_of_nonneg_right hσ2 (by linarith)
    have h3 : σ * Real.log 32 ≤ 8 / 5 * 3.5 := mul_le_mul hσ2 hl32 hl32' (by norm_num)
    have h4 : 0 ≤ (σ - 1) * Real.log M := mul_nonneg (by linarith) hlogM
    have h5 : 0 ≤ σ * Real.log u := mul_nonneg (by linarith) (by linarith)
    have h6 : 0 ≤ σ * Real.log 32 := mul_nonneg (by linarith) hl32'
    have h7 : 0 ≤ B * Real.log u := mul_nonneg hB.le (by linarith)
    have h8 : B ≤ B * Real.log u := le_mul_of_one_le_right hB.le hlu
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hA : |((σ - 1) * Real.log M - σ * Real.log u + σ * Real.log 32) / (4 * π * u)| ≤
      (0.2 * B + 0.75) * (Real.log u / u) := by
    rw [abs_div, abs_of_pos (show 0 < 4 * π * u by positivity), mul_div_assoc',
      div_le_div_iff₀ (by positivity) hu0]
    have h1 : (2.4 * B + 9) * Real.log u * u ≤
        (0.2 * B + 0.75) * Real.log u * (4 * π * u) := by
      have h2 : (0 : ℝ) ≤ (0.2 * B + 0.75) * Real.log u * u := by
        have : 0 ≤ Real.log u := by linarith
        positivity
      have h3 := mul_le_mul_of_nonneg_left (show (12 : ℝ) ≤ 4 * π by linarith) h2
      linarith
    exact (mul_le_mul_of_nonneg_right hnum hu0.le).trans h1
  have hB' : |σ * δ / u| ≤ 0.2 * (Real.log u / u) := by
    rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ σ by linarith), abs_of_pos hu0, mul_div_assoc']
    have h1 : σ * |δ| ≤ 8 / 5 * (1 / 8) := mul_le_mul hσ2 hre (abs_nonneg _) (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  have hC : |σ * m.im / u| ≤ 0.6 * (Real.log u / u) := by
    have h0 : 0 ≤ σ * m.im := mul_nonneg (by linarith) (by linarith)
    rw [abs_of_nonneg (div_nonneg h0 hu0.le), mul_div_assoc']
    have h1 : σ * m.im ≤ 8 / 5 * (3 / 8) := mul_le_mul hσ2 him' (by linarith) (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  have hL : 0 ≤ Real.log u / u := div_nonneg (by linarith) hu0.le
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 := abs_sub (((σ - 1) * Real.log M - σ * Real.log u + σ * Real.log 32) / (4 * π * u))
    (σ * δ / u)
  have h2 : 0 ≤ B * (Real.log u / u) := mul_nonneg hB.le hL
  linarith

/-! ### The root, its position and the derivative of the free average -/

/-- The free root of §17.2 with its position, its distance to the edge and the bound of
`γF_n′` on the vertical segment of height `h² = u/M` above `z₀`. -/
private lemma freeRoot_main (B : ℝ) (hB : 0 < B) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ d₀ ≤ 1 / 8 ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l],
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 →
    ∃ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m ∧ 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
      |m.re| ≤ (B + 1) * (2 + Real.log u) ∧
      edgeVar M T * u / 2 ≤ 4 - (freeZ (edgeVar M T) (4 - d) m).re ∧
      4 - (freeZ (edgeVar M T) (4 - d) m).re ≤ 2 * (edgeVar M T * u) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ u / M →
        ‖(edgeVar M T : ℂ) * deriv (freeGreenAvg l)
          (freeZ (edgeVar M T) (4 - d) m + (t : ℂ) * Complex.I)‖ ≤ C / u := by
  obtain ⟨r₁, C₁, hr₁, hr₁', hC₁, hexp⟩ := edgeTorus_expansion
  obtain ⟨r₂, C₂, hr₂, -, hC₂, hder⟩ := edgeTorus_deriv
  obtain ⟨c₃, C₃, hc₃, hC₃, hgrid⟩ := edgeGreen_sub_torus
  obtain ⟨c₄, C₄, hc₄, hC₄, hgrid'⟩ := edgeGreen_deriv_sub_torus
  have hτ : 0 < (1 / (200 * C₁)) ^ 2 := by positivity
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = min (min r₁ r₂) ((1 / (200 * C₁)) ^ 2) / 9 := ⟨_, rfl⟩
  have hd₀pos : 0 < d₀ := by
    rw [hd₀]
    exact div_pos (lt_min (lt_min hr₁ hr₂) hτ) (by norm_num)
  have h9r₁ : 9 * d₀ ≤ r₁ := by
    have := (min_le_left (min r₁ r₂) ((1 / (200 * C₁)) ^ 2)).trans (min_le_left _ _)
    linarith
  have h9r₂ : 9 * d₀ ≤ r₂ := by
    have := (min_le_left (min r₁ r₂) ((1 / (200 * C₁)) ^ 2)).trans (min_le_right _ _)
    linarith
  have h9τ : 9 * d₀ ≤ (1 / (200 * C₁)) ^ 2 := by
    have := min_le_right (min r₁ r₂) ((1 / (200 * C₁)) ^ 2)
    linarith
  have hd₀8 : d₀ ≤ 1 / 8 := by linarith
  refine ⟨d₀, 3 * C₂ + 2, hd₀pos, hd₀8, by linarith, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (freeRoot_eventually_log (A := 1) one_pos hd₀pos)
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop N,
    freeRoot_eventually_log (A := B + 3) (by linarith) (show (0 : ℝ) < 1 / 16 by norm_num),
    freeRoot_eventually_exp (32 * C₃) (4 * B + 1) hc₃ (show (0 : ℝ) < 1 / 96 by norm_num),
    freeRoot_eventually_exp (1024 * C₄) (8 * B + 3) hc₄ one_pos] with u hu huN hη hE₃ hE₄
  intro M T d hP l _ hl
  obtain ⟨hM1, huM, hγ, hlo, hhi, hh, hinv⟩ := freeRoot_params hd₀8 (by linarith) hP
  obtain ⟨hM, -, hdd, hT, -, hMu⟩ := hP
  have hu0 : 0 < u := by linarith
  have hπ := Real.pi_gt_three
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog : Real.log M ≤ Real.log 4 + (4 * B + 1) * Real.log u := by
    rw [← Real.log_rpow hu0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hu0 _).ne']
    exact Real.log_le_log hM hMu
  have hh0 : 0 < u / M := div_pos hu0 hM
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = edgeVar M T := ⟨_, rfl⟩
  rw [← hγdef] at hγ hlo hhi hinv hl ⊢
  -- the size of `x = γu`
  have hx3 : γ * u ≤ 3 * d₀ := by
    have h1 : Real.log M / M ≤ d₀ := by
      have := hN M (huN.trans huM)
      rwa [one_mul] at this
    have h2 : Real.log M / (4 * π * M) ≤ d₀ / 12 := by
      rw [show Real.log M / (4 * π * M) = Real.log M / M / (4 * π) by
        rw [div_div, mul_comm M]]
      exact div_le_div₀ hd₀pos.le h1 (by norm_num) (by linarith)
    linarith
  have hx0 : 0 < γ * u := mul_pos hγ hu0
  have hγ1 : γ ≤ 1 := by
    have : γ * 1 ≤ γ * u := mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith
  have hγlow : 1 ≤ γ * (4 * u ^ (4 * B + 1)) := by
    have := mul_le_mul_of_nonneg_left hinv hγ.le
    rwa [mul_inv_cancel₀ hγ.ne'] at this
  -- the disk
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℂ, m₁ =
      ((Real.log (u / M / 32) / (4 * π) : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have hdisk : ∀ m ∈ Metric.closedBall m₁ (1 / 8),
      |m.re - Real.log (u / M / 32) / (4 * π)| ≤ 1 / 8 ∧ 1 / 8 ≤ m.im ∧ m.im ≤ 3 / 8 ∧
        ‖((d : ℂ) - (γ : ℂ) * m) / ((u / M : ℝ) : ℂ) - 1‖ ≤ 1 / 16 ∧
        γ * u / 2 ≤ d - γ * m.re ∧ ‖(d : ℂ) - (γ : ℂ) * m‖ ≤ 2 * (γ * u) := by
    intro m hm
    rw [Metric.mem_closedBall, dist_eq_norm] at hm
    have h1 := (Complex.abs_re_le_norm (m - m₁)).trans hm
    have h2 := (Complex.abs_im_le_norm (m - m₁)).trans hm
    have e1 : (m - m₁).re = m.re - Real.log (u / M / 32) / (4 * π) := by
      rw [hm₁]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero]
    have e2 : (m - m₁).im = m.im - 1 / 4 := by
      rw [hm₁]
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, zero_add]
    rw [e1] at h1
    rw [e2, abs_le] at h2
    have him : 1 / 8 ≤ m.im := by linarith [h2.1]
    have him' : m.im ≤ 3 / 8 := by linarith [h2.2]
    have hq : ‖((d : ℂ) - (γ : ℂ) * m) / ((u / M : ℝ) : ℂ) - 1‖ ≤ 1 / 16 := by
      rw [hγdef]
      exact (freeRoot_disk hB hu hM hT hlogM hlog hh h1 him him').trans hη
    have hw : ‖(d : ℂ) - (γ : ℂ) * m - ((u / M : ℝ) : ℂ)‖ ≤ 1 / 16 * (u / M) := by
      have e : (d : ℂ) - (γ : ℂ) * m - ((u / M : ℝ) : ℂ) =
          (((d : ℂ) - (γ : ℂ) * m) / ((u / M : ℝ) : ℂ) - 1) * ((u / M : ℝ) : ℂ) := by
        have : ((u / M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh0.ne'
        rw [sub_one_mul, div_mul_cancel₀ _ this]
      rw [e, norm_mul, Complex.norm_of_nonneg hh0.le]
      exact mul_le_mul_of_nonneg_right hq hh0.le
    have hwre := (Complex.abs_re_le_norm _).trans hw
    have e3 : ((d : ℂ) - (γ : ℂ) * m - ((u / M : ℝ) : ℂ)).re = d - γ * m.re - u / M := by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [e3, abs_le] at hwre
    have hwn := norm_le_norm_add_norm_sub' ((d : ℂ) - (γ : ℂ) * m) ((u / M : ℝ) : ℂ)
    rw [Complex.norm_of_nonneg hh0.le] at hwn
    refine ⟨h1, him, him', hq, ?_, ?_⟩
    · linarith [hwre.1]
    · linarith
  have hz4 : ∀ m : ℂ, (4 : ℂ) - freeZ γ (4 - d) m = (d : ℂ) - (γ : ℂ) * m := fun m => by
    simp only [freeZ]
    push_cast
    ring
  have hzim : ∀ m : ℂ, (freeZ γ (4 - d) m).im = γ * m.im := fun m => by simp [freeZ]
  have hzre : ∀ m : ℂ, 4 - (freeZ γ (4 - d) m).re = d - γ * m.re := fun m => by
    have : (freeZ γ (4 - d) m).re = 4 - d + γ * m.re := by simp [freeZ]
    rw [this]
    ring
  -- the grid error at a point of the upper half-plane near the edge
  have herr : ∀ z : ℂ, γ / 8 ≤ z.im → 0 < ‖(4 : ℂ) - z‖ → ‖(4 : ℂ) - z‖ ≤ 4 * (γ * u) →
      0 < z.im ∧ u ≤ (l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖) ∧
        1 ≤ z.im * (32 * u ^ (4 * B + 1)) := by
    intro z hz hW hW4
    have hz0 : 0 < z.im := lt_of_lt_of_le (by positivity) hz
    refine ⟨hz0, freeRoot_ratio (by linarith) hγ hl hz hW hW4, ?_⟩
    have h1 : γ / 8 * (32 * u ^ (4 * B + 1)) ≤ z.im * (32 * u ^ (4 * B + 1)) :=
      mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _))
    linarith
  -- the map
  have hmapz : ∀ m ∈ Metric.closedBall m₁ (1 / 8),
      ‖freeGreenAvg l (freeZ γ (4 - d) m) - m₁‖ ≤ 1 / 32 := by
    intro m hm
    obtain ⟨-, him, -, hq, hrew, hnw⟩ := hdisk m hm
    obtain ⟨z, hz⟩ : ∃ z, z = freeZ γ (4 - d) m := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (d : ℂ) - (γ : ℂ) * m := ⟨_, rfl⟩
    rw [← hw] at hq hnw
    have h4z : (4 : ℂ) - z = w := by rw [hz, hw, hz4]
    have hwre : w.re = d - γ * m.re := by
      rw [hw]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    have hw0 : 0 < ‖w‖ := by
      have h1 := Complex.re_le_norm w
      rw [hwre] at h1
      linarith
    have hzimge : γ / 8 ≤ z.im := by
      rw [hz, hzim]
      have := mul_le_mul_of_nonneg_left him hγ.le
      linarith
    have hw6 : ‖w‖ ≤ 6 * d₀ := by linarith
    obtain ⟨hz0, hrat, hinvz⟩ := herr z hzimge (h4z ▸ hw0) (by rw [h4z]; linarith)
    have hwr₁ : ‖(4 : ℂ) - z‖ ≤ r₁ := by rw [h4z]; linarith
    -- grid error
    have hT1 : ‖freeGreenAvg l z - freeTorusAvg z‖ ≤ 1 / 96 := by
      refine (hgrid l z hz0 (hwr₁.trans (hr₁'.trans (by norm_num)))
        (le_trans (by linarith) hrat)).trans (le_trans ?_ hE₃)
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hrat hc₃.le)))
        (Real.exp_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hu0.le _))
      rw [div_le_iff₀ hz0]
      have := mul_le_mul_of_nonneg_left hinvz hC₃.le
      linarith
    -- expansion
    have hT2 : ‖freeTorusAvg z - ((1 / (4 * π) : ℝ) : ℂ) *
        (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I)‖ ≤ 1 / 96 := by
      refine (hexp z hz0 hwr₁).trans ?_
      rw [h4z]
      have h1 := freeRoot_mul_log hw0
      have h2 : Real.sqrt ‖w‖ ≤ 1 / (200 * C₁) := by
        rw [Real.sqrt_le_left (by positivity)]
        linarith
      have h3 : ‖w‖ * (1 + Real.log (1 / ‖w‖)) ≤ 2 * (1 / (200 * C₁)) := by linarith
      refine (mul_le_mul_of_nonneg_left h3 hC₁.le).trans ?_
      have e : C₁ * (2 * (1 / (200 * C₁))) = 1 / 100 := by
        field_simp
        ring
      rw [e]
      norm_num
    -- logarithm
    have hT3 : ‖((1 / (4 * π) : ℝ) : ℂ) *
        (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I) - m₁‖ ≤ 1 / 96 := by
      obtain ⟨q, hqdef⟩ : ∃ q : ℂ, q = w / ((u / M : ℝ) : ℂ) := ⟨_, rfl⟩
      rw [← hqdef] at hq
      have hhc : ((u / M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh0.ne'
      have hwq : w = ((u / M : ℝ) : ℂ) * q := by rw [hqdef, mul_div_cancel₀ _ hhc]
      have hq0 : q ≠ 0 := fun h => by
        rw [h] at hq
        norm_num at hq
      have hlogw : Complex.log w = (Real.log (u / M) : ℂ) + Complex.log q := by
        conv_lhs => rw [hwq]
        exact Complex.log_ofReal_mul hh0 hq0
      have e : ((1 / (4 * π) : ℝ) : ℂ) *
          (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I) - m₁ =
          ((1 / (4 * π) : ℝ) : ℂ) * Complex.log q := by
        have hπc : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
        rw [h4z, hlogw, hm₁, Real.log_div hh0.ne' (by norm_num : (32 : ℝ) ≠ 0)]
        push_cast
        field_simp
        ring
      have h1 : ‖Complex.log q‖ ≤ 3 / 32 := by
        have h2 := Complex.norm_log_one_add_half_le_self (z := q - 1) (hq.trans (by norm_num))
        rw [add_sub_cancel] at h2
        linarith
      have h3 : 1 / (4 * π) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [e, norm_mul, Complex.norm_of_nonneg (by positivity)]
      exact (mul_le_mul h3 h1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
    rw [← hz]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (freeGreenAvg l z) (freeTorusAvg z) m₁
    have h2 := norm_sub_le_norm_sub_add_norm_sub (freeTorusAvg z) (((1 / (4 * π) : ℝ) : ℂ) *
      (Complex.log (4 - z) - (Real.log 32 : ℂ) + (π : ℂ) * Complex.I)) m₁
    linarith
  -- the fixed point
  have hdiff : DifferentiableOn ℂ (fun m => freeGreenAvg l (freeZ γ (4 - d) m))
      (Metric.closedBall m₁ ((1 / 4) / 2)) := by
    intro m hm
    rw [show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num] at hm
    have hz0 : 0 < (freeZ γ (4 - d) m).im := by
      rw [hzim]
      exact mul_pos hγ (lt_of_lt_of_le (by norm_num) (hdisk m hm).2.1)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (freeRoot_hasDerivAt l hz0).differentiableAt.comp m ?_
    unfold freeZ
    fun_prop
  obtain ⟨m, hfix, hm⟩ := exists_fixedPt_of_closedBall
    (fun m => freeGreenAvg l (freeZ γ (4 - d) m)) m₁ (1 / 4) (1 / 8) (by norm_num) le_rfl hdiff
    fun m hm => by
      rw [show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num] at hm
      exact (hmapz m hm).trans (by norm_num)
  have hmball : m ∈ Metric.closedBall m₁ (1 / 8) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hm.trans (by norm_num)
  obtain ⟨hre, him, him', -, hrew, hnw⟩ := hdisk m hmball
  have hz0 : 0 < (freeZ γ (4 - d) m).im := by
    rw [hzim]
    exact mul_pos hγ (lt_of_lt_of_le (by norm_num) him)
  refine ⟨m, ⟨hz0, hfix.symm⟩, him, him'.trans (by norm_num), ?_, ?_, ?_, ?_⟩
  · have h1 : Real.log (u / M / 32) = Real.log u - Real.log M - Real.log 32 := by
      rw [Real.log_div hh0.ne' (by norm_num), Real.log_div hu0.ne' hM.ne']
    have h2 : Real.log u ≤ Real.log M := Real.log_le_log hu0 huM
    have h3 : Real.log 4 + Real.log 32 ≤ 5 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow,
        Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h4 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
    have h5 : |Real.log (u / M / 32) / (4 * π)| ≤ (5 + 4 * B * Real.log u) / 12 := by
      rw [abs_div, abs_of_pos (show 0 < 4 * π by positivity)]
      have h6 : 0 ≤ B * Real.log u := mul_nonneg hB.le hlogu
      refine div_le_div₀ (by linarith) ?_ (by norm_num) (by linarith)
      rw [h1, abs_le]
      constructor <;> linarith
    have h7 := abs_sub_abs_le_abs_sub m.re (Real.log (u / M / 32) / (4 * π))
    have h8 : 0 ≤ B * Real.log u := mul_nonneg hB.le hlogu
    linarith
  · rw [hzre]
    exact hrew
  · rw [hzre]
    exact (Complex.re_le_norm ((d : ℂ) - (γ : ℂ) * m)).trans' (by
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, le_refl]) |>.trans hnw
  · intro t ht htu
    obtain ⟨z, hz⟩ : ∃ z, z = freeZ γ (4 - d) m + (t : ℂ) * Complex.I := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (d : ℂ) - (γ : ℂ) * m - (t : ℂ) * Complex.I := ⟨_, rfl⟩
    have h4z : (4 : ℂ) - z = w := by rw [hz, hw, ← hz4]; ring
    have hwre : w.re = d - γ * m.re := by
      rw [hw]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, sub_zero]
    have hwlow : γ * u / 2 ≤ ‖w‖ := by
      refine le_trans ?_ (Complex.re_le_norm w)
      rw [hwre]
      exact hrew
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwlow
    have hwup : ‖w‖ ≤ 3 * (γ * u) := by
      have h1 := norm_sub_le ((d : ℂ) - (γ : ℂ) * m) ((t : ℂ) * Complex.I)
      rw [← hw, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht] at h1
      linarith
    have hzimge : γ / 8 ≤ z.im := by
      have h1 : z.im = γ * m.im + t := by
        rw [hz, Complex.add_im, hzim]
        simp
      rw [h1]
      have := mul_le_mul_of_nonneg_left him hγ.le
      linarith
    obtain ⟨hz0', hrat, hinvz⟩ := herr z hzimge (h4z ▸ hw0) (by rw [h4z]; linarith)
    have hwr₂ : ‖(4 : ℂ) - z‖ ≤ r₂ := by rw [h4z]; linarith
    have hw2 : ‖(4 : ℂ) - z‖ ≤ 1 / 2 := by rw [h4z]; linarith
    rw [← hz]
    -- grid error of the derivative
    have hT1 : γ * ‖deriv (freeGreenAvg l) z - deriv freeTorusAvg z‖ ≤ 1 / u := by
      have h1 := hgrid' l z hz0' hw2 (le_trans (by linarith) hrat)
      have h2 : C₄ / z.im ^ 2 ≤ 1024 * C₄ * u ^ (8 * B + 2) := by
        rw [div_le_iff₀ (pow_pos hz0' 2)]
        have h3 : (1 : ℝ) ≤ (z.im * (32 * u ^ (4 * B + 1))) ^ 2 := one_le_pow₀ hinvz
        have h4 : (u ^ (4 * B + 1)) ^ 2 = u ^ (8 * B + 2) := by
          rw [sq, ← Real.rpow_add hu0]
          congr 1
          ring
        have h5 := mul_le_mul_of_nonneg_left h3 hC₄.le
        rw [mul_one, mul_pow, mul_pow, h4] at h5
        linarith
      have h6 : C₄ / z.im ^ 2 *
          Real.exp (-(c₄ * ((l : ℝ) * (z.im / Real.sqrt ‖(4 : ℂ) - z‖)))) ≤
          1024 * C₄ * u ^ (8 * B + 2) * Real.exp (-(c₄ * u)) :=
        mul_le_mul h2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hrat hc₄.le)))
          (Real.exp_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hu0.le _))
      have h7 : u ^ (8 * B + 3) = u ^ (8 * B + 2) * u := by
        rw [← Real.rpow_add_one hu0.ne']
        congr 1
        ring
      rw [le_div_iff₀ hu0]
      have h8 : γ * ‖deriv (freeGreenAvg l) z - deriv freeTorusAvg z‖ ≤
          1024 * C₄ * u ^ (8 * B + 2) * Real.exp (-(c₄ * u)) :=
        (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans (h1.trans h6)
      refine (mul_le_mul_of_nonneg_right h8 hu0.le).trans ?_
      rw [h7] at hE₄
      linarith
    -- remainder of the torus derivative
    have hT2 : γ * ‖deriv freeTorusAvg z + 1 / ((4 * π : ℝ) * (4 - z))‖ ≤ 3 * C₂ / u := by
      have h1 := (hder z hz0' hwr₂).2
      rw [h4z] at h1 ⊢
      have h2 : Real.log (1 / ‖w‖) ≤ Real.log 2 - Real.log (γ * u) := by
        have h3 : Real.log (γ * u / 2) ≤ Real.log ‖w‖ := Real.log_le_log (by positivity) hwlow
        rw [Real.log_div hx0.ne' two_ne_zero] at h3
        rw [one_div, Real.log_inv]
        linarith
      have h4 : γ * u * (1 + Real.log (1 / ‖w‖)) ≤ 3 := by
        have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 hx0)
        rw [Real.log_inv] at h5
        have h6 := mul_le_mul_of_nonneg_left h5 hx0.le
        rw [mul_sub, mul_one, mul_inv_cancel₀ hx0.ne'] at h6
        have h7 := mul_le_mul_of_nonneg_left h2 hx0.le
        have h8 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have h9 := mul_le_mul_of_nonneg_left h8 hx0.le
        have h10 : γ * u ≤ 1 / 2 := by linarith
        linarith
      rw [le_div_iff₀ hu0]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hγ.le) hu0.le).trans ?_
      have h11 := mul_le_mul_of_nonneg_left h4 hC₂.le
      linarith
    -- main term
    have hT3 : γ * ‖1 / (((4 * π : ℝ) : ℂ) * (4 - z))‖ ≤ 1 / u := by
      rw [h4z, norm_div, norm_one, norm_mul,
        Complex.norm_of_nonneg (show (0 : ℝ) ≤ 4 * π by positivity), mul_one_div,
        div_le_div_iff₀ (mul_pos (by positivity) hw0) hu0, one_mul]
      have h1 : 12 * (γ * u / 2) ≤ 4 * π * ‖w‖ :=
        mul_le_mul (by linarith) hwlow (by positivity) (by positivity)
      linarith
    have e : (γ : ℂ) * deriv (freeGreenAvg l) z =
        (γ : ℂ) * (deriv (freeGreenAvg l) z - deriv freeTorusAvg z) +
        (γ : ℂ) * (deriv freeTorusAvg z + 1 / (((4 * π : ℝ) : ℂ) * (4 - z))) -
        (γ : ℂ) * (1 / (((4 * π : ℝ) : ℂ) * (4 - z))) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hγ.le]
    have h1 : (3 * C₂ + 2) / u = 1 / u + 3 * C₂ / u + 1 / u := by ring
    rw [h1]
    exact add_le_add (add_le_add hT1 hT2) hT3

/-- The free root of §17.2: it exists, `1/8 ≤ Y ≤ 1/2`, `|Re m₀| ≤ C(2 + log u)`, and the distance
of `Re z₀` to the band edge is comparable to `γu`. -/
theorem edgeFree_root (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ d₀ ≤ 1 / 8 ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∃ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m ∧ 1 / 8 ≤ m.im ∧ m.im ≤ 1 / 2 ∧
      |m.re| ≤ C * (2 + Real.log u) ∧
      edgeVar M T * u / 2 ≤ 4 - (freeZ (edgeVar M T) (4 - d) m).re ∧
      4 - (freeZ (edgeVar M T) (4 - d) m).re ≤ 2 * (edgeVar M T * u) := by
  obtain ⟨d₀, C, hd₀, hd₀8, -, h⟩ := freeRoot_main B hB
  refine ⟨d₀, B + 1, hd₀, hd₀8, by linarith, ?_⟩
  filter_upwards [h] with u hu M T d hP l _ _ hl _
  obtain ⟨m, hm, h1, h2, h3, h4, h5, -⟩ := hu M T d hP l hl
  exact ⟨m, hm, h1, h2, h3, h4, h5⟩

/-- The bound `|γF_n′| ≤ C/u` of §17.2 at `z₀ + it` for `0 ≤ t ≤ u/M`. -/
theorem edgeFree_deriv (B B₀ : ℝ) (hB : 0 < B) (hB₀ : 40 < B₀) :
    ∃ d₀ C : ℝ, 0 < d₀ ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    ∀ M T d : ℝ, EdgeParams B d₀ u M T d → ∀ (l : ℕ) [NeZero l], Even l →
    u ^ 63 ≤ edgeVar M T * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ m : ℂ, FreeRoot l (4 - d) (edgeVar M T) m →
    ∀ t : ℝ, 0 ≤ t → t ≤ u / M →
      ‖(edgeVar M T : ℂ) * deriv (freeGreenAvg l)
        (freeZ (edgeVar M T) (4 - d) m + (t : ℂ) * Complex.I)‖ ≤ C / u := by
  obtain ⟨d₀, C, hd₀, hd₀8, hC, h⟩ := freeRoot_main B hB
  refine ⟨d₀, C, hd₀, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with u hu hu1 M T d hP l _ _ hl _ m hm
  obtain ⟨m', hm', -, -, -, -, -, hder⟩ := hu M T d hP l hl
  have hγ : 0 < edgeVar M T := (freeRoot_params hd₀8 hu1 hP).2.2.1
  rw [freeRoot_unique l (4 - d) (edgeVar M T) hγ hm hm']
  exact hder

/-- The zero mode of `Q̂₀` is the derivative of the free average: `Q̂₀(0) = γF_n′(z)` (§17.2). -/
theorem freeQhat_zero_eq_deriv (l : ℕ) [NeZero l] (γ : ℝ) (z : ℂ) (hz : 0 < z.im) :
    freeQhat l γ z 0 = (γ : ℂ) * deriv (freeGreenAvg l) z := by
  have hL : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  have hphase0 : ∀ x : Site l, phase l 0 x = 1 := fun x => by simp [phase]
  have hpair : ∀ k k' x : Site l,
      phase l k (0 - x) * phase l k' (0 - x) = phase l (k + k') (-x) := fun k k' x => by
    rw [zero_sub]
    simp only [phase, Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]
    ring
  have horth : ∀ k k' : Site l,
      ∑ x : Site l, phase l k (0 - x) * phase l k' (0 - x) =
        if k' = -k then (l : ℂ) ^ 2 else 0 := fun k k' => by
    simp only [hpair]
    rw [Fintype.sum_equiv (Equiv.neg (Site l)) (fun x => phase l (k + k') (-x))
      (fun x => phase l (k + k') x) (fun _ => rfl), phase_sum]
    simp only [add_eq_zero_iff_neg_eq, eq_comm]
  have hsum : ∑ x : Site l, freeKernel l z 0 x ^ 2 =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, (((dispersion l k : ℂ) - z)⁻¹) ^ 2 := by
    have h1 : ∀ x : Site l, freeKernel l z 0 x ^ 2 = (((l : ℂ) ^ 2)⁻¹) ^ 2 *
        ∑ k : Site l, ∑ k' : Site l, (phase l k (0 - x) * phase l k' (0 - x)) *
          (((dispersion l k : ℂ) - z)⁻¹ * ((dispersion l k' : ℂ) - z)⁻¹) := fun x => by
      simp only [freeKernel, Matrix.of_apply]
      rw [mul_pow, sq (∑ k : Site l, _), Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      ring
    have h2 : ∀ k : Site l, ∑ x : Site l, ∑ k' : Site l,
        (phase l k (0 - x) * phase l k' (0 - x)) *
          (((dispersion l k : ℂ) - z)⁻¹ * ((dispersion l k' : ℂ) - z)⁻¹) =
        (l : ℂ) ^ 2 * (((dispersion l k : ℂ) - z)⁻¹) ^ 2 := fun k => by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, horth, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, dispersion_neg]
      rw [sq (((dispersion l k : ℂ) - z)⁻¹)]
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [h2]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    field_simp
  rw [(freeRoot_hasDerivAt l hz).deriv, ← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [hphase0, mul_one]

end AndersonEdge
