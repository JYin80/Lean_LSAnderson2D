module

public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.StageNode
public import AndersonEdge.Stage.StepTest
public import Anderson2D.PathWarm.TrDriftProb

/-!
# The kernel of the restricted squares at a node of a stage (§18.4 [sec:compressions])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-- The lower end of the grid of extra widths of §18.4 [sec:compressions], just below `β` at
`s_w = 60 log u`. -/
def driftVlo (u γ Y : ℝ) : ℝ := Y ^ 2 * remVar γ (60 * Real.log u) / 2

/-! ### The caps of the kernel along a base branch -/

section Kernel

open Anderson2D.Fourier
open Anderson2D.Warm (wideG wideC wideLam InvBound PolySize)

variable {l : ℕ} [NeZero l]

/-- At a positive root the kernel of §18.4 [sec:compressions] is `β|G_v|²` entrywise, `G_v` the
widened resolvent in the units before rescaling. -/
private theorem driftNode_obs_eq {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y v : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) (hv : 0 ≤ v) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ)
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) w) (a b : Site l) :
    trDriftProb_obs v (Anderson2D.Stage.baseData H0 E γ Y q w) a b = ((remVar γ q.2 : ℝ) : ℂ) *
      (wideG (branchData' H0 (1 / γ) E γ (fun _ => w) q) (v / Y ^ 2) a b *
        starRingEnd ℂ (wideG (branchData' H0 (1 / γ) E γ (fun _ => w) q) (v / Y ^ 2) a b)) := by
  obtain ⟨hC, hmass, -, hlam⟩ := passDiagCaps_base_eq H0 E γ hY q w
  set d' := branchData' H0 (1 / (γ * Y)) E γ (fun _ => w) q with hd'
  have hm : 0 < d'.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d'.β := mul_pos hγ (Real.exp_pos _)
  have hy : ∀ x, 0 < d'.y x := fun x => hr.2.2 x
  have hpass := (passDiagStep_passive (respHam' H0 q.1) E (v / Y ^ 2) d'
    (passDiagCaps_realSym hH q.1).1 hβ hm hr rfl (by positivity)).1
  have e1 : passiveC (Anderson2D.Stage.baseData H0 E γ Y q w).C
      (passiveWidth (Anderson2D.Stage.baseData H0 E γ Y q w).β v) = wideC d' (v / Y ^ 2) := by
    rw [hC, ← hpass, ← hlam v]
    simp only [passiveWidth, wideLam]
  have hmsame : (Anderson2D.Stage.baseData H0 E γ Y q w).m = d'.m := by
    simp only [Anderson2D.Stage.baseData, hd', branchData']
  have hma : ∀ x, d'.mass x = d'.β / d'.m * d'.y x ^ 2 := fun x => rfl
  have hsq : d'.m * Real.sqrt (d'.mass a * d'.mass b) = d'.β * (d'.y a * d'.y b) := by
    have h1 : d'.mass a * d'.mass b = (d'.β / d'.m * (d'.y a * d'.y b)) ^ 2 := by
      rw [hma, hma]
      ring
    have h2 : 0 ≤ d'.β / d'.m * (d'.y a * d'.y b) :=
      mul_nonneg (div_nonneg hβ.le hm.le) (mul_nonneg (hy a).le (hy b).le)
    rw [h1, Real.sqrt_sq h2]
    field_simp
  have hn : ‖wideC d' (v / Y ^ 2) a b‖ ^ 2 =
      d'.β ^ 2 * (d'.y a * d'.y b) * ‖wideG d' (v / Y ^ 2) a b‖ ^ 2 := by
    simp only [wideC, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hy a).le, Real.sq_sqrt (hy b).le]
    ring
  unfold trDriftProb_obs gammaC
  rw [e1, of_apply, hmsame, hmass]
  have h0 : d'.β * (d'.y a * d'.y b) ≠ 0 := (mul_pos hβ (mul_pos (hy a) (hy b))).ne'
  rw [hsq, hn, show d'.β ^ 2 * (d'.y a * d'.y b) * ‖wideG d' (v / Y ^ 2) a b‖ ^ 2 =
    d'.β * ‖wideG d' (v / Y ^ 2) a b‖ ^ 2 * (d'.β * (d'.y a * d'.y b)) by ring,
    mul_div_cancel_right₀ _ h0, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem driftNode_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A linear contraction keeps the cap. -/
private theorem driftNode_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (L : F' →L[ℝ] G') (hL : ‖L‖ ≤ 1) :
    branchStep_cap U (fun q => L (f q)) T := by
  obtain ⟨hT, hfc, hfb⟩ := hf
  refine ⟨hT, L.contDiff.comp_contDiffOn hfc, fun q hq j hj => ?_⟩
  have hca : ContDiffAt ℝ 3 f q := hfc.contDiffAt (hU.mem_nhds hq)
  refine (L.norm_iteratedFDeriv_comp_left hca (by exact_mod_cast hj)).trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ j f q‖ ≤ 1 * T :=
        mul_le_mul hL (hfb q hq j hj) (norm_nonneg _) zero_le_one
    _ = T := one_mul T

end Caps

/-- The caps of the entries of the kernel along a base branch, `10¹⁸T³³` for `0 ≤ v/Y² ≤ V`. -/
private theorem driftNode_obs_cap {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (h : BaseExpand_Prim H0 E γ ν U V T) (hH : RealSym H0) (hγ : 0 < γ) {Y v : ℝ} (hY : 0 < Y)
    (hN : (Fintype.card (Site l) : ℝ) ≤ V) (hv : 0 ≤ v) (hvV : v / Y ^ 2 ≤ V)
    {p : (Site l → ℝ) × ℝ} (hball : ∀ q ∈ U, ‖q.1 - p.1‖ ≤ 1) (a b : Site l) :
    branchStep_cap U
      (fun q => trDriftProb_obs v (Anderson2D.Stage.baseData H0 E γ Y q (ν q)) a b)
      (10 ^ 18 * T ^ 33) := by
  have hUo := h.isOpen
  have hT1 := h.one_le_T
  have hg := passDiagCaps_cap_wide h hH hN (N := 1 / γ) (div_nonneg hv (sq_nonneg Y)) hvV hball a b
  have hgc := driftNode_cap_clm hUo hg Complex.conjCLE.toContinuousLinearMap
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact le_of_eq (Complex.norm_conj z))
  have hb := driftNode_cap_clm hUo h.cap_beta Complex.ofRealCLM
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  have h1 := be_cap_mul hUo hb (be_cap_mul hUo hg hgc)
  refine be_cap_mono (driftNode_cap_congr hUo h1 fun q hq => ?_) ?_
  · rw [driftNode_obs_eq hH hγ hY hv q (ν q) (h.root q hq) a b]
    rfl
  · have : 0 ≤ T ^ 33 := by positivity
    calc 8 * T * (8 * (9 * 10 ^ 7 * T ^ 16) * (9 * 10 ^ 7 * T ^ 16)) =
        (64 * 81 * 10 ^ 14) * T ^ 33 := by ring
      _ ≤ 10 ^ 18 * T ^ 33 := mul_le_mul_of_nonneg_right (by norm_num) this

/-! ### The data of a node at the variance `1/u` and a shifted time -/

/-- The polynomial size of the base data of a node with `y ∈ [3/4, 5/4]`, for a time `s` with
`e^s ≤ u^(2B₀−2)`. -/
private theorem driftNode_size {𝔪 𝔟 Y Ab B₀ s : ℝ} (d : RespData l) (h𝔪 : 2 ≤ 𝔪) (hY : 0 < Y)
    (h𝔟 : 0 < 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hB₀ : 0 ≤ B₀)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hY1 : Y ≤ 𝔪) (hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪)
    (hY3 : 2 * Y ^ 3 ≤ 𝔪) (hY4 : 1 / Y ≤ 𝔪) (hs0 : 0 ≤ s)
    (hexp : Real.exp s ≤ 𝔪 ^ (2 * B₀ - 2))
    (hm : d.m = 𝔪 / Y) (hmass : ∀ x, d.mass x = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 * d.y x ^ 2)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) : PolySize d 𝔟 (Ab * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set a := Ab * (2 * B₀ + 64) with ha
  have hpow : 𝔪 ^ (2 * B₀ + 64) ≤ 𝔟 ^ a := by
    rw [ha, Real.rpow_mul h𝔟.le]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (by linarith)
  have hpow64 : 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
    refine le_trans ?_ hpow
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have h𝔟a : 0 < 𝔟 ^ a := Real.rpow_pos_of_pos h𝔟 _
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔟a1 : 1 ≤ 𝔟 ^ a := (one_le_pow₀ h𝔪1).trans hpow64
  refine ⟨?_, fun x => ?_, ?_, ?_⟩
  · have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by rw [stb_card]
    rw [hc]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_trans ?_ hpow)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  · have hy1 : d.y x ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ (by linarith [(hy x).1]) (hy x).2 2
      exact this.trans (by norm_num)
    have hy2 : 1 / 2 ≤ d.y x ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (hy x).1 2
      exact le_trans (by norm_num) this
    have hy0 : 0 < d.y x ^ 2 := by linarith
    have hmpos : 0 < d.mass x := by
      rw [hmass x]
      positivity
    constructor
    · rw [Real.rpow_neg h𝔟.le]
      refine inv_le_of_inv_le₀ hmpos (le_trans ?_ hpow)
      have e : (d.mass x)⁻¹ = (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2) := by
        rw [hmass x, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        have := hy0.ne'
        have : d.y x ≠ 0 := fun h => by simp [h] at hy0
        field_simp
      have h2 : 1 / d.y x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ hy0]
        linarith
      have h3 : 𝔪 ^ (2 * B₀ - 2) * 𝔪 ^ (2 : ℕ) = 𝔪 ^ (2 * B₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h𝔪0]
        norm_num
      rw [e]
      calc (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2)
          ≤ (1 / Y) ^ 3 * 𝔪 ^ (2 * B₀ - 2) * 𝔪 ^ 2 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
              (by positivity)) (by positivity)) h2 (by positivity) ?_
            have := Real.rpow_nonneg h𝔪0.le (2 * B₀ - 2)
            positivity
        _ = (2 * (1 / Y) ^ 3) * 𝔪 ^ (2 * B₀) := by rw [← h3]; ring
        _ ≤ 𝔪 * 𝔪 ^ (2 * B₀) :=
            mul_le_mul_of_nonneg_right hY2 (Real.rpow_nonneg h𝔪0.le _)
        _ = 𝔪 ^ (2 * B₀ + 1) := by rw [Real.rpow_add h𝔪0, Real.rpow_one, mul_comm]
        _ ≤ 𝔪 ^ (2 * B₀ + 64) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
    · refine le_trans ?_ (h𝔪64.trans hpow64)
      have h1 : Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 ≤ Y ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have h2 : Real.exp (-s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have h3 : (1 : ℝ) ≤ 𝔪 ^ 2 := one_le_pow₀ h𝔪1
        exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      rw [hmass x]
      refine (mul_le_mul h1 hy1 (sq_nonneg _) (by positivity)).trans ?_
      linarith
  · rw [Real.rpow_neg h𝔟.le, hm]
    refine le_trans (inv_le_one_of_one_le₀ h𝔟a1) ?_
    rw [one_le_div hY]
    exact hY1
  · rw [hm, show 𝔪 / Y = 𝔪 * (1 / Y) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left hY4 h𝔪0.le) (le_trans ?_ hpow64)
    rw [← sq]
    exact pow_le_pow_right₀ h𝔪1 (by norm_num)

/-- A real symmetric base at a positive root: `|ν_x| ≤ (β Im ν_x)⁻¹`. -/
private theorem driftNode_field_le {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
    (hγ : 0 < γ) (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ)
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀) (x : Site l) :
    ‖ν₀ x‖ ≤ (remVar γ p.2)⁻¹ * (1 / (ν₀ x).im) := by
  set d := branchData' H0 (1 / γ) E γ (fun _ => ν₀) p with hd
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have h1 := passDiagCaps_entry (respHam' H0 p.1) E 0 d (passDiagCaps_realSym hH p.1).1
    (passDiagCaps_realSym hH p.1).2 hβ hr rfl le_rfl x x
  rw [passDiagCaps_wideG_zero d (isUnit_nonsing_inv_det _ hr.1)] at h1
  have h2 : d.G x x = ν₀ x := (hr.2.1 x).symm
  have h3 : 0 < d.y x := hr.2.2 x
  rw [h2, mul_assoc d.β, Real.mul_self_sqrt h3.le] at h1
  have h4 : 0 < remVar γ p.2 * (ν₀ x).im := mul_pos hβ h3
  rw [← div_eq_mul_one_div, div_eq_mul_inv, ← mul_inv, ← one_div, le_div_iff₀ h4, mul_comm]
  exact h1

/-- The node facts of §18.4 [sec:compressions] at the variance `1/u` and the time
`t + log(1/(uγ))`, `0 ≤ t ≤ 60 log u`, from the frame and the bounds `|y − 1| ≤ 1/4` and
`‖(1 − Q)⁻¹‖ ≤ C_I`: for large `u`, with `V = l²`, `ρ = V^(−a_ρ)` and `C₀ = max(1, C_I)`. -/
private theorem driftNode_pt (c₀ K₀ Ab B₀ CI : ℝ) (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) (hAb : 1 ≤ Ab)
    (hB₀ : 32 ≤ B₀) (hCI : 0 < CI) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ (γ 𝔟 : ℝ), 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → u ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], u ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (Y : ℝ), c₀ ≤ Y → Y ≤ K₀ * Real.log u →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E aρ t : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ),
      RealSym H0 → 19 ≤ aρ → 0 ≤ t → t ≤ 60 * Real.log u →
      IsPositiveRoot (respHam' H0 Z) E (remVar (1 / u) (t + Real.log (1 / (u * γ)))) ν₀ →
      (∀ x, |(Anderson2D.Stage.baseData H0 E (1 / u) Y
        (Z, t + Real.log (1 / (u * γ))) ν₀).y x - 1| ≤ 1 / 4) →
      IsUnit (1 - analyticQ
        (Anderson2D.Stage.baseData H0 E (1 / u) Y (Z, t + Real.log (1 / (u * γ))) ν₀).G
        (Anderson2D.Stage.baseData H0 E (1 / u) Y (Z, t + Real.log (1 / (u * γ))) ν₀).β).det →
      OpNormLe (1 - analyticQ
        (Anderson2D.Stage.baseData H0 E (1 / u) Y (Z, t + Real.log (1 / (u * γ))) ν₀).G
        (Anderson2D.Stage.baseData H0 E (1 / u) Y (Z, t + Real.log (1 / (u * γ))) ν₀).β)⁻¹ CI →
      TrDriftProb_Pt H0 E (1 / u) Y 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) (max 1 CI)
        (Ab * (2 * B₀ + 64)) (Z, t + Real.log (1 / (u * γ))) ν₀ := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 0) (K1 := K₀) (K2 := 2) (e := 1 / 4) le_rfl
    hK₀.le (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (2 : ℝ),
    Filter.eventually_ge_atTop (2 * (1 / c₀) ^ 3), Filter.eventually_ge_atTop (2 / c₀),
    Filter.eventually_ge_atTop (1000 * max 1 CI)] with u hMm h2 hc3 hc1 hC1000
  intro γ 𝔟 hγ hγu h𝔟0 h𝔪𝔟 l _ h63 hlB Y hYlo hYhi H0 E aρ t Z ν₀ hH haρ ht0 ht hr hy hdet
    hinv
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hY : 0 < Y := hc₀.trans_le hYlo
  have hγ' : 0 < 1 / u := by positivity
  have hγu' : γ * u ≤ 1 := hγu
  obtain ⟨hL0, hshift⟩ := remVar_shift hu0 hγ hγu' t
  set σ := t + Real.log (1 / (u * γ)) with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hY14 : Y ≤ u ^ (1 / 4 : ℝ) / 2 := by
    have := hM u hMm
    linarith
  have hr14 : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg hu0.le _
  have hY3 : 2 * Y ^ 3 ≤ u := by
    have h1 : Y ^ 3 ≤ (u ^ (1 / 4 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hY.le hY14 3
    have h3 : (u ^ (1 / 4 : ℝ)) ^ 3 ≤ u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      refine (Real.rpow_le_rpow_of_exponent_le hu1 (y := _) (z := 1) (by norm_num)).trans ?_
      rw [Real.rpow_one]
    rw [div_pow] at h1
    linarith
  have hY1 : Y ≤ u := by
    have h1 : u ^ (1 / 4 : ℝ) ≤ u := by
      refine (Real.rpow_le_rpow_of_exponent_le hu1 (y := _) (z := 1) (by norm_num)).trans ?_
      rw [Real.rpow_one]
    linarith
  have hinvY : 1 / Y ≤ 1 / c₀ := one_div_le_one_div_of_le hc₀ hYlo
  have hY2 : 2 * (1 / Y) ^ 3 ≤ u := by
    have := pow_le_pow_left₀ (by positivity) hinvY 3
    linarith
  have h2Y : 2 / Y ≤ u := (div_le_div_of_nonneg_left (by norm_num) hc₀ hYlo).trans hc1
  have hY4 : 1 / Y ≤ u := by
    refine le_trans ?_ h2Y
    exact div_le_div_of_nonneg_right (by norm_num) hY.le
  -- the side length and the variance
  have hV63 : u ^ 63 / γ ≤ (l : ℝ) ^ 2 := by
    rw [div_le_iff₀ hγ, mul_comm]
    exact h63
  have hγle : γ ≤ 1 / u := (le_div_iff₀ hu0).2 hγu
  have hu64 : u ^ 64 ≤ u ^ 63 / γ := by
    rw [le_div_iff₀ hγ]
    calc u ^ 64 * γ = u ^ 63 * (γ * u) := by ring
      _ ≤ u ^ 63 * 1 := mul_le_mul_of_nonneg_left hγu (by positivity)
      _ = u ^ 63 := mul_one _
  have hl2 : u ^ 64 ≤ (l : ℝ) ^ 2 := hu64.trans hV63
  have h𝔪64 : u ≤ u ^ 64 := le_self_pow₀ hu1 (by norm_num)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := hu1.trans (h𝔪64.trans hl2)
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  have hC1 : 1 ≤ max 1 CI := le_max_left _ _
  have hexpt : Real.exp t ≤ u ^ 60 := by
    refine (Real.exp_le_exp.2 ht).trans (le_of_eq ?_)
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
  have hγinv : 1 / γ ≤ u ^ (2 * B₀ - 61) := by
    have h1 : 1 / γ ≤ (l : ℝ) ^ 2 / u ^ 63 := by
      rw [div_le_div_iff₀ hγ (by positivity), one_mul, mul_comm]
      exact h63
    have h2 : (l : ℝ) ^ 2 ≤ u ^ (2 * B₀ + 2) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      congr 1
      push_cast
      ring
    have h3 : u ^ (2 * B₀ + 2) / u ^ 63 = u ^ (2 * B₀ - 61) := by
      rw [← Real.rpow_natCast u 63, ← Real.rpow_sub hu0]
      congr 1
      push_cast
      ring
    exact h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans_eq h3)
  have hexpσ : Real.exp σ ≤ u ^ (2 * B₀ - 2) := by
    have h1 : Real.exp σ = Real.exp t * (1 / u) * (1 / γ) := by
      rw [hσ, Real.exp_add, Real.exp_log (by positivity)]
      field_simp
    have h2 : u ^ (60 : ℕ) * (1 / u) = u ^ (59 : ℕ) := by
      field_simp
    have h3 : u ^ (59 : ℕ) * u ^ (2 * B₀ - 61) = u ^ (2 * B₀ - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
      congr 1
      push_cast
      ring
    rw [h1, ← h3, ← h2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hexpt (by positivity)) hγinv (by positivity)
      (by positivity)
  set d := Anderson2D.Stage.baseData H0 E (1 / u) Y (Z, σ) ν₀ with hd
  have hyb : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    have := abs_le.1 (hy x)
    constructor <;> linarith [this.1, this.2]
  have him : ∀ x, (ν₀ x).im = Y * d.y x := fun x => by
    have h1 : d.y x = (ν₀ x / (Y : ℂ)).im := by
      simp only [hd, Anderson2D.Stage.baseData, RespData.y]
    rw [h1, Complex.div_ofReal_im]
    field_simp
  have hdm : d.m = u / Y := by
    have h1 : d.m = 1 / (1 / u * Y) := by simp only [hd, Anderson2D.Stage.baseData]
    rw [h1]
    field_simp
  have hdh : d.h = Y ^ 3 * Real.exp (-σ) / u ^ 2 := by
    have hdβ : d.β = Y ^ 2 * (1 / u * Real.exp (-σ)) := by
      simp only [hd, Anderson2D.Stage.baseData, remVar]
    rw [RespData.h, hdm, hdβ]
    field_simp
  have hmass : ∀ x, d.mass x = Y ^ 3 * Real.exp (-σ) / u ^ 2 * d.y x ^ 2 := fun x => by
    rw [RespData.mass, hdh]
  have hβinv : (remVar (1 / u) σ)⁻¹ ≤ u ^ 60 / γ := by
    have e : (remVar (1 / u) σ)⁻¹ = Real.exp t * (1 / γ) := by
      rw [← hshift, remVar, Real.exp_neg, mul_inv, inv_inv, mul_comm, one_div]
    rw [e, div_eq_mul_one_div (u ^ 60)]
    exact mul_le_mul_of_nonneg_right hexpt (by positivity)
  have h60 : u ^ 60 / γ ≤ u ^ 63 / γ :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) hγ.le
  refine
    { realSym := hH
      γ_pos := hγ'
      Y_pos := hY
      one_lt := h𝔟1
      side_le := le_rfl
      beta_le := hβinv.trans (h60.trans hV63)
      root := hr
      inv := ?_
      cap := ?_
      ρ_pos := Real.rpow_pos_of_pos hV0 _
      ρ_le := ?_
      invY := ?_
      size := driftNode_size d h2 hY h𝔟0 h𝔪𝔟 (by linarith) hlB hY1 hY2 hY3 hY4 hσ0 hexpσ hdm
        hmass hyb }
  · have hh : 0 < (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₀) (Z, σ)).h := by
      have h1 : (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₀) (Z, σ)).h =
          remVar (1 / u) σ / (1 / (1 / u)) := by simp only [branchData', RespData.h]
      have h2 : 0 < remVar (1 / u) σ := mul_pos hγ' (Real.exp_pos _)
      rw [h1]
      positivity
    rw [invBound_iff_opNormLe _ _ hh fun x => hr.2.2 x]
    have e1 := (passDiagCaps_base_eq H0 E (1 / u) hY (Z, σ) ν₀).2.2.1
    have e2 : analyticQ (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₀) (Z, σ)).G
        (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₀) (Z, σ)).β =
        analyticQ d.G d.β := e1.symm
    rw [e2]
    exact ⟨hdet, stb_op_mono hCI.le (le_max_right _ _) hinv⟩
  · intro x
    have e1 : (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₀) (Z, σ)).ν x = ν₀ x := by
      simp only [branchData']
    have e2 : (branchData' H0 (1 / (1 / u)) E (1 / u) (fun _ => ν₀) (Z, σ)).y x =
        (ν₀ x).im := by simp only [branchData', RespData.y]
    rw [e1, e2]
    have h1 : 1 / (ν₀ x).im ≤ 2 / Y := by
      rw [him, div_le_div_iff₀ (mul_pos hY (by linarith [(hyb x).1])) hY]
      have := mul_le_mul_of_nonneg_left (hyb x).1 (show (0 : ℝ) ≤ 2 * Y by positivity)
      nlinarith
    have h3 := h1.trans h2Y
    have h4 := (driftNode_field_le hH hγ' (Z, σ) ν₀ hr x).trans
      (mul_le_mul hβinv h3 (one_div_nonneg.2 (hr.2.2 x).le) (by positivity))
    refine le_trans (add_le_add h4 h3) (le_trans ?_ hV63)
    have h61 : u ^ 60 / γ * u = u ^ 61 / γ := by ring
    have h62 : u ≤ u ^ 61 / γ := by
      rw [le_div_iff₀ hγ]
      calc u * γ = γ * u := mul_comm _ _
        _ ≤ 1 := hγu
        _ ≤ u ^ 61 := one_le_pow₀ hu1
    have h63' : 2 * (u ^ 61 / γ) ≤ u ^ 63 / γ := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hγ.le
      calc 2 * u ^ 61 ≤ u * u ^ 61 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = u ^ 62 := by ring
        _ ≤ u ^ 63 := pow_le_pow_right₀ hu1 (by norm_num)
    rw [h61]
    linarith
  · have h1 : ((l : ℝ) ^ 2) ^ (-aρ) ≤ ((l : ℝ) ^ 2) ^ (-(18 : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    refine h1.trans ?_
    rw [Real.rpow_sub hV0, Real.rpow_one, div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
    exact one_div_le_one_div_of_le (by positivity) (hC1000.trans (h𝔪64.trans hl2))
  · have hh : 0 < d.h := by
      rw [hdh]
      positivity
    rw [invBound_iff_opNormLe _ _ hh fun x => by linarith [(hyb x).1]]
    exact ⟨hdet, stb_op_mono hCI.le (le_max_right _ _) hinv⟩

/-! ### The one-step expansion of the kernel -/

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem driftNode_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

omit [NeZero l] in
/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem driftNode_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := driftNode_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem driftNode_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
    D c c = ∑ y, ∑ y', (c y : ℂ) * (c y' : ℂ) * D (Pi.single y 1) (Pi.single y' 1) := by
  have hc : c = ∑ y, c y • (Pi.single y 1 : Site l → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun y _ => ?_
    ext x
    simp [Pi.single_apply]
  conv_lhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- Second-order expansion of one entry of `F` over a step `p → p'` inside a convex open set on
which the entry is `C³` with second and third derivatives at most `K`. -/
private theorem driftNode_expand {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {W : Set ((Site l → ℝ) × ℝ)} {p p' : (Site l → ℝ) × ℝ} {γ K K' : ℝ} (hγ : 0 ≤ γ)
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hpW : p ∈ W) (hp'W : p' ∈ W) (hs : p.2 ≤ p'.2)
    (hs1 : p'.2 - p.2 ≤ 1) (a b : Site l) (hFd : ContDiffOn ℝ 3 (fun q => F q a b) W)
    (hFb : ∀ r ∈ W, ‖iteratedFDeriv ℝ 2 (fun q => F q a b) r‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 3 (fun q => F q a b) r‖ ≤ K)
    (hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * K ≤ K') :
    ‖F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p a b -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y a b) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p a b *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * (comparisonStep_quad F p a b).trace)‖ ≤
      K' * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  have hv := driftNode_var γ hs hγ
  have ht := branch_step_taylor (X := fun q => F q a b) (W := W) (p := p) (q := p') (γ := γ)
    (K := K) (v := remVar γ p.2 - remVar γ p'.2) hWo hWc hFd hpW hp'W hFb hγ
    (sub_nonneg.mpr hs) hs1 hv
  set dZ : Site l → ℂ := fun y => ((p'.1 y - p.1 y : ℝ) : ℂ) with hdZ
  have e4 : fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) =
      ∑ y, dZ y * comparisonStep_lin F p y a b := by
    conv_lhs => rw [← Finset.univ_sum_single (p'.1 - p.1)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show Pi.single y ((p'.1 - p.1) y) = (p'.1 y - p.1 y) • (Pi.single y 1 : Site l → ℝ) by
      ext x; simp [Pi.single_apply], map_smul, Complex.real_smul]
    rfl
  have e5 : iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2) a b) p.1 (fun _ => p'.1 - p.1) =
      dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) := by
    rw [iteratedFDeriv_two_apply, driftNode_bilin]
    simp only [dotProduct, mulVec, Finset.mul_sum, comparisonStep_quad, of_apply,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dZ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  have e6 : (comparisonStep_quad F p a b).trace = ∑ y, iteratedFDeriv ℝ 2
      (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1) := by
    simp only [Matrix.trace, Matrix.diag, comparisonStep_quad, of_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    funext i
    fin_cases i <;> rfl
  have e3 : genM γ F p a b = gen γ (fun q => F q a b) p := rfl
  have hR : 0 ≤ ‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ) := by
    have := Real.rpow_nonneg (sub_nonneg.mpr hs) (3 / 2 : ℝ)
    positivity
  rw [e3, ← e4, e6]
  rw [e5] at ht
  have key : F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
      fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
      ((1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ)) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
          (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) =
      F p' a b - F p a b - ((p'.2 - p.2 : ℝ) : ℂ) * gen γ (fun q => F q a b) p -
        fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (p'.1 - p.1) -
        (1 / 2 : ℂ) * (dZ ⬝ᵥ (comparisonStep_quad F p a b *ᵥ dZ) -
          ((remVar γ p.2 - remVar γ p'.2 : ℝ) : ℂ) * ∑ y, iteratedFDeriv ℝ 2
            (fun Z => F (Z, p.2) a b) p.1 (fun _ => Pi.single y 1)) := by
    push_cast
    ring
  rw [key]
  exact ht.trans (mul_le_mul_of_nonneg_right hK hR)

/-- The branch of a node and the kernel along it: the state of the generator identity, the
continuation on the step ball, the caps of the kernel and its second-order expansion. -/
private theorem driftNode_step (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 ρ V a v : ℝ)
      (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ),
    TrDriftProb_Pt H0 E γ Y 𝔟 ρ V C₀ a p ν₀ → 0 ≤ v → v / Y ^ 2 ≤ V →
    let U : Set ((Site l → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0
    let F := baseObsFn H0 E γ Y ρ (trDriftProb_obs v) ν₀
    BranchState' H0 E γ Y a C₀ 𝔟 ν U p ∧ ν p = ν₀ ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q)) ∧ IsOpen U ∧
      (∀ x z : Site l, branchStep_cap U (fun q => F q x z) (C₁ * V ^ A₁)) ∧
      ∀ p' ∈ U, p.2 ≤ p'.2 → ∀ x z : Site l,
      ‖F p' x z - F p x z - ((p'.2 - p.2 : ℝ) : ℂ) * genM γ F p x z -
          (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x z) -
          ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quad F p x z *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
            (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) *
              (comparisonStep_quad F p x z).trace)‖ ≤
        C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := baseStep_branch C₀ hC₀
  set C₁ : ℝ := 3 * 10 ^ 18 * (Cd + 16) ^ 33 with hC₁
  set A₁ : ℝ := (A + 2) * (33 : ℕ) + 3 with hA₁
  have hCd1 : (1 : ℝ) ≤ (Cd + 16) ^ 33 := one_le_pow₀ (by linarith)
  refine ⟨C₁, A₁, ?_, by positivity, ?_⟩
  · rw [hC₁]
    linarith
  intro l _ H0 E γ Y 𝔟 ρ V a v p ν₀ hP hv hvV U ν F
  have hV1 : 1 ≤ V := by
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    exact (one_le_pow₀ hl1).trans hP.side_le
  have hV0 : 0 < V := by linarith
  have hγ := hP.γ_pos
  obtain ⟨hbranch, hpU, hνp, hstepU, -, hderU⟩ := hbr l H0 E γ V ρ p ν₀ hP.realSym hγ hP.side_le
    hP.beta_le hP.root hP.inv hP.cap hP.ρ_pos hP.ρ_le
  have hV18 : V ^ (-18 : ℝ) ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have hC1000 : 1 / (1000 * C₀) ≤ 1 / 1000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hVi1 : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1
  have hr1 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) ≤ 1 / 1000 * V⁻¹ :=
    mul_le_mul hC1000 hV18 (Real.rpow_nonneg hV0.le _) (by norm_num)
  have hρV : ρ ≤ V⁻¹ := by
    have := inv_pos.2 hV0
    linarith [hP.ρ_le]
  have hr2 : 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ 1 / 1000 := by
    calc 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ ≤ (1 / 1000 * V⁻¹) * 1 :=
          mul_le_mul hr1 (hρV.trans hVi1) hP.ρ_pos.le (by positivity)
      _ ≤ 1 / 1000 := by linarith
  have hds : ∀ q ∈ U, |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    linarith [norm_nonneg (q.1 - p.1)]
  obtain ⟨hPr, hβ2⟩ := be_prim hP.realSym hγ hP.side_le hP.beta_le hP.root hP.cap hρV hCd hA
    hbranch hds (fun q hq => (hstepU q hq).2) (fun q hq j hj => hderU q hq j hj)
  set T : ℝ := (Cd + 16) * V ^ (A + 2) with hT
  have hN : (Fintype.card (Site l) : ℝ) ≤ V := by
    rw [stb_card]
    exact hP.side_le
  have hb1 : ∀ q ∈ U, ‖q.1 - p.1‖ ≤ 1 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := hq
    linarith [abs_nonneg (q.2 - p.2)]
  have hcF : ∀ x z, branchStep_cap U (fun q => F q x z) (10 ^ 18 * T ^ 33) := fun x z =>
    driftNode_obs_cap hPr hP.realSym hγ hP.Y_pos hN hv hvV hb1 x z
  have hK0 : 0 ≤ 10 ^ 18 * T ^ 33 := (hcF 0 0).1
  have hβ0 : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
  have hT33 : T ^ 33 = (Cd + 16) ^ 33 * V ^ ((A + 2) * (33 : ℕ)) := by
    rw [hT, mul_pow, ← Real.rpow_mul_natCast hV0.le]
  have hK : (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (10 ^ 18 * T ^ 33) ≤
      C₁ * V ^ A₁ := by
    have h1 : 2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ 3 * V ^ 3 := by
      have : (Fintype.card (Site l) : ℝ) * remVar γ p.2 ≤ V * V ^ 2 :=
        mul_le_mul hN hβ2 hβ0 hV0.le
      have h3 : 1 ≤ V ^ 3 := one_le_pow₀ hV1
      have h4 : V * V ^ 2 = V ^ 3 := by ring
      linarith
    have hVe : V ^ ((A + 2) * (33 : ℕ)) * V ^ 3 = V ^ A₁ := by
      rw [hA₁, show V ^ 3 = V ^ (3 : ℝ) from (Real.rpow_natCast V 3).symm, ← Real.rpow_add hV0]
    calc (2 + (Fintype.card (Site l) : ℝ) * remVar γ p.2) * (10 ^ 18 * T ^ 33) ≤
        (3 * V ^ 3) * (10 ^ 18 * T ^ 33) := mul_le_mul_of_nonneg_right h1 hK0
      _ = (3 * 10 ^ 18 * (Cd + 16) ^ 33) * (V ^ ((A + 2) * (33 : ℕ)) * V ^ 3) := by
          rw [hT33]
          ring
      _ = C₁ * V ^ A₁ := by rw [hVe]
  have hK1 : 10 ^ 18 * T ^ 33 ≤ C₁ * V ^ A₁ := by
    refine le_trans ?_ hK
    refine le_mul_of_one_le_left hK0 ?_
    have : 0 ≤ (Fintype.card (Site l) : ℝ) * remVar γ p.2 := mul_nonneg (Nat.cast_nonneg _) hβ0
    linarith
  obtain ⟨hUo, hUc, -⟩ := be_W p (1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ)
  refine ⟨⟨hP.realSym, hγ, hP.Y_pos, hP.one_lt, hbranch, hpU, ?_, ?_⟩, hνp,
    fun q hq => (hstepU q hq).1, hUo, fun x z => be_cap_mono (hcF x z) hK1, ?_⟩
  · have e : Anderson2D.Stage.baseBranch H0 E γ Y ν p =
        Anderson2D.Stage.baseData H0 E γ Y p ν₀ :=
      congrArg (Anderson2D.Stage.baseData H0 E γ Y p) hνp
    rw [e]
    exact hP.invY
  · have e : Anderson2D.Stage.baseBranch H0 E γ Y ν p =
        Anderson2D.Stage.baseData H0 E γ Y p ν₀ :=
      congrArg (Anderson2D.Stage.baseData H0 E γ Y p) hνp
    rw [e]
    exact hP.size
  · intro p' hp' hs x z
    have hs1 : p'.2 - p.2 ≤ 1 := by
      have := hds p' hp'
      linarith [le_abs_self (p'.2 - p.2)]
    exact driftNode_expand (F := F) hγ.le hUo hUc hpU hp' hs hs1 x z (hcF x z).2.1
      (fun r hr => ⟨(hcF x z).2.2 r hr 2 (by norm_num), (hcF x z).2.2 r hr 3 (by norm_num)⟩) hK

/-- `𝔟^{−ϑ} ≤ 1/4` for large `u`, when `u ≤ 𝔟^{A_b}`. -/
private theorem driftNode_small {Ab ϑ : ℝ} (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) :
    ∀ᶠ u : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → u ≤ 𝔟 ^ Ab → 𝔟 ^ (-ϑ) ≤ 1 / 4 ∧ 1 < 𝔟 := by
  set M : ℝ := 4 ^ (1 / ϑ) with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [Filter.eventually_ge_atTop (M ^ Ab)] with u hu 𝔟 h𝔟 h𝔪𝔟
  have h4 : M ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff hM0.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (hu.trans h𝔪𝔟)
  have h1 : (1 : ℝ) < M := Real.one_lt_rpow (by norm_num) (by positivity)
  refine ⟨?_, h1.trans_le h4⟩
  have h5 := Real.rpow_le_rpow hM0.le h4 hϑ.le
  rw [hM, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hϑ.ne', Real.rpow_one] at h5
  rw [Real.rpow_neg h𝔟.le, one_div]
  exact inv_anti₀ (by norm_num) h5

end Kernel

/-! ### Measurability of the inputs (21.4) -/

section InputsMeas

variable {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The field norm is continuous in the field for `p > 0`. -/
private theorem driftNode_fieldNorm_cont {p : ℝ} (hp : 0 < p) (c : Site l → ℝ) :
    Continuous fun f : Site l → ℝ => fieldNorm p c f := by
  unfold fieldNorm
  refine (continuous_finsetSum _ fun x _ => continuous_const.mul ?_).rpow_const fun _ =>
    Or.inr (by positivity)
  exact ((continuous_apply x).abs).rpow_const fun _ => Or.inr hp.le

/-- The field norm of a measurable field in measurable weights is measurable. -/
private theorem driftNode_fieldNorm_meas (p : ℝ) {c f : Ω → Site l → ℝ}
    (hc : ∀ x, Measurable fun ω => c ω x) (hf : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => fieldNorm p (c ω) (f ω) := by
  unfold fieldNorm
  refine (Finset.measurable_sum _ fun x _ => (hc x).mul ?_).pow_const _
  exact (continuous_abs.measurable.comp (hf x)).pow_const _

/-- The bound for the Markov kernel on all fields is Borel. -/
private theorem driftNode_field_clause (h : TsEvent_DatOK d m₀ β₀) (CP : ℝ) :
    MeasurableSet {ω | ∀ f : Site l → ℝ, fieldNorm 2 (d ω).mass (pKer (d ω) *ᵥ f) ≤
      CP * fieldNorm 1 (d ω).mass f + fieldNorm 2 (d ω).mass f / 8} := by
  have e : {ω | ∀ f : Site l → ℝ, fieldNorm 2 (d ω).mass (pKer (d ω) *ᵥ f) ≤
      CP * fieldNorm 1 (d ω).mass f + fieldNorm 2 (d ω).mass f / 8} =
      ⋂ n : ℕ, {ω | fieldNorm 2 (d ω).mass (pKer (d ω) *ᵥ TopologicalSpace.denseSeq
        (Site l → ℝ) n) ≤ CP * fieldNorm 1 (d ω).mass (TopologicalSpace.denseSeq (Site l → ℝ) n) +
          fieldNorm 2 (d ω).mass (TopologicalSpace.denseSeq (Site l → ℝ) n) / 8} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hω n => hω _, fun hω f => ?_⟩
    have hcl : IsClosed {f : Site l → ℝ | fieldNorm 2 (d ω).mass (pKer (d ω) *ᵥ f) ≤
        CP * fieldNorm 1 (d ω).mass f + fieldNorm 2 (d ω).mass f / 8} := by
      refine isClosed_le ((driftNode_fieldNorm_cont two_pos _).comp
        (Continuous.matrix_mulVec continuous_const continuous_id)) ?_
      exact ((driftNode_fieldNorm_cont one_pos _).const_mul CP).add
        ((driftNode_fieldNorm_cont two_pos _).div_const 8)
    have := hcl.closure_subset_iff.2 (Set.range_subset_iff.2 hω)
    exact this ((TopologicalSpace.denseRange_denseSeq (Site l → ℝ)) f)
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_le ?_ ?_
  · refine driftNode_fieldNorm_meas 2 (tsEvent_mass h) fun x => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun y _ =>
      (show Measurable fun ω => pKer (d ω) x y from tsEvent_P h x y).mul_const _
  · have hf : ∀ p : ℝ, Measurable fun ω =>
        fieldNorm p (d ω).mass (TopologicalSpace.denseSeq (Site l → ℝ) n) := fun p =>
      driftNode_fieldNorm_meas p (f := fun _ => TopologicalSpace.denseSeq (Site l → ℝ) n)
        (tsEvent_mass h) fun x => measurable_const
    exact ((hf 1).const_mul CP).add ((hf 2).div_const 8)

/-- The inputs give passive data: positive weights and `C = (L − i)⁻¹` with `L` Hermitian. -/
private theorem driftNode_pos {D : RespData l} (hmass : ∀ x, 0 < D.mass x)
    (hC : D.C⁻¹ = (realL D).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hs : (realL D).IsSymm) : TsEvent_Pos D := by
  refine ⟨hmass, (realL D).map Complex.ofReal, ?_, ?_⟩
  · refine Matrix.IsHermitian.ext fun a b => ?_
    have := congrFun (congrFun hs a) b
    simp only [transpose_apply] at this
    simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, this]
  · rw [← hC]
    by_cases hu : IsUnit D.C.det
    · exact (nonsing_inv_nonsing_inv D.C hu).symm
    · exfalso
      rw [nonsing_inv_apply_not_isUnit _ hu] at hC
      have := congrArg Complex.im (congrFun (congrFun hC 0) 0)
      simp [Matrix.smul_apply] at this

/-- The inputs (21.4) are a Borel condition on the state when `𝔟^{−ϑ} < 1`. -/
private theorem driftNode_inputs_meas (h : TsEvent_DatOK d m₀ β₀) (𝔪 𝔟 CP CI Cb ϑ : ℝ)
    (h1 : 𝔟 ^ (-ϑ) < 1) : MeasurableSet {ω | TrInputs (d ω) 𝔪 𝔟 CP CI Cb ϑ} := by
  have hCm : Measurable fun ω => (d ω).C := Measurable.of_eval_matrix _ (tsEvent_C h)
  have hmass : Measurable fun ω => (d ω).mass := measurable_pi_iff.mpr (tsEvent_mass h)
  have hCi : ∀ a b, Measurable fun ω => ((d ω).C⁻¹ a b) := fun a b =>
    (tsEvent_inv_meas hCm).eval_matrix
  have hL : ∀ a b, Measurable fun ω => realL (d ω) a b := fun a b =>
    Complex.measurable_re.comp (hCi a b)
  have hJ : Measurable fun ω => (d ω).J 0 / (d ω).m := by
    simp only [h.m]
    exact (tsEvent_J h 0).div_const _
  have hg : ∀ a, Measurable fun ω => (d ω).gd a := by
    intro a
    have h1 : Measurable fun ω => ((d ω).C * (d ω).B * (d ω).C) a a :=
      (tsEvent_mul_meas (tsEvent_mul_meas hCm (tsEvent_B h)) hCm).eval_matrix
    simp only [RespData.gd, h.m]
    exact h1.div (Complex.measurable_ofReal.comp ((tsEvent_mass h a).const_mul m₀))
  -- the clauses that do not involve the widths
  let P : RespData l → Prop := fun D => 0 < D.m ∧ 0 < D.β ∧ (∀ x, 0 < D.mass x) ∧
    D.C⁻¹ = (realL D).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
    (realL D).IsSymm ∧ (∀ x, D.ν x = D.G x x) ∧ (∀ x, |D.y x - 1| ≤ 𝔟 ^ (-ϑ)) ∧
    D.J 0 / D.m ≤ 𝔪 ^ (-(0.069 : ℝ)) ∧
    (∀ f : Site l → ℝ,
      fieldNorm 2 D.mass (pKer D *ᵥ f) ≤ CP * fieldNorm 1 D.mass f + fieldNorm 2 D.mass f / 8) ∧
    IsUnit (1 - analyticQ D.G D.β).det ∧ OpNormLe (1 - analyticQ D.G D.β)⁻¹ CI ∧
    (∀ x, ∑ j, ‖D.u j x‖ ^ 2 ≤ Cb * (D.J 0 / D.m)) ∧
    (∀ x, ‖D.gd x‖ ≤ Cb * Real.sqrt (D.J 0 / D.m)) ∧
    OpNormLe D.B (Cb * Real.sqrt (D.J 0 / D.m)) ∧
    ∀ x, ‖D.v x‖ ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt (D.J 0 / D.m)
  have hop : ∀ {M : Ω → Matrix (Site l) (Site l) ℂ} {t : Ω → ℝ}, Measurable M → Measurable t →
      MeasurableSet {ω | OpNormLe (M ω) (t ω)} := by
    intro M t hM ht
    have e : {ω | OpNormLe (M ω) (t ω)} = ⋂ n : ℕ, {ω |
        ∑ a, ‖(M ω *ᵥ TopologicalSpace.denseSeq (Site l → ℂ) n) a‖ ^ 2 ≤
          t ω ^ 2 * ∑ a, ‖TopologicalSpace.denseSeq (Site l → ℂ) n a‖ ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun hω n => hω _, fun hω x => ?_⟩
      have hcl : IsClosed {x : Site l → ℂ | ∑ a, ‖(M ω *ᵥ x) a‖ ^ 2 ≤
          t ω ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
        refine isClosed_le (continuous_finsetSum _ fun a _ => ?_) (continuous_const.mul
          (continuous_finsetSum _ fun a _ => ((continuous_apply a).norm).pow 2))
        exact (((continuous_apply a).comp
          (Continuous.matrix_mulVec continuous_const continuous_id)).norm).pow 2
      have := hcl.closure_subset_iff.2 (Set.range_subset_iff.2 hω)
      exact this ((TopologicalSpace.denseRange_denseSeq (Site l → ℂ)) x)
    rw [e]
    refine MeasurableSet.iInter fun n => measurableSet_le ?_ ((ht.pow_const 2).mul_const _)
    exact Finset.measurable_sum _ fun a _ =>
      (((measurable_pi_apply a).comp (tsEvent_mulVec_meas hM measurable_const)).norm).pow_const 2
  have hQ1 : Measurable fun ω => 1 - analyticQ (d ω).G (d ω).β :=
    Measurable.of_eval_matrix _ fun a b => measurable_const.sub (tsEvent_Q h).eval_matrix
  have hU : MeasurableSet {ω | P (d ω)} := by
    simp only [P, Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_
      (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))))))))))
    · simp only [h.m]
      exact measurableSet_lt measurable_const measurable_const
    · simp only [h.β]
      exact measurableSet_lt measurable_const measurable_const
    · exact .iInter fun x => measurableSet_lt measurable_const (tsEvent_mass h x)
    · simp only [← Matrix.ext_iff, Set.ofPred_forall]
      refine .iInter fun a => .iInter fun b => measurableSet_eq_fun (hCi a b) ?_
      exact (Complex.measurable_ofReal.comp (hL a b)).sub measurable_const
    · simp only [Matrix.IsSymm, ← Matrix.ext_iff, Set.ofPred_forall]
      exact .iInter fun a => .iInter fun b => measurableSet_eq_fun (hL b a) (hL a b)
    · exact .iInter fun x => measurableSet_eq_fun ((measurable_pi_apply x).comp h.ν)
        h.G.eval_matrix
    · exact .iInter fun x => measurableSet_le
        (continuous_abs.measurable.comp ((tsEvent_y h x).sub_const 1)) measurable_const
    · exact measurableSet_le hJ measurable_const
    · have := driftNode_field_clause h CP
      rwa [Set.ofPred_forall] at this
    · simp only [isUnit_iff_ne_zero]
      refine (measurableSet_eq_fun ?_ measurable_const).compl
      simp only [Matrix.det_apply]
      exact Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun a _ =>
        hQ1.eval_matrix).const_smul _
    · exact hop (tsEvent_inv_meas hQ1) measurable_const
    · exact .iInter fun x => measurableSet_le (Finset.measurable_sum _ fun j _ =>
        (((measurable_pi_apply x).comp (tsEvent_u h j)).norm).pow_const 2) (hJ.const_mul _)
    · exact .iInter fun x => measurableSet_le (hg x).norm (hJ.sqrt.const_mul _)
    · exact hop (tsEvent_B h) (hJ.sqrt.const_mul _)
    · exact .iInter fun x => measurableSet_le ((measurable_pi_apply x).comp (tsEvent_v h)).norm
        (hJ.sqrt.const_mul _)
  have hupos : ∀ ω ∈ {ω | P (d ω)}, ∀ x, 0 < (d ω).mass x := fun ω hω => hω.2.2.1
  have hpos : ∀ ω ∈ {ω | P (d ω)}, TsEvent_Pos (d ω) := fun ω hω =>
    driftNode_pos hω.2.2.1 hω.2.2.2.1 hω.2.2.2.2.1
  have h3 : MeasurableSet ({ω | P (d ω)} ∩ {ω | ∀ w : ℝ, 1 ≤ w →
      MixLe (d ω).mass (passiveN (d ω).C w) (𝔪 ^ (0.461 : ℝ))}) := by
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw => ?_)
    · have := hU.inter (tsEvent_mixLe_meas hmass (tsEvent_passiveN_meas hCm (q : ℝ))
        (𝔪 ^ (0.461 : ℝ)))
      convert this using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b⟩ => ⟨a, hupos ω a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
    · exact tsEvent_all_w (Ψ := fun A => MixLe (d ω).mass A (𝔪 ^ (0.461 : ℝ)))
        (tsEvent_mixLe_closed (hupos ω hω) _) (tsEvent_passiveN_cont (hpos ω hω)) hq w hw
  have h4 : MeasurableSet ({ω | P (d ω)} ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ x,
      (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ CP}) := by
    refine tsEvent_forall_rat hU (fun q _ => ?_) (fun ω hω hq w hw => ?_)
    · refine hU.inter ?_
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun x => measurableSet_le ?_ measurable_const
      refine (Complex.measurable_re.comp (tsEvent_passiveN_meas hCm (q : ℝ)).eval_matrix).div ?_
      simp only [h.m]
      exact (tsEvent_mass h x).const_mul _
    · refine tsEvent_all_w (Ψ := fun A => ∀ x, (A x x).re / ((d ω).m * (d ω).mass x) ≤ CP) ?_
        (tsEvent_passiveN_cont (hpos ω hω)) hq w hw
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le
        ((Complex.continuous_re.comp ((continuous_apply x).comp (continuous_apply x))).div_const _)
        continuous_const
  have e : {ω | TrInputs (d ω) 𝔪 𝔟 CP CI Cb ϑ} =
      ({ω | P (d ω)} ∩ {ω | ∀ w : ℝ, 1 ≤ w →
        MixLe (d ω).mass (passiveN (d ω).C w) (𝔪 ^ (0.461 : ℝ))}) ∩
      ({ω | P (d ω)} ∩ {ω | ∀ w : ℝ, 1 ≤ w → ∀ x,
        (passiveN (d ω).C w x x).re / ((d ω).m * (d ω).mass x) ≤ CP}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, P, TrInputs]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
      have hm : ∀ x, 0 < (d ω).mass x := fun x => by
        have := (abs_le.1 (a6 x)).1
        have hy : 0 < (d ω).y x := by linarith
        exact mul_pos (div_pos a2 a1) (pow_pos hy 2)
      have hP : _ := And.intro a1 (And.intro a2 (And.intro hm (And.intro a3 (And.intro a4
        (And.intro a5 (And.intro a6 (And.intro a7 (And.intro a10 (And.intro a11 (And.intro a12
          (And.intro a13 (And.intro a14 (And.intro a15 a16)))))))))))))
      exact ⟨⟨hP, a9⟩, hP, a8⟩
    · rintro ⟨⟨⟨a1, a2, -, a3, a4, a5, a6, a7, a10, a11, a12, a13, a14, a15, a16⟩, a9⟩, -, a8⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  rw [e]
  exact h3.inter h4

end InputsMeas

/-! ### Measurability and causality of the node condition -/

section Node

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The last join of a node of stage `j` is `j`. -/
private theorem driftNode_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- The base matrix at join `j` reads the corrections at joins `< j` only. -/
private theorem driftNode_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem driftNode_post_congr (E u γ 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E u γ 𝔟 m g ℰ k ω j ν = stagePostE E u γ 𝔟 m g ℰ' k ω j ν := by
  have hB := driftNode_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E u γ m g ℰ k ω j ν = stagePreOfE E u γ m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem driftNode_preRoot_congr (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j = stagePreRootE E u γ 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => simp only [stagePreRootE]
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [driftNode_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      driftNode_post_congr E u γ 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

/-- On stage `j` the roots and the states of the process read the corrections at joins `≤ j`
only. -/
private theorem driftNode_node_causal (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hi : k j ≤ i)
    (hi' : i < k (j + 1)) (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageRootE E u γ 𝔟 ρ m g ℰ k ω i = stageRootE E u γ 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E u γ 𝔟 ρ m g ℰ k ω i = stageDataE E u γ 𝔟 ρ m g ℰ' k ω i := by
  have hB := driftNode_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := driftNode_preRoot_congr E u γ 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E u γ 𝔟 m g ℰ k ω j ν = stagePostE E u γ 𝔟 m g ℰ' k ω j ν :=
    fun ν => driftNode_post_congr E u γ 𝔟 m g ℰ ℰ' k ω j ν h
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := driftNode_lastJoin hk hi hi'
  have hRoot : stageRootE E u γ 𝔟 ρ m g ℰ k ω i = stageRootE E u γ 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

/-- The mass scale and the width of the state at a node do not depend on the sample: the state is
determined by them and by `G` and the field. -/
private theorem driftNode_data_form (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageDataE E u γ 𝔟 ρ m g ℰ k ω i =
      ⟨u / m.im, m.im ^ 2 * remVar γ (gridTime g i),
        (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).G, (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).ν⟩ := by
  have e : ∀ (d : RespData l) (a b : ℝ), d.m = a → d.β = b → d = ⟨a, b, d.G, d.ν⟩ := by
    rintro ⟨a', b', G, ν⟩ a b rfl rfl
    rfl
  refine e _ _ _ ?_ ?_ <;> unfold stageDataE <;> split_ifs <;> simp only [clData, baseData]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stop is measurable for the past at the node. -/
private theorem driftNode_stop_meas (E u γ 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : Monotone k) (hℰ : CorrAdapted k ℰ) (h1 : 𝔟 ^ (-ϑ) < 1) (v : ℝ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | (stageRootE E u γ 𝔟 ρ m g ℰ k ω i).isSome ∧
      TrInputs (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) u 𝔟 CP CI Cb ϑ ∧
      passiveWidth (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).β v ≤ u ^ (0.002 : ℝ)} := by
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (a : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω a := fun j _ => hme j
  have hV : ∀ (j : ℕ) (a : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω a := fun j _ => measurable_const
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E u γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set M := u / m.im with hM
  set β := m.im ^ 2 * remVar γ (gridTime g i) with hβ
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨M, β, q.1, q.2⟩
  have hd : TsEvent_DatOK d M β := ⟨fun _ => rfl, fun _ => rfl, measurable_fst, measurable_snd⟩
  have hO : MeasurableSet {q | TrInputs (d q) u 𝔟 CP CI Cb ϑ ∧
      passiveWidth β v ≤ u ^ (0.002 : ℝ)} :=
    (driftNode_inputs_meas hd u 𝔟 CP CI Cb ϑ h1).inter
      (.const (passiveWidth β v ≤ u ^ (0.002 : ℝ)))
  have e : {ω : GridSpace (Site l) n Ωs | (stageRootE E u γ 𝔟 ρ m g ℰ k ω i).isSome ∧
      TrInputs (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) u 𝔟 CP CI Cb ϑ ∧
      passiveWidth (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).β v ≤ u ^ (0.002 : ℝ)} =
      {ω | (stageRoot E u γ 𝔟 ρ m g (oneCell ℰ) k ω i).isSome = true} ∩
        (fun ω => ((stageData E u γ 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E u γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {q | TrInputs (d q) u 𝔟 CP CI Cb ϑ ∧ passiveWidth β v ≤ u ^ (0.002 : ℝ)} := by
    ext ω
    have hR : stageRoot E u γ 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E u γ 𝔟 ρ m g ℰ k ω i := by
      rw [stageRoot_eq_E, hcorr]
    have hD : stageData E u γ 𝔟 ρ m g (oneCell ℰ) k ω i = stageDataE E u γ 𝔟 ρ m g ℰ k ω i := by
      rw [stageData_eq_E, hcorr]
    have hf : stageDataE E u γ 𝔟 ρ m g ℰ k ω i =
        d ((stageDataE E u γ 𝔟 ρ m g ℰ k ω i).G, (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).ν) :=
      driftNode_data_form E u γ 𝔟 ρ m g ℰ k ω i
    have hw : (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).β = β := by
      rw [driftNode_data_form E u γ 𝔟 ρ m g ℰ k ω i]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hR, hD, hw, ← hf]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

end Node

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The node condition of the stop of §18.4 [sec:compressions] for the extra width `v`: the root
exists, the inputs hold and `ω ≤ u^{.002}`. -/
def driftNode_stop (E u γ 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (v : ℝ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (stageRootE E u γ 𝔟 ρ m g ℰ k ω i).isSome ∧
    TrInputs (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) u 𝔟 CP CI Cb ϑ ∧
    passiveWidth (stageDataE E u γ 𝔟 ρ m g ℰ k ω i).β v ≤ u ^ (0.002 : ℝ)

/-- The extra widths of the tests: `0` and the dyadic widths `2^e` with `−W log u ≤ e ≤ 0`. For
`1/γ ≤ u^{2B₀−61}` the constant `W` depends on `B₀` only. -/
def driftNode_widths (W u : ℝ) : Finset ℝ :=
  insert 0 ((Finset.Icc (-⌈W * Real.log u⌉) 0).image fun e : ℤ => (2 : ℝ) ^ e)

/-- There are at most `u` extra widths, all in `[0, 1]`, and they contain the dyadic grid from
`v_lo` to one (§18.4 [sec:compressions]). -/
theorem driftNode_grid (c₀ B₀ : ℝ) (hc₀ : 0 < c₀) (hB₀ : 32 ≤ B₀) : ∃ W u₀ : ℝ, 0 < W ∧
    ∀ u γ Y : ℝ, ∀ (l : ℕ), u₀ ≤ u → 0 < γ → c₀ ≤ Y → u ^ 63 ≤ γ * (l : ℝ) ^ 2 →
    (l : ℝ) ≤ u ^ (B₀ + 1) →
    ((driftNode_widths W u).card : ℝ) ≤ u ∧ (∀ v ∈ driftNode_widths W u, 0 ≤ v ∧ v ≤ 1) ∧
      ∀ v ∈ insert 0 (dyadGrid (driftVlo u γ Y) 1), v ∈ driftNode_widths W u := by
  have hB₀0 : 0 < B₀ := by linarith
  have h1 : ∀ᶠ u : ℝ in Filter.atTop, 3 * B₀ * Real.log u + 3 ≤ u ∧ 2 ≤ u ∧ 2 / c₀ ^ 2 ≤ u := by
    have hc : (0 : ℝ) < 1 / (6 * B₀) := by positivity
    filter_upwards [Real.isLittleO_log_id_atTop.bound hc, Filter.eventually_ge_atTop (6 : ℝ),
      Filter.eventually_ge_atTop (2 / c₀ ^ 2)] with u hlog h6 hc0
    have hu0 : 0 ≤ u := by linarith
    have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hl, id_eq, Real.norm_of_nonneg hu0] at hlog
    have h2 : 3 * B₀ * Real.log u ≤ u / 2 := by
      calc 3 * B₀ * Real.log u ≤ 3 * B₀ * (1 / (6 * B₀) * u) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = u / 2 := by field_simp; ring
    exact ⟨by linarith, by linarith, hc0⟩
  obtain ⟨u₀, h1⟩ := Filter.eventually_atTop.1 h1
  refine ⟨3 * B₀, u₀, by positivity, fun u γ Y l hu hγ hY h63 hlB => ?_⟩
  obtain ⟨hcard, h2, hc⟩ := h1 u hu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  refine ⟨?_, fun v hv => ?_, fun v hv => ?_⟩
  · have h3 : (driftNode_widths (3 * B₀) u).card ≤
        (Finset.Icc (-⌈3 * B₀ * Real.log u⌉) 0).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have h4 : 0 ≤ ⌈3 * B₀ * Real.log u⌉ := Int.ceil_nonneg (by positivity)
    have h5 : (Finset.Icc (-⌈3 * B₀ * Real.log u⌉) 0).card =
        ⌈3 * B₀ * Real.log u⌉.toNat + 1 := by
      rw [Int.card_Icc]
      omega
    have h6 : ((⌈3 * B₀ * Real.log u⌉.toNat : ℕ) : ℝ) = (⌈3 * B₀ * Real.log u⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h4
    have h7 : ((driftNode_widths (3 * B₀) u).card : ℝ) ≤
        (⌈3 * B₀ * Real.log u⌉.toNat : ℝ) + 2 := by
      have : (driftNode_widths (3 * B₀) u).card ≤ ⌈3 * B₀ * Real.log u⌉.toNat + 2 := by omega
      exact_mod_cast this
    have h8 := Int.ceil_lt_add_one (3 * B₀ * Real.log u)
    linarith
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨(zpow_pos (by norm_num) e).le,
        zpow_le_one_of_nonpos₀ (by norm_num) (Finset.mem_Icc.1 he).2⟩
  · rcases hv with rfl | ⟨e, rfl, hlo, hhi⟩
    · exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩)
    · have hY0 : 0 < Y := hc₀.trans_le hY
      have hγlo : u ^ (61 - 2 * B₀) ≤ γ := by
        have h3 : (l : ℝ) ^ 2 ≤ u ^ (2 * B₀ + 2) := by
          refine (pow_le_pow_left₀ (Nat.cast_nonneg l) hlB 2).trans (le_of_eq ?_)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
          congr 1
          push_cast
          ring
        have h4 : u ^ (61 - 2 * B₀) * u ^ (2 * B₀ + 2) = u ^ (63 : ℕ) := by
          rw [← Real.rpow_add hu0, ← Real.rpow_natCast]
          congr 1
          push_cast
          ring
        refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hu0 (2 * B₀ + 2))
        rw [h4]
        exact h63.trans (mul_le_mul_of_nonneg_left h3 hγ.le)
      have hvlo : u ^ (-(2 * B₀)) ≤ driftVlo u γ Y := by
        have hexp : Real.exp (-(60 * Real.log u)) = u ^ (-60 : ℝ) := by
          rw [Real.rpow_def_of_pos hu0]
          congr 1
          ring
        have h5 : u ^ (61 - 2 * B₀) * u ^ (-60 : ℝ) = u ^ (-(2 * B₀)) * u := by
          rw [← Real.rpow_add hu0]
          nth_rewrite 3 [← Real.rpow_one u]
          rw [← Real.rpow_add hu0]
          congr 1
          ring
        have h6 : 2 ≤ c₀ ^ 2 * u := by
          rw [div_le_iff₀ (by positivity)] at hc
          linarith
        have h7 : c₀ ^ 2 * (u ^ (61 - 2 * B₀) * u ^ (-60 : ℝ)) ≤
            Y ^ 2 * (γ * u ^ (-60 : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hc₀.le hY 2)
            (mul_le_mul_of_nonneg_right hγlo (Real.rpow_nonneg hu0.le _))
            (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)) (sq_nonneg _)
        unfold driftVlo remVar
        rw [hexp]
        rw [h5] at h7
        have h8 : 2 * u ^ (-(2 * B₀)) ≤ c₀ ^ 2 * (u ^ (-(2 * B₀)) * u) := by
          calc 2 * u ^ (-(2 * B₀)) ≤ (c₀ ^ 2 * u) * u ^ (-(2 * B₀)) :=
                mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hu0.le _)
            _ = c₀ ^ 2 * (u ^ (-(2 * B₀)) * u) := by ring
        linarith
      by_contra hlt
      have h9 : (e : ℝ) < -(3 * B₀ * Real.log u) := by
        have h10 : e < -⌈3 * B₀ * Real.log u⌉ := not_le.1 hlt
        have h11 : (e : ℝ) < ((-⌈3 * B₀ * Real.log u⌉ : ℤ) : ℝ) := by exact_mod_cast h10
        rw [Int.cast_neg] at h11
        linarith [Int.le_ceil (3 * B₀ * Real.log u)]
      have h12 : (2 : ℝ) ^ e < u ^ (-(2 * B₀)) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hu0]
        refine Real.exp_lt_exp.2 ?_
        have h13 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h14 : (e : ℝ) ≤ 0 := by
          have : 0 ≤ 3 * B₀ * Real.log u := by positivity
          linarith
        have h15 : Real.log 2 * (e : ℝ) ≤ 2 / 3 * (e : ℝ) := mul_le_mul_of_nonpos_right h13 h14
        nlinarith
      linarith
    · by_contra hlt
      have h3 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ e :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h3
      linarith

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stop is measurable for the past at the node, and it reads the
corrections at earlier joins only (§18.4 [sec:compressions]). -/
theorem driftNode_measurable (E u γ 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (hk : StrictMono k) (h1 : 𝔟 ^ (-ϑ) < 1) (v : ℝ) :
    (∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ), CorrAdapted k ℰ →
      ∀ i, MeasurableSet[gridPast i] {ω | driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i}) ∧
    ∀ (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) →
      (∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) →
      (driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i ↔
        driftNode_stop E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ' k v ω i) := by
  refine ⟨fun ℰ hℰ i => ?_, fun ℰ ℰ' ω j i hi hi' h => ?_⟩
  · exact driftNode_stop_meas E u γ 𝔟 ρ CP CI Cb ϑ m g ℰ k hk.monotone hℰ h1 v i
  · obtain ⟨hR, hD⟩ := driftNode_node_causal E u γ 𝔟 ρ m g ℰ ℰ' k hk ω j i hi hi' h
    unfold driftNode_stop
    rw [hR, hD]

/-- The facts at a node of a stage under the stop (§18.4 [sec:compressions]). The state is the base
data at the variance `1/u` and the shifted time `s + log(1/(uγ))`, so the generator, the errors and
the brackets of the kernel are those of `TrDriftProb_Node` there; `C_E` depends on `c₀, C₀` and on
the constants of the inputs only. -/
theorem driftNode_facts (c₀ C₀ CP CI Cb ϑ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hCP : 0 < CP)
    (hCI : 0 < CI) (hCb : 0 < Cb) (hϑ : 0 < ϑ) : ∃ CE : ℝ, 0 < CE ∧
    ∀ Ab B₀ : ℝ, 1 ≤ Ab → 32 ≤ B₀ → ∃ C₁ A₁ u₀ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ), 2 ≤ E → E ≤ 4 →
    BasePt Ab B₀ u γ 𝔟 l E m → RootPt c₀ C₀ u m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (aρ : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ →
    ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log u → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      driftNode_stop E u γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP CI Cb ϑ m g ℰ k v ω i →
      ∃ ν₀ : Site l → ℂ,
        stageRootE E u γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν₀ ∧
        TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E u m.im (((l : ℝ) ^ 2) ^ (-aρ))
          ((l : ℝ) ^ 2) (1 / (1000 * max 1 CI)) (C₁ * ((l : ℝ) ^ 2) ^ A₁) CE v
          (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) ν₀
          (stageDataE E u γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) := by
  have h2C₀ : 0 < 2 * C₀ := by linarith
  obtain ⟨CE, hCE, hgen⟩ := tr_gen CP CI Cb ϑ (2 * C₀) hCP hCI hCb hϑ h2C₀
  refine ⟨CE, hCE, fun Ab B₀ hAb hB₀ => ?_⟩
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  have hC1 : 1 ≤ max 1 CI := le_max_left _ _
  obtain ⟨C₁, A₁, hC₁, hA₁, hstep⟩ := driftNode_step (max 1 CI) hC1
  obtain ⟨𝔪₁, hgen⟩ := hgen Ab (max 1 CI) (Ab * (2 * B₀ + 64)) hAb hC1 ha
  have hev := (driftNode_pt c₀ (2 * C₀) Ab B₀ CI hc₀ h2C₀ hAb hB₀ hCI).and
    ((driftNode_small hAb hϑ).and ((Filter.eventually_ge_atTop 𝔪₁).and
      ((Filter.eventually_ge_atTop (1 / c₀)).and (Filter.eventually_ge_atTop (Real.exp 2)))))
  obtain ⟨u₀, hev⟩ := Filter.eventually_atTop.1 hev
  refine ⟨C₁, A₁, u₀, hC₁, hA₁, ?_⟩
  intro u γ 𝔟 hu l _ E m _ _ hbase hroot0 n Ωs g aρ ℰ k hk hs haρ ω j i hji hij hs0 hs1 v hv0
    hv1 hstop
  obtain ⟨hnode, hsmall, h𝔪₁, hc₀u, hexp2⟩ := hev u hu
  obtain ⟨hγ, hγu, h𝔟0, h𝔟2, h𝔪𝔟, -, h63, hlB, -⟩ := hbase
  obtain ⟨hYlo, hYhi0, -⟩ := hroot0
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have hu0 : 0 < u := (Real.exp_pos 2).trans_le hexp2
  have hu1 : 1 ≤ u := (Real.one_le_exp (by norm_num)).trans hexp2
  have hlog : 2 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact hexp2
  have hYhi : m.im ≤ 2 * C₀ * Real.log u := by
    refine hYhi0.trans ?_
    have : C₀ * 2 ≤ C₀ * Real.log u := mul_le_mul_of_nonneg_left hlog hC₀.le
    linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  obtain ⟨h𝔟4, h𝔟1⟩ := hsmall 𝔟 h𝔟0 h𝔪𝔟
  obtain ⟨hsome, hin, hw⟩ := hstop
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 hsome
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (u * γ))) with hp
  have hD : stageDataE E u γ 𝔟 ρ m g ℰ k ω i =
      Anderson2D.Stage.baseData H0 E (1 / u) m.im p ν₀ := by
    have h1 : stageDataE E u γ 𝔟 ρ m g ℰ k ω i =
        baseData H0 E u γ m.im (gridX g γ i ω, gridTime g i) ν₀ := by
      simp only [stageDataE, hk0, ↓reduceIte, driftNode_lastJoin hk hji hij, hν₀,
        Option.getD_some, hH0]
    rw [h1, baseData_shift hu0 hγ]
  have hRS : RootState (stageDataE E u γ 𝔟 ρ m g ℰ k ω i) := by
    have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
    have hR : stageRoot E u γ 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E u γ 𝔟 ρ m g ℰ k ω i := by
      rw [stageRoot_eq_E, hcorr]
    have hDD : stageData E u γ 𝔟 ρ m g (oneCell ℰ) k ω i = stageDataE E u γ 𝔟 ρ m g ℰ k ω i := by
      rw [stageData_eq_E, hcorr]
    rw [← hDD]
    exact (stage_rootState E u γ 𝔟 ρ m g (oneCell ℰ) k hk hγ hu0 hY h𝔟1 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) (by rw [hR]; exact hsome)
  rw [hD] at hRS hin hw
  have hpos := passDiagData_posRoot hY _ _ hRS
  have ⟨_, _, _, _, _, hy, _, _, _, _, hdet, hinv, _⟩ := hin
  have hpt : TrDriftProb_Pt H0 E (1 / u) m.im 𝔟 ρ ((l : ℝ) ^ 2) (max 1 CI)
      (Ab * (2 * B₀ + 64)) p ν₀ :=
    hnode γ 𝔟 hγ hγu h𝔟0 h𝔪𝔟 l h63 hlB m.im hYlo hYhi H0 E aρ (gridTime g i) (gridX g γ i ω) ν₀
      (passDiagTests_base_realSym m.im ℰ hs ω (j + 1)) haρ hs0 hs1 hpos
      (fun x => (hy x).trans h𝔟4) hdet hinv
  have hvV : v / m.im ^ 2 ≤ (l : ℝ) ^ 2 := by
    have h2 : 1 / m.im ≤ u := (one_div_le_one_div_of_le hc₀ hYlo).trans hc₀u
    have h3 : u ^ 2 ≤ (l : ℝ) ^ 2 := by
      have h4 : u ^ 63 ≤ (l : ℝ) ^ 2 := by
        have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le hu1) hγu
        exact h63.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1)
      exact (pow_le_pow_right₀ hu1 (by norm_num)).trans h4
    refine le_trans ?_ h3
    have h5 : (1 / m.im) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    refine le_trans ?_ h5
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right hv1 (by positivity)
  obtain ⟨hst, hνp, hsome', -, hcap, hexp⟩ := hstep l H0 E (1 / u) m.im 𝔟 ρ ((l : ℝ) ^ 2)
    (Ab * (2 * B₀ + 64)) v p ν₀ hpt hv0 hvV
  have hbb : Anderson2D.Stage.baseBranch H0 E (1 / u) m.im
      (fun q => (baseStep H0 E (1 / u) ρ q ν₀).getD 0) p =
      Anderson2D.Stage.baseData H0 E (1 / u) m.im p ν₀ :=
    congrArg (Anderson2D.Stage.baseData H0 E (1 / u) m.im p) hνp
  have hg := hgen u 𝔟 h𝔪₁ h𝔟0 h𝔟2 h𝔪𝔟 l H0 E m.im _ _ p hst
  simp only [hbb] at hg
  have hdm : u / (Anderson2D.Stage.baseData H0 E (1 / u) m.im p ν₀).m ≤ 2 * C₀ * Real.log u := by
    have h1 : (Anderson2D.Stage.baseData H0 E (1 / u) m.im p ν₀).m = 1 / (1 / u * m.im) := by
      simp only [Anderson2D.Stage.baseData]
    have h2 : u / (1 / (1 / u * m.im)) = m.im := by field_simp
    rw [h1, h2]
    exact hYhi
  obtain ⟨g1, g2, g3, g4⟩ := hg hdm hin v hv0 hw
  have hrad : 0 < 1 / (1000 * max 1 CI) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ := by
    have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    have h1 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have := hpt.ρ_pos
    have h2 : 0 < ((l : ℝ) ^ 2) ^ (-18 : ℝ) := Real.rpow_pos_of_pos h1 _
    positivity
  rw [hD]
  refine ⟨ν₀, hν₀, ?_⟩
  exact
    { data := rfl
      self := hνp
      step := fun q hq => hsome' q hq
      rad := hrad
      cap := hcap
      expand := fun p' hp' hs => hexp p' hp' hs
      errS := g1
      err := g2
      br := g3
      br' := g4 }

end AndersonEdge
