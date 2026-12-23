module

public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TrGen
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.PathWarm.TsEvent
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Stage.PassDiagProb

/-!
# The primitive tests of the set kernel

Per stage a causal test on which the integrated drift (21.8) [tr:drift] holds, §21.2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage
open Anderson2D.Warm (wideG wideC wideLam InvBound PolySize)

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The observable -/

/-- The set kernel `𝒦_ω = Γ_c(C_ω)` of §21.1 at the extra width `v`, `ω = 1 + v/β`, as an
observable of the state. -/
def trDriftProb_obs (v : ℝ) (d : RespData l) : Matrix (Site l) (Site l) ℂ :=
  gammaC d (passiveC d.C (passiveWidth d.β v))

/-- At a positive root the kernel is `β|G_v|²` entrywise, `G_v` the widened resolvent in the
units before rescaling. -/
private theorem td_obs_eq {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ Y v : ℝ}
    (hγ : 0 < γ) (hY : 0 < Y) (hv : 0 ≤ v) (q : (Site l → ℝ) × ℝ) (w : Site l → ℂ)
    (hr : IsPositiveRoot (respHam' H0 q.1) E (remVar γ q.2) w) (a b : Site l) :
    trDriftProb_obs v (baseData H0 E γ Y q w) a b = ((remVar γ q.2 : ℝ) : ℂ) *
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
  have e1 : passiveC (baseData H0 E γ Y q w).C (passiveWidth (baseData H0 E γ Y q w).β v) =
      wideC d' (v / Y ^ 2) := by
    rw [hC, ← hpass, ← hlam v]
    rfl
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
  rw [e1, hmass, of_apply]
  change ((‖wideC d' (v / Y ^ 2) a b‖ ^ 2 / (d'.m * Real.sqrt (d'.mass a * d'.mass b)) : ℝ) : ℂ) = _
  have h0 : d'.β * (d'.y a * d'.y b) ≠ 0 := (mul_pos hβ (mul_pos (hy a) (hy b))).ne'
  rw [hsq, hn, show d'.β ^ 2 * (d'.y a * d'.y b) * ‖wideG d' (v / Y ^ 2) a b‖ ^ 2 =
    d'.β * ‖wideG d' (v / Y ^ 2) a b‖ ^ 2 * (d'.β * (d'.y a * d'.y b)) by ring,
    mul_div_cancel_right₀ _ h0, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- The observable is Borel in the state. -/
private theorem td_obs_borel (v : ℝ) :
    stepTestProb_ObsBorel (l := l) fun _ d => trDriftProb_obs v d := by
  refine stepTestProb_obsBorel_local (X := trDriftProb_obs v) fun mm β => ?_
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨mm, β, q.1, q.2⟩
  have hd : TsEvent_DatOK d mm β := ⟨fun _ => rfl, fun _ => rfl, measurable_fst, measurable_snd⟩
  have hC : Measurable fun q => (d q).C := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => tsEvent_C hd a b
  have hW := tsEvent_passiveC_meas hC (passiveWidth β v)
  refine stp_meas_matrix.2 fun a b => ?_
  have h1 := stp_meas_matrix.1 hW a b
  have h2 := tsEvent_mass hd a
  have h3 := tsEvent_mass hd b
  change Measurable fun q => ((‖passiveC (d q).C (passiveWidth β v) a b‖ ^ 2 /
    (mm * Real.sqrt ((d q).mass a * (d q).mass b)) : ℝ) : ℂ)
  exact Complex.measurable_ofReal.comp ((h1.norm.pow_const 2).div
    (((h2.mul h3).sqrt).const_mul mm))

section Caps

variable {E' F' G' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Functions equal on the open set have the same caps. -/
private theorem td_cap_congr {U : Set E'} (hU : IsOpen U) {f g : E' → F'} {T : ℝ}
    (hf : branchStep_cap U f T) (hfg : ∀ q ∈ U, f q = g q) : branchStep_cap U g T := by
  refine ⟨hf.1, hf.2.1.congr fun q hq => (hfg q hq).symm, fun q hq j hj => ?_⟩
  have heq : f =ᶠ[nhds q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  rw [← (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 q hq j hj

/-- A linear contraction keeps the cap. -/
private theorem td_cap_clm {U : Set E'} (hU : IsOpen U) {f : E' → F'} {T : ℝ}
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

section ObsCap

variable {H0 : Matrix (Site l) (Site l) ℂ} {E γ V T : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The caps of the entries of the observable along a base branch, `10¹⁸T³³` for
`0 ≤ v/Y² ≤ V`. -/
private theorem td_obs_cap (h : BaseExpand_Prim H0 E γ ν U V T) (hH : RealSym H0) (hγ : 0 < γ)
    {Y v : ℝ} (hY : 0 < Y) (hN : (Fintype.card (Site l) : ℝ) ≤ V) (hv : 0 ≤ v)
    (hvV : v / Y ^ 2 ≤ V) {p : (Site l → ℝ) × ℝ} (hball : ∀ q ∈ U, ‖q.1 - p.1‖ ≤ 1)
    (a b : Site l) :
    branchStep_cap U (fun q => trDriftProb_obs v (baseData H0 E γ Y q (ν q)) a b)
      (10 ^ 18 * T ^ 33) := by
  have hUo := h.isOpen
  have hT1 := h.one_le_T
  have hg := passDiagCaps_cap_wide h hH hN (N := 1 / γ) (div_nonneg hv (sq_nonneg Y)) hvV hball a b
  have hgc := td_cap_clm hUo hg Complex.conjCLE.toContinuousLinearMap
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]
      exact le_of_eq (Complex.norm_conj z))
  have hb := td_cap_clm hUo h.cap_beta Complex.ofRealCLM
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  have h1 := be_cap_mul hUo hb (be_cap_mul hUo hg hgc)
  refine be_cap_mono (td_cap_congr hUo h1 fun q hq => ?_) ?_
  · rw [td_obs_eq hH hγ hY hv q (ν q) (h.root q hq) a b]
    rfl
  · have : 0 ≤ T ^ 33 := by positivity
    calc 8 * T * (8 * (9 * 10 ^ 7 * T ^ 16) * (9 * 10 ^ 7 * T ^ 16)) =
        (64 * 81 * 10 ^ 14) * T ^ 33 := by ring
      _ ≤ 10 ^ 18 * T ^ 33 := mul_le_mul_of_nonneg_right (by norm_num) this

end ObsCap

/-! ### The data of a node -/

/-- The facts at a node of the base flow that the one-step expansion reads: a real symmetric
base, a positive root with the inverse bound `C₀` and the field cap `V`, the size of the step
ball and the polynomial size of the state. -/
structure TrDriftProb_Pt (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y 𝔟 ρ V C₀ a : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) : Prop where
  /-- The base is real symmetric. -/
  realSym : RealSym H0
  /-- The coupling is positive. -/
  γ_pos : 0 < γ
  /-- The height is positive. -/
  Y_pos : 0 < Y
  /-- The size parameter exceeds one. -/
  one_lt : 1 < 𝔟
  /-- The number of sites is at most `V`. -/
  side_le : (l : ℝ) ^ 2 ≤ V
  /-- The remaining variance is at least `V⁻¹`. -/
  beta_le : (remVar γ p.2)⁻¹ ≤ V
  /-- The field is a positive root. -/
  root : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀
  /-- The inverse bound of the data before rescaling. -/
  inv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) C₀
  /-- The field cap of the data before rescaling. -/
  cap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V
  /-- The radius of the continuation is positive. -/
  ρ_pos : 0 < ρ
  /-- The radius of the continuation is small. -/
  ρ_le : ρ ≤ 1 / (1000 * C₀) * V ^ (-18 : ℝ)
  /-- The inverse bound of the state. -/
  invY : InvBound (baseData H0 E γ Y p ν₀) C₀
  /-- The polynomial size of the state. -/
  size : PolySize (baseData H0 E γ Y p ν₀) 𝔟 a

/-- The polynomial size of the base data of a node with `y ∈ [3/4, 5/4]`. -/
private theorem td_size {𝔪 𝔟 Y Ab B₀ s : ℝ} (d : RespData l) (h𝔪 : 2 ≤ 𝔪) (hY : 0 < Y)
    (h𝔟 : 0 < 𝔟) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hB₀ : 0 ≤ B₀)
    (hlB : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (hY1 : Y ≤ 𝔪) (hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪)
    (hY3 : 2 * Y ^ 3 ≤ 𝔪) (hY4 : 1 / Y ≤ 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪)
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
  have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
    refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
    rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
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
      refine inv_le_of_inv_le₀ hmpos (le_trans ?_ hpow64)
      have e : (d.mass x)⁻¹ = (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2) := by
        rw [hmass x, Real.exp_neg]
        have := (Real.exp_pos s).ne'
        have := hy0.ne'
        have : d.y x ≠ 0 := fun h => by simp [h] at hy0
        field_simp
      have h2 : 1 / d.y x ^ 2 ≤ 2 := by
        rw [div_le_iff₀ hy0]
        linarith
      rw [e]
      calc (1 / Y) ^ 3 * Real.exp s * 𝔪 ^ 2 * (1 / d.y x ^ 2)
          ≤ (1 / Y) ^ 3 * 𝔪 ^ 60 * 𝔪 ^ 2 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
              (by positivity)) (by positivity)) h2 (by positivity) (by positivity)
        _ = 2 * (1 / Y) ^ 3 * 𝔪 ^ 62 := by ring
        _ ≤ 𝔪 * 𝔪 ^ 62 := mul_le_mul_of_nonneg_right hY2 (by positivity)
        _ = 𝔪 ^ 63 := by ring
        _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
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

/-- A real symmetric base at a positive root: `|ν_x| ≤ (βIm ν_x)⁻¹`. -/
private theorem td_field_le {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E γ : ℝ}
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

/-- The node facts from the frame and the bounds `|y − 1| ≤ 1/4` and `‖(1 − Q)⁻¹‖ ≤ C_I`: for
large `𝔪`, with `V = l²`, `ρ = V^{−a_ρ}` and `C₀ = max(1, C_I)`. -/
private theorem td_node (c₀ K₀ Ab B₀ CI : ℝ) (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hCI : 0 < CI) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (Y : ℝ), c₀ ≤ Y → Y ≤ K₀ * Real.log 𝔪 →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E aρ s : ℝ) (Z : Site l → ℝ) (ν₀ : Site l → ℂ),
      RealSym H0 → 19 ≤ aρ → 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      IsPositiveRoot (respHam' H0 Z) E (remVar (1 / 𝔪) s) ν₀ →
      (∀ x, |(baseData H0 E (1 / 𝔪) Y (Z, s) ν₀).y x - 1| ≤ 1 / 4) →
      IsUnit (1 - analyticQ (baseData H0 E (1 / 𝔪) Y (Z, s) ν₀).G
        (baseData H0 E (1 / 𝔪) Y (Z, s) ν₀).β).det →
      OpNormLe (1 - analyticQ (baseData H0 E (1 / 𝔪) Y (Z, s) ν₀).G
        (baseData H0 E (1 / 𝔪) Y (Z, s) ν₀).β)⁻¹ CI →
      TrDriftProb_Pt H0 E (1 / 𝔪) Y 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) (max 1 CI)
        (Ab * (2 * B₀ + 64)) (Z, s) ν₀ := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 0) (K1 := K₀) (K2 := 2) (e := 1 / 4) le_rfl
    hK₀.le (by norm_num) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop M, Filter.eventually_ge_atTop (2 : ℝ),
    Filter.eventually_ge_atTop (2 * (1 / c₀) ^ 3), Filter.eventually_ge_atTop (2 / c₀),
    Filter.eventually_ge_atTop (1000 * max 1 CI)] with 𝔪 hMm h2 hc3 hc1 hC1000
  intro 𝔟 h𝔟0 h𝔪𝔟 l _ hl32 hlB Y hYlo hYhi H0 E aρ s Z ν₀ hH haρ hs0 hs hr hy hdet hinv
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < Y := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY14 : Y ≤ 𝔪 ^ (1 / 4 : ℝ) / 2 := by
    have := hM 𝔪 hMm
    linarith
  have hr14 : 0 ≤ 𝔪 ^ (1 / 4 : ℝ) := Real.rpow_nonneg h𝔪0.le _
  have hY3 : 2 * Y ^ 3 ≤ 𝔪 := by
    have h1 : Y ^ 3 ≤ (𝔪 ^ (1 / 4 : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hY.le hY14 3
    have h3 : (𝔪 ^ (1 / 4 : ℝ)) ^ 3 ≤ 𝔪 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      refine (Real.rpow_le_rpow_of_exponent_le h𝔪1 (y := _) (z := 1) (by norm_num)).trans ?_
      rw [Real.rpow_one]
    rw [div_pow] at h1
    linarith
  have hY1 : Y ≤ 𝔪 := by
    have h1 : 𝔪 ^ (1 / 4 : ℝ) ≤ 𝔪 := by
      refine (Real.rpow_le_rpow_of_exponent_le h𝔪1 (y := _) (z := 1) (by norm_num)).trans ?_
      rw [Real.rpow_one]
    linarith
  have hinvY : 1 / Y ≤ 1 / c₀ := one_div_le_one_div_of_le hc₀ hYlo
  have hY2 : 2 * (1 / Y) ^ 3 ≤ 𝔪 := by
    have := pow_le_pow_left₀ (by positivity) hinvY 3
    linarith
  have h2Y : 2 / Y ≤ 𝔪 := (div_le_div_of_nonneg_left (by norm_num) hc₀ hYlo).trans hc1
  have hY4 : 1 / Y ≤ 𝔪 := by
    refine le_trans ?_ h2Y
    exact div_le_div_of_nonneg_right (by norm_num) hY.le
  set d := baseData H0 E (1 / 𝔪) Y (Z, s) ν₀ with hd
  have hyb : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4 := fun x => by
    have := abs_le.1 (hy x)
    constructor <;> linarith [this.1, this.2]
  have him : ∀ x, (ν₀ x).im = Y * d.y x := fun x => by
    change (ν₀ x).im = Y * (ν₀ x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    field_simp
  have hdm : d.m = 𝔪 / Y := by
    change 1 / (1 / 𝔪 * Y) = 𝔪 / Y
    field_simp
  have hdh : d.h = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 := by
    have hdβ : d.β = Y ^ 2 * (1 / 𝔪 * Real.exp (-s)) := rfl
    rw [RespData.h, hdm, hdβ]
    field_simp
  have hmass : ∀ x, d.mass x = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 * d.y x ^ 2 := fun x => by
    rw [RespData.mass, hdh]
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans (h𝔪64.trans hl2)
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
  have h𝔟1 : 1 < 𝔟 := by
    by_contra h0
    have := Real.rpow_le_one h𝔟0.le (not_lt.1 h0) (show (0 : ℝ) ≤ Ab by linarith)
    linarith
  have hC1 : 1 ≤ max 1 CI := le_max_left _ _
  have hinv' : OpNormLe (1 - analyticQ d.G d.β)⁻¹ (max 1 CI) :=
    stb_op_mono hCI.le (le_max_right _ _) hinv
  have hb0 : 0 < remVar (1 / 𝔪) s := mul_pos hγ (Real.exp_pos _)
  have hbi : (remVar (1 / 𝔪) s)⁻¹ ≤ 𝔪 ^ 61 := by
    have e : (remVar (1 / 𝔪) s)⁻¹ = 𝔪 * Real.exp s := by
      rw [remVar, Real.exp_neg]
      field_simp
    have hexp : Real.exp s ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 hs).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h𝔪0]
    rw [e]
    calc 𝔪 * Real.exp s ≤ 𝔪 * 𝔪 ^ 60 := mul_le_mul_of_nonneg_left hexp h𝔪0.le
      _ = 𝔪 ^ 61 := by ring
  refine
    { realSym := hH
      γ_pos := hγ
      Y_pos := hY
      one_lt := h𝔟1
      side_le := le_rfl
      beta_le := hbi.trans ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl2)
      root := hr
      inv := ?_
      cap := ?_
      ρ_pos := Real.rpow_pos_of_pos hV0 _
      ρ_le := ?_
      invY := ?_
      size := td_size d h2 hY h𝔟0 h𝔪𝔟 hB₀ hlB hY1 hY2 hY3 hY4 hs0 hs hdm hmass hyb }
  · have hh : 0 < (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) (Z, s)).h := by
      change 0 < remVar (1 / 𝔪) s / (1 / (1 / 𝔪))
      positivity
    rw [invBound_iff_opNormLe _ _ hh fun x => hr.2.2 x]
    have e1 := (passDiagCaps_base_eq H0 E (1 / 𝔪) hY (Z, s) ν₀).2.2.1
    have e2 : analyticQ (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) (Z, s)).G
        (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) (Z, s)).β =
        analyticQ d.G d.β := e1.symm
    rw [e2]
    exact ⟨hdet, hinv'⟩
  · intro x
    change ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ (l : ℝ) ^ 2
    have h1 : 1 / (ν₀ x).im ≤ 2 / Y := by
      rw [him, div_le_div_iff₀ (mul_pos hY (by linarith [(hyb x).1])) hY]
      have := mul_le_mul_of_nonneg_left (hyb x).1 (show (0 : ℝ) ≤ 2 * Y by positivity)
      nlinarith
    have h3 := h1.trans h2Y
    have h4 := (td_field_le hH hγ (Z, s) ν₀ hr x).trans
      (mul_le_mul hbi h3 (one_div_nonneg.2 (hr.2.2 x).le) (by positivity))
    refine le_trans (add_le_add h4 h3) (le_trans ?_ hl2)
    calc 𝔪 ^ 61 * 𝔪 + 𝔪 ≤ 𝔪 ^ 62 + 𝔪 ^ 62 :=
          add_le_add (le_of_eq (by ring)) (le_self_pow₀ h𝔪1 (by norm_num))
      _ = 2 * 𝔪 ^ 62 := by ring
      _ ≤ 𝔪 * 𝔪 ^ 62 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 𝔪 ^ 63 := by ring
      _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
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
    exact ⟨hdet, hinv'⟩

/-! ### The one-step expansion -/

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
private theorem td_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-x)
  have h4 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, sq_nonneg (x ^ 2)]

omit [NeZero l] in
/-- The step variance `β_s − β_{s'}` against `β_sΔs`, `β_s = γe^{−s}`. -/
private theorem td_var (γ : ℝ) {s s' : ℝ} (hs : s ≤ s') (hγ : 0 ≤ γ) :
    |(remVar γ s - remVar γ s') - remVar γ s * (s' - s)| ≤ remVar γ s * (s' - s) ^ 2 / 2 := by
  have hΔ0 : 0 ≤ s' - s := sub_nonneg.mpr hs
  have hβ : 0 ≤ remVar γ s := mul_nonneg hγ (Real.exp_pos _).le
  have hv : remVar γ s - remVar γ s' = remVar γ s * (1 - Real.exp (-(s' - s))) := by
    simp only [remVar]
    rw [show -s' = -s + -(s' - s) by ring, Real.exp_add]
    ring
  have h1 : -(s' - s) + 1 ≤ Real.exp (-(s' - s)) := Real.add_one_le_exp _
  have h2 := td_exp_neg_le hΔ0
  rw [hv, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hβ]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hβ, mul_nonneg hβ (sq_nonneg (s' - s))]

/-- A bilinear form at `c` in coordinates: `D[c, c] = ∑_{y,y′} c_y c_{y′} D[e_y, e_{y′}]`. -/
private theorem td_bilin (D : (Site l → ℝ) →L[ℝ] (Site l → ℝ) →L[ℝ] ℂ) (c : Site l → ℝ) :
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
private theorem td_expand {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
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
  have hv := td_var γ hs hγ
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
    rw [iteratedFDeriv_two_apply, td_bilin]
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


/-- The branch of a node and the observable along it: the state of the generator identity, the
continuation on the step ball, the caps of the kernel and its second-order expansion. -/
private theorem td_step (C₀ : ℝ) (hC₀ : 1 ≤ C₀) : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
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
    td_obs_cap hPr hP.realSym hγ hP.Y_pos hN hv hvV hb1 x z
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
  · change InvBound (baseData H0 E γ Y p (ν p)) C₀
    rw [show ν p = ν₀ from hνp]
    exact hP.invY
  · change PolySize (baseData H0 E γ Y p (ν p)) 𝔟 a
    rw [show ν p = ν₀ from hνp]
    exact hP.size
  · intro p' hp' hs x z
    have hs1 : p'.2 - p.2 ≤ 1 := by
      have := hds p' hp'
      linarith [le_abs_self (p'.2 - p.2)]
    exact td_expand (F := F) hγ.le hUo hUc hpU hp' hs hs1 x z (hcF x z).2.1
      (fun r hr => ⟨(hcF x z).2.2 r hr 2 (by norm_num), (hcF x z).2.2 r hr 3 (by norm_num)⟩) hK

/-! ### Operator norms and the damped recursion -/

section Norms

/-- The counting operator norm is nonnegative. -/
private theorem td_op_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

open scoped Matrix.Norms.L2Operator in
/-- The triangle inequality for `opNorm`. -/
private theorem td_op_add (A B : Matrix (Site l) (Site l) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  simp only [lateSmoothSteps_opNorm_eq]
  exact norm_add_le _ _

open scoped Matrix.Norms.L2Operator in
/-- `opNorm` of a finite sum. -/
private theorem td_op_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Site l) (Site l) ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  simp only [lateSmoothSteps_opNorm_eq]
  exact norm_sum_le _ _

open scoped Matrix.Norms.L2Operator in
/-- `opNorm` of a real multiple. -/
private theorem td_op_smul (c : ℝ) (M : Matrix (Site l) (Site l) ℂ) :
    opNorm ((c : ℂ) • M) = |c| * opNorm M := by
  simp only [lateSmoothSteps_opNorm_eq]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
/-- Restriction to sets of rows and columns does not increase the norm. -/
private theorem td_op_restr (F S : Finset (Site l)) (M : Matrix (Site l) (Site l) ℂ) :
    opNorm (restr F * M * restr S) ≤ opNorm M := by
  have h1 : ∀ S : Finset (Site l), ‖restr S‖ ≤ 1 := fun S => by
    refine (lateSmoothSteps_opNormLe_iff zero_le_one).1 fun x => ?_
    rw [one_pow, one_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [restr, mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
      positivity
  simp only [lateSmoothSteps_opNorm_eq]
  calc ‖restr F * M * restr S‖ ≤ ‖restr F‖ * ‖M‖ * ‖restr S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖M‖ * 1 := by
        gcongr
        · exact h1 F
        · exact h1 S
    _ = ‖M‖ := by ring

/-- The norm from a bound of the entries. -/
private theorem td_op_entry {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a b, ‖M a b‖ ≤ t) : opNorm M ≤ Fintype.card (Site l) * t := by
  have h0 : 0 ≤ (Fintype.card (Site l) : ℝ) * t := by positivity
  rw [lateSmoothSteps_opNorm_eq]
  refine (lateSmoothSteps_opNormLe_iff h0).1 fun x => ?_
  have hrow : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * (Fintype.card (Site l) * ∑ b, ‖x b‖ ^ 2) := by
    intro a
    have h1 : ‖(M *ᵥ x) a‖ ≤ t * ∑ b, ‖x b‖ := by
      rw [mulVec, dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l))) (f := fun b => ‖x b‖)
    rwa [Finset.card_univ] at this
  refine (Finset.sum_le_sum fun a _ => hrow a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Restriction to all sites is the identity. -/
private theorem td_restr_univ : (restr Finset.univ : Matrix (Site l) (Site l) ℂ) = 1 := by
  simp [restr]

end Norms

/-- Summation by parts: with nonnegative increasing weights at most one, the weighted sum is at
most the largest tail sum. -/
private theorem td_parts {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℂ E'] (w : ℕ → ℝ)
    (N : ℕ → E') {a i : ℕ} {τ : ℝ} (hai : a ≤ i) (hw : ∀ r, w r ≤ w (r + 1)) (h0 : ∀ r, 0 ≤ w r)
    (h1 : w i ≤ 1) (hN : ∀ k, a ≤ k → k ≤ i → ‖∑ r ∈ Finset.Ico k i, N r‖ ≤ τ) :
    ‖∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r‖ ≤ τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (hN a le_rfl hai)
  have key : ∀ m k, a ≤ k → k + m = i →
      ‖(∑ r ∈ Finset.Ico k i, ((w r : ℝ) : ℂ) • N r) -
        ((w k : ℝ) : ℂ) • ∑ r ∈ Finset.Ico k i, N r‖ ≤ (w i - w k) * τ := by
    intro m
    induction m with
    | zero =>
      intro k _ hk
      obtain rfl : k = i := by omega
      simp
    | succ m ih =>
      intro k hak hk
      have hki : k < i := by omega
      have h2 := ih (k + 1) (by omega) (by omega)
      have h3 := hN (k + 1) (by omega) (by omega)
      rw [Finset.sum_eq_sum_Ico_succ_bot hki, Finset.sum_eq_sum_Ico_succ_bot hki N]
      set S := ∑ r ∈ Finset.Ico (k + 1) i, ((w r : ℝ) : ℂ) • N r
      set P := ∑ r ∈ Finset.Ico (k + 1) i, N r
      have e : ((w k : ℝ) : ℂ) • N k + S - ((w k : ℝ) : ℂ) • (N k + P) =
          (S - ((w (k + 1) : ℝ) : ℂ) • P) + ((w (k + 1) - w k : ℝ) : ℂ) • P := by
        push_cast
        module
      rw [e]
      have h4 : ‖((w (k + 1) - w k : ℝ) : ℂ) • P‖ ≤ (w (k + 1) - w k) * τ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (hw k))]
        exact mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 (hw k))
      calc _ ≤ (w i - w (k + 1)) * τ + (w (k + 1) - w k) * τ :=
            (norm_add_le _ _).trans (add_le_add h2 h4)
        _ = (w i - w k) * τ := by ring
  have h2 := key (i - a) a le_rfl (by omega)
  have h3 : ‖((w a : ℝ) : ℂ) • ∑ r ∈ Finset.Ico a i, N r‖ ≤ w a * τ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h0 a)]
    exact mul_le_mul_of_nonneg_left (hN a le_rfl hai) (h0 a)
  have h4 := norm_add_le ((∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) -
    ((w a : ℝ) : ℂ) • ∑ r ∈ Finset.Ico a i, N r) (((w a : ℝ) : ℂ) • ∑ r ∈ Finset.Ico a i, N r)
  rw [sub_add_cancel] at h4
  calc _ ≤ (w i - w a) * τ + w a * τ := h4.trans (add_le_add h2 h3)
    _ = w i * τ := by ring
    _ ≤ τ := mul_le_of_le_one_left hτ h1

/-- The damped weights are increasing, nonnegative and at most one. -/
private theorem td_weight {t : ℕ → ℝ} (ht : ∀ r, t r ≤ t (r + 1)) (i : ℕ) :
    (∀ r, Real.exp (-(t i - t (min (r + 1) i))) ≤ Real.exp (-(t i - t (min (r + 1 + 1) i)))) ∧
      Real.exp (-(t i - t (min (i + 1) i))) ≤ 1 := by
  have hm : Monotone t := monotone_nat_of_le_succ ht
  refine ⟨fun r => Real.exp_le_exp.2 ?_, ?_⟩
  · have : t (min (r + 1) i) ≤ t (min (r + 1 + 1) i) := hm (by omega)
    linarith
  · rw [show min (i + 1) i = i by omega, sub_self, neg_zero, Real.exp_zero]

/-- The damped solution of a one-step recursion `X_{r+1} = X_r + Δ_r(−X_r + S_r) + W_r`. -/
private theorem td_damped {E' : Type*} [AddCommGroup E'] [Module ℂ E'] (t : ℕ → ℝ)
    (X S W : ℕ → E') {a i : ℕ} (hai : a ≤ i)
    (hstep : ∀ r, a ≤ r → r < i →
      X (r + 1) = X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + S r) + W r) :
    X i = ((Real.exp (-(t i - t a)) : ℝ) : ℂ) • X a +
      ∑ r ∈ Finset.Ico a i, ((Real.exp (-(t i - t (r + 1))) : ℝ) : ℂ) •
        (((t (r + 1) - t r : ℝ) : ℂ) • S r + W r +
          ((1 - (t (r + 1) - t r) - Real.exp (-(t (r + 1) - t r)) : ℝ) : ℂ) • X r) := by
  induction i, hai using Nat.le_induction with
  | base => simp
  | succ i hai ih =>
    have h1 := ih fun r h2 h3 => hstep r h2 (by omega)
    rw [Finset.sum_Ico_succ_top hai, hstep i hai (Nat.lt_succ_self i), sub_self, neg_zero,
      Real.exp_zero, Complex.ofReal_one, one_smul]
    have e1 : ∀ r, ((Real.exp (-(t (i + 1) - t (r + 1))) : ℝ) : ℂ) =
        ((Real.exp (-(t (i + 1) - t i)) : ℝ) : ℂ) * ((Real.exp (-(t i - t (r + 1))) : ℝ) : ℂ) := by
      intro r
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    have e2 : ((Real.exp (-(t (i + 1) - t a)) : ℝ) : ℂ) =
        ((Real.exp (-(t (i + 1) - t i)) : ℝ) : ℂ) * ((Real.exp (-(t i - t a)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    simp only [e1, mul_smul]
    rw [← Finset.smul_sum, e2, mul_smul, ← add_assoc, ← smul_add, ← h1]
    push_cast
    module

/-- `|1 − x − e^{−x}| ≤ x²/2` for `x ≥ 0`. -/
private theorem td_exp_second {x : ℝ} (hx : 0 ≤ x) : |1 - x - Real.exp (-x)| ≤ x ^ 2 / 2 := by
  have h1 := td_exp_neg_le hx
  have h2 := Real.add_one_le_exp (-x)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x]

open scoped Matrix.Norms.L2Operator in
/-- The integrated drift from a one-step recursion of the kernel: primitives of size `τ`, small
second-order sums `τ'` entrywise and one-step errors `Δ_rη` entrywise. -/
private theorem td_integrated (t : ℕ → ℝ) (ht : ∀ r, t r ≤ t (r + 1))
    (X S N Q R : ℕ → Matrix (Site l) (Site l) ℂ) {a i : ℕ} (hai : a ≤ i) {τ τ' η K : ℝ}
    (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hstep : ∀ r, a ≤ r → r < i →
      X (r + 1) = X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + S r) + (N r + Q r + R r))
    (hN : ∀ k, a ≤ k → k ≤ i → opNorm (∑ r ∈ Finset.Ico k i, N r) ≤ τ)
    (hQ : ∀ k, a ≤ k → k ≤ i → ∀ x z, ‖∑ r ∈ Finset.Ico k i, Q r x z‖ ≤ τ')
    (hR : ∀ r, a ≤ r → r < i → ∀ x z, ‖R r x z‖ ≤ (t (r + 1) - t r) * η)
    (hX : ∀ r, a ≤ r → r < i → ∀ x z, ‖X r x z‖ ≤ K)
    (hsm : ∀ r, a ≤ r → r < i → (t (r + 1) - t r) * K ≤ η) (F G : Finset (Site l)) :
    opNorm (restr F * X i * restr G) ≤
      Real.exp (-(t i - t a)) * opNorm (restr F * X a * restr G) +
        (∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
          opNorm (restr F * S r * restr G)) +
        (τ + Fintype.card (Site l) * τ' + Fintype.card (Site l) * ((t i - t a) * (2 * η))) := by
  have hm : Monotone t := monotone_nat_of_le_succ ht
  have hΔ : ∀ r, 0 ≤ t (r + 1) - t r := fun r => sub_nonneg.2 (ht r)
  set w : ℕ → ℝ := fun r => Real.exp (-(t i - t (min (r + 1) i))) with hw
  have hwe : ∀ r, r < i → Real.exp (-(t i - t (r + 1))) = w r := fun r hr => by
    rw [hw]
    simp only
    rw [show min (r + 1) i = r + 1 by omega]
  obtain ⟨hw1, hw2⟩ := td_weight ht i
  have hw0 : ∀ r, 0 ≤ w r := fun r => (Real.exp_pos _).le
  have hwle : ∀ r, w r ≤ 1 := fun r => by
    rw [hw]
    simp only
    rw [Real.exp_le_one_iff]
    have : t (min (r + 1) i) ≤ t i := hm (by omega)
    linarith
  set δ : ℕ → ℝ := fun r => 1 - (t (r + 1) - t r) - Real.exp (-(t (r + 1) - t r)) with hδ
  have hsol := td_damped t X S (fun r => N r + Q r + R r) hai hstep
  -- the four parts of the sum
  have e : X i = ((Real.exp (-(t i - t a)) : ℝ) : ℂ) • X a +
      (∑ r ∈ Finset.Ico a i, ((w r * (t (r + 1) - t r) : ℝ) : ℂ) • S r) +
      ((∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) +
        (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • Q r) +
        ∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) := by
    rw [hsol, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hwe r (Finset.mem_Ico.1 hr).2]
    simp only [hδ]
    push_cast
    module
  have hN' : opNorm (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) ≤ τ := by
    rw [lateSmoothSteps_opNorm_eq]
    refine td_parts w N hai hw1 hw0 hw2 fun k h1 h2 => ?_
    rw [← lateSmoothSteps_opNorm_eq]
    exact hN k h1 h2
  have hQ' : opNorm (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • Q r) ≤
      Fintype.card (Site l) * τ' := by
    refine td_op_entry ((norm_nonneg _).trans (hQ a le_rfl hai 0 0)) fun x z => ?_
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply]
    exact td_parts w (fun r => Q r x z) hai hw1 hw0 hw2 fun k h1 h2 => hQ k h1 h2 x z
  have hR' : opNorm (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) ≤
      Fintype.card (Site l) * ((t i - t a) * (2 * η)) := by
    have hta : 0 ≤ t i - t a := sub_nonneg.2 (hm hai)
    refine td_op_entry (by positivity) fun x z => ?_
    rw [Matrix.sum_apply]
    have h1 : ∀ r ∈ Finset.Ico a i, ‖(((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) x z‖ ≤
        (t (r + 1) - t r) * (2 * η) := by
      intro r hr
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hr
      rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 r),
        Matrix.add_apply, Matrix.smul_apply]
      have h4 : ‖((δ r : ℝ) : ℂ) • X r x z‖ ≤ (t (r + 1) - t r) * η := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have h5 : |δ r| ≤ (t (r + 1) - t r) ^ 2 / 2 := td_exp_second (hΔ r)
        have h6 := mul_le_mul h5 (hX r h2 h3 x z) (norm_nonneg _) (by positivity)
        have h7 := mul_le_mul_of_nonneg_left (hsm r h2 h3) (hΔ r)
        have h8 : 0 ≤ (t (r + 1) - t r) ^ 2 * K := by positivity
        nlinarith
      have h5 : ‖R r x z + ((δ r : ℝ) : ℂ) • X r x z‖ ≤ (t (r + 1) - t r) * (2 * η) := by
        refine (norm_add_le _ _).trans ?_
        linarith [hR r h2 h3 x z]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hwle r)).trans h5
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, stb_tele t hai]
  have h1 : restr F * X i * restr G = ((Real.exp (-(t i - t a)) : ℝ) : ℂ) •
      (restr F * X a * restr G) + (∑ r ∈ Finset.Ico a i,
        ((w r * (t (r + 1) - t r) : ℝ) : ℂ) • (restr F * S r * restr G)) +
      restr F * ((∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • N r) +
        (∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • Q r) +
        ∑ r ∈ Finset.Ico a i, ((w r : ℝ) : ℂ) • (R r + ((δ r : ℝ) : ℂ) • X r)) * restr G := by
    conv_lhs => rw [e]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    congr 2
    · rw [Matrix.mul_smul, Matrix.smul_mul]
    · rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1]
  refine (td_op_add _ _).trans (add_le_add ((td_op_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [td_op_smul, abs_of_pos (Real.exp_pos _)]
  · refine (td_op_sum _ _).trans (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
    rw [td_op_smul, abs_of_nonneg (mul_nonneg (hw0 r) (hΔ r)), hwe r (Finset.mem_Ico.1 hr).2]
  · exact (td_op_restr F G _).trans ((td_op_add _ _).trans (add_le_add ((td_op_add _ _).trans
      (add_le_add hN' hQ')) hR'))

/-! ### Measurability of the inputs -/

section InputsMeas

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → RespData l} {m₀ β₀ : ℝ}

/-- The field norm is continuous in the field for `p > 0`. -/
private theorem td_fieldNorm_cont {p : ℝ} (hp : 0 < p) (c : Site l → ℝ) :
    Continuous fun f : Site l → ℝ => fieldNorm p c f := by
  unfold fieldNorm
  refine (continuous_finsetSum _ fun x _ => continuous_const.mul ?_).rpow_const fun _ =>
    Or.inr (by positivity)
  exact ((continuous_apply x).abs).rpow_const fun _ => Or.inr hp.le

/-- The field norm of a measurable field in measurable weights is measurable. -/
private theorem td_fieldNorm_meas (p : ℝ) {c f : Ω → Site l → ℝ}
    (hc : ∀ x, Measurable fun ω => c ω x) (hf : ∀ x, Measurable fun ω => f ω x) :
    Measurable fun ω => fieldNorm p (c ω) (f ω) := by
  unfold fieldNorm
  refine (Finset.measurable_sum _ fun x _ => (hc x).mul ?_).pow_const _
  exact (continuous_abs.measurable.comp (hf x)).pow_const _

/-- The bound for the Markov kernel on all fields is Borel. -/
private theorem td_field_clause (h : TsEvent_DatOK d m₀ β₀) (CP : ℝ) :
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
      refine isClosed_le ((td_fieldNorm_cont two_pos _).comp
        (Continuous.matrix_mulVec continuous_const continuous_id)) ?_
      exact ((td_fieldNorm_cont one_pos _).const_mul CP).add
        ((td_fieldNorm_cont two_pos _).div_const 8)
    have := hcl.closure_subset_iff.2 (Set.range_subset_iff.2 hω)
    exact this ((TopologicalSpace.denseRange_denseSeq (Site l → ℝ)) f)
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_le ?_ ?_
  · refine td_fieldNorm_meas 2 (tsEvent_mass h) fun x => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun y _ =>
      (show Measurable fun ω => pKer (d ω) x y from tsEvent_P h x y).mul_const _
  · have hf : ∀ p : ℝ, Measurable fun ω =>
        fieldNorm p (d ω).mass (TopologicalSpace.denseSeq (Site l → ℝ) n) := fun p =>
      td_fieldNorm_meas p (f := fun _ => TopologicalSpace.denseSeq (Site l → ℝ) n)
        (tsEvent_mass h) fun x => measurable_const
    exact ((hf 1).const_mul CP).add ((hf 2).div_const 8)

/-- The inputs give passive data: positive weights and `C = (L − i)⁻¹` with `L` Hermitian. -/
private theorem td_pos {D : RespData l} (hmass : ∀ x, 0 < D.mass x)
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

/-- The inputs (21.4) [tr:inputs] are a Borel condition on the state when `𝔟^{−ϑ} < 1`. -/
private theorem td_inputs_meas (h : TsEvent_DatOK d m₀ β₀) (𝔪 𝔟 CP CI Cb ϑ : ℝ)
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
    · have := td_field_clause h CP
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
    td_pos hω.2.2.1 hω.2.2.2.1 hω.2.2.2.2.1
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

/-! ### The stop and the tests -/

section Tests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The node condition of the stop at the node `i` for the extra width `v`: the root exists, the
inputs (21.4) [tr:inputs] hold and `ω ≤ 𝔪^{.002}`. -/
def trDriftProb_stop (E 𝔪 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (v : ℝ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Prop :=
  (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i).isSome ∧
    TrInputs (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) 𝔪 𝔟 CP CI Cb ϑ ∧
    passiveWidth (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).β v ≤ 𝔪 ^ (0.002 : ℝ)

/-- The extra widths of the tests: `0` and the dyadic widths `2^e`, `−⌈124 log 𝔪⌉ ≤ e ≤ 0`. -/
def trDriftProb_widths (𝔪 : ℝ) : Finset ℝ :=
  insert 0 ((Finset.Icc (passDiagTests_low 𝔪) 0).image fun e : ℤ => (2 : ℝ) ^ e)

/-- The primitive tests of §21.2 at stage `j`: for every extra width the primitives of the kernel
are at most `𝔪^{−.01}` and its second-order sums at most `l^{−8}` up to the stop. -/
def trDriftProb_test (E 𝔪 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ v ∈ trDriftProb_widths 𝔪, StageTestOKE E 𝔪 𝔟 ρ m g ℰ k
    (trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v) [fun _ d => trDriftProb_obs v d]
    [fun _ d => trDriftProb_obs v d] (𝔪 ^ (-(0.01 : ℝ))) (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j}

/-- The last join of a node of stage `j` is `j`. -/
private theorem td_lastJoin {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base Hamiltonian at join `j` reads the corrections at joins `< j` only. -/
private theorem td_base_congr (Y : ℝ)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE Y ℰ ω j = stageBaseE Y ℰ' ω j := by
  unfold stageBaseE
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root after the jump at join `j` reads the corrections at joins `≤ j` only. -/
private theorem td_post_congr (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν := by
  have hB := td_base_congr m.im ℰ ℰ' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOfE E 𝔪 m g ℰ k ω j ν = stagePreOfE E 𝔪 m g ℰ' k ω j ν := by
    simp only [stagePreOfE, hB]
  unfold stagePostE
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root before join `j` reads the corrections at joins `< j` only. -/
private theorem td_preRoot_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ) (hE : ∀ j' < j, ℰ j' ω = ℰ' j' ω) :
    stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j = stagePreRootE E 𝔪 𝔟 ρ m g ℰ' k ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih fun j' hj' => hE j' (by omega)
    simp only [stagePreRootE]
    rw [td_base_congr m.im ℰ ℰ' ω (j + 1) hE, ih',
      td_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j _ fun j' hj' => hE j' (by omega)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- On stage `j` the base, the roots and the states of the `ℰ`-process read the corrections at
joins `≤ j` only. -/
private theorem td_node_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' ≤ j, ℰ j' ω = ℰ' j' ω) :
    stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) ∧
    ∀ i, k j ≤ i → i < k (j + 1) →
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i ∧
      stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = stageDataE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
  have hB := td_base_congr m.im ℰ ℰ' ω (j + 1) fun j' hj' => h j' (by omega)
  have hR := td_preRoot_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k ω j fun j' hj' => h j' hj'.le
  have hP : ∀ ν, stagePostE E 𝔪 𝔟 m g ℰ k ω j ν = stagePostE E 𝔪 𝔟 m g ℰ' k ω j ν :=
    fun ν => td_post_congr E 𝔪 𝔟 m g ℰ ℰ' k ω j ν h
  refine ⟨hB, fun i hi hi' => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := td_lastJoin hk hi hi'
  have hRoot : stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ' k ω i := by
    simp only [stageRootE, hk0, ↓reduceIte, hlj, hR, hP, hB]
  refine ⟨hRoot, ?_⟩
  simp only [stageDataE, hk0, ↓reduceIte, hlj, hB, hRoot]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The stage tests of stage `j` read the node condition and the observables only at the nodes
of the stage. -/
private theorem td_stageTestOK_congr (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ ℰ' : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : StrictMono k) (OK OK' : GridSpace (Site l) n Ωs → ℕ → Prop)
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ)) (tol tolχ : ℝ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hOK : ∀ r, r < k (j + 1) - k j → (OK ω (k j + r) ↔ OK' ω (k j + r)))
    (hF : ∀ i, k j ≤ i → i < k (j + 1) → ∀ X,
      stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i = stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i) :
    StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK obs obsχ tol tolχ ω j ↔
      StageTestOKE E 𝔪 𝔟 ρ m g ℰ' k OK' obs obsχ tol tolχ ω j := by
  have hτ := stepTestProb_stop_congr (OK := OK ω) (OK' := OK' ω) k j hOK
  have hb : k j + stageStop (OK ω) k j ≤ k (j + 1) := by
    have := stepTestProb_stop_le (OK ω) k j
    have := hk (Nat.lt_add_one j)
    omega
  have hprim : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j →
      gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X) ω k₁ k₂ =
        gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X) ω k₁ k₂ := by
    intro X k₁ k₂ h1 h2
    unfold gridPrimitive
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  have hchaos : ∀ X k₁ k₂, k j ≤ k₁ → k₂ ≤ k j + stageStop (OK ω) k j → ∀ a a',
      (∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace)) =
      ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i)
          (gridX g (1 / 𝔪) i ω) a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 ρ m g ℰ' k ω j X i) (gridX g (1 / 𝔪) i ω) a a').trace) := by
    intro X k₁ k₂ h1 h2 a a'
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    rw [hF i (h1.trans hi1) (by omega) X]
  unfold StageTestOKE
  simp only [← hτ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [← hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [← hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun X hX k₁ k₂ hk₁ hk₂ hk₃ => ?_, fun X hX k₁ k₂ hk₁ hk₂ hk₃ a a' => ?_⟩
    · rw [hprim X k₁ k₂ hk₁ hk₃]
      exact h2 X hX k₁ k₂ hk₁ hk₂ hk₃
    · rw [hchaos X k₁ k₂ hk₁ hk₃ a a']
      exact h3 X hX k₁ k₂ hk₁ hk₂ hk₃ a a'

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The primitive tests are causal: the tests of stage `j` read the corrections at joins `≤ j`
only. -/
private theorem td_test_causal (E 𝔪 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)
    (hk : StrictMono k) :
    TestCausalE (trDriftProb_test (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ CP CI Cb ϑ m g k) := by
  intro ℰ ℰ' j ω h
  obtain ⟨hB, hN⟩ := td_node_causal E 𝔪 𝔟 ρ m g ℰ ℰ' k hk ω j h
  refine forall₂_congr fun v _ => ?_
  refine td_stageTestOK_congr E 𝔪 𝔟 ρ m g ℰ ℰ' k hk _ _ _ _ _ _ ω j (fun r hr => ?_)
    fun i hi hi' X => ?_
  · obtain ⟨hR, hD⟩ := hN (k j + r) (by omega) (by omega)
    simp only [trDriftProb_stop, hR, hD]
  · obtain ⟨hR, hD⟩ := hN i hi hi'
    have hL : stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageLocalE E 𝔪 𝔟 ρ m g ℰ' k ω j i := by
      funext Z
      simp only [stageLocalE, hB, hR]
    funext Z
    simp only [stageObsFnE, hD, hL]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The mass scale and the width of the state at a node do not depend on the sample. -/
private theorem td_data_const (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i =
      ⟨1 / (1 / 𝔪 * m.im), m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i),
        (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).G, (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).ν⟩ := by
  by_cases hi : i < k 0
  · simp only [stageDataE, hi, ↓reduceIte]
    rfl
  · simp only [stageDataE, hi, ↓reduceIte]
    rfl

/-- The node condition of the stop is measurable for the past at the node. -/
private theorem td_stop_meas (E 𝔪 𝔟 ρ CP CI Cb ϑ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (hk : Monotone k) (hℰ : CorrAdapted k ℰ) (h1 : 𝔟 ^ (-ϑ) < 1) (v : ℝ) (i : ℕ) :
    MeasurableSet[gridPast i] {ω | trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i} := by
  obtain ⟨hs, hme⟩ := hℰ
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  obtain ⟨hS, hG, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV i
  set M := 1 / (1 / 𝔪 * m.im) with hM
  set β := m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) with hβ
  let d : Matrix (Site l) (Site l) ℂ × (Site l → ℂ) → RespData l := fun q => ⟨M, β, q.1, q.2⟩
  have hd : TsEvent_DatOK d M β := ⟨fun _ => rfl, fun _ => rfl, measurable_fst, measurable_snd⟩
  have hO : MeasurableSet {q | TrInputs (d q) 𝔪 𝔟 CP CI Cb ϑ ∧
      passiveWidth (d q).β v ≤ 𝔪 ^ (0.002 : ℝ)} :=
    (td_inputs_meas hd 𝔪 𝔟 CP CI Cb ϑ h1).inter
      (.const (passiveWidth β v ≤ 𝔪 ^ (0.002 : ℝ)))
  have e : {ω : GridSpace (Site l) n Ωs | trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i} =
      {ω | (stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).isSome = true} ∩
        (fun ω => ((stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).G,
          (stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i).ν)) ⁻¹'
          {q | TrInputs (d q) 𝔪 𝔟 CP CI Cb ϑ ∧ passiveWidth (d q).β v ≤ 𝔪 ^ (0.002 : ℝ)} := by
    ext ω
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    have hD := stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i
    have hc := td_data_const E 𝔪 𝔟 ρ m g ℰ k ω i
    simp only [trDriftProb_stop, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hR, ← hD,
      d, hM, hβ]
    rw [← hc, show (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) by rw [hc]]
  rw [e]
  exact (hS (measurableSet_singleton true)).inter ((hG.prodMk hν) hO)

end Tests

/-! ### The nodes under the stop -/

section Nodes

/-- The facts at a node of a stage under the stop, for `F` the kernel along the step from the root
`ν₀` at the node `p`: the caps of `F` on the step ball `U`, the continuation of the root on `U`, the
second-order expansion of `F`, the generator identity with the errors (21.7) [tr:insert] and the
noise brackets of §21.2. -/
structure TrDriftProb_Node (H0 : Matrix (Site l) (Site l) ℂ) (E 𝔪 Y ρ V r K CE v : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ) (d : RespData l) : Prop where
  /-- The state is the base data of the root. -/
  data : d = baseData H0 E (1 / 𝔪) Y p ν₀
  /-- The continuation of the root to the node is the root. -/
  self : (baseStep H0 E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀
  /-- The root continues on the step ball. -/
  step : ∀ q : (Site l → ℝ) × ℝ, ‖q.1 - p.1‖ + |q.2 - p.2| < r * V ^ (-18 : ℝ) * ρ →
    baseStep H0 E (1 / 𝔪) ρ q ν₀ = some ((baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0)
  /-- The step ball has positive radius. -/
  rad : 0 < r * V ^ (-18 : ℝ) * ρ
  /-- The caps of the kernel on the step ball. -/
  cap : ∀ x z : Site l, branchStep_cap
    {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < r * V ^ (-18 : ℝ) * ρ}
    (fun q => baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀ q x z) K
  /-- The second-order expansion of the kernel. -/
  expand : ∀ p' : (Site l → ℝ) × ℝ, ‖p'.1 - p.1‖ + |p'.2 - p.2| < r * V ^ (-18 : ℝ) * ρ →
    p.2 ≤ p'.2 → ∀ x z : Site l,
    ‖baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀ p' x z -
          baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀ p x z -
          ((p'.2 - p.2 : ℝ) : ℂ) *
            genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p x z -
        (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) *
          comparisonStep_lin (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p y x z) -
        ((1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p x z *ᵥ
            fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀)
              p x z).trace)‖ ≤
      K * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ))
  /-- The error (21.7) [tr:insert] of the generator on every set. -/
  errS : ∀ S : Finset (Site l), opNorm (restr S *
      (genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p -
        (-trDriftProb_obs v d + trDriftProb_obs v d * trDriftProb_obs v d)) * restr S) ≤
    CE * ((1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m) +
      if 0 < v then passiveWidth d.β v ^ (-(1 / 2 : ℝ)) else 0) *
      opNorm (restr S * trDriftProb_obs v d * restr S) + CE * Real.sqrt (d.J 0 / d.m)
  /-- The error (21.7) [tr:insert] of the generator in norm. -/
  err : OpNormLe (genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p -
      (-trDriftProb_obs v d + trDriftProb_obs v d * trDriftProb_obs v d))
    (CE * ((1 + Real.log 𝔪) * Real.sqrt (d.J 0 / d.m) +
      if 0 < v then passiveWidth d.β v ^ (-(1 / 2 : ℝ)) else 0))
  /-- The bracket of the noise. -/
  br : OpNormLe (∑ y,
      (noiseM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p y)ᴴ *
        noiseM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p y)
    (𝔪 ^ (-(0.067 : ℝ)))
  /-- The adjoint bracket of the noise. -/
  br' : OpNormLe (∑ y,
      noiseM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p y *
        (noiseM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀) p y)ᴴ)
    (𝔪 ^ (-(0.067 : ℝ)))

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- Every constant is below `𝔟` for large `𝔪`, when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem td_big {Ab : ℝ} (hAb : 1 ≤ Ab) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
  filter_upwards [Filter.eventually_ge_atTop (M ^ Ab)] with 𝔪 h𝔪 𝔟 h𝔟 h𝔪𝔟
  exact (Real.rpow_le_rpow_iff hM.le h𝔟.le (by linarith : (0 : ℝ) < Ab)).1 (h𝔪.trans h𝔪𝔟)

/-- `𝔟^{−ϑ} ≤ 1/4` and `𝔟 > 1` for large `𝔪`. -/
private theorem td_small {Ab ϑ : ℝ} (hAb : 1 ≤ Ab) (hϑ : 0 < ϑ) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-ϑ) ≤ 1 / 4 ∧ 1 < 𝔟 := by
  filter_upwards [td_big hAb (4 ^ (1 / ϑ)) (by positivity)] with 𝔪 h 𝔟 h𝔟 h𝔪𝔟
  have h4 := h 𝔟 h𝔟 h𝔪𝔟
  have h1 : (1 : ℝ) < 4 ^ (1 / ϑ) := Real.one_lt_rpow (by norm_num) (by positivity)
  refine ⟨?_, h1.trans_le h4⟩
  have h5 := Real.rpow_le_rpow (by positivity) h4 hϑ.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hϑ.ne', Real.rpow_one] at h5
  rw [Real.rpow_neg h𝔟.le, one_div]
  exact inv_anti₀ (by norm_num) h5

set_option maxHeartbeats 1000000 in
-- the node data, the branch and the generator facts share one context
/-- The nodes of a stage under the stop: for large `𝔪` the root exists and the facts
`TrDriftProb_Node` hold with constants independent of the node; `C_E` depends on the constants of
(21.4) [tr:inputs] and on `K₀` only. -/
private theorem td_nodeAll (CP CI Cb ϑ c₀ K₀ : ℝ) (hCP : 0 < CP) (hCI : 0 < CI) (hCb : 0 < Cb)
    (hϑ : 0 < ϑ) (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) : ∃ CE : ℝ, 0 < CE ∧
    ∀ Ab B₀ : ℝ, 1 ≤ Ab → 0 ≤ B₀ → ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ m : ℂ, c₀ ≤ m.im → m.im ≤ K₀ * Real.log 𝔪 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (E aρ : ℝ)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ),
      StrictMono k → (∀ j ω, (ℰ j ω).IsSymm) → 19 ≤ aρ →
    ∀ (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i →
      gridTime g i ≤ 60 * Real.log 𝔪 → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      trDriftProb_stop E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP CI Cb ϑ m g ℰ k v ω i →
      ∃ ν₀ : Site l → ℂ,
        stageRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i = some ν₀ ∧
        TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 m.im (((l : ℝ) ^ 2) ^ (-aρ))
          ((l : ℝ) ^ 2) (1 / (1000 * max 1 CI)) (C₁ * ((l : ℝ) ^ 2) ^ A₁) CE v
          (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω i) := by
  obtain ⟨CE, hCE, hgen⟩ := tr_gen CP CI Cb ϑ K₀ hCP hCI hCb hϑ hK₀
  refine ⟨CE, hCE, fun Ab B₀ hAb hB₀ => ?_⟩
  have ha : 0 < Ab * (2 * B₀ + 64) := mul_pos (by linarith) (by linarith)
  have hC1 : 1 ≤ max 1 CI := le_max_left _ _
  obtain ⟨C₁, A₁, hC₁, hA₁, hstep⟩ := td_step (max 1 CI) hC1
  obtain ⟨𝔪₁, hgen⟩ := hgen Ab (max 1 CI) (Ab * (2 * B₀ + 64)) hAb hC1 ha
  refine ⟨C₁, A₁, hC₁, hA₁, ?_⟩
  filter_upwards [td_node c₀ K₀ Ab B₀ CI hc₀ hK₀ hAb hB₀ hCI, td_small hAb hϑ,
    Filter.eventually_ge_atTop 𝔪₁, Filter.eventually_ge_atTop (1 : ℝ),
    Filter.eventually_ge_atTop (1 / c₀)] with 𝔪 hnode hsmall h𝔪₁ h𝔪1 hc₀𝔪
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi n Ωs g E aρ ℰ k hk hs haρ ω j i hji hij hs0 hs1
    v hv0 hv1 hstop
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  obtain ⟨h𝔟4, h𝔟1⟩ := hsmall 𝔟 h𝔟0 h𝔪𝔟
  obtain ⟨hsome, hin, hw⟩ := hstop
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 hsome
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  have hD : stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i = baseData H0 E (1 / 𝔪) m.im p ν₀ := by
    simp only [stageDataE, hk0, ↓reduceIte, td_lastJoin hk hji hij, hν₀, Option.getD_some, hH0, hp]
  have hroot : RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := by
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      have h : stageCorrE (oneCell ℰ) = ℰ :=
        funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
      rw [stageRoot_eq_E, h]
    rw [stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i]
    exact (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪0 hY h𝔟1 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) (by rw [hR]; exact hsome)
  rw [hD] at hroot hin hw
  have hpos := passDiagData_posRoot hY _ _ hroot
  have ⟨_, _, _, _, _, hy, _, _, _, _, hdet, hinv, _⟩ := hin
  have hpt : TrDriftProb_Pt H0 E (1 / 𝔪) m.im 𝔟 ρ ((l : ℝ) ^ 2) (max 1 CI)
      (Ab * (2 * B₀ + 64)) p ν₀ :=
    hnode 𝔟 h𝔟0 h𝔪𝔟 l hl32 hlB m.im hYlo hYhi H0 E aρ (gridTime g i) (gridX g (1 / 𝔪) i ω) ν₀
      (passDiagTests_base_realSym m.im ℰ hs ω (j + 1)) haρ hs0 hs1 hpos
      (fun x => (hy x).trans h𝔟4) hdet hinv
  have hvV : v / m.im ^ 2 ≤ (l : ℝ) ^ 2 := by
    have h2 : 1 / m.im ≤ 𝔪 := (one_div_le_one_div_of_le hc₀ hYlo).trans hc₀𝔪
    have h3 : (1 / m.im) ^ 2 ≤ (l : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (h2.trans ((le_self_pow₀ h𝔪1 ?_).trans hl32)) 2
      norm_num
    refine le_trans ?_ h3
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right hv1 (by positivity)
  obtain ⟨hst, hνp, hsome', -, hcap, hexp⟩ := hstep l H0 E (1 / 𝔪) m.im 𝔟 ρ ((l : ℝ) ^ 2)
    (Ab * (2 * B₀ + 64)) v p ν₀ hpt hv0 hvV
  have hbb : baseBranch H0 E (1 / 𝔪) m.im (fun q => (baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0) p =
      baseData H0 E (1 / 𝔪) m.im p ν₀ := congrArg (baseData H0 E (1 / 𝔪) m.im p) hνp
  have hg := hgen 𝔪 𝔟 h𝔪₁ h𝔟0 h𝔟2 h𝔪𝔟 l H0 E m.im _ _ p hst
  simp only [hbb] at hg
  have hdm : 𝔪 / (baseData H0 E (1 / 𝔪) m.im p ν₀).m ≤ K₀ * Real.log 𝔪 := by
    have : 𝔪 / (baseData H0 E (1 / 𝔪) m.im p ν₀).m = m.im := by
      change 𝔪 / (1 / (1 / 𝔪 * m.im)) = m.im
      field_simp
    rw [this]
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

end Nodes

/-! ### One step of the path -/

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- `opNorm` is at most every bound `OpNormLe`. -/
private theorem td_op_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) : opNorm M ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

/-- The noise of one step of the kernel. -/
private theorem td_lin_eq {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p p' : (Site l → ℝ) × ℝ} {vn : ℝ} {w : Site l → ℝ}
    (hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * w y) (x z : Site l) :
    (∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) * comparisonStep_lin F p y x z) =
      (((Real.sqrt vn : ℝ) : ℂ) • ∑ y, ((w y : ℝ) : ℂ) •
        of fun a b => fderiv ℝ (fun Z => F (Z, p.2) a b) p.1 (Pi.single y 1)) x z := by
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := congrFun hdZ y
  rw [Pi.sub_apply] at h1
  rw [h1, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rfl

/-- The second-order part of one step of the kernel. -/
private theorem td_quad_eq {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ}
    {p p' : (Site l → ℝ) × ℝ} {vn γ : ℝ} (hvn : 0 ≤ vn) {w : Site l → ℝ}
    (hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * w y)
    (hvar : remVar γ p.2 - remVar γ p'.2 = vn) (x z : Site l) :
    (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x z *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
        (((remVar γ p.2 - remVar γ p'.2) / 2 : ℝ) : ℂ) *
          (comparisonStep_quad F p x z).trace =
      ((vn / 2 : ℝ) : ℂ) * ((fun y => ((w y : ℝ) : ℂ)) ⬝ᵥ
          (comparisonStep_quad F p x z *ᵥ fun y => ((w y : ℝ) : ℂ)) -
        (comparisonStep_quad F p x z).trace) := by
  have hdZc : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
      ((Real.sqrt vn : ℝ) : ℂ) • fun y => ((w y : ℝ) : ℂ) := by
    funext y
    have h1 := congrFun hdZ y
    rw [Pi.sub_apply] at h1
    rw [h1]
    push_cast
    rfl
  rw [hvar, hdZc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hsq : ((Real.sqrt vn : ℝ) : ℂ) * ((Real.sqrt vn : ℝ) : ℂ) = (vn : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hvn]
  rw [← mul_assoc ((Real.sqrt vn : ℝ) : ℂ), hsq]
  push_cast
  ring

/-- One step of the kernel along the path: the root continues over the step and the kernel moves
by its generator, the noise and second-order parts of the draw, and an error `Δs·2K mesh^{1/4}`
in every entry. -/
private theorem td_onestep {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 Y V aρ C₀ K CE v : ℝ}
    {ν₀ : Site l → ℂ} {d : RespData l} (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hin : i < n) (h𝔪 : 1 ≤ 𝔪) (hC₀ : 0 < C₀) (hV : 2 * (1000 * C₀) < V) (hV1 : 1 ≤ V)
    (haρ : 0 ≤ aρ) (hmeshV : g.mesh ≤ V ^ (-(4 * (18 + aρ + 2))))
    (h : TrDriftProb_Node H0 E 𝔪 Y (V ^ (-aρ)) V (1 / (1000 * C₀)) K CE v
      (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ d) (hK : 0 ≤ K)
    (hdraw : ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) :
    ∃ ν' : Site l → ℂ,
      baseStep H0 E (1 / 𝔪) (V ^ (-aρ)) (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν₀ =
        some ν' ∧
      ∀ x z : Site l,
        ‖trDriftProb_obs v (baseData H0 E (1 / 𝔪) Y
              (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ν') x z - trDriftProb_obs v d x z -
            ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) *
              genM (1 / 𝔪) (baseObsFn H0 E (1 / 𝔪) Y (V ^ (-aρ)) (trDriftProb_obs v) ν₀)
                (gridX g (1 / 𝔪) i ω, gridTime g i) x z -
            (((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) • ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
              of fun a b => fderiv ℝ (fun Z => baseObsFn H0 E (1 / 𝔪) Y (V ^ (-aρ))
                (trDriftProb_obs v) ν₀ (Z, gridTime g i) a b) (gridX g (1 / 𝔪) i ω)
                (Pi.single y 1)) x z -
            ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
              ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
                (stageHess (fun Z => baseObsFn H0 E (1 / 𝔪) Y (V ^ (-aρ)) (trDriftProb_obs v) ν₀
                  (Z, gridTime g i)) (gridX g (1 / 𝔪) i ω) x z *ᵥ
                  fun y => ((drawAt ω i y : ℝ) : ℂ)) -
                (stageHess (fun Z => baseObsFn H0 E (1 / 𝔪) Y (V ^ (-aρ)) (trDriftProb_obs v) ν₀
                  (Z, gridTime g i)) (gridX g (1 / 𝔪) i ω) x z).trace)‖ ≤
          (gridTime g (i + 1) - gridTime g i) * (2 * K * g.mesh ^ (1 / 4 : ℝ)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by
    rw [div_le_one h𝔪0]
    exact h𝔪
  have hV0 : 0 < V := by linarith
  set ρ := V ^ (-aρ) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set p' : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) with hp'
  set F := baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀ with hF
  set Δ : ℝ := gridTime g (i + 1) - gridTime g i with hΔdef
  set vn : ℝ := g.stepVarN (1 / 𝔪) i with hvn
  obtain ⟨hh0', hhmesh'⟩ := passDiagPath_time_step g i
  have hh0 : 0 ≤ Δ := hh0'
  have hhmesh : Δ ≤ g.mesh := hhmesh'
  have hmesh0 : 0 ≤ g.mesh := hh0.trans hhmesh
  have hvn0 : 0 ≤ vn := (stb_stepVar g hγ.le i).1
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  have hvh : vn ≤ Δ := by
    refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left hh0 ?_)
    refine le_trans ?_ hγ1
    unfold remVar
    exact mul_le_of_le_one_right hγ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hh1 : Δ ≤ 1 := hhmesh.trans hmesh1
  have hdZ : p'.1 - p.1 = fun y => Real.sqrt vn * drawAt ω i y :=
    gridX_succ_sub g (1 / 𝔪) i hin ω
  have hdZn : ‖p'.1 - p.1‖ ≤ vn ^ (5 / 12 : ℝ) := by
    rw [hdZ]
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hvn0 _)).2 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le hvn0 with h0 | h0
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact Real.rpow_nonneg le_rfl _
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      norm_num
  have hdZh : ‖p'.1 - p.1‖ ≤ Δ ^ (5 / 12 : ℝ) :=
    hdZn.trans (Real.rpow_le_rpow hvn0 hvh (by norm_num))
  have hh512 : Δ ≤ Δ ^ (5 / 12 : ℝ) := by
    rcases eq_or_lt_of_le hh0 with h0 | h0
    · rw [← h0]
      exact Real.rpow_nonneg le_rfl _
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hh1 (show (5 / 12 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  have hsmall : ‖p'.1 - p.1‖ + |p'.2 - p.2| < 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by
    have e : |p'.2 - p.2| = Δ := abs_of_nonneg hh0
    rw [e]
    have h1 : Δ ^ (5 / 12 : ℝ) ≤ V ^ (-((18 : ℝ) + aρ + 2)) := by
      refine (Real.rpow_le_rpow hh0 (hhmesh.trans hmeshV) (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      nlinarith
    have h2 : V ^ (-((18 : ℝ) + aρ + 2)) = V ^ (-18 : ℝ) * ρ * (V ^ 2)⁻¹ := by
      rw [hρdef, show -((18 : ℝ) + aρ + 2) = -18 + -aρ + -((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add hV0, Real.rpow_add hV0, Real.rpow_neg hV0.le ((2 : ℕ) : ℝ),
        Real.rpow_natCast]
    have h3 : 2 * (V ^ 2)⁻¹ < 1 / (1000 * C₀) := by
      have h4 : 2 * (1000 * C₀) < V ^ 2 := hV.trans_le (le_self_pow₀ hV1 two_ne_zero)
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h6 : 0 < V ^ (-18 : ℝ) * ρ := mul_pos (Real.rpow_pos_of_pos hV0 _) hρ0
    calc ‖p'.1 - p.1‖ + Δ ≤ 2 * V ^ (-((18 : ℝ) + aρ + 2)) := by
          linarith [hdZh.trans h1, hh512.trans h1]
      _ = 2 * (V ^ 2)⁻¹ * (V ^ (-18 : ℝ) * ρ) := by
          rw [h2]
          ring
      _ < 1 / (1000 * C₀) * (V ^ (-18 : ℝ) * ρ) := mul_lt_mul_of_pos_right h3 h6
      _ = 1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ := by ring
  refine ⟨_, h.step p' hsmall, fun x z => ?_⟩
  have hE := h.expand p' hsmall (show p.2 ≤ p'.2 from sub_nonneg.1 hh0) x z
  have hvar : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = vn := (stb_stepVar_eq g (1 / 𝔪) i).symm
  rw [td_lin_eq hdZ x z, td_quad_eq hvn0 hdZ hvar x z] at hE
  have hFp : F p x z = trDriftProb_obs v d x z := by
    rw [h.data]
    exact congrFun (congrFun (congrArg (fun w => trDriftProb_obs v (baseData H0 E (1 / 𝔪) Y p w))
      h.self) x) z
  have hrem : K * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ)) ≤
      Δ * (2 * K * g.mesh ^ (1 / 4 : ℝ)) := by
    have hpow : ∀ e : ℝ, 5 / 4 ≤ e → Δ ^ e ≤ Δ * g.mesh ^ (1 / 4 : ℝ) := by
      intro e he
      rcases eq_or_lt_of_le hh0 with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have h1 := Real.rpow_le_rpow_of_exponent_ge h0 hh1 he
        refine h1.trans ?_
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh0 hhmesh (by norm_num)) hh0
    have h1 : ‖p'.1 - p.1‖ ^ 3 ≤ Δ * g.mesh ^ (1 / 4 : ℝ) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hdZh 3).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0]
      exact hpow _ (by norm_num)
    have h2 : (p'.2 - p.2) ^ (3 / 2 : ℝ) ≤ Δ * g.mesh ^ (1 / 4 : ℝ) := hpow _ (by norm_num)
    calc K * (‖p'.1 - p.1‖ ^ 3 + (p'.2 - p.2) ^ (3 / 2 : ℝ))
        ≤ K * (Δ * g.mesh ^ (1 / 4 : ℝ) + Δ * g.mesh ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
      _ = Δ * (2 * K * g.mesh ^ (1 / 4 : ℝ)) := by ring
  rw [show baseObsFn H0 E (1 / 𝔪) Y ρ (trDriftProb_obs v) ν₀ p x z = F p x z from rfl, hFp] at hE
  exact hE.trans hrem

set_option maxHeartbeats 1000000 in
-- the recursion over the stage and its two set bounds share one context
/-- The integrated drift (21.8) [tr:drift] on a stage from the facts at its nodes and the bounds of
the tests up to the node `i`. -/
private theorem td_drift {E 𝔪 𝔟 V aρ C₀ K CE CE' v L₀ : ℝ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (hk : StrictMono k)
    (ω : GridSpace (Site l) n Ωs) {j i : ℕ} (hji : k j ≤ i) (hij : i ≤ k (j + 1))
    (hjn : k (j + 1) ≤ n) (h𝔪 : 1 ≤ 𝔪) (hC₀ : 0 < C₀) (hV : 2 * (1000 * C₀) < V) (hV1 : 1 ≤ V)
    (hlV : (l : ℝ) ^ 2 = V) (haρ : 0 ≤ aρ) (hmeshV : g.mesh ≤ V ^ (-(4 * (18 + aρ + 2))))
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hCE : 0 < CE) (hCE' : CE ≤ CE') (h3 : 3 ≤ CE')
    (hlen : gridTime g i - gridTime g (k j) ≤ 2 * L₀)
    (hnode : ∀ r, k j ≤ r → r < i → ∃ ν₀ : Site l → ℂ,
      stageRootE E 𝔪 𝔟 (V ^ (-aρ)) m g ℰ k ω r = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 m.im (V ^ (-aρ)) V (1 / (1000 * C₀)) K CE v
        (gridX g (1 / 𝔪) r ω, gridTime g r) ν₀
        (stageDataE E 𝔪 𝔟 (V ^ (-aρ)) m g ℰ k ω r))
    (hdraw : ∀ r, k j ≤ r → r < i → ∀ y,
      |drawAt ω r y| ≤ g.stepVarN (1 / 𝔪) r ^ (-(1 / 12 : ℝ)))
    (hprim : ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ i →
      opNorm (gridPrimitive g (1 / 𝔪) (stageObsFnE E 𝔪 𝔟 (V ^ (-aρ)) m g ℰ k ω j
        fun _ d => trDriftProb_obs v d) ω k₁ k₂) ≤ 𝔪 ^ (-(0.01 : ℝ)))
    (hchaos : ∀ k₁ k₂, k j ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ i → ∀ a a' : Site l,
      ‖∑ r ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) r / 2 : ℝ) : ℂ) *
        ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ
          (stageHess (stageObsFnE E 𝔪 𝔟 (V ^ (-aρ)) m g ℰ k ω j
            (fun _ d => trDriftProb_obs v d) r) (gridX g (1 / 𝔪) r ω) a a' *ᵥ
              fun y => ((drawAt ω r y : ℝ) : ℂ)) -
          (stageHess (stageObsFnE E 𝔪 𝔟 (V ^ (-aρ)) m g ℰ k ω j
            (fun _ d => trDriftProb_obs v d) r) (gridX g (1 / 𝔪) r ω) a a').trace)‖ ≤
        V ^ (-(4 : ℝ)))
    (hη1 : V * V ^ (-(4 : ℝ)) ≤ 𝔪 ^ (-(0.01 : ℝ)))
    (hη2 : V * (2 * L₀ * (2 * (2 * K * g.mesh ^ (1 / 4 : ℝ)))) ≤ 𝔪 ^ (-(0.01 : ℝ))) :
    TrDrift (stageRunDataE E 𝔪 𝔟 (V ^ (-aρ)) m g ℰ k ω j) (gridTime g) (k j) i 𝔪 CE' v := by
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  set ρ := V ^ (-aρ) with hρdef
  set H0 := stageBaseE m.im ℰ ω (j + 1) with hH0
  set D := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j with hD
  set X : ℕ → Matrix (Site l) (Site l) ℂ := fun r => trDriftProb_obs v (D r) with hX
  set t := gridTime g with ht
  have htm : ∀ r, t r ≤ t (r + 1) := fun r => stb_time_mono g (Nat.le_succ r)
  have hmesh0 : 0 ≤ g.mesh := (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have h14 : 0 ≤ g.mesh ^ (1 / 4 : ℝ) := Real.rpow_nonneg hmesh0 _
  have hmesh14 : g.mesh ≤ g.mesh ^ (1 / 4 : ℝ) := by
    rcases eq_or_lt_of_le hmesh0 with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_ge h0 hmesh1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
  have hDr : ∀ r, k j ≤ r → r < i → D r = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω r := fun r h1 h2 =>
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω j r h1 (h2.trans_le hij)
  set Fs := stageObsFnE E 𝔪 𝔟 ρ m g ℰ k ω j (fun _ d => trDriftProb_obs v d) with hFs
  set N : ℕ → Matrix (Site l) (Site l) ℂ := fun r =>
    ((Real.sqrt (g.stepVarN (1 / 𝔪) r) : ℝ) : ℂ) • ∑ y, ((drawAt ω r y : ℝ) : ℂ) •
      of fun a b => fderiv ℝ (fun Z => Fs r Z a b) (gridX g (1 / 𝔪) r ω) (Pi.single y 1) with hN
  set Q : ℕ → Matrix (Site l) (Site l) ℂ := fun r => of fun a a' =>
    ((g.stepVarN (1 / 𝔪) r / 2 : ℝ) : ℂ) *
      ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ (stageHess (Fs r) (gridX g (1 / 𝔪) r ω) a a' *ᵥ
        fun y => ((drawAt ω r y : ℝ) : ℂ)) -
        (stageHess (Fs r) (gridX g (1 / 𝔪) r ω) a a').trace) with hQ
  set e : ℕ → ℝ := fun r => Real.sqrt ((D r).J 0 / (D r).m) with he
  set Vr : ℕ → ℝ := fun r => (1 + Real.log 𝔪) * e r +
    if 0 < v then passiveWidth (D r).β v ^ (-(1 / 2 : ℝ)) else 0 with hVr
  -- the generator at the nodes
  have hEr : ∀ r, ∃ Er : Matrix (Site l) (Site l) ℂ, k j ≤ r → r < i →
      (∀ x z, ‖X (r + 1) x z - (X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + (X r * X r + Er)) +
        (N r + Q r)) x z‖ ≤ (t (r + 1) - t r) * (2 * K * g.mesh ^ (1 / 4 : ℝ))) ∧
      (∀ x z, ‖X r x z‖ ≤ K) ∧
      (∀ S : Finset (Site l), opNorm (restr S * Er * restr S) ≤
        CE * Vr r * opNorm (restr S * X r * restr S) + CE * e r) ∧
      OpNormLe Er (CE * Vr r) ∧ 0 ≤ Vr r := by
    intro r
    by_cases hr : k j ≤ r ∧ r < i
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
    obtain ⟨hr1, hr2⟩ := hr
    obtain ⟨ν₀, hν₀, hP⟩ := hnode r hr1 hr2
    set F := baseObsFn H0 E (1 / 𝔪) m.im ρ (trDriftProb_obs v) ν₀ with hF
    set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) r ω, gridTime g r) with hp
    refine ⟨genM (1 / 𝔪) F p - (-X r + X r * X r), fun _ _ => ?_⟩
    have hDd := hDr r hr1 hr2
    have hFn : Fs r = fun Z => F (Z, gridTime g r) := by
      funext Z
      change trDriftProb_obs v (stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j r Z) = _
      unfold stageLocalE
      rw [hν₀]
      rfl
    obtain ⟨ν', hν', hstep⟩ := td_onestep g ω (hr2.trans_le (hij.trans hjn)) h𝔪 hC₀ hV hV1 haρ
      hmeshV hP hK (hdraw r hr1 hr2)
    have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j r = some ν₀ := by
      rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j r hr1 (hr2.trans_le hij), hν₀]
    have hrun' : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j (r + 1) = some ν' := by
      rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω j r hr1, hrun]
      exact hν'
    have hD' : D (r + 1) = baseData H0 E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (r + 1) ω, gridTime g (r + 1)) ν' := by
      simp only [hD, stageRunDataE, hrun', Option.getD_some, hH0]
    have hXr : X r = trDriftProb_obs v (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω r) := by
      simp only [hX]
      rw [hDd]
    refine ⟨fun x z => ?_, fun x z => ?_, fun S => ?_, ?_, ?_⟩
    · have h1 := hstep x z
      rw [← hD', ← hXr] at h1
      refine (le_of_eq ?_).trans h1
      congr 1
      have hNr : N r = ((Real.sqrt (g.stepVarN (1 / 𝔪) r) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω r y : ℝ) : ℂ) • of fun a b =>
            fderiv ℝ (fun Z => F (Z, gridTime g r) a b) (gridX g (1 / 𝔪) r ω) (Pi.single y 1) := by
        simp only [hN, hFn]
      have hQr : Q r x z = ((g.stepVarN (1 / 𝔪) r / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω r y : ℝ) : ℂ)) ⬝ᵥ
            (stageHess (fun Z => F (Z, gridTime g r)) (gridX g (1 / 𝔪) r ω) x z *ᵥ
              fun y => ((drawAt ω r y : ℝ) : ℂ)) -
            (stageHess (fun Z => F (Z, gridTime g r)) (gridX g (1 / 𝔪) r ω) x z).trace) := by
        simp only [hQ, of_apply, hFn]
      have e0 : -X r + (X r * X r + (genM (1 / 𝔪) F p - (-X r + X r * X r))) =
          genM (1 / 𝔪) F p := by abel
      rw [e0, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hQr, hNr]
      change X (r + 1) x z - _ = X (r + 1) x z - _ - _ - _ - _
      ring
    · have hpU : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
          1 / (1000 * C₀) * V ^ (-18 : ℝ) * ρ} := by
        change ‖p.1 - p.1‖ + |p.2 - p.2| < _
        rw [sub_self, sub_self, norm_zero, abs_zero, add_zero]
        exact hP.rad
      have h1 := (hP.cap x z).2.2 p hpU 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 : F p x z = X r x z := by
        rw [hXr, hP.data]
        exact congrFun (congrFun (congrArg (fun w => trDriftProb_obs v
          (baseData H0 E (1 / 𝔪) m.im p w)) hP.self) x) z
      rw [← h2]
      exact h1
    · have h1 := hP.errS S
      rw [← hDd] at h1
      exact h1
    · have h1 := hP.err
      rw [← hDd] at h1
      exact h1
    · have hβ : 0 ≤ (D r).β := by
        rw [hDd, hP.data]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
      have hw0 : 0 ≤ passiveWidth (D r).β v ^ (-(1 / 2 : ℝ)) := by
        refine Real.rpow_nonneg ?_ _
        have := div_nonneg hv hβ
        unfold passiveWidth
        linarith
      have he0 : 0 ≤ e r := Real.sqrt_nonneg _
      simp only [hVr]
      split_ifs <;> positivity
  choose Er hEr using hEr
  set S : ℕ → Matrix (Site l) (Site l) ℂ := fun r => X r * X r + Er r with hS
  set R : ℕ → Matrix (Site l) (Site l) ℂ := fun r =>
    X (r + 1) - (X r + ((t (r + 1) - t r : ℝ) : ℂ) • (-X r + S r) + (N r + Q r)) with hR
  have hcard : (Fintype.card (Site l) : ℝ) = V := by rw [stb_card, hlV]
  have hη0 : 0 ≤ 2 * K * g.mesh ^ (1 / 4 : ℝ) := by positivity
  have hta : 0 ≤ t i - t (k j) := sub_nonneg.2 (stb_time_mono g hji)
  have he0 : ∀ r, 0 ≤ e r := fun r => Real.sqrt_nonneg _
  have hmain := fun F G => td_integrated t htm X S N Q R hji (τ := 𝔪 ^ (-(0.01 : ℝ)))
    (τ' := V ^ (-(4 : ℝ))) hη0 hK
    (fun r _ _ => by
      simp only [hR]
      abel)
    (fun k₁ h1 h2 => hprim k₁ i h1 h2 le_rfl)
    (fun k₁ h1 h2 x z => by
      simp only [hQ, of_apply]
      exact hchaos k₁ i h1 h2 le_rfl x z)
    (fun r h1 h2 x z => (hEr r h1 h2).1 x z) (fun r h1 h2 => (hEr r h1 h2).2.1)
    (fun r _ _ => by
      calc (t (r + 1) - t r) * K ≤ g.mesh ^ (1 / 4 : ℝ) * K :=
            mul_le_mul_of_nonneg_right ((passDiagPath_time_step g r).2.trans hmesh14) hK
        _ ≤ 2 * K * g.mesh ^ (1 / 4 : ℝ) := by nlinarith [mul_nonneg hK h14]) F G
  have hrest : 𝔪 ^ (-(0.01 : ℝ)) + Fintype.card (Site l) * V ^ (-(4 : ℝ)) +
      Fintype.card (Site l) * ((t i - t (k j)) * (2 * (2 * K * g.mesh ^ (1 / 4 : ℝ)))) ≤
      CE' * 𝔪 ^ (-(0.01 : ℝ)) := by
    rw [hcard]
    have h1 : V * ((t i - t (k j)) * (2 * (2 * K * g.mesh ^ (1 / 4 : ℝ)))) ≤
        𝔪 ^ (-(0.01 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) hV0.le).trans hη2
    have h2 : 0 ≤ 𝔪 ^ (-(0.01 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
    nlinarith
  intro G
  refine ⟨(hmain Finset.univ G).trans (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum fun r hr => ?_)) hrest), (hmain G G).trans (add_le_add (add_le_add le_rfl
    (Finset.sum_le_sum fun r hr => ?_)) hrest)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨-, -, -, h4, h5⟩ := hEr r h1 h2
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (htm r)))
    simp only [hS]
    rw [Matrix.mul_add, Matrix.add_mul]
    refine (td_op_add _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [td_restr_univ, Matrix.one_mul]
      rfl
    · refine (td_op_restr _ _ _).trans ((td_op_le (mul_nonneg hCE.le h5) h4).trans ?_)
      exact mul_le_mul_of_nonneg_right hCE' h5
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨-, -, h4, -, h5⟩ := hEr r h1 h2
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (htm r)))
    simp only [hS]
    rw [Matrix.mul_add, Matrix.add_mul]
    refine (td_op_add _ _).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((h4 G).trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE' h5) (td_op_nonneg _)
    · exact mul_le_mul_of_nonneg_right hCE' (he0 r)

end Path

/-! ### The failure probability -/

section Prob

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

set_option maxHeartbeats 1000000 in
-- the smoothness, the brackets and the failure bound of one width share one context
/-- The tests of one extra width on one stage: they are measurable for the past at the end of the
stage, and their conditional failure is at most the sum of the rates of the draws, of the
primitive and of the second-order sums. -/
private theorem td_oneWidth (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {E 𝔪 𝔟 V ρ r K CE CP CI Cb ϑ v L₀ : ℝ} {m : ℂ} (g : GridNodes n) (k : ℕ → ℕ)
    (hk : StrictMono k) (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hℰ : CorrAdapted k ℰ) (h1 : 𝔟 ^ (-ϑ) < 1) (h𝔪 : 1 ≤ 𝔪) (hY : m.im ≠ 0) (hV : 0 < V)
    (hL₀ : 0 < L₀) (j : ℕ) (hlen : gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀)
    (hnode : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i → i < k (j + 1) →
      trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i → ∃ ν₀ : Site l → ℂ,
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 m.im ρ V r K CE v
        (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i)) :
    MeasurableSet[gridPast (k (j + 1))] {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k
        (trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v) [fun _ d => trDriftProb_obs v d]
        [fun _ d => trDriftProb_obs v d] (𝔪 ^ (-(0.01 : ℝ))) (V ^ (-(4 : ℝ))) ω j} ∧
      Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
        {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k
          (trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v) [fun _ d => trDriftProb_obs v d]
          [fun _ d => trDriftProb_obs v d] (𝔪 ^ (-(0.01 : ℝ))) (V ^ (-(4 : ℝ))) ω j}ᶜ
        ((2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
            Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
          2 * Fintype.card (Site l) * Real.exp (-(𝔪 ^ (-(0.01 : ℝ))) ^ 2 /
            (8 * (𝔪 ^ (-(0.067 : ℝ)) * (2 * L₀)))) +
          Fintype.card (Site l) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
            Fintype.card (Site l) ^ 2 * K ^ 2) / (V ^ (-(4 : ℝ))) ^ 2)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hs := hℰ.1
  have hme := hℰ.2
  have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hΦ : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).Φ j ω u := fun j _ => hme j
  have hV' : ∀ (j : ℕ) (u : Unit), Measurable[gridPast (k j)]
      fun ω => (oneCell ℰ).V j ω u := fun j _ => measurable_const
  set OK := trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v with hOKdef
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := fun i =>
    td_stop_meas E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k hk.monotone hℰ h1 v i
  set obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ) :=
    [fun _ d => trDriftProb_obs v d] with hobsdef
  have hmem : ∀ X ∈ obs, X = fun _ d => trDriftProb_obs v d := fun X hX => List.mem_singleton.1 hX
  have hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X := fun X hX => by
    rw [hmem X hX]
    exact td_obs_borel v
  have hset : {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK obs obs (𝔪 ^ (-(0.01 : ℝ)))
        (V ^ (-(4 : ℝ))) ω j} =
      {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k OK obs obs (𝔪 ^ (-(0.01 : ℝ)))
        (V ^ (-(4 : ℝ))) ω j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, StageTestOK, StageTestOKE, stageObsFn_eq_E, hcorr]
  -- the observable at a node under the stop
  have hF : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ) (ν₀ : Site l → ℂ),
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν₀ → ∀ Z,
      stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j (fun _ d => trDriftProb_obs v d) i Z =
        baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ (trDriftProb_obs v) ν₀
          (Z, gridTime g i) := by
    intro ω i ν₀ hν Z
    rw [stageObsFn_eq_E, hcorr]
    change trDriftProb_obs v (stageLocalE E 𝔪 𝔟 ρ m g ℰ k ω j i Z) = _
    unfold stageLocalE baseObsFn
    rw [hν]
    rfl
  have hpt : ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∃ ν₀ : Site l → ℂ, stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 m.im ρ V r K CE v
        (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) := by
    intro ω i hji hib
    have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
    have hτ := stepTestProb_stop_le (OK ω) k j
    refine hnode ω i hji (by omega) ?_
    have h := stepTestProb_stop_ok (OK ω) k j (r := i - k j) (by omega)
    rwa [show k j + (i - k j) = i by omega] at h
  -- smoothness of the observable at a node before the stop
  have hsm : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) ∧
      ∀ y y' : Site l,
        ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
          (gridX g (1 / 𝔪) i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤ K := by
    intro X hX ω i hji hib a b
    rw [hmem X hX]
    obtain ⟨ν₀, hν, hP⟩ := hpt ω i hji hib
    set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
    have hcap := hP.cap a b
    obtain ⟨hUo, -, -⟩ := be_W p (r * V ^ (-18 : ℝ) * ρ)
    have hpU : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
        r * V ^ (-18 : ℝ) * ρ} := by
      change ‖p.1 - p.1‖ + |p.2 - p.2| < _
      rw [sub_self, sub_self, norm_zero, abs_zero, add_zero]
      exact hP.rad
    set G : (Site l → ℝ) × ℝ → ℂ := fun q => baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪)
      m.im ρ (trDriftProb_obs v) ν₀ q a b with hG
    have hfun : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
        (fun _ d => trDriftProb_obs v d) i Z a b) = fun Z => G (Z, p.2) := by
      funext Z
      rw [hF ω i ν₀ hν Z]
    have hGp : ContDiffAt ℝ 3 G p := hcap.2.1.contDiffAt (hUo.mem_nhds hpU)
    refine ⟨?_, fun y y' => ?_⟩
    · rw [hfun]
      exact (hGp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).comp p.1
        (contDiffAt_id.prodMk contDiffAt_const)
    · rw [hfun]
      exact (stb_quad_le hUo hcap.2.1 hpU y y').trans (hcap.2.2 p hpU 2 (by norm_num))
  have hd2 : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun X hX ω i hji hib a b => (hsm X hX ω i hji hib a b).1
  have hd : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω) := fun X hX ω i hji hib a b =>
    (hd2 X hX ω i hji hib a b).differentiableAt (by norm_num)
  have hθ0 : 0 < 𝔪 ^ (-(0.067 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  have hbr : ∀ X ∈ obs, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        𝔪 ^ (-(0.067 : ℝ)) * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        𝔪 ^ (-(0.067 : ℝ)) * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro X hX ω i hji hib w
    rw [hmem X hX]
    obtain ⟨ν₀, hν, hP⟩ := hpt ω i hji hib
    set D := fun y => stepTestBound_D E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
      (fun _ d => trDriftProb_obs v d) i y with hD
    have hDn : ∀ y, noiseM (1 / 𝔪) (baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ
        (trDriftProb_obs v) ν₀) (gridX g (1 / 𝔪) i ω, gridTime g i) y =
        ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) • D y := by
      intro y
      ext a b
      have hfun : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω j
          (fun _ d => trDriftProb_obs v d) i Z a b) = fun Z =>
          baseObsFn (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) m.im ρ (trDriftProb_obs v) ν₀
            (Z, gridTime g i) a b := by
        funext Z
        rw [hF ω i ν₀ hν Z]
      rw [Matrix.smul_apply, smul_eq_mul]
      simp only [hD, stepTestBound_D, of_apply]
      rw [hfun]
      rfl
    have hb := hP.br
    have hb' := hP.br'
    simp only [hDn] at hb hb'
    obtain ⟨hv0, hvle⟩ := stb_stepVar g hγ.le i
    have hβ : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
    have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
      sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
    exact ⟨stb_br D hβ hvle hΔ hθ0.le hb w, stb_br' D hβ hvle hΔ hθ0.le hb' w⟩
  constructor
  · rw [hset]
    exact stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY OK _ _
      _ _ j (fun i hi => gridPast_mono (ι := Site l) (Ωs := Ωs) hi.le _ (hOK i)) hobs hobs hd hd2
  · rw [hset]
    have hfail := stb_stageFail P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY h𝔪0 OK hOK obs obs
      hobs hobs (tol := 𝔪 ^ (-(0.01 : ℝ))) (tolχ := V ^ (-(4 : ℝ))) (θ := 𝔪 ^ (-(0.067 : ℝ)))
      (T := 2 * L₀) (K := K) (M := 1 / 𝔪 * g.mesh) j (Real.rpow_pos_of_pos h𝔪0 _)
      (Real.rpow_pos_of_pos hV _) hθ0 (by positivity) hlen
      (fun i => stb_stepVar_mesh g hγ.le i) hd hd2 hbr
      (fun X hX ω i hji hib a a' y y' => (hsm X hX ω i hji hib a a').2 y y')
    refine stb_jfb_le (le_of_eq ?_) hfail
    simp only [hobsdef, List.length_singleton, Nat.cast_one, one_mul]

end Prob

/-! ### The rates -/

/-- The rate of the primitives: `2l²e^{−𝔪^{.047}/(16L₀)} ≤ 𝔪^{−D}/3`. -/
private theorem td_rate_prim (D L₀ B₀ : ℝ) (hD : 0 ≤ D) (hL₀ : 0 < L₀) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ V : ℝ, 0 ≤ V → V ≤ 𝔪 ^ (2 * B₀ + 2) →
      2 * V * Real.exp (-(𝔪 ^ (-(0.01 : ℝ))) ^ 2 / (8 * (𝔪 ^ (-(0.067 : ℝ)) * (2 * L₀)))) ≤
        𝔪 ^ (-D) / 3 := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := Real.log 6) (K1 := D + 2 * B₀ + 2)
    (K2 := 16 * L₀) (e := 0.047) (Real.log_nonneg (by norm_num)) (by linarith) (by positivity)
    (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop M] with 𝔪 h𝔪 V hV0 hV
  have h𝔪1 : 1 ≤ 𝔪 := hM1.trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have e1 : -(𝔪 ^ (-(0.01 : ℝ))) ^ 2 / (8 * (𝔪 ^ (-(0.067 : ℝ)) * (2 * L₀))) =
      -(𝔪 ^ (0.047 : ℝ) / (16 * L₀)) := by
    have h1 : (𝔪 ^ (-(0.01 : ℝ))) ^ 2 = 𝔪 ^ (0.047 : ℝ) * 𝔪 ^ (-(0.067 : ℝ)) := by
      rw [← Real.rpow_mul_natCast h𝔪0.le, ← Real.rpow_add h𝔪0]
      norm_num
    have h2 : 𝔪 ^ (-(0.067 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h𝔪0 _).ne'
    rw [h1]
    field_simp
    ring
  have h1 : Real.exp (-(𝔪 ^ (0.047 : ℝ) / (16 * L₀))) ≤ 𝔪 ^ (-(D + 2 * B₀ + 2)) / 6 := by
    refine (Real.exp_le_exp.2 (neg_le_neg (hM 𝔪 h𝔪))).trans (le_of_eq ?_)
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 6),
      Real.rpow_def_of_pos h𝔪0, show Real.log 𝔪 * -(D + 2 * B₀ + 2) =
        -((D + 2 * B₀ + 2) * Real.log 𝔪) by ring]
    ring
  have h2 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(D + 2 * B₀ + 2)) = 𝔪 ^ (-D) := by
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  rw [e1]
  calc 2 * V * Real.exp (-(𝔪 ^ (0.047 : ℝ) / (16 * L₀)))
      ≤ 2 * 𝔪 ^ (2 * B₀ + 2) * (𝔪 ^ (-(D + 2 * B₀ + 2)) / 6) :=
        mul_le_mul (by linarith) h1 (Real.exp_pos _).le
          (mul_nonneg zero_le_two (Real.rpow_nonneg h𝔪0.le _))
    _ = 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(D + 2 * B₀ + 2)) / 3 := by ring
    _ = 𝔪 ^ (-D) / 3 := by rw [h2]

/-- The rate of the second-order sums, for a mesh `V^{−A_g}` with `A_g ≥ 2A₁ + 13 + D`. -/
private theorem td_rate_chaos (D C₁ A₁ : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ V mesh Ag : ℝ, 𝔪 ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      2 * A₁ + 13 + D ≤ Ag →
      V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (C₁ * V ^ A₁) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2) ≤
        𝔪 ^ (-D) / 3 := by
  filter_upwards [Filter.eventually_ge_atTop (24 * C₁ ^ 2), Filter.eventually_ge_atTop (1 : ℝ)]
    with 𝔪 hC h𝔪1 V mesh Ag hV hm0 hm hAg
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ V := h𝔪1.trans hV
  have hV0 : 0 < V := by linarith
  have e1 : (V ^ (-(4 : ℝ))) ^ 2 = (V ^ (8 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast (V ^ (-(4 : ℝ))), ← Real.rpow_mul hV0.le,
      ← Real.rpow_natCast V 8, ← Real.rpow_neg hV0.le]
    norm_num
  have e2 : (V ^ A₁) ^ 2 = V ^ (2 * A₁) := by
    rw [← Real.rpow_mul_natCast hV0.le]
    congr 1
    push_cast
    ring
  have h1 : V ^ (2 * A₁) * V ^ (12 : ℕ) * mesh ≤ V⁻¹ * 𝔪 ^ (-D) := by
    have h2 : V ^ (2 * A₁) * V ^ (12 : ℕ) * V ^ (-Ag) ≤ V ^ (-(1 : ℝ) + -D) := by
      rw [← Real.rpow_natCast V 12, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
      push_cast
      linarith
    rw [Real.rpow_add hV0, Real.rpow_neg_one] at h2
    refine (mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.rpow_nonneg hV0.le _)
      (pow_nonneg hV0.le _))).trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith))
      (inv_nonneg.2 hV0.le)
  have h3 : 8 * C₁ ^ 2 * (1 / 𝔪 ^ 2) * V⁻¹ ≤ 1 / 3 := by
    have h4 : (1 : ℝ) / 𝔪 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ h𝔪1
    have h5 : 8 * C₁ ^ 2 * V⁻¹ ≤ 1 / 3 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
      linarith
    calc 8 * C₁ ^ 2 * (1 / 𝔪 ^ 2) * V⁻¹ = 8 * C₁ ^ 2 * V⁻¹ * (1 / 𝔪 ^ 2) := by ring
      _ ≤ 8 * C₁ ^ 2 * V⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ 1 / 3 := by rwa [mul_one]
  have hDm : 0 ≤ 𝔪 ^ (-D) := Real.rpow_nonneg h𝔪0.le _
  rw [e1, div_inv_eq_mul, mul_pow, e2]
  calc V ^ 2 * (8 * (1 / 𝔪 * mesh * (1 / 𝔪) * V ^ 2 * (C₁ ^ 2 * V ^ (2 * A₁))) * V ^ (8 : ℕ))
      = 8 * C₁ ^ 2 * (1 / 𝔪 ^ 2) * (V ^ (2 * A₁) * V ^ (12 : ℕ) * mesh) := by ring
    _ ≤ 8 * C₁ ^ 2 * (1 / 𝔪 ^ 2) * (V⁻¹ * 𝔪 ^ (-D)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8 * C₁ ^ 2 * (1 / 𝔪 ^ 2) * V⁻¹ * 𝔪 ^ (-D) := by ring
    _ ≤ 1 / 3 * 𝔪 ^ (-D) := mul_le_mul_of_nonneg_right h3 hDm
    _ = 𝔪 ^ (-D) / 3 := by ring

/-- The one-step errors summed over a stage: at most `𝔪^{−.01}` for a mesh `V^{−A_g}`,
`A_g ≥ 4(A₁ + 3)`. -/
private theorem td_rate_error (L₀ C₁ A₁ : ℝ) (hL₀ : 0 < L₀) (hC₁ : 0 < C₁) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ V mesh Ag : ℝ, 𝔪 ≤ V → 0 ≤ mesh → mesh ≤ V ^ (-Ag) →
      4 * (A₁ + 3) ≤ Ag →
      V * V ^ (-(4 : ℝ)) ≤ 𝔪 ^ (-(0.01 : ℝ)) ∧
      V * (2 * L₀ * (2 * (2 * (C₁ * V ^ A₁) * mesh ^ (1 / 4 : ℝ)))) ≤ 𝔪 ^ (-(0.01 : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop (8 * L₀ * C₁), Filter.eventually_ge_atTop (1 : ℝ)]
    with 𝔪 hC h𝔪1 V mesh Ag hV hm0 hm hAg
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV1 : 1 ≤ V := h𝔪1.trans hV
  have hV0 : 0 < V := by linarith
  have hneg : V ^ (-(1 : ℝ)) ≤ 𝔪 ^ (-(0.01 : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num))
  constructor
  · refine le_trans ?_ hneg
    nth_rewrite 1 [← Real.rpow_one V]
    rw [← Real.rpow_add hV0]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  · refine le_trans ?_ hneg
    have h1 : mesh ^ (1 / 4 : ℝ) ≤ V ^ (-(A₁ + 3)) := by
      refine (Real.rpow_le_rpow hm0 hm (by norm_num)).trans ?_
      rw [← Real.rpow_mul hV0.le]
      exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : V * V ^ A₁ * V ^ (-(A₁ + 3)) = V ^ (-(1 : ℝ)) * V⁻¹ := by
      nth_rewrite 1 [← Real.rpow_one V]
      rw [← Real.rpow_neg_one V, ← Real.rpow_add hV0, ← Real.rpow_add hV0, ← Real.rpow_add hV0]
      congr 1
      ring
    have hA : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
    calc V * (2 * L₀ * (2 * (2 * (C₁ * V ^ A₁) * mesh ^ (1 / 4 : ℝ)))) =
          8 * L₀ * C₁ * (V * V ^ A₁ * mesh ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 8 * L₀ * C₁ * (V * V ^ A₁ * V ^ (-(A₁ + 3))) := by gcongr
      _ = 8 * L₀ * C₁ * V⁻¹ * V ^ (-(1 : ℝ)) := by
          rw [h2]
          ring
      _ ≤ 1 * V ^ (-(1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
          rw [← div_eq_mul_inv, div_le_one hV0]
          exact hC.trans hV
      _ = V ^ (-(1 : ℝ)) := one_mul _

/-- There are at most `𝔪 + 1` extra widths, all in `[0, 1]`. -/
private theorem td_widths : ∀ᶠ 𝔪 : ℝ in Filter.atTop,
    ((trDriftProb_widths 𝔪).card : ℝ) ≤ 𝔪 + 1 ∧ ∀ v ∈ trDriftProb_widths 𝔪, 0 ≤ v ∧ v ≤ 1 := by
  filter_upwards [passDiagProb_count (l := 1)] with 𝔪 h
  constructor
  · have h1 : (trDriftProb_widths 𝔪).card ≤ (Finset.Icc (passDiagTests_low 𝔪) 0).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have h2 : (passDiagTests_list 1 (passDiagTests_low 𝔪)).length =
        (Finset.Icc (passDiagTests_low 𝔪) 0).card := by
      rw [passDiagTests_list_length, Int.card_Icc]
      congr 1
    rw [h2] at h
    have h3 : ((trDriftProb_widths 𝔪).card : ℝ) ≤
        ((Finset.Icc (passDiagTests_low 𝔪) 0).card : ℝ) + 1 := by exact_mod_cast h1
    linarith
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨(zpow_pos (by norm_num) e).le,
        zpow_le_one_of_nonpos₀ (by norm_num) (Finset.mem_Icc.1 he).2⟩

/-! ### The widths of the grid and the free root -/

/-- For large `𝔪` the widths of the dyadic grid from `v_lo` to `1` are among those of the tests. -/
private theorem td_grid (c₀ : ℝ) (hc₀ : 0 < c₀) : ∀ᶠ 𝔪 : ℝ in Filter.atTop, ∀ Y : ℝ, c₀ ≤ Y →
    ∀ v ∈ insert 0 (dyadGrid (trVlo 𝔪 Y) 1), v ∈ trDriftProb_widths 𝔪 := by
  filter_upwards [Filter.eventually_ge_atTop (2 / c₀ ^ 2), Filter.eventually_ge_atTop (2 : ℝ)]
    with 𝔪 hc h2 Y hY v hv
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  rcases hv with rfl | ⟨e, rfl, hlo, hhi⟩
  · exact Finset.mem_insert_self _ _
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩)
  · by_contra hlt
    unfold passDiagTests_low at hlt
    have h3 : (e : ℝ) < -(124 * Real.log 𝔪) := by
      have h4 : e < -⌈124 * Real.log 𝔪⌉ := not_le.1 hlt
      have h5 : (e : ℝ) < ((-⌈124 * Real.log 𝔪⌉ : ℤ) : ℝ) := by exact_mod_cast h4
      rw [Int.cast_neg] at h5
      linarith [Int.le_ceil (124 * Real.log 𝔪)]
    have h6 : (2 : ℝ) ^ e < Real.exp (-(62 * Real.log 𝔪)) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_lt_exp.2 ?_
      have h7 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have h8 : Real.exp (-(62 * Real.log 𝔪)) ≤ trVlo 𝔪 Y := by
      have h9 : Real.exp (-(62 * Real.log 𝔪)) =
          1 / 𝔪 * (1 / 𝔪 * Real.exp (-(60 * Real.log 𝔪))) := by
        have h10 : 1 / 𝔪 = Real.exp (-Real.log 𝔪) := by
          rw [Real.exp_neg, Real.exp_log h𝔪0, one_div]
        rw [h10, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have h11 : 1 / 𝔪 ≤ Y ^ 2 / 2 := by
        have h12 : c₀ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hc₀.le hY 2
        have h13 : 1 / 𝔪 ≤ c₀ ^ 2 / 2 := by
          rw [div_le_iff₀ (by positivity)] at hc
          rw [div_le_div_iff₀ h𝔪0 (by norm_num)]
          linarith
        linarith
      rw [h9]
      unfold trVlo remVar
      calc 1 / 𝔪 * (1 / 𝔪 * Real.exp (-(60 * Real.log 𝔪))) ≤
            Y ^ 2 / 2 * (1 / 𝔪 * Real.exp (-(60 * Real.log 𝔪))) :=
            mul_le_mul_of_nonneg_right h11 (by positivity)
        _ = Y ^ 2 * (1 / 𝔪 * Real.exp (-(60 * Real.log 𝔪))) / 2 := by ring
    linarith
  · by_contra hlt
    have h3 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at h3
    linarith

/-- The height function is at most `2 log 𝔪` for large `𝔪`. -/
private theorem td_height {𝔪 E : ℝ} (h𝔪 : 3 ≤ 𝔪) : heightFn 𝔪 E ≤ 2 * Real.log 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9]
  have h1 : Real.log (1 / (|E| + 1 / 𝔪)) ≤ Real.log 𝔪 := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ 𝔪 * |E| := by positivity
    have h2 : 𝔪 * (|E| + 1 / 𝔪) = 𝔪 * |E| + 1 := by field_simp
    linarith
  unfold heightFn
  have := max_le (by linarith : (0 : ℝ) ≤ Real.log 𝔪) h1
  linarith

/-! ### The tests -/

set_option maxHeartbeats 1000000 in
-- the choice of the constants, the failure bound and the drift share one context
/-- The primitive tests of §21.2: per stage a causal Borel test, with conditional failure at most
`𝔪^{−D_*}`, on which (21.8) [tr:drift] holds in integrated form at every node of the stage and at
the incoming state of the next join, for `v' = 0` and every `v'` of the grid while
`ω ≤ 𝔪^{.002}`, as long as the inputs (21.4) hold. The constant `C_E` is independent of
`A_b, B₀, D_*, L₀`. -/
theorem tr_drift (κ : ℝ) (hκ : 0 < κ ∧ κ < 4) (CP CI Cb ϑ : ℝ) (hCP : 0 < CP) (hCI : 0 < CI)
    (hCb : 0 < Cb) (hϑ : 0 < ϑ) : ∃ CE : ℝ, 0 < CE ∧
    ∀ Ab B₀ DS aρ L₀ : ℝ, 1 ≤ Ab → 32 ≤ B₀ → 0 < DS → 19 ≤ aρ → 1 ≤ L₀ → ∃ Ag 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, TsWindow κ 𝔟 E → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.MeshCond ((l : ℝ) ^ 2) Ag →
    ∀ (N : ℕ) (k : ℕ → ℕ), IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
      Set (GridSpace (Site l) n Ωs), TestCausalE T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, CorrAdapted k ℰ →
      ∀ j < N, MeasurableSet[gridPast (k (j + 1))] (T ℰ j) ∧
        Return.JointFailureBound (gridMeasure P) (gridPast (k j)) (T ℰ j)ᶜ (𝔪 ^ (-DS)) ∧
        ∀ ω ∈ T ℰ j,
          (∀ i, k j ≤ i → i ≤ k (j + 1) →
            TrInputs (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i) 𝔪 𝔟 CP CI Cb ϑ) →
          ∀ v ∈ insert 0 (dyadGrid (trVlo 𝔪 m.im) 1), ∀ i, k j ≤ i → i ≤ k (j + 1) →
            passiveWidth (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).β v ≤ 𝔪 ^ (0.002 : ℝ) →
            TrDrift (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j) (gridTime g) (k j) i 𝔪 CE v := by
  obtain ⟨c, C, hc, hC, hfree⟩ := ts_free κ hκ
  obtain ⟨CE, hCE, hnodes⟩ := td_nodeAll CP CI Cb ϑ c (2 * C) hCP hCI hCb hϑ hc (by positivity)
  refine ⟨max CE 3, lt_of_lt_of_le hCE (le_max_left _ _),
    fun Ab B₀ DS aρ L₀ hAb hB₀ hDS haρ hL₀ => ?_⟩
  obtain ⟨𝔪₁, hfree⟩ := hfree (B₀ + 1) Ab (by linarith) hAb
  obtain ⟨C₁, A₁, hC₁, hA₁, hnodes⟩ := hnodes Ab B₀ hAb (by linarith)
  have hL₀' : 0 < L₀ := by linarith
  have hC₀ : 0 < max 1 CI := lt_of_lt_of_le one_pos (le_max_left _ _)
  set D : ℝ := DS + 2 with hD
  have hD0 : 0 ≤ D := by linarith
  set Ag : ℝ := 4 * (18 + aρ + 2) + (1 + D) + (2 * A₁ + 13 + D) + 4 * (A₁ + 3) with hAg
  have hAg1 : 4 * (18 + aρ + 2) ≤ Ag := by linarith
  have hAg2 : 1 + D ≤ Ag := by linarith
  have hAg3 : 2 * A₁ + 13 + D ≤ Ag := by linarith
  have hAg4 : 4 * (A₁ + 3) ≤ Ag := by linarith
  refine ⟨Ag, ?_⟩
  obtain ⟨𝔪₀, h𝔪₀⟩ := Filter.eventually_atTop.1 (hnodes.and ((td_small hAb hϑ).and
    ((td_rate_prim D L₀ B₀ hD0 hL₀' (by linarith)).and ((td_rate_chaos D C₁ A₁ hD0).and
    ((td_rate_error L₀ C₁ A₁ hL₀' (by linarith)).and (td_widths.and ((td_grid c hc).and
    ((Filter.eventually_ge_atTop 𝔪₁).and ((Filter.eventually_ge_atTop (3 : ℝ)).and
    ((Filter.eventually_gt_atTop (2 * (1000 * max 1 CI))).and (Filter.eventually_ge_atTop
      (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)))))))))))))
  refine ⟨𝔪₀, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl hl32 hlB E hE m hm n Ωs _ P _ g hmesh N k hdiv ρ
  obtain ⟨hnode, hsmall, hrprim, hrchaos, hrerr, hwid, hgrid, h𝔪₁, h𝔪3, h𝔪C, h𝔪12⟩ :=
    h𝔪₀ 𝔪 h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  obtain ⟨h𝔟4, h𝔟1⟩ := hsmall 𝔟 h𝔟0 h𝔪𝔟
  have h𝔟lt : 𝔟 ^ (-ϑ) < 1 := by linarith
  -- the free root
  have hl7 : 𝔪 ^ 7 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  obtain ⟨-, hTs⟩ := hfree 𝔪 𝔟 h𝔪₁ h𝔟0 h𝔟2 h𝔪𝔟 l hl hl7 hlB E hE
  have hcube : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    refine (Real.rpow_le_rpow_of_exponent_le h𝔪1 (y := _) (z := 1) (by norm_num)).trans ?_
    rw [Real.rpow_one]
  obtain ⟨⟨-, hYlo, hYhi, -⟩, -⟩ := (hTs m hm).2 𝔪 hcube le_rfl m hm
  have hYlo' : c ≤ m.im := (le_mul_of_one_le_right hc.le (Defs_one_le_heightFn 𝔪 E)).trans hYlo
  have hYhi' : m.im ≤ 2 * C * Real.log 𝔪 := by
    refine hYhi.trans ((mul_le_mul_of_nonneg_left (td_height h𝔪3) hC.le).trans (le_of_eq ?_))
    ring
  have hY : 0 < m.im := hc.trans_le hYlo'
  -- the volume
  have hl2 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hl2
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪V
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := lt_of_lt_of_le one_pos hV1
  have hmesh0 : 0 ≤ g.mesh := (passDiagPath_time_step g 0).1.trans (passDiagPath_time_step g 0).2
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag) := hmesh
  have hk : StrictMono k := hdiv.1
  obtain ⟨hwcard, hw01⟩ := hwid
  refine ⟨trDriftProb_test E 𝔪 𝔟 ρ CP CI Cb ϑ m g k, td_test_causal E 𝔪 𝔟 ρ CP CI Cb ϑ m g k hk,
    fun ℰ hℰ j hj => ?_⟩
  have hs := hℰ.1
  obtain ⟨htimes, hlen⟩ := stb_stage (l := l) g hdiv hj h𝔟1.le h𝔪1 hl2
  have hjn : k (j + 1) ≤ n := (hk.monotone (Nat.succ_le_of_lt hj)).trans hdiv.2.1
  have hN : ∀ v, 0 ≤ v → v ≤ 1 → ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ), k j ≤ i →
      i < k (j + 1) → trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω i → ∃ ν₀ : Site l → ℂ,
      stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i = some ν₀ ∧
      TrDriftProb_Node (stageBaseE m.im ℰ ω (j + 1)) E 𝔪 m.im ρ ((l : ℝ) ^ 2)
        (1 / (1000 * max 1 CI)) (C₁ * ((l : ℝ) ^ 2) ^ A₁) CE v
        (gridX g (1 / 𝔪) i ω, gridTime g i) ν₀ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) :=
    fun v hv0 hv1 ω i h1 h2 hst => hnode 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l hl32 hlB m hYlo' hYhi' n Ωs g E aρ ℰ k
      hk hs haρ ω j i h1 h2 (htimes i h1 h2).1 (htimes i h1 h2).2.1 v hv0 hv1 hst
  -- the tests of one width
  have hone := fun v (hv : v ∈ trDriftProb_widths 𝔪) =>
    td_oneWidth P g k hk ℰ hℰ h𝔟lt h𝔪1 hY.ne' hV0
    hL₀' j hlen (hN v (hw01 v hv).1 (hw01 v hv).2)
  have hset : trDriftProb_test E 𝔪 𝔟 ρ CP CI Cb ϑ m g k ℰ j = ⋂ v : trDriftProb_widths 𝔪,
      {ω | StageTestOKE E 𝔪 𝔟 ρ m g ℰ k (trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v)
        [fun _ d => trDriftProb_obs v d] [fun _ d => trDriftProb_obs v d] (𝔪 ^ (-(0.01 : ℝ)))
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ω j} := by
    ext ω
    simp only [trDriftProb_test, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact MeasurableSet.iInter fun v => (hone v v.property).1
  · rw [hset, Set.compl_iInter]
    have hr0 : 0 ≤ 𝔪 ^ (-D) := Real.rpow_nonneg h𝔪0.le _
    have hU := stb_jfb_iUnion (r := fun _ : trDriftProb_widths 𝔪 => 𝔪 ^ (-D)) (fun _ => hr0)
      fun v => stb_jfb_le ?_ (hone v v.property).2
    · refine stb_jfb_le ?_ hU
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h1 : 𝔪 ^ (-D) * 𝔪 ^ (2 : ℕ) = 𝔪 ^ (-DS) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h𝔪0]
        congr 1
        rw [hD]
        push_cast
        ring
      rw [← h1, mul_comm]
      refine mul_le_mul_of_nonneg_left (hwcard.trans ?_) hr0
      nlinarith
    · have hd := stb_rate_draw (l := l) g (DS := D) h𝔪1 (h𝔪12.trans (le_self_pow₀ h𝔪1 two_ne_zero))
        h𝔪V hmesh' hAg2 hD0 (k j) (k (j + 1))
      have hp := hrprim ((l : ℝ) ^ 2) hV0.le (stb_l2_le h𝔪0 hlB)
      have hch := hrchaos ((l : ℝ) ^ 2) g.mesh Ag h𝔪V hmesh0 hmesh' hAg3
      have hca : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
      rw [hca] at hd ⊢
      linarith
  -- the drift on the tests
  intro ω hω hin v hv i hji hij hw
  have hvw := hgrid m.im hYlo' v hv
  obtain ⟨hv0, hv1⟩ := hw01 v hvw
  obtain ⟨hdraw, hprim, hchaos⟩ := hω v hvw
  have hβ : ∀ r, (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j r).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g r) := fun r => rfl
  have hβ0 : ∀ r, 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g r) := fun r =>
    mul_pos (pow_pos hY 2) (mul_pos (by positivity) (Real.exp_pos _))
  -- the node condition holds before the node `i`
  have hok : ∀ r, k j ≤ r → r < i → trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω r := by
    intro r h1 h2
    have h3 : r < k (j + 1) := h2.trans_le hij
    have hI := hin r h1 h3.le
    have hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j r).isSome := by
      by_contra hno
      have hnone : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j r = none := by
        simpa using hno
      have hy := hI.2.2.2.2.2.1 0
      have hy0 : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j r).y 0 = 0 := by
        change (((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j r).getD 0) 0 / (m.im : ℂ)).im = 0
        rw [hnone]
        simp
      rw [hy0, zero_sub, abs_neg, abs_one] at hy
      linarith
    have hwr : passiveWidth (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j r).β v ≤ 𝔪 ^ (0.002 : ℝ) := by
      refine le_trans ?_ hw
      unfold passiveWidth
      rw [hβ, hβ]
      have h4 : m.im ^ 2 * remVar (1 / 𝔪) (gridTime g i) ≤
          m.im ^ 2 * remVar (1 / 𝔪) (gridTime g r) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        unfold remVar
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (stb_time_mono g h2.le)))
          (by positivity)
      have h5 := div_le_div_of_nonneg_left hv0 (hβ0 i) h4
      linarith
    rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j r h1 h3] at hsome
    rw [stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω j r h1 h3] at hI hwr
    exact ⟨hsome, hI, hwr⟩
  have hib : i ≤ k j + stageStop (trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω) k j := by
    rcases Nat.eq_or_lt_of_le hji with h | h
    · omega
    · have h1 := (stepTestProb_lt_stop_iff (trDriftProb_stop E 𝔪 𝔟 ρ CP CI Cb ϑ m g ℰ k v ω) k j
        (r := i - 1 - k j) (by omega)).2 fun r' hr' => hok _ (by omega) (by omega)
      omega
  have hbound := hrerr ((l : ℝ) ^ 2) g.mesh Ag h𝔪V hmesh0 hmesh' hAg4
  exact td_drift g ℰ k hk ω hji hij hjn h𝔪1 hC₀ (h𝔪C.trans_le h𝔪V) hV1 rfl (by linarith)
    (hmesh'.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _)) hv0 hCE (le_max_left _ _)
    (le_max_right _ _)
    ((sub_le_sub_right (stb_time_mono g hij) _).trans hlen)
    (fun r h1 h2 => hN v hv0 hv1 ω r h1 (h2.trans_le hij) (hok r h1 h2))
    (fun r h1 h2 => hdraw r h1 (h2.trans_le hib) (h2.trans_le (hij.trans hjn)))
    (fun k₁ k₂ h1 h2 h3 => hprim _ (List.mem_singleton_self _) k₁ k₂ h1 h2 (h3.trans hib))
    (fun k₁ k₂ h1 h2 h3 => hchaos _ (List.mem_singleton_self _) k₁ k₂ h1 h2 (h3.trans hib))
    hbound.1 hbound.2

end Anderson2D.PathWarm
