module

public import AndersonEdge.Warm.PassBase
public import AndersonEdge.Warm.CleanNode
public import AndersonEdge.Warm.FreeFourth
public import Anderson2D.Stage.PassDiagNode
public import Anderson2D.Stage.PassDiagPath

/-!
# One step of the passive diagonals (§18.1)

The logarithm `log(p_{λ,x} + .01)`, `λ = 1 + v/β_s`, of a passive diagonal at a node of the clean
stage: polynomial derivative bounds along the continuation step (`edgePass_caps`), and the bounds of
its generator and bracket with the errors `u^{−.05}` (`edgePass_drift`). The observable reads
`G` and the field only, and `J₀/𝔪` does not depend on the mass scale, so the data of §17.2 and the
data of mass `1/(γY)` give the same quantities.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-! ### The data of the two mass scales -/

private theorem passStep_respHam (Z : Site l → ℝ) : respHam' (hopping l) Z = respHam Z := by
  simp only [respHam', respHam]

/-- The observable depends on `G` and the field only. -/
private theorem passStep_obs_congr {d d' : RespData l} (v : ℝ) (hG : d.G = d'.G) (hν : d.ν = d'.ν) :
    passDiagCaps_obs v d = passDiagCaps_obs v d' := by
  simp only [passDiagCaps_obs, wideG, RespData.y, hG, hν]

/-- The base data over the hopping matrix is the data of mass `1/(γY)`. -/
private theorem passStep_base (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    baseData (hopping l) E γ Y p ν = Anderson2D.Evol.clData E γ Y p ν := by
  simp only [baseData, Anderson2D.Evol.clData, passStep_respHam]

/-- The data of §17.2 and the base data have the same `G`, field and width. -/
private theorem passStep_same (E u γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (baseData (hopping l) E γ Y p ν).G = (clData E u γ Y p ν).G ∧
      (baseData (hopping l) E γ Y p ν).ν = (clData E u γ Y p ν).ν ∧
      (baseData (hopping l) E γ Y p ν).β = (clData E u γ Y p ν).β := by
  refine ⟨?_, rfl, rfl⟩
  simp only [baseData, clData, passStep_respHam]

private theorem passStep_obs (E u γ Y v : ℝ) (q : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    passDiagCaps_obs v (clData E u γ Y q ν) = passDiagCaps_obs v (baseData (hopping l) E γ Y q ν) :=
  passStep_obs_congr v (passStep_same E u γ Y q ν).1.symm (passStep_same E u γ Y q ν).2.1.symm

/-- `J₀/𝔪` agrees for two data with the same `C` and the same `𝔪c`. -/
private theorem passStep_J {d d' : RespData l} (hm : 0 < d.m) (hm' : 0 < d'.m) (hC : d'.C = d.C)
    (hmass : ∀ x, d'.m * d'.mass x = d.m * d.mass x) (h0 : ∀ x, 0 < d.mass x) :
    d'.J 0 / d'.m = d.J 0 / d.m := by
  have h3 := hm.ne'
  have h4 := hm'.ne'
  have hmass' : ∀ x, d'.mass x = d.m * d.mass x / d'.m := fun x => by
    rw [← hmass x]
    field_simp
  have e : ∀ a, ∑ b, d'.mass b * d'.rho a b ^ (2 * 0) * d'.D a b ^ 2 =
      d'.m / d.m * ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := (h0 a).ne'
    have h2 := (h0 b).ne'
    simp only [mul_zero, pow_zero, mul_one, RespData.D, hC, hmass']
    field_simp
  have hJ : d'.J 0 = d'.m / d.m * d.J 0 := by
    unfold RespData.J
    rw [Real.mul_iSup_of_nonneg (div_nonneg hm'.le hm.le)]
    exact iSup_congr e
  rw [hJ]
  field_simp

/-! ### The facts at a node -/

/-- At a node of the clean stage with `u` large the unscaled data has the inverse cap `4/min(1, c)`
and the field cap `V = L²`, and `u ≤ V`, `β_s^{−1} ≤ V` (§17.3). -/
private theorem passStep_node (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ u₀ : ℝ, 4000 / min 1 c ≤ u₀ ∧ 1 / c ^ 2 ≤ u₀ ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    (0 < γ ∧ c ≤ m.im ∧ u ≤ (L : ℝ) ^ 2 ∧ (remVar γ p.2)⁻¹ ≤ (L : ℝ) ^ 2) ∧
      InvBound (branchData (1 / γ) E γ (fun _ => ν₀) p) (4 / min 1 c) ∧
      FieldCap (branchData (1 / γ) E γ (fun _ => ν₀) p) ((L : ℝ) ^ 2) := by
  obtain ⟨uN, hN⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have t1 : 0 ≤ 4000 / min 1 c := by positivity
  have t2 : 0 ≤ 1 / c ^ 2 := by positivity
  have t3 : 0 ≤ 2 / c := by positivity
  refine ⟨max uN (4000 / min 1 c + 1 / c ^ 2 + 3 * C + 2 / c + 2),
    le_trans (by linarith) (le_max_right _ _), le_trans (by linarith) (le_max_right _ _), ?_⟩
  intro u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar
  have huN : uN ≤ u := (le_max_left _ _).trans hu
  have hu' := (le_max_right _ _).trans hu
  have hu2 : 2 ≤ u := by linarith
  have huC : 3 * C + 2 / c ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hγ : 0 < γ := h.base.1
  have hγu : γ * u ≤ 1 := h.base.2.1
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu1).trans hγu
  have h63 : u ^ 63 ≤ γ * (L : ℝ) ^ 2 := h.base.2.2.2.2.2.2.1
  have hu2V : u * u ≤ γ * (L : ℝ) ^ 2 := by
    refine le_trans ?_ h63
    rw [← sq]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have huuV : u * u ≤ (L : ℝ) ^ 2 := hu2V.trans (mul_le_of_le_one_left (sq_nonneg _) hγ1)
  have huV : u ≤ (L : ℝ) ^ 2 := (le_mul_of_one_le_left hu0.le hu1).trans huuV
  have huγ : u / γ ≤ (L : ℝ) ^ 2 := by
    rw [div_le_iff₀ hγ, mul_comm]
    exact (le_mul_of_one_le_left hu0.le hu1).trans hu2V
  have hri : (remVar γ p.2)⁻¹ ≤ (L : ℝ) ^ 2 := by
    have e : (remVar γ p.2)⁻¹ = Real.exp p.2 / γ := by
      rw [show remVar γ p.2 = γ * Real.exp (-p.2) from rfl, mul_inv, Real.exp_neg, inv_inv,
        div_eq_inv_mul]
    rw [e]
    refine (div_le_div_of_nonneg_right ?_ hγ.le).trans huγ
    exact (Real.exp_le_exp.2 hsT).trans_eq (Real.exp_log hu0)
  have hcY : c ≤ m.im := h.free.im_ge
  have hY0 : 0 < m.im := hc.trans_le hcY
  have hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ := hmar.1
  have hy0 : ∀ x, 0 < (ν₀ x).im := hroot.2.2
  obtain ⟨hst, hνp, -, hy, -⟩ := hN u γ 𝔟 huN L E m h p ν₀ hs0 hsT hmar
  obtain ⟨-, -, -, -, -, hinv, -⟩ := hst
  have hinvc : InvBound (Anderson2D.Evol.clData E γ m.im p ν₀) (4 / min 1 c) := by
    unfold branchCl at hinv
    simp only at hinv hνp
    rwa [hνp] at hinv
  have eQ : analyticQ (Anderson2D.Evol.clData E γ m.im p ν₀).G
        (Anderson2D.Evol.clData E γ m.im p ν₀).β =
      analyticQ (branchData (1 / γ) E γ (fun _ => ν₀) p).G
        (branchData (1 / γ) E γ (fun _ => ν₀) p).β := by
    have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0.ne'
    ext a b
    simp only [analyticQ, Anderson2D.Evol.clData, branchData, of_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    field_simp
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hylib : ∀ x, (Anderson2D.Evol.clData E γ m.im p ν₀).y x = (ν₀ x).im / m.im := fun x => by
    simp only [RespData.y, Anderson2D.Evol.clData, Complex.div_ofReal_im]
  have hh1 : 0 < (Anderson2D.Evol.clData E γ m.im p ν₀).h := by
    have e : (Anderson2D.Evol.clData E γ m.im p ν₀).h =
        m.im ^ 2 * remVar γ p.2 / (1 / (γ * m.im)) := by
      simp only [RespData.h, Anderson2D.Evol.clData]
    rw [e]
    positivity
  have eν : ∀ a, (branchData (1 / γ) E γ (fun _ => ν₀) p).ν a = ν₀ a := fun a => by
    simp only [branchData]
  have eyb : ∀ a, (branchData (1 / γ) E γ (fun _ => ν₀) p).y a = (ν₀ a).im := fun a => by
    simp only [RespData.y, branchData]
  have hh2 : 0 < (branchData (1 / γ) E γ (fun _ => ν₀) p).h := by
    have e : (branchData (1 / γ) E γ (fun _ => ν₀) p).h = remVar γ p.2 / (1 / γ) := by
      simp only [RespData.h, branchData]
    rw [e]
    positivity
  refine ⟨⟨hγ, hcY, huV, hri⟩, ?_, fun a => ?_⟩
  · rw [invBound_iff_opNormLe _ _ hh2 (fun x => by rw [eyb]; exact hy0 x), ← eQ,
      ← invBound_iff_opNormLe _ _ hh1 (fun x => by rw [hylib]; exact div_pos (hy0 x) hY0)]
    exact hinvc
  · rw [eν, eyb]
    have hsup : supNorm (fun x => (clData E u γ m.im p ν₀).ν x - m / (m.im : ℂ)) ≤ 1 / 8 :=
      hmar.2.1
    have hpt : ‖ν₀ a / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 8 := by
      have h1 := le_trans (le_ciSup
        (f := fun x => ‖(clData E u γ m.im p ν₀).ν x - m / (m.im : ℂ)‖)
        (Set.finite_range _).bddAbove a) hsup
      simpa only [clData] using h1
    have hnorm : ‖ν₀ a - m‖ ≤ m.im / 8 := by
      have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY0.ne'
      have e : ν₀ a - m = (m.im : ℂ) * (ν₀ a / (m.im : ℂ) - m / (m.im : ℂ)) := by field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
      have := mul_le_mul_of_nonneg_left hpt hY0.le
      linarith
    have hm : ‖m‖ ≤ C * (2 + Real.log u) + m.im := by
      refine (Complex.norm_le_abs_re_add_abs_im m).trans (add_le_add h.free.re_le ?_)
      rw [abs_of_pos hY0]
    have hlog : Real.log u ≤ u := Real.log_le_self hu0.le
    have h1 : ‖ν₀ a‖ ≤ ‖m‖ + m.im / 8 := by
      have := norm_le_norm_add_norm_sub' (ν₀ a) m
      linarith
    have h2 : 1 / (ν₀ a).im ≤ 2 / c := by
      have h3 := (hy a).1
      have e : (clData E u γ m.im p ν₀).y a = (ν₀ a).im / m.im := by
        simp only [RespData.y, clData, Complex.div_ofReal_im]
      rw [e, le_div_iff₀ hY0] at h3
      rw [div_le_div_iff₀ (hy0 a) hc]
      linarith
    have h3 : ‖ν₀ a‖ ≤ 3 * C * u := by
      have h4 : C * (2 + Real.log u) ≤ C * (2 * u) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
      have h5 : m.im + m.im / 8 ≤ C * u := by
        have h6 : m.im ≤ C := h.free.im_le
        have : C * 2 ≤ C * u := mul_le_mul_of_nonneg_left hu2 hC.le
        linarith
      linarith
    have h6 : 2 / c ≤ 2 / c * u := le_mul_of_one_le_right t3 hu1
    have h7 : (3 * C + 2 / c) * u ≤ u * u := mul_le_mul_of_nonneg_right huC hu0.le
    linarith

/-! ### The three statements -/

/-- The observable `log(p_{λ,x} + .01)`, `λ = 1 + v/β_s`, along the continuation step (§18.1): for
`0 ≤ v ≤ 1` its entries are `C³` on the step ball with derivatives at most `C₁V^{A₁}`, `V = L²`. -/
theorem edgePass_caps (c C Ab B₀ aρ : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ u₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let V := (L : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    let W : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / C₁ * V ^ (-A₁)}
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ a b : Site L,
      ContDiffOn ℝ 3 (fun q => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v) ν₀ q a b) W ∧
      ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j
        (fun q' => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v) ν₀ q' a b) q‖ ≤
          C₁ * V ^ A₁ := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hm1]
    linarith [min_le_left 1 c]
  obtain ⟨uN, hNc, hNc2, hN⟩ := passStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := contStep_branch (4 / min 1 c) hCa
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 ^ 36 * (Cd + 16) ^ 64 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 1000 * (4 / min 1 c) + K + 1 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 18 + aρ + (A + 2) * (64 : ℕ) := ⟨_, rfl⟩
  have hAm : 0 ≤ (A + 2) * (64 : ℕ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hC₁a : 1000 * (4 / min 1 c) ≤ C₁ := by rw [hC₁]; linarith
  have hC₁b : K ≤ C₁ := by rw [hC₁]; linarith
  have hC₁c : 1000 ≤ C₁ := le_trans (by linarith) hC₁a
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨C₁, A₁, uN, by linarith, by rw [hA₁]; linarith,
    fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar => ?_⟩
  intro V ρ W v hv0 hv1 a b
  obtain ⟨⟨hγ, hcY, huV, hri⟩, hinvb, hcap⟩ := hN u γ 𝔟 hu L E m h p ν₀ hs0 hsT hmar
  have hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ := hmar.1
  have hY0 : 0 < m.im := hc.trans_le hcY
  have hVc : 4000 / min 1 c ≤ V := (hNc.trans hu).trans huV
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ 4000 / min 1 c := by
      rw [le_div_iff₀ hm1]
      linarith [min_le_left 1 c]
    exact h1.trans hVc
  have hV0 : 0 < V := by linarith
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hV0 _
  have hρV : ρ ≤ V⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hρle : ρ ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) := by
    calc ρ ≤ V ^ ((-1 : ℝ) + (-18 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      _ = V ^ (-1 : ℝ) * V ^ (-18 : ℝ) := Real.rpow_add hV0 _ _
      _ ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hV0.le _)
        have e : 1 / (1000 * (4 / min 1 c)) = min 1 c / 4000 := by
          field_simp
          ring
        rw [Real.rpow_neg_one, e]
        rw [div_le_iff₀ hm1] at hVc
        rw [inv_le_iff_one_le_mul₀ hV0]
        linarith
  obtain ⟨⟨-, hνc, hνr⟩, -, -, hstep, -, hder⟩ :=
    hbr L E γ V ρ p ν₀ hγ le_rfl hri hroot hinvb hcap hρ0 hρle
  obtain ⟨ν, hν⟩ : ∃ ν : (Site L → ℝ) × ℝ → Site L → ℂ,
      ν = fun q => (contStep E γ ρ q ν₀).getD 0 := ⟨_, rfl⟩
  rw [← hν] at hνc hνr hstep hder
  have hr : 1 / C₁ * V ^ (-A₁) ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ := by
    change _ ≤ 1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * V ^ (-aρ)
    rw [mul_assoc, ← Real.rpow_add hV0]
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity) hC₁a)
      (Real.rpow_le_rpow_of_exponent_le hV1 (by rw [hA₁]; linarith)) (Real.rpow_nonneg hV0.le _)
      (by positivity)
  have hr1 : 1 / C₁ * V ^ (-A₁) ≤ 1 / 1000 := by
    have h1 : V ^ (-A₁) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hV1 (by rw [hA₁]; linarith)
    calc 1 / C₁ * V ^ (-A₁) ≤ 1 / 1000 * 1 :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hC₁c) h1
            (Real.rpow_nonneg hV0.le _) (by norm_num)
      _ = 1 / 1000 := mul_one _
  have hWo : IsOpen W := (be_W p (1 / C₁ * V ^ (-A₁))).1
  have hWU : W ⊆ {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / min 1 c)) * V ^ (-18 : ℝ) * ρ} := fun q hq => lt_of_lt_of_le hq hr
  have hds : ∀ q ∈ W, ‖q.1 - p.1‖ < 1 / 2 ∧ |q.2 - p.2| < 1 / 2 := fun q hq => by
    have h1 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / 1000 := lt_of_lt_of_le hq hr1
    have h2 := norm_nonneg (q.1 - p.1)
    have h3 := abs_nonneg (q.2 - p.2)
    constructor <;> linarith
  have hbW : IsBranch' (hopping L) E γ ν W := by
    refine ⟨hWo, hνc.mono hWU, fun q hq => ?_⟩
    rw [passStep_respHam]
    exact hνr q (hWU hq)
  have hbD : ∀ (N : ℝ) (ν' : (Site L → ℝ) × ℝ → Site L → ℂ) (q),
      branchData' (hopping L) N E γ ν' q = branchData N E γ ν' q := fun N ν' q => by
    simp only [branchData', branchData, passStep_respHam]
  have hroot' : IsPositiveRoot (respHam' (hopping L) p.1) E (remVar γ p.2) ν₀ := by
    rw [passStep_respHam]
    exact hroot
  have hcap' : FieldCap (branchData' (hopping L) (1 / γ) E γ (fun _ => ν₀) p) V := by
    rw [hbD]
    exact hcap
  obtain ⟨hP, -⟩ := be_prim (H0 := hopping L) (p := p) (ν := ν) (U := W)
    Anderson2D.Probe.realSym_hopping hγ le_rfl hri hroot' hcap' hρV hCd hA hbW
    (fun q hq => (hds q hq).2) (fun q hq x => (hstep q (hWU hq)).2 x)
    (fun q hq j hj => by
      refine ⟨(hder q (hWU hq) j hj).1, fun a b => ?_⟩
      simp only [hbD]
      exact (hder q (hWU hq) j hj).2 a b)
  have hvV : v / m.im ^ 2 ≤ V := by
    have h1 : v / m.im ^ 2 ≤ 1 / c ^ 2 :=
      div_le_div₀ zero_le_one hv1 (by positivity) (pow_le_pow_left₀ hc.le hcY 2)
    exact h1.trans ((hNc2.trans hu).trans huV)
  have hcp := passDiagCaps_cap_obs hP Anderson2D.Probe.realSym_hopping
    (by rw [stb_card]) (N := 1 / γ) (v' := v / m.im ^ 2)
    (div_nonneg hv0 (sq_nonneg _)) hvV (p := p)
    (fun q hq => (hds q hq).1.le.trans (by norm_num)) a b
  have e : ∀ q ∈ W, comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v) ν₀ q a b =
      passDiagCaps_obs (v / m.im ^ 2) (branchData' (hopping L) (1 / γ) E γ ν q) a b := by
    intro q hq
    have h1 := passDiagCaps_obs_scale (H0 := hopping L) Anderson2D.Probe.realSym_hopping hγ (1 / γ)
      hY0 q (ν q) hv0 (hbW.2.2 q hq)
    have h2 : comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v) ν₀ q =
        passDiagCaps_obs v (clData E u γ m.im q (ν q)) := by
      rw [hν]
      rfl
    rw [h2, passStep_obs, h1]
    rfl
  have hbound : (10 : ℝ) ^ 36 * ((Cd + 16) * V ^ (A + 2)) ^ 64 ≤ C₁ * V ^ A₁ := by
    rw [mul_pow, ← Real.rpow_mul_natCast hV0.le, ← mul_assoc, ← hK]
    exact mul_le_mul hC₁b (Real.rpow_le_rpow_of_exponent_le hV1 (by rw [hA₁]; linarith))
      (Real.rpow_nonneg hV0.le _) hC₁0.le
  refine ⟨hcp.2.1.congr e, fun q hq j hj => ?_⟩
  have heq : (fun q' => comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v) ν₀ q' a b)
      =ᶠ[nhds q] fun q' =>
        passDiagCaps_obs (v / m.im ^ 2) (branchData' (hopping L) (1 / γ) E γ ν q') a b :=
    Filter.eventually_of_mem (hWo.mem_nhds hq) e
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hcp.2.2 q hq j (Finset.mem_Icc.mp hj).2).trans hbound

/-- The error of the logarithmic drift of §18.1 at `ε = u^{−.99}` is at most `u^{−.06}` for large
`u`. -/
theorem edgePass_rate (P : ℝ) (hP : 1 ≤ P) : ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u →
    passDiagNode_err u P (u ^ (-(0.99 : ℝ))) ≤ u ^ (-(0.06 : ℝ)) := by
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have hPP : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
  have hB : 1 ≤ 44 * P ^ 3 := by linarith
  refine ⟨(44 * P ^ 3) ^ (167 : ℕ), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (one_le_pow₀ hB).trans hu
  have hu0 : 0 < u := by linarith
  have h6 : 44 * P ^ 3 ≤ u ^ (0.006 : ℝ) := by
    calc 44 * P ^ 3 = (44 * P ^ 3) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (44 * P ^ 3) ^ (((167 : ℕ) : ℝ) * 0.006) :=
          Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
      _ = ((44 * P ^ 3) ^ (167 : ℕ)) ^ (0.006 : ℝ) := Real.rpow_natCast_mul (by positivity) _ _
      _ ≤ u ^ (0.006 : ℝ) := Real.rpow_le_rpow (by positivity) hu (by norm_num)
  have key : ∀ K δ : ℝ, 0.006 ≤ δ → 4 * K ≤ 44 * P ^ 3 →
      K * u ^ (-(0.06 + δ)) ≤ u ^ (-(0.06 : ℝ)) / 4 := by
    intro K δ hδ hK
    have h1 : 4 * K ≤ u ^ δ := hK.trans (h6.trans (Real.rpow_le_rpow_of_exponent_le hu1 hδ))
    have h2 : u ^ (-(0.06 + δ)) * u ^ δ = u ^ (-(0.06 : ℝ)) := by
      rw [← Real.rpow_add hu0]
      ring_nf
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu0.le (-(0.06 + δ)))
    rw [h2] at h3
    linarith
  have hs : Real.sqrt (u ^ (-(0.99 : ℝ))) = u ^ (-(0.495 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    norm_num
  have h1 : (1 + Real.log u) * Real.sqrt (u ^ (-(0.99 : ℝ))) ≤ u ^ (-(0.06 : ℝ)) / 4 := by
    have hlog : Real.log u ≤ u ^ (0.1 : ℝ) / 0.1 := Real.log_le_rpow_div hu0.le (by norm_num)
    have h01 : 1 ≤ u ^ (0.1 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have h11 : 1 + Real.log u ≤ 11 * u ^ (0.1 : ℝ) := by
      have e : u ^ (0.1 : ℝ) / 0.1 = 10 * u ^ (0.1 : ℝ) := by ring
      linarith
    have e : 11 * u ^ (0.1 : ℝ) * u ^ (-(0.495 : ℝ)) = 11 * u ^ (-(0.06 + 0.335 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hu0]
      norm_num
    rw [hs]
    refine (mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [e]
    exact key 11 0.335 (by norm_num) (by linarith)
  have h2 : Real.sqrt (u ^ (-(0.99 : ℝ)) * P) ≤ u ^ (-(0.06 : ℝ)) / 4 := by
    have hsP : Real.sqrt P ≤ P := by
      rw [Real.sqrt_le_left (by linarith)]
      exact le_self_pow₀ hP two_ne_zero
    have e : u ^ (-(0.495 : ℝ)) = u ^ (-(0.06 + 0.435 : ℝ)) := by norm_num
    rw [Real.sqrt_mul (Real.rpow_nonneg hu0.le _), hs]
    refine (mul_le_mul_of_nonneg_left hsP (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [mul_comm, e]
    exact key P 0.435 (by norm_num) (by linarith)
  have h3 : u ^ (-(0.99 : ℝ)) ≤ u ^ (-(0.06 : ℝ)) / 4 := by
    have e : u ^ (-(0.99 : ℝ)) = 1 * u ^ (-(0.06 + 0.93 : ℝ)) := by
      rw [one_mul]
      norm_num
    rw [e]
    exact key 1 0.93 (by norm_num) (by linarith)
  have h4 : P ^ 3 * (u ^ (-(0.99 : ℝ))) ^ (1 / 15 : ℝ) ≤ u ^ (-(0.06 : ℝ)) / 4 := by
    have e : (u ^ (-(0.99 : ℝ))) ^ (1 / 15 : ℝ) = u ^ (-(0.06 + 0.006 : ℝ)) := by
      rw [← Real.rpow_mul hu0.le]
      norm_num
    rw [e]
    exact key (P ^ 3) 0.006 le_rfl (by linarith)
  unfold passDiagNode_err
  linarith

/-- The logarithm `log(p_{λ,x} + .01)`, `λ = 1 + v/β_s`, at a node (§18.1): with `p_{λ,x} ≤ P_v` and
all passive diagonals at most `P`, the generator is at most `(λ − 1)λ^{−3/2}√P_v + u^{−.05}` and the
bracket is at most `u^{−.05}`. -/
theorem edgePass_drift (c C Ab B₀ aρ P : ℝ) (hc : 0 < c) (hC : 0 < C) (hAb : 1 ≤ Ab)
    (hB₀ : 40 < B₀) (haρ : 19 ≤ aρ) (hP : 1 ≤ P) :
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u →
    ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ), EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ), 0 ≤ p.2 → p.2 ≤ Real.log u →
    comparisonNode_margin E u γ c m p ν₀ →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let d := clData E u γ m.im p ν₀
    d.J 0 / d.m ≤ u ^ (-(0.99 : ℝ)) → PassiveDiagLine d P → ∀ v Pv : ℝ, 0 ≤ v → Pv ≤ P →
    let lam := wideLam d v
    let F := comparisonNode_fn E u γ m.im ρ (passDiagCaps_obs v) ν₀
    (∀ z, (passiveN d.C lam z z).re / (d.m * d.mass z) ≤ Pv) → ∀ x : Site L,
      (genM γ F p x x).re ≤ (lam - 1) / lam * Real.sqrt (Pv / lam) + u ^ (-(0.05 : ℝ)) ∧
      ∑ y, ‖noiseM γ F p y x x‖ ^ 2 ≤ u ^ (-(0.05 : ℝ)) := by
  have hm1 : 0 < min 1 c := lt_min one_pos hc
  have hCa : 1 ≤ 4 / min 1 c := by
    rw [le_div_iff₀ hm1]
    linarith [min_le_left 1 c]
  obtain ⟨uN, hN⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cst, hCst, hB⟩ :=
    passDiagCaps_obs_bounds (4 / min 1 c) (4 * B₀ + 10) hCa (by linarith)
  obtain ⟨uR, hR⟩ := edgePass_rate P hP
  refine ⟨max uN (max uR (max (Cst ^ (100 : ℕ)) 2)),
    fun u γ 𝔟 hu L _ E m h p ν₀ hs0 hsT hmar => ?_⟩
  intro ρ d hJ hpas v Pv hv hPvP lam F hPv x
  have huN : uN ≤ u := (le_max_left _ _).trans hu
  have huR : uR ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huC : Cst ^ (100 : ℕ) ≤ u :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu
  have hu2 : 2 ≤ u :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hroot : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀ := hmar.1
  obtain ⟨hst, hνp, -⟩ := hN u γ 𝔟 huN L E m h p ν₀ hs0 hsT hmar
  obtain ⟨hγ, hY, -, ⟨hUo, hνc, hνr⟩, hpU, hinv, hps⟩ := hst
  obtain ⟨ν, hν⟩ : ∃ ν : (Site L → ℝ) × ℝ → Site L → ℂ,
      ν = fun q => (contStep E γ ρ q ν₀).getD 0 := ⟨_, rfl⟩
  have hνp' : ν p = ν₀ := by
    rw [hν]
    exact hνp
  have hbr : IsBranch' (hopping L) E γ ν {q : (Site L → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / min 1 c)) * ((L : ℝ) ^ 2) ^ (-18 : ℝ) * ρ} := by
    rw [hν]
    refine ⟨hUo, hνc, fun q hq => ?_⟩
    rw [passStep_respHam]
    exact hνr q hq
  have hbase : baseBranch (hopping L) E γ m.im ν p = baseData (hopping L) E γ m.im p ν₀ := by
    unfold baseBranch
    rw [hνp']
  have hcl : branchCl E γ m.im ν p = baseBranch (hopping L) E γ m.im ν p := by
    unfold branchCl baseBranch
    rw [passStep_base]
  have hinv' : InvBound (baseBranch (hopping L) E γ m.im ν p) (4 / min 1 c) := by
    rw [← hcl, hν]
    exact hinv
  have hps' : PolySize (baseBranch (hopping L) E γ m.im ν p) u (4 * B₀ + 10) := by
    rw [← hcl, hν]
    exact hps
  obtain ⟨b, hb⟩ : ∃ b : RespData L, b = baseData (hopping L) E γ m.im p ν₀ := ⟨_, rfl⟩
  rw [← hb] at hbase
  have hG : b.G = d.G := by
    rw [hb]
    exact (passStep_same E u γ m.im p ν₀).1
  have hνe : b.ν = d.ν := by
    rw [hb]
    exact (passStep_same E u γ m.im p ν₀).2.1
  have hβ : b.β = d.β := by
    rw [hb]
    exact (passStep_same E u γ m.im p ν₀).2.2
  have hbm0 : 0 < b.m := by
    rw [hb]
    change 0 < 1 / (γ * m.im)
    positivity
  have hdm0 : 0 < d.m := by
    change 0 < u / m.im
    positivity
  have hC' : b.C = d.C := by
    ext i j
    simp only [RespData.C, RespData.y, of_apply, hG, hνe, hβ]
  have hmm : ∀ z, b.m * b.mass z = d.m * d.mass z := by
    intro z
    have h1 := hbm0.ne'
    have h2 := hdm0.ne'
    simp only [RespData.mass, RespData.h, RespData.y, hνe, hβ]
    field_simp
  have hmass0 : ∀ z, 0 < d.mass z := by
    intro z
    have h1 : 0 < d.y z := by
      have e : d.y z = (ν₀ z).im / m.im := by
        simp only [d, RespData.y, clData, Complex.div_ofReal_im]
      rw [e]
      exact div_pos (hroot.2.2 z) hY
    have h2 : 0 < d.β := by
      change 0 < m.im ^ 2 * remVar γ p.2
      exact mul_pos (pow_pos hY 2) (mul_pos hγ (Real.exp_pos _))
    exact mul_pos (div_pos h2 hdm0) (pow_pos h1 2)
  have hlam : wideLam b v = lam := by
    change 1 + v / b.β = 1 + v / d.β
    rw [hβ]
  have hJ' : b.J 0 / b.m = d.J 0 / d.m := passStep_J hdm0 hbm0 hC' hmm hmass0
  have hbJ : b.J 0 ≤ b.m := by
    have h1 : b.J 0 / b.m ≤ 1 := by
      rw [hJ']
      exact hJ.trans (Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by norm_num))
    rwa [div_le_one hbm0] at h1
  have hres := hB L (hopping L) E γ m.im u v Pv P ν _ p Anderson2D.Probe.realSym_hopping hγ hY hu1
    hbr hpU hv hinv' hps' (by rw [hbase]; exact hbJ) hP
    (fun w hw z => by
      rw [hbase, hC', hmm z]
      exact hpas w hw z)
    (fun z => by
      rw [hbase, hlam, hC', hmm z]
      exact hPv z) x
  obtain ⟨h1, h2, -⟩ := hres
  rw [hbase, hlam, hJ'] at h1
  rw [hbase, hJ'] at h2
  have eF : (fun p' => F p' x x) =
      fun q => passDiagCaps_obs v (baseBranch (hopping L) E γ m.im ν q) x x := by
    funext q
    have e : F q = passDiagCaps_obs v (clData E u γ m.im q (ν q)) := by
      rw [hν]
      rfl
    rw [e, passStep_obs]
    rfl
  have hε0 : 0 ≤ d.J 0 / d.m := by
    refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun c' _ => ?_) hdm0.le
    exact mul_nonneg (mul_nonneg (hmass0 c').le (by simp)) (sq_nonneg _)
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hL : 0 ≤ 1 + Real.log u := by
    have := Real.log_nonneg hu1.le
    linarith
  have herr : (1 + Real.log u) * Real.sqrt (d.J 0 / d.m) + Real.sqrt (d.J 0 / d.m * Pv) +
      d.J 0 / d.m + P ^ 3 * (d.J 0 / d.m) ^ (1 / 15 : ℝ) ≤
      passDiagNode_err u P (u ^ (-(0.99 : ℝ))) := by
    unfold passDiagNode_err
    have e1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) hL
    have e2 : Real.sqrt (d.J 0 / d.m * Pv) ≤ Real.sqrt (u ^ (-(0.99 : ℝ)) * P) :=
      Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hPvP hε0).trans
        (mul_le_mul_of_nonneg_right hJ hP0))
    have e3 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hε0 hJ (by norm_num : (0 : ℝ) ≤ 1 / 15)) (pow_nonneg hP0 3)
    linarith
  have hn1 : 0 ≤ (1 + Real.log u) * Real.sqrt (d.J 0 / d.m) := mul_nonneg hL (Real.sqrt_nonneg _)
  have hn2 : 0 ≤ Real.sqrt (d.J 0 / d.m * Pv) := Real.sqrt_nonneg _
  have hn3 : 0 ≤ P ^ 3 * (d.J 0 / d.m) ^ (1 / 15 : ℝ) :=
    mul_nonneg (pow_nonneg hP0 3) (Real.rpow_nonneg hε0 _)
  have hfin : Cst * passDiagNode_err u P (u ^ (-(0.99 : ℝ))) ≤ u ^ (-(0.05 : ℝ)) := by
    have h3 : Cst ≤ u ^ (0.01 : ℝ) := by
      calc Cst = (Cst ^ (100 : ℕ)) ^ (((100 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hCst.le (by norm_num)).symm
        _ ≤ u ^ (((100 : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg hCst.le _) huC (by positivity)
        _ = u ^ (0.01 : ℝ) := by norm_num
    have h4 : 0 ≤ passDiagNode_err u P (u ^ (-(0.99 : ℝ))) := by linarith
    calc Cst * passDiagNode_err u P (u ^ (-(0.99 : ℝ)))
        ≤ u ^ (0.01 : ℝ) * u ^ (-(0.06 : ℝ)) :=
          mul_le_mul h3 (hR u huR) h4 (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-(0.05 : ℝ)) := by
          rw [← Real.rpow_add hu0]
          norm_num
  refine ⟨?_, ?_⟩
  · change (gen γ (fun p' => F p' x x) p).re ≤ _
    rw [eF]
    exact h1.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left herr hCst.le).trans hfin))
  · have e : ∀ y, noiseM γ F p y x x = noiseCoef γ (fun p' => F p' x x) p y := fun _ => rfl
    simp only [e, eF]
    refine h2.trans ((mul_le_mul_of_nonneg_left ?_ hCst.le).trans hfin)
    linarith

end AndersonEdge
