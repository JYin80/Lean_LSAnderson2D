module

public import Anderson2D.Evol.LowDecay

/-!
# Steps of the improvement of the non-column tests of §13.8

Tools for the improvement of the scalar and comparison tests of §13.8 with the levels as
parameters: the bounds (13.23) and (13.19) on the drift and the bracket of `Z'_i` at a node
passing the state tests at column levels `L_b, H_b, U_b`, the pathwise closing of `ν̃`, of `Z'`
and of the two sums of (13.7) before an arbitrary stop, the site maxima of the martingale and
chaos parts of `ν̃/Y` and `Z'` stopped at an arbitrary stopping index, and the arithmetic of the
column levels of §13.8 up to `T = Y³`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Elementary bounds -/

/-- A logarithm below a power: `1 + log Y ≤ (1 + 1/a)Y^a` for `Y ≥ 1`, `a > 0`. -/
theorem lowImproveSteps_logLe {Y a : ℝ} (hY : 1 ≤ Y) (ha : 0 < a) :
    1 + Real.log Y ≤ (1 + 1 / a) * Y ^ a := by
  have hY0 : 0 ≤ Y := by linarith
  have h1 : Real.log Y ≤ Y ^ a / a := Real.log_le_rpow_div hY0 ha
  have h2 : 1 ≤ Y ^ a := Real.one_le_rpow hY ha.le
  have e : (1 + 1 / a) * Y ^ a = Y ^ a + Y ^ a / a := by ring
  rw [e]
  linarith

/-- Powers beat powers of a logarithm: for `a < b`, `C Y^a (1 + log Y)^k ≤ Y^b` for all large
`Y`. -/
theorem lowImproveSteps_eventually {a b : ℝ} (hab : a < b) (C : ℝ) (k : ℕ) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → C * Y ^ a * (1 + Real.log Y) ^ k ≤ Y ^ b := by
  set ε : ℝ := (b - a) / (2 * ((k : ℝ) + 1)) with hε
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := by rw [hε]; exact div_pos (by linarith) (by positivity)
  have hkε : a + k * ε < b := by
    have e : (k : ℝ) * ε = (b - a) * ((k : ℝ) / (2 * ((k : ℝ) + 1))) := by
      rw [hε]; field_simp
    have h1 : (k : ℝ) / (2 * ((k : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h2 : (b - a) * ((k : ℝ) / (2 * ((k : ℝ) + 1))) < (b - a) * 1 :=
      mul_lt_mul_of_pos_left h1 (by linarith)
    linarith
  obtain ⟨Y₀, hY₀, h⟩ := typicalImproveSteps_eventually hkε (max C 0 * (1 + 1 / ε) ^ k)
  refine ⟨Y₀, hY₀, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := hY₀.trans hY
  have hY0 : 0 < Y := by linarith
  have hl0 : 0 ≤ 1 + Real.log Y := by linarith [Real.log_nonneg hY1]
  have hlog : (1 + Real.log Y) ^ k ≤ ((1 + 1 / ε) * Y ^ ε) ^ k :=
    pow_le_pow_left₀ hl0 (lowImproveSteps_logLe hY1 hε0) k
  have e : ((1 + 1 / ε) * Y ^ ε) ^ k = (1 + 1 / ε) ^ k * Y ^ (k * ε) := by
    rw [mul_pow, ← Real.rpow_natCast (Y ^ ε), ← Real.rpow_mul hY0.le, mul_comm ε]
  have hYa : 0 ≤ Y ^ a := (Real.rpow_pos_of_pos hY0 a).le
  have hC : C * Y ^ a * (1 + Real.log Y) ^ k ≤ max C 0 * Y ^ a * (1 + Real.log Y) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hYa)
      (pow_nonneg hl0 k)
  refine hC.trans ((mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (le_max_right _ _) hYa)).trans (le_of_eq_of_le ?_ (h Y hY)))
  rw [e, Real.rpow_add hY0]
  ring

/-- A Gaussian tail with a squared logarithm beats the polynomial factors:
`B𝔪^A exp(−Y(log Y)²/K) ≤ 𝔪^{−D}` once `Y` is large and `log 𝔪 ≤ Y/c`. -/
theorem lowImproveSteps_logTail {K B A D c : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ 𝔪 : ℝ, 1 ≤ 𝔪 → Real.log 𝔪 ≤ Y / c →
      B * 𝔪 ^ A * Real.exp (-(Y * Real.log Y ^ 2 / K)) ≤ 𝔪 ^ (-D) := by
  set M : ℝ := K * ((A + D) / c + B + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max 1 (Real.exp (Real.sqrt M)), le_max_left _ _, fun Y hY 𝔪 h𝔪 hlog => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hY0 : 0 < Y := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlY : Real.sqrt M ≤ Real.log Y := by
    rw [← Real.log_exp (Real.sqrt M)]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hY)
  have hl2 : M ≤ Real.log Y ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg M) hlY 2
    rwa [Real.sq_sqrt hM0] at h
  have hpos : 0 ≤ (A + D) / c + B + 1 := by positivity
  have h3 : Y * ((A + D) / c + B + 1) ≤ Y * Real.log Y ^ 2 / K := by
    rw [le_div_iff₀ hK]
    have := mul_le_mul_of_nonneg_left hl2 hY0.le
    rw [hM] at this
    nlinarith
  have e : Y * ((A + D) / c + B + 1) = (B + 1) * Y + A * (Y / c) + D * (Y / c) := by
    field_simp
    ring
  rw [Real.rpow_def_of_pos h𝔪0, Real.rpow_def_of_pos h𝔪0]
  have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪
  have hlA : Real.log 𝔪 * A ≤ A * (Y / c) := by nlinarith
  have hlD : -(D * (Y / c)) ≤ Real.log 𝔪 * -D := by nlinarith
  have hBe : B ≤ Real.exp ((B + 1) * Y) := by
    have h5 := Real.add_one_le_exp B
    have h6 : Real.exp B ≤ Real.exp ((B + 1) * Y) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  calc B * Real.exp (Real.log 𝔪 * A) * Real.exp (-(Y * Real.log Y ^ 2 / K))
      ≤ Real.exp ((B + 1) * Y) * Real.exp (A * (Y / c)) *
          Real.exp (-(Y * Real.log Y ^ 2 / K)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hBe (Real.exp_le_exp.mpr hlA)
          (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((B + 1) * Y + A * (Y / c) + -(Y * Real.log Y ^ 2 / K)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(D * (Y / c))) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.exp (Real.log 𝔪 * -D) := Real.exp_le_exp.mpr hlD

/-- Left Riemann sums of `e^{−ps}` along the nodes for mesh at most `1` and `0 < p ≤ 1`:
`∑_{j<k}Δs_j e^{−ps_j} ≤ 3/p`. -/
theorem lowImproveSteps_riemann {n : ℕ} (g : GridNodes n) (hmesh : g.mesh ≤ 1) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
      Real.exp (-(p * gridTime g j)) ≤ 3 / p := by
  refine (typicalImproveSteps_riemann g hp k).trans ?_
  have hm0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have h1 : Real.exp (p * g.mesh) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
  have h2 := Real.exp_one_lt_d9
  exact div_le_div_of_nonneg_right (by linarith) hp.le

/-! ### The column levels of §13.8 -/

/-- A barrier `T₀^p(T/T₀)^q` with `p, q ≥ 0` is at least `1` for `1 ≤ T₀ ≤ T`. -/
theorem lowImproveSteps_barOne {T₀ T p q : ℝ} (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T) (hp : 0 ≤ p)
    (hq : 0 ≤ q) : 1 ≤ T₀ ^ p * (T / T₀) ^ q := by
  have hT₀0 : 0 < T₀ := by linarith
  have h1 : 1 ≤ T₀ ^ p := Real.one_le_rpow hT₀ hp
  have h2 : 1 ≤ (T / T₀) ^ q := Real.one_le_rpow (by rw [le_div_iff₀ hT₀0]; linarith) hq
  nlinarith

/-- The column levels of §13.8 are at least `1` when the cap is: `1 ≤ L₁`, `1 ≤ T₀`. -/
theorem lowImproveSteps_lowBarOne {L₁ T₀ : ℝ} (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀) (s : ℝ) :
    1 ≤ lowBar L₁ T₀ barL s ∧ 1 ≤ lowBar L₁ T₀ barH s ∧ 1 ≤ lowBar L₁ T₀ barU s := by
  unfold lowBar
  split_ifs with h
  · exact ⟨hL₁, hL₁, hL₁⟩
  · push Not at h
    have hT : T₀ ≤ Real.exp s := by
      have := Real.exp_lt_exp.mpr h
      rw [Real.exp_log (by linarith)] at this
      exact this.le
    exact ⟨lowImproveSteps_barOne hT₀ hT (by norm_num) (by norm_num),
      lowImproveSteps_barOne hT₀ hT (by norm_num) (by norm_num),
      lowImproveSteps_barOne hT₀ hT (by norm_num) (by norm_num)⟩

/-- The column level `L_b` of §13.8 has `L_b⁴ ≤ Y` up to `s = 3 log Y`, when `T₀ = Y^δ`,
`δ ≤ .65`, and the cap satisfies `L₁⁴ ≤ Y`. -/
theorem lowImproveSteps_bar4 {L₁ Y δ s : ℝ} (hY : 1 ≤ Y) (hL : L₁ ^ 4 ≤ Y) (hδ : δ ≤ 0.65)
    (hs : s ≤ 3 * Real.log Y) : lowBar L₁ (Y ^ δ) barL s ^ 4 ≤ Y := by
  unfold lowBar
  split_ifs with h
  · exact hL
  · refine (barL_P7 Y δ (Real.exp s) hY (Real.exp_pos s) ?_).2.1 hδ
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)

/-- The scale of `𝖠` of (13.19) at the column level `L_b` of §13.8:
`L_b^{2/3}e^{−2s/3} ≤ e^{−s/2} + L₁^{2/3}e^{−2s/3}` for `T₀ ≥ 1`, `L₁ ≥ 0`. -/
theorem lowImproveSteps_legBar {L₁ T₀ : ℝ} (hL₁ : 0 ≤ L₁) (hT₀ : 1 ≤ T₀) (s : ℝ) :
    lowBar L₁ T₀ barL s ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * s)) ≤
      Real.sqrt (Real.exp (-s)) + L₁ ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * s)) := by
  have hsq := Real.sqrt_nonneg (Real.exp (-s))
  unfold lowBar
  split_ifs with h
  · linarith
  · push Not at h
    have hT₀0 : 0 < T₀ := by linarith
    have ht : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
    have hd : 0 < Real.exp s / T₀ := div_pos (Real.exp_pos s) hT₀0
    have hl : Real.log (Real.exp s / T₀) = s - Real.log T₀ := by
      rw [Real.log_div (Real.exp_pos s).ne' hT₀0.ne', Real.log_exp]
    have hb : barL T₀ (Real.exp s) = Real.exp (0.24 * Real.log T₀ + 0.04 * (s - Real.log T₀)) := by
      unfold barL
      rw [Real.rpow_def_of_pos hT₀0, Real.rpow_def_of_pos hd, hl, ← Real.exp_add]
      ring_nf
    rw [hb, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_half]
    have h1 : Real.exp ((0.24 * Real.log T₀ + 0.04 * (s - Real.log T₀)) * (2 / 3) +
        -(2 / 3 * s)) ≤ Real.exp (-s / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : 0 ≤ L₁ ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * s)) :=
      mul_nonneg (Real.rpow_nonneg hL₁ _) (Real.exp_pos _).le
    linarith

/-- The nodes up to `k_{Y³}` have `s_k ≤ 3 log Y`, for `Y ≥ 1`. -/
theorem lowImproveSteps_nodeY3 {n : ℕ} (g : GridNodes n) {Y : ℝ} (hY : 1 ≤ Y) {k : ℕ}
    (hk : k ≤ nodeT0 g (Y ^ (3 : ℝ))) : gridTime g k ≤ 3 * Real.log Y := by
  have h := typicalImproveSteps_nodeT0 g (Real.one_le_rpow hY (by norm_num)) hk
  rwa [Real.log_rpow (by linarith)] at h

/-! ### The drift and the bracket of `Z'_i` at a node -/

set_option maxHeartbeats 1000000 in
/-- At a node passing the state tests at column levels `L_b, H_b, U_b ≥ 1` with `L_b⁴ ≤ Y` and
level `Z_b` of `Z'`: the drift (13.23) of `Z'_i` with the counting matrix `β̃|G̃|^{∘2}`,
`(13.23) ≤ −Z'_i + ∑_k β̃|G̃_{ik}|²Z'_k + C(√Z_b(‖v‖_∞ + e^{−s/2}/Y) + e^{−s}/Y²)`, and the
bracket of `Z'_i` over the step, `v∑_y(∂_yZ'_i)² ≤ Δs·CZ_bY^{−3/2}L_b^{2/3}e^{−2s/3}`, through
(13.19). -/
theorem lowImproveSteps_node (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ C 𝔪₁ : ℝ, 0 < C ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ Lb Hb Ub νb Zb : ℝ, 1 ≤ Lb → 1 ≤ Hb → 1 ≤ Ub → Lb ^ 4 ≤ m.im →
    ∀ (ω : GridSpace (Site l) n Ωs) (j : ℕ),
    typTests E 𝔪 cg ρ m g Lb Hb Ub νb Zb ω j →
    let s := gridTime g j
    let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) j ω, s)
    let ν₀ := (rootPath E (1 / 𝔪) ρ m g ω j).getD 0
    let d := clData E (1 / 𝔪) m.im p ν₀
    let Zn : Site l → ℝ := fun i =>
      projMass l z m.im (remVar (1 / 𝔪) s) (typData E 𝔪 ρ m g ω j).G i
    (∀ i, (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p).re ≤
        -Zn i + (∑ k, remVar (1 / 𝔪) s * ‖(typData E 𝔪 ρ m g ω j).G i k‖ ^ 2 * Zn k) +
          C * (Real.sqrt Zb * (supNorm d.v + Real.sqrt (Real.exp (-s)) / m.im) +
            Real.exp (-s) / m.im ^ 2)) ∧
      ∀ i, g.stepVarN (1 / 𝔪) j * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        (gridTime g (j + 1) - s) * (C * (Zb * m.im ^ (-(3 / 2 : ℝ)) * Lb ^ (2 / 3 : ℝ) *
          Real.exp (-(2 / 3 * s)))) := by
  intro haE hcg hCL hCT haρ
  have hc0 : 0 < min 1 cg := lt_min one_pos hcg
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc0]; linarith [min_le_left 1 cg]
  have ha : (0 : ℝ) < 2 * CL + 10 := by linarith
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cp, 𝔪p, hCp, hPJ⟩ := cl_projection aE (4 / min 1 cg) (2 * CL + 10) haE hCa ha
  obtain ⟨Cl, 𝔪l, hCl, hLG⟩ := cl_legs aE haE
  refine ⟨Cp + Cp * Cl ^ 2, max (max 𝔪b 𝔪p) (max 𝔪l 1), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ g hT ρ Lb Hb Ub νb Zb hL1 hH1 hU1 hL4 ω j
    htest s p ν₀ d Zn
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪p : 𝔪p ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪l : 𝔪l ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  obtain ⟨⟨hgood, hcol⟩, -, hZt⟩ := htest
  obtain ⟨hs0, hsle, hΔs0, -, -⟩ := typicalImproveSteps_time g j
  have hsT : p.2 ≤ CT * Real.log 𝔪 := hsle.trans hT
  have hmarg : comparisonNode_margin E 𝔪 cg m p ν₀ := hgood.2
  obtain ⟨hst, hνp, -, hy, -, -⟩ := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ hs0 hsT hmarg
  clear hbranch
  set ν : (Site l → ℝ) × ℝ → Site l → ℂ := fun q =>
    (contStep E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) q ν₀).getD 0 with hνdef
  have hY : 0 < m.im := hst.2.1
  have hroot : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀ := hmarg.1
  have hyν : ∀ x, m.im / 2 ≤ (ν₀ x).im ∧ (ν₀ x).im ≤ 2 * m.im := fun x => by
    obtain ⟨h1, h2⟩ := hy x
    have e : (clData E (1 / 𝔪) m.im p ν₀).y x = (ν₀ x).im / m.im := by
      simp only [RespData.y, clData, Complex.div_ofReal_im]
    rw [e, le_div_iff₀ hY] at h1
    rw [e, div_le_iff₀ hY] at h2
    constructor <;> linarith
  have hcl : branchCl E (1 / 𝔪) m.im ν p = d := by
    simp only [branchCl]
    rw [hνp]
  have hGt : (branchData 𝔪 E (1 / 𝔪) ν p).G = (typData E 𝔪 ρ m g ω j).G := by
    change (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) (ν p))⁻¹ =
      (fieldPencil (respHam p.1) E (remVar (1 / 𝔪) p.2) ν₀)⁻¹
    rw [hνp]
  have hCp' : Cp ≤ Cp + Cp * Cl ^ 2 := by
    have := mul_nonneg hCp.le (sq_nonneg Cl)
    linarith
  have hCl' : Cp * Cl ^ 2 ≤ Cp + Cp * Cl ^ 2 := by linarith
  set C := Cp + Cp * Cl ^ 2 with hC
  have hMu := (hLG 𝔪 h𝔪l l hl E hE m hm hlow p.1 p.2 ν₀ Lb Hb Ub hs0 hroot hyν hL1 hH1 hU1
    hcol).2.1
  have hyν' : ∀ x, m.im / 2 ≤ (ν (p.1, p.2) x).im ∧ (ν (p.1, p.2) x).im ≤ 2 * m.im := by
    intro x
    change m.im / 2 ≤ (ν p x).im ∧ (ν p x).im ≤ 2 * m.im
    rw [hνp]
    exact hyν x
  have hL' : ∀ x, muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G x) ≤ Lb := by
    intro x
    change muNorm l z.im 4 (wCol l z (branchData 𝔪 E (1 / 𝔪) ν p).G x) ≤ Lb
    rw [hGt]
    exact hcol.1 x
  have hMu' : MuBounded l z.im 2 4 (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
      Lb ^ (2 / 3 : ℝ)))) (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G := by
    change MuBounded l z.im 2 4 _ (branchData 𝔪 E (1 / 𝔪) ν p).G
    rw [hGt]
    exact hMu
  have hZ' : ∀ i, projMass l z m.im (remVar (1 / 𝔪) (p.1, p.2).2)
      (branchData 𝔪 E (1 / 𝔪) ν (p.1, p.2)).G i ≤ Zb := by
    intro i
    change projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i ≤ _
    rw [hGt]
    exact hZt i
  refine ⟨fun i => ?_, fun i => ?_⟩
  -- the drift (13.23)
  · have hpj := (hPJ 𝔪 h𝔪p l hl E hE m hm ν _ p.1 p.2 Zb Lb _ hst hs0 hyν'
      hL4 hL' hMu' hZ' i).1
    have hpN : ((pNat (branchData 𝔪 E (1 / 𝔪) ν p) *ᵥ fun k =>
        ((projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G k : ℝ) :
          ℂ)) i).re =
        ∑ k, remVar (1 / 𝔪) s * ‖(typData E 𝔪 ρ m g ω j).G i k‖ ^ 2 * Zn k := by
      simp only [mulVec, dotProduct, pNat, of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      change remVar (1 / 𝔪) p.2 * ‖(branchData 𝔪 E (1 / 𝔪) ν p).G i k‖ ^ 2 *
        projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G k = _
      rw [hGt]
    have hZp : projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i =
        Zn i := by
      rw [hGt]
    have hvcl : supNorm (branchCl E (1 / 𝔪) m.im ν p).v = supNorm d.v := by
      rw [hcl]
    have hpj2 : (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p).re ≤
        -projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i +
          ((pNat (branchData 𝔪 E (1 / 𝔪) ν p) *ᵥ fun k =>
            ((projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G k : ℝ) :
              ℂ)) i).re +
          Cp * Real.sqrt Zb * (supNorm (branchCl E (1 / 𝔪) m.im ν p).v +
            Real.sqrt (Real.exp (-p.2)) / m.im) + Cp * Real.exp (-p.2) / m.im ^ 2 := hpj
    rw [hpN, hZp, hvcl] at hpj2
    refine hpj2.trans ?_
    have hA : 0 ≤ Real.sqrt Zb * (supNorm d.v + Real.sqrt (Real.exp (-p.2)) / m.im) := by
      have : 0 ≤ supNorm d.v := le_trans (norm_nonneg _)
        (le_ciSup (f := fun x => ‖d.v x‖) (Set.finite_range _).bddAbove (Classical.arbitrary _))
      positivity
    have hB : 0 ≤ Real.exp (-p.2) / m.im ^ 2 := by positivity
    have e1 : Cp * Real.sqrt Zb * (supNorm d.v + Real.sqrt (Real.exp (-p.2)) / m.im) =
        Cp * (Real.sqrt Zb * (supNorm d.v + Real.sqrt (Real.exp (-p.2)) / m.im)) := by ring
    have e2 : Cp * Real.exp (-p.2) / m.im ^ 2 = Cp * (Real.exp (-p.2) / m.im ^ 2) := by ring
    change _ ≤ -Zn i + _ + C * (Real.sqrt Zb *
      (supNorm d.v + Real.sqrt (Real.exp (-p.2)) / m.im) + Real.exp (-p.2) / m.im ^ 2)
    rw [e1, e2]
    have h0 : 0 ≤ Cp * Cl ^ 2 := by positivity
    nlinarith
  -- the bracket
  · have hnz := (hPJ 𝔪 h𝔪p l hl E hE m hm ν _ p.1 p.2 Zb Lb _ hst hs0 hyν'
      hL4 hL' hMu' hZ' i).2
    set β := remVar (1 / 𝔪) s with hβ
    have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
    have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.mpr (by linarith)
    have hβ0 : 0 < β := mul_pos hγ (Real.exp_pos _)
    obtain ⟨hv0, hvle, -⟩ := typicalImproveSteps_stepVar g hγ.le j
    have hnz2 : ∑ y, ‖noiseCoef (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p y‖ ^ 2 ≤
        Cp * projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i *
          m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ))))) ^ 2 :=
      hnz
    have hZp2 : projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i ≤ Zb :=
      hZ' i
    have hlin : ∀ y, β * typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        ‖noiseCoef (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p y‖ ^ 2 := by
      intro y
      set fd := fderiv ℝ (fun Z => typicalImproveSteps_zC E 𝔪 ρ m ν₀ i (Z, p.2)) p.1
        (Pi.single y 1) with hfd
      have hn : ‖noiseCoef (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ν₀ i) p y‖ ^ 2 =
          β * ‖fd‖ ^ 2 := by
        change ‖((Real.sqrt (remVar (1 / 𝔪) p.2) : ℝ) : ℂ) * fd‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hβ0.le]
      have hz : typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y = fd.re := by
        simp only [typicalImproveSteps_zLin, hgood, ↓reduceIte]
        rfl
      rw [hn, hz]
      have h1 := Complex.abs_re_le_norm fd
      have h2 : fd.re ^ 2 ≤ ‖fd‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_left h2 hβ0.le
    have hsum : β * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        Cp * Zb * m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
            Lb ^ (2 / 3 : ℝ))))) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun y _ => hlin y).trans (hnz2.trans ?_)
      have h0 : 0 ≤ m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
          (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
            Lb ^ (2 / 3 : ℝ))))) ^ 2 := by
        positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZp2 hCp.le) h0
      calc _ = Cp * projMass l z m.im (remVar (1 / 𝔪) p.2) (branchData 𝔪 E (1 / 𝔪) ν p).G i *
            (m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) * (Cl * Real.sqrt (Real.exp p.2 *
              (Real.exp p.2 ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ))))) ^ 2) := by ring
        _ ≤ Cp * Zb * (m.im ^ (-(3 / 2 : ℝ)) * (Real.exp (-p.2) *
            (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
              Lb ^ (2 / 3 : ℝ))))) ^ 2) := this
        _ = _ := by ring
    -- the scale of `A₂₄`
    have hA24 : (Real.exp (-p.2) * (Cl * Real.sqrt (Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) *
        Lb ^ (2 / 3 : ℝ))))) ^ 2 = Cl ^ 2 * (Lb ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * p.2))) := by
      have he3 : Real.exp p.2 ^ (1 / 3 : ℝ) = Real.exp (p.2 / 3) := by
        rw [← Real.exp_mul]
        ring_nf
      have hLb0 : 0 ≤ Lb ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hin : 0 ≤ Real.exp p.2 * (Real.exp p.2 ^ (1 / 3 : ℝ) * Lb ^ (2 / 3 : ℝ)) := by
        positivity
      rw [mul_pow, mul_pow, Real.sq_sqrt hin, he3]
      have e0 : Real.exp (-p.2) ^ 2 * (Real.exp p.2 * Real.exp (p.2 / 3)) =
          Real.exp (-(2 / 3 * p.2)) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-p.2) ^ 2 * (Cl ^ 2 * (Real.exp p.2 * (Real.exp (p.2 / 3) *
            Lb ^ (2 / 3 : ℝ))))
          = Cl ^ 2 * (Lb ^ (2 / 3 : ℝ) * (Real.exp (-p.2) ^ 2 *
              (Real.exp p.2 * Real.exp (p.2 / 3)))) := by ring
        _ = _ := by rw [e0]
    have hS0 : 0 ≤ ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvb : g.stepVarN (1 / 𝔪) j * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        (gridTime g (j + 1) - s) * (β * ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2)
        := by
      have := mul_le_mul_of_nonneg_right hvle hS0
      change _ ≤ (gridTime g (j + 1) - gridTime g j) * (remVar (1 / 𝔪) (gridTime g j) * _)
      nlinarith
    refine hvb.trans (mul_le_mul_of_nonneg_left (hsum.trans ?_) hΔs0)
    rw [hA24]
    have hLb0 : 0 ≤ Lb ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hZb0 : 0 ≤ Zb := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hZt i)
    have hP : 0 ≤ Zb * m.im ^ (-(3 / 2 : ℝ)) * Lb ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * p.2)) := by
      positivity
    calc Cp * Zb * m.im ^ (-(3 / 2 : ℝ)) * (Cl ^ 2 * (Lb ^ (2 / 3 : ℝ) *
          Real.exp (-(2 / 3 * p.2))))
        = Cp * Cl ^ 2 * (Zb * m.im ^ (-(3 / 2 : ℝ)) * Lb ^ (2 / 3 : ℝ) *
          Real.exp (-(2 / 3 * p.2))) := by ring
      _ ≤ C * (Zb * m.im ^ (-(3 / 2 : ℝ)) * Lb ^ (2 / 3 : ℝ) * Real.exp (-(2 / 3 * p.2))) :=
          mul_le_mul_of_nonneg_right hCl' hP

/-! ### Pathwise closing before an arbitrary stop -/

set_option maxHeartbeats 1000000 in
/-- The field improves pathwise (§13.8): at a node `k ≤ min(σ, n)` of an arbitrary stop `σ`,
with good nodes `j < k`, the first sum of (13.7) at `k` at most `d_M`, the steps inside the
ball, small cubes of the steps, and martingale and chaos sums of the field stopped at `σ` below
`r`, `‖ν̃ − m‖_∞ ≤ 2Y(2d_M + 3r/2 + 2V^{−1})` (drift at most `2‖v‖_∞`). -/
theorem lowImproveSteps_nuPath (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cb Ab 𝔪₁ : ℝ, 1 ≤ Cb ∧ 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    let γ := 1 / 𝔪
    let V := (l : ℝ) ^ 2
    let ρ := V ^ (-aρ)
    ∀ (σ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ) (dM r : ℝ),
    k ≤ min (σ ω) n →
    (∀ j < k, comparisonStep_good E 𝔪 cg ρ m g ω j) →
    (comparisonInts E γ ρ m g ω k).1 ≤ dM →
    rootPath E γ ρ m g ω 0 = some (fun _ => m) →
    (∀ j : Fin n, ‖gridX g γ ((j : ℕ) + 1) ω - gridX g γ j ω‖ +
      (g.time j.succ - g.time j.castSucc) <
      1 / Cb * V ^ (-Ab)) →
    ∑ j ∈ Finset.range n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 < V ^ (-Ab - 1) / Cb →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN γ j) *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g σ c j ω y * drawAt ω j y| < r) →
    (∀ c : Site l × Bool, |∑ j ∈ Finset.range k, g.stepVarN γ j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g σ c j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g σ c j ω).trace)| < r) →
    supNorm (fun x => (rootPath E γ ρ m g ω k).getD 0 x - m) ≤
      2 * m.im * (2 * dM + 3 / 2 * r + 2 * V⁻¹) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪e, hC1, hA1, hexp⟩ :=
    comparisonStep_expand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨C₂, 𝔪d, hC₂, hdrift⟩ := comparisonNode_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨C₁, A₁, max (max 𝔪e 𝔪d) (max 𝔪y (7 * C₁)), hC1, hA1, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT hmesh γ V ρ σ ω k dM r hk hgoodk hint h0 hball
    hcube hmart hchaos
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 7 * C₁ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, hY1, -, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hstep := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT
  clear hexp
  have hkτ : k ≤ σ ω := le_trans hk (min_le_left _ _)
  have hkn : k ≤ n := le_trans hk (min_le_right _ _)
  have hV1 : 1 ≤ V := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  -- the node expansions, real and imaginary parts, at each site
  set u : ℕ → Site l → ℂ := fun j x => (clData E γ m.im (gridX g γ j ω, gridTime g j)
    ((rootPath E γ ρ m g ω j).getD 0)).ν x with hu
  set R : ℕ → ℝ := fun j => C₁ * V ^ A₁ * (‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 +
    (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) with hR
  have hpart : ∀ (x : Site l) (b : Bool) (j : ℕ), j < k →
      |typicalImproveSteps_part b (u (j + 1) x) - typicalImproveSteps_part b (u j x) -
        (gridTime g (j + 1) - gridTime g j) * typicalImproveSteps_part b
          (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
            ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x) -
        (Real.sqrt (g.stepVarN γ j) * (∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          σ (x, b) j ω y * drawAt ω j y) +
          g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            σ (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              σ (x, b) j ω).trace))| ≤ R j := by
    intro x b j hj
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hjτ : j < σ ω := lt_of_lt_of_le hj hkτ
    have hgood : comparisonStep_good E 𝔪 cg ρ m g ω j := hgoodk j hj
    have hb := hball ⟨j, hjn⟩
    have hd := gridTime_succ_sub g ⟨j, hjn⟩
    simp only at hd
    rw [← hd] at hb
    obtain ⟨-, hX⟩ := hstep ω j hjn hgood hb
    have h1 := hX (fun d => diagonal d.ν) (by simp [comparisonNode_obs]) x x
    have hZ : gridX g γ (j + 1) ω - gridX g γ j ω =
        fun y => Real.sqrt (g.stepVarN γ j) * drawAt ω j y := gridX_succ_sub g γ j hjn ω
    have hlin : ∀ y, comparisonStep_lin (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y x x =
        comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x := fun y => by
      simp only [comparisonStep_linProc, hgood, ↓reduceIte]
      rfl
    have hquad : comparisonStep_quad (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x =
        comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j x x ω := by
      simp only [comparisonStep_quadProc, hgood, ↓reduceIte]
      rfl
    have hZy : ∀ y, (gridX g γ (j + 1) ω - gridX g γ j ω) y =
        Real.sqrt (g.stepVarN γ j) * drawAt ω j y := fun y => congrFun hZ y
    have h1' : ‖diagonal (clData E γ m.im (gridX g γ (j + 1) ω, gridTime g (j + 1))
            ((rootPath E γ ρ m g ω (j + 1)).getD 0)).ν x x -
          diagonal (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).ν x x -
          ((gridTime g (j + 1) - gridTime g j : ℝ) : ℂ) * genM γ (comparisonNode_fn E γ m.im ρ
            (fun d => diagonal d.ν) ((rootPath E γ ρ m g ω j).getD 0))
              (gridX g γ j ω, gridTime g j) x x -
          (∑ y, (((gridX g γ (j + 1) ω - gridX g γ j ω) y : ℝ) : ℂ) *
            comparisonStep_lin (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
              ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) y x x) -
          ((g.stepVarN γ j / 2 : ℝ) : ℂ) * ((fun y => (drawAt ω j y : ℂ)) ⬝ᵥ
            (comparisonStep_quad (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
              ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x *ᵥ
              fun y => (drawAt ω j y : ℂ)) -
            (comparisonStep_quad (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
              ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x).trace)‖ ≤
          R j := h1
    simp only [hlin, hquad, Matrix.diagonal_apply_eq, hZy] at h1'
    have h2 := typicalImproveSteps_partExpand b
      (fun y => comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x)
      (comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j x x ω)
      (fun y => drawAt ω j y) (A := u (j + 1) x) (B := u j x)
      (G := genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
        ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x)
      (Δs := gridTime g (j + 1) - gridTime g j) (v := g.stepVarN γ j) (R := R j) h1'
    have hlinS : ∀ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
        σ (x, b) j ω y =
        typicalImproveSteps_part b
          (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x) := fun y => by
      simp only [typicalImproveSteps_nuLin, hjτ, ↓reduceIte]
    have hquadS : typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
        σ (x, b) j ω =
        (comparisonStep_quadProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j x x ω).map
          (typicalImproveSteps_part b) := by
      simp only [typicalImproveSteps_nuQuad, hjτ, ↓reduceIte]
    simp only [hlinS, hquadS]
    have hc : ∑ y, typicalImproveSteps_part b
        (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x) * drawAt ω j y =
        ∑ y, drawAt ω j y * typicalImproveSteps_part b
        (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => diagonal d.ν) j y ω x x) :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hc]
    refine le_of_eq_of_le ?_ h2
    congr 1
    ring
  -- the drift through (13.7)
  have hdr : ∀ (x : Site l) (b : Bool), ∑ j ∈ Finset.range k,
      |(gridTime g (j + 1) - gridTime g j) * typicalImproveSteps_part b
        (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x)| ≤
      2 * dM := by
    intro x b
    have h1 : ∀ j ∈ Finset.range k, |(gridTime g (j + 1) - gridTime g j) *
        typicalImproveSteps_part b (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x)| ≤
        2 * ((gridTime g (j + 1) - gridTime g j) *
          (Real.sqrt ((clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).J 0 / (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).m) +
          supNorm (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).v)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hgood : comparisonStep_good E 𝔪 cg ρ m g ω j := hgoodk j hj'
      obtain ⟨hs0, hsle, hΔ0, -, -⟩ := typicalImproveSteps_time g j
      have hg := (hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0) hs0 (hsle.trans hT) hgood.2).1 x
      rw [abs_mul, abs_of_nonneg hΔ0]
      have hp := (typicalImproveSteps_part_facts b).1 (genM γ (comparisonNode_fn E γ m.im ρ
        (fun d => diagonal d.ν) ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω,
          gridTime g j) x x)
      have hsq := Real.sqrt_nonneg ((clData E γ m.im (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0)).J 0 / (clData E γ m.im (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0)).m)
      have := mul_le_mul_of_nonneg_left (hp.trans hg) hΔ0
      nlinarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have : (comparisonInts E (1 / 𝔪) ρ m g ω k).1 = ∑ j ∈ Finset.range k,
        (gridTime g (j + 1) - gridTime g j) * (Real.sqrt ((clData E γ m.im
          (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)).J 0 /
          (clData E γ m.im (gridX g γ j ω, gridTime g j) ((rootPath E γ ρ m g ω j).getD 0)).m) +
          supNorm (clData E γ m.im (gridX g γ j ω, gridTime g j)
            ((rootPath E γ ρ m g ω j).getD 0)).v) := rfl
    rw [← this]
    linarith
  -- the remainders
  have hRsum : ∑ j ∈ Finset.range k, R j ≤ 2 * V⁻¹ := by
    have hc : ∑ j ∈ Finset.range k, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 ≤
        V ^ (-A₁ - 1) / C₁ := by
      refine le_trans ?_ hcube.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
        fun _ _ _ => by positivity
    have hp := typicalImproveSteps_powSum g k
    have hsk : gridTime g k ≤ 7 * 𝔪 := by
      have h1 := ((typicalImproveSteps_time g k).2.1).trans hT
      have h2 : Real.log 𝔪 ≤ 𝔪 := (Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith)
      have h3 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
      nlinarith
    have hsk0 : 0 ≤ gridTime g k := (typicalImproveSteps_time g k).1
    have hsm : Real.sqrt g.mesh ≤ V ^ (-(A₁ + 3)) := by
      rw [show V ^ (-(A₁ + 3)) = Real.sqrt (V ^ (-(2 * A₁ + 6))) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf]
      exact Real.sqrt_le_sqrt hmesh
    have hsum : ∑ j ∈ Finset.range k, R j = C₁ * V ^ A₁ *
        ((∑ j ∈ Finset.range k, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3) +
          ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    have hCV : 0 ≤ C₁ * V ^ A₁ := by positivity
    have e1 : C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁) = V⁻¹ := by
      have h6 : V ^ A₁ * V ^ (-A₁ - 1) = V⁻¹ := by
        rw [← Real.rpow_add hV0, show A₁ + (-A₁ - 1) = -1 by ring, Real.rpow_neg_one]
      calc C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁) = (C₁ / C₁) * (V ^ A₁ * V ^ (-A₁ - 1)) := by ring
        _ = V⁻¹ := by rw [div_self (by linarith), h6, one_mul]
    have e2 : C₁ * V ^ A₁ * (V ^ (-(A₁ + 3)) * (7 * 𝔪)) = 7 * C₁ * 𝔪 / V ^ 3 := by
      have : V ^ A₁ * V ^ (-(A₁ + 3)) = (V ^ 3)⁻¹ := by
        rw [← Real.rpow_add hV0, show A₁ + -(A₁ + 3) = -(3 : ℝ) by ring, Real.rpow_neg hV0.le]
        norm_cast
      rw [div_eq_mul_inv, ← this]
      ring
    have h3 : 7 * C₁ * 𝔪 / V ^ 3 ≤ V⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) hV0]
      have h4 : 7 * C₁ * 𝔪 ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right h𝔪C h𝔪0.le
      have h5 : 𝔪 * 𝔪 ≤ V ^ 2 := by
        have ha : 𝔪 ^ 2 ≤ 𝔪 ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have hb : V ≤ V ^ 2 := by nlinarith
        nlinarith
      have h6 := mul_le_mul_of_nonneg_right (h4.trans h5) hV0.le
      rw [one_mul, show V ^ 3 = V ^ 2 * V by ring]
      exact h6
    have hp' : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
        V ^ (-(A₁ + 3)) * (7 * 𝔪) :=
      hp.trans (mul_le_mul hsm hsk hsk0 (by positivity))
    calc C₁ * V ^ A₁ * ((∑ j ∈ Finset.range k, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3) +
          ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))
        ≤ C₁ * V ^ A₁ * (V ^ (-A₁ - 1) / C₁ + V ^ (-(A₁ + 3)) * (7 * 𝔪)) :=
          mul_le_mul_of_nonneg_left (add_le_add hc hp') hCV
      _ = V⁻¹ + 7 * C₁ * 𝔪 / V ^ 3 := by rw [mul_add, e1, e2]
      _ ≤ 2 * V⁻¹ := by linarith
  -- each part at each site
  have hsite : ∀ (x : Site l) (b : Bool), |typicalImproveSteps_part b (u k x) -
      typicalImproveSteps_part b (u 0 x)| ≤
      2 * dM + 3 / 2 * r + 2 * V⁻¹ := by
    intro x b
    have ht := typicalImproveSteps_telescope (fun j => typicalImproveSteps_part b (u j x))
      (fun j => (gridTime g (j + 1) - gridTime g j) * typicalImproveSteps_part b
        (genM γ (comparisonNode_fn E γ m.im ρ (fun d => diagonal d.ν)
          ((rootPath E γ ρ m g ω j).getD 0)) (gridX g γ j ω, gridTime g j) x x))
      (fun j => Real.sqrt (g.stepVarN γ j) * (∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          σ (x, b) j ω y * drawAt ω j y) +
          g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            σ (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              σ (x, b) j ω).trace))
      R k (fun j hj => hpart x b j hj)
    have he : |∑ j ∈ Finset.range k, (Real.sqrt (g.stepVarN γ j) *
        (∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          σ (x, b) j ω y * drawAt ω j y) +
          g.stepVarN γ j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            σ (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              σ (x, b) j ω).trace))| ≤
        3 / 2 * r := by
      rw [Finset.sum_add_distrib]
      have e : ∑ j ∈ Finset.range k, g.stepVarN γ j / 2 *
          (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            σ (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              σ (x, b) j ω).trace) =
          1 / 2 * ∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            σ (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              σ (x, b) j ω).trace) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      have h1 := (hmart (x, b)).le
      have h2 := (hchaos (x, b)).le
      have h3 := abs_add_le (∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN γ j) *
        ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g
          σ (x, b) j ω y * drawAt ω j y)
        (1 / 2 * ∑ j ∈ Finset.range k, g.stepVarN γ j *
          (drawAt ω j ⬝ᵥ (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
            σ (x, b) j ω *ᵥ drawAt ω j) -
            (typicalImproveSteps_nuQuad E 𝔪 cg ρ m g
              σ (x, b) j ω).trace))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
      linarith
    have := hdr x b
    linarith
  -- assembling
  have hu0 : ∀ x, u 0 x = m / (m.im : ℂ) := fun x => by
    simp only [hu, clData, h0, Option.getD_some]
  have hnorm : ∀ x, ‖u k x - m / (m.im : ℂ)‖ ≤ 2 * (2 * dM + 3 / 2 * r + 2 * V⁻¹) := by
    intro x
    have hre := hsite x true
    have him := hsite x false
    rw [hu0] at hre him
    simp only [typicalImproveSteps_part, ↓reduceIte, Complex.reCLM_apply, Bool.false_eq_true,
      Complex.imCLM_apply] at hre him
    calc ‖u k x - m / (m.im : ℂ)‖ ≤ |(u k x - m / (m.im : ℂ)).re| + |(u k x - m / (m.im : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |(u k x).re - (m / (m.im : ℂ)).re| + |(u k x).im - (m / (m.im : ℂ)).im| := by
          rw [Complex.sub_re, Complex.sub_im]
      _ ≤ _ := by linarith
  refine ciSup_le fun x => ?_
  show ‖(rootPath E γ ρ m g ω k).getD 0 x - m‖ ≤ _
  have e : (rootPath E γ ρ m g ω k).getD 0 x - m = (m.im : ℂ) * (u k x - m / (m.im : ℂ)) := by
    have hY' : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0.ne'
    simp only [hu, clData]
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  calc m.im * ‖u k x - m / (m.im : ℂ)‖ ≤ m.im * (2 * (2 * dM + 3 / 2 * r + 2 * V⁻¹)) :=
        mul_le_mul_of_nonneg_left (hnorm x) hY0.le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- `Z'` closes pathwise (§13.8, (13.23) and the row sums of `𝒫^♮` by Ward): at a node
`k ≤ min(σ, n)` of an arbitrary stop `σ`, if every node `j < k` is good, has
`‖ν̃ − m‖_∞ ≤ xY` with `0 ≤ x ≤ 1/3`, and has drift of `Z'_i` at most
`−Z'_i + ∑_k β̃|G̃_{ik}|²Z'_k + D_j` with `D_j ≥ 0`, if `Z'_i ≤ Z₀` at node `0`, the steps are
inside the ball with small cubes, and the martingale and chaos sums of `Z'` stopped at `σ` stay
below `r` at every site and node `k' ≤ k`, then
`Z'_i ≤ 3r/2 + (Z₀ + 9rs_k/2 + ∑_{j<k}Δs_jD_j + 2V^{−1})exp(3xs_k)` at node `k`. -/
theorem lowImproveSteps_zPath (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cb Ab 𝔪₁ : ℝ, 1 ≤ Cb ∧ 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ (σ : GridSpace (Site l) n Ωs → ℕ) (ω : GridSpace (Site l) n Ωs) (k : ℕ)
      (x r Z₀ : ℝ) (D : ℕ → ℝ),
    k ≤ min (σ ω) n → 0 ≤ x → x ≤ 1 / 3 → 0 ≤ Z₀ → (∀ j, 0 ≤ D j) →
    (∀ j < k, comparisonStep_good E 𝔪 cg ρ m g ω j ∧
      supNorm (fun y => (rootPath E (1 / 𝔪) ρ m g ω j).getD 0 y - m) ≤ m.im * x ∧
      ∀ i, (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 ρ m ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
          i) (gridX g (1 / 𝔪) j ω, gridTime g j)).re ≤
        -projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g j))
          (typData E 𝔪 ρ m g ω j).G i +
          (∑ k, remVar (1 / 𝔪) (gridTime g j) * ‖(typData E 𝔪 ρ m g ω j).G i k‖ ^ 2 *
            projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g j))
              (typData E 𝔪 ρ m g ω j).G k) +
          D j) →
    (∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g 0))
      (typData E 𝔪 ρ m g ω 0).G i ≤
      Z₀) →
    (∀ j : Fin n, ‖gridX g (1 / 𝔪) ((j : ℕ) + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (g.time j.succ - g.time j.castSucc) < 1 / Cb * ((l : ℝ) ^ 2) ^ (-Ab)) →
    ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 <
      ((l : ℝ) ^ 2) ^ (-Ab - 1) / Cb →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', Real.sqrt (g.stepVarN (1 / 𝔪) j) *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g σ i j ω y * drawAt ω j y| < r) →
    (∀ i, ∀ k' ≤ k, |∑ j ∈ Finset.range k', g.stepVarN (1 / 𝔪) j *
      (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g σ i j ω *ᵥ drawAt ω j) -
        (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g σ i j ω).trace)| < r) →
    ∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g k))
      (typData E 𝔪 ρ m g ω k).G i ≤
      3 / 2 * r + (Z₀ + 9 / 2 * r * gridTime g k +
        (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * D j) +
          2 * ((l : ℝ) ^ 2)⁻¹) * Real.exp (3 * x * gridTime g k) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨C₁, A₁, 𝔪e, hC1, hA1, hexp⟩ :=
    comparisonStep_expand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cz, Az, 𝔪z, hCz, hAz, hzexp⟩ :=
    typicalImproveSteps_zExpand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE 1
  refine ⟨max C₁ Cz, max A₁ Az, max (max 𝔪e 𝔪z) (max 𝔪y (max (7 * Cz) 3)),
    le_trans hC1 (le_max_left _ _), le_trans hA1 (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT hmesh ρ hρ σ ω k x r Z₀ D hk hx0 hx3 hZ₀
    hD0 hnode hZinit hball hcube hmart hchaos i
  subst hρ
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪C : 7 * Cz ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪3 : 3 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨-, hY1, -, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h𝔪8 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg (by linarith)
  have hT7 : g.time (Fin.last n) ≤ 7 * Real.log 𝔪 :=
    hT.trans (mul_le_mul_of_nonneg_right hCT hlog0)
  have hstep := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT
  have hzstep := hzexp 𝔪 h𝔪z l hl hlC E hE m hm hgap n Ωs g hT
  clear hexp hzexp
  have hkn : k ≤ n := le_trans hk (min_le_right _ _)
  have hkτ' : k ≤ σ ω := le_trans hk (min_le_left _ _)
  -- the objects of the Grönwall step
  obtain ⟨Zs, hZs⟩ : ∃ Zs : ℕ → Site l → ℝ, ∀ j i, Zs j i =
      projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g j))
        (typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).G i := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℕ → Site l → ℝ, ∀ j i, Mt j i =
      ∑ j' ∈ Finset.range j, (Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        (∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω y *
          drawAt ω j' y) +
        g.stepVarN (1 / 𝔪) j' / 2 * (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg
          (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω *ᵥ drawAt ω j') -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω).trace)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Site l → Site l → ℝ, ∀ j i l', P j i l' =
      remVar (1 / 𝔪) (gridTime g j) *
        ‖(typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).G i l'‖ ^ 2 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ → ℝ, ∀ j, Δ j = gridTime g (j + 1) - gridTime g j :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, ∀ j, R j = Cz * ((l : ℝ) ^ 2) ^ Az *
      (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
        (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := ⟨_, fun _ => rfl⟩
  have hr0 : 0 < r := by
    have h := hmart 0 0 (Nat.zero_le _)
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero] at h
    exact h
  set N : ℝ := 3 / 2 * r with hN
  have hN0 : 0 ≤ N := by positivity
  have hΔ0 : ∀ j, 0 ≤ Δ j := fun j => by rw [hΔ]; exact (typicalImproveSteps_time g j).2.2.1
  have hm1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by
    have : 0 ≤ max A₁ Az := le_trans hA1 (le_max_left _ _)
    linarith))
  have hΔ1 : ∀ j, Δ j ≤ 1 := fun j => by
    rw [hΔ]; exact ((typicalImproveSteps_time g j).2.2.2.1).trans hm1
  have hR0 : ∀ j, 0 ≤ R j := fun j => by
    rw [hR]
    have := (typicalImproveSteps_time g j).2.2.1
    have : 0 ≤ (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) := Real.rpow_nonneg this _
    have : 0 ≤ Cz := by linarith
    positivity
  have hP0 : ∀ j i l', 0 ≤ P j i l' := fun j i l' => by
    rw [hP]; unfold remVar; positivity
  -- the nodes before the stop
  have hgoodj : ∀ j < k, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j :=
    fun j hj => (hnode j hj).1
  have hballs : ∀ j < k, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
      (gridTime g (j + 1) - gridTime g j) < 1 / (max C₁ Cz) * ((l : ℝ) ^ 2) ^ (-(max A₁ Az)) := by
    intro j hj
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hb := hball ⟨j, hjn⟩
    have hd := gridTime_succ_sub g ⟨j, hjn⟩
    simp only at hd
    rw [← hd] at hb
    exact hb
  have hPs : ∀ j < k, ∀ i, ∑ l', P j i l' ≤ 1 + 3 * x := by
    intro j hj i
    have hgood := hgoodj j hj
    have hsome := typicalImproveSteps_some_getD (0 : Site l → ℂ) hgood.1
    have hroot := typicalImproveSteps_rootPath_root E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j hsome
    have hβ : 0 < remVar (1 / 𝔪) (gridTime g j) := by unfold remVar; positivity
    have hν := (hnode j hj).2.1
    have hν' : ∀ j', m.im * (1 - x) ≤ ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD
        0 j').im ∧ ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0 j').im ≤
          m.im * (1 + x) := by
      intro j'
      have h1 := (typicalImproveSteps_supEntry _ j').trans hν
      have h2 := Complex.abs_im_le_norm ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω
        j).getD 0 j' - m)
      rw [Complex.sub_im] at h2
      have h4 := abs_le.mp (h2.trans h1)
      constructor <;> nlinarith
    have hrs := typicalImproveSteps_rowSum hβ hroot hY0 hx0 hx3 hν' i
    simp only [hP]
    rw [← Finset.mul_sum]
    exact hrs
  have hMN : ∀ j ≤ k, ∀ i, |Mt j i| ≤ N := by
    intro j hj i
    have hlinS : ∑ j' ∈ Finset.range j, Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
          σ i j' ω y *
            drawAt ω j' y =
        ∑ j' ∈ Finset.range j, Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        ∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω y *
            drawAt ω j' y := by
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hlt : j' < σ ω :=
        lt_of_lt_of_le (Finset.mem_range.mp hj') (hj.trans hkτ')
      simp only [typicalImproveSteps_zLinS, hlt, ↓reduceIte]
    have hquadS : ∑ j' ∈ Finset.range j, g.stepVarN (1 / 𝔪) j' *
        (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
          σ i j' ω *ᵥ
            drawAt ω j') -
          (typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
            σ i j'
              ω).trace) =
        ∑ j' ∈ Finset.range j, g.stepVarN (1 / 𝔪) j' *
        (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω *ᵥ
            drawAt ω j') -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω).trace) := by
      refine Finset.sum_congr rfl fun j' hj' => ?_
      have hlt : j' < σ ω :=
        lt_of_lt_of_le (Finset.mem_range.mp hj') (hj.trans hkτ')
      simp only [typicalImproveSteps_zQuadS, hlt, ↓reduceIte]
    have h1 := hmart i j hj
    have h2 := hchaos i j hj
    rw [hlinS] at h1
    rw [hquadS] at h2
    have e : Mt j i = (∑ j' ∈ Finset.range j, Real.sqrt (g.stepVarN (1 / 𝔪) j') *
        (∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω y *
            drawAt ω j' y)) + 1 / 2 * ∑ j' ∈ Finset.range j, g.stepVarN (1 / 𝔪) j' *
        (drawAt ω j' ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω *ᵥ
            drawAt ω j') -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j' ω).trace) := by
      rw [hMt, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j' _ => by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hN]
    linarith
  have hstepZ : ∀ j < k, ∀ i, Zs (j + 1) i - Zs j i - (Mt (j + 1) i - Mt j i) ≤
      Δ j * (-Zs j i + (∑ l', P j i l' * Zs j l') + D j) + R j := by
    intro j hj i
    have hjn : j < n := lt_of_lt_of_le hj hkn
    have hgood := hgoodj j hj
    have hb := hballs j hj
    have hb1 : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) :=
      typicalImproveSteps_ballMono hV1 (by linarith) (le_max_left _ _) (le_max_left _ _) hb
    have hb2 : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < 1 / Cz * ((l : ℝ) ^ 2) ^ (-Az) :=
      typicalImproveSteps_ballMono hV1 (by linarith) (le_max_right _ _) (le_max_right _ _) hb
    have hsucc := (hstep ω j hjn hgood hb1).1
    have hz : |projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g (j + 1)))
          (typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (j + 1)).G i -
        projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g j))
          (typData E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).G i -
        (gridTime g (j + 1) - gridTime g j) * (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪
          (((l : ℝ) ^ 2) ^ (-aρ)) m ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0) i)
          (gridX g (1 / 𝔪) j ω, gridTime g j)).re -
        (∑ y, (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y *
          typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y) -
        g.stepVarN (1 / 𝔪) j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg
          (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω).trace)| ≤ R j := by
      rw [hR]
      exact hzstep ω j hjn hgood hsucc hb2 i
    have hgen : (gen (1 / 𝔪) (typicalImproveSteps_zC E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0) i)
        (gridX g (1 / 𝔪) j ω, gridTime g j)).re ≤ -Zs j i + (∑ l', P j i l' * Zs j l') + D j := by
      simp only [hZs, hP]
      exact (hnode j hj).2.2 i
    have hZy : ∑ y, (gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y *
        typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y =
        Real.sqrt (g.stepVarN (1 / 𝔪) j) *
          ∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y *
            drawAt ω j y := by
      rw [gridX_succ_sub g (1 / 𝔪) j hjn ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hZy] at hz
    have hMd : Mt (j + 1) i - Mt j i = Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        (∑ y, typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y * drawAt ω j y) +
        g.stepVarN (1 / 𝔪) j / 2 * (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuad E 𝔪 cg
          (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuad E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω).trace) := by
      rw [hMt, hMt, Finset.sum_range_succ]
      ring
    rw [← hZs, ← hZs] at hz
    rw [hMd, hΔ]
    have hΔj := (typicalImproveSteps_time g j).2.2.1
    have hmul := mul_le_mul_of_nonneg_left hgen hΔj
    have habs := (abs_le.mp hz).2
    linarith
  have hG := typicalImproveSteps_zGronwall Zs Mt P Δ D R k hx0 hx3 hN0 hΔ0 hΔ1 hD0 hR0 hP0 hPs
    (fun i => by rw [hMt]; simp) hMN hstepZ i
  -- the initial value
  have hZ0 : max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) ≤ Z₀ :=
    max_le hZ₀ (Finset.sup'_le _ _ fun i _ => by rw [hZs]; exact hZinit i)
  have hsk : ∑ j ∈ Finset.range k, Δ j = gridTime g k := by
    simp only [hΔ]
    exact typicalImproveSteps_timeSum g k
  have hRsum : ∑ j ∈ Finset.range k, R j ≤ 2 * ((l : ℝ) ^ 2)⁻¹ := by
    simp only [hR]
    refine typicalImproveSteps_remSum g hCz h𝔪C h𝔪8 hT7
      (typicalImproveSteps_meshMono hV1 (le_max_right _ _) hmesh)
      (fun j => ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖) (fun j => norm_nonneg _)
      (typicalImproveSteps_cubeMono hV1 (by linarith) (le_max_right _ _) (le_max_right _ _)
        hcube) hkn
  have hsplit : ∑ j ∈ Finset.range k, (Δ j * (3 * N + D j) + R j) =
      3 * N * (∑ j ∈ Finset.range k, Δ j) + (∑ j ∈ Finset.range k, Δ j * D j) +
        ∑ j ∈ Finset.range k, R j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hDs : ∑ j ∈ Finset.range k, Δ j * D j =
      ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * D j :=
    Finset.sum_congr rfl fun j _ => by rw [hΔ]
  have hS : max 0 (Finset.univ.sup' Finset.univ_nonempty (Zs 0)) +
      ∑ j ∈ Finset.range k, (Δ j * (3 * N + D j) + R j) ≤
      Z₀ + 9 / 2 * r * gridTime g k +
        (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) * D j) +
          2 * ((l : ℝ) ^ 2)⁻¹ := by
    rw [hsplit, hsk, ← hDs, hN]
    linarith
  rw [hsk] at hG
  have h1 := mul_le_mul_of_nonneg_right hS (Real.exp_pos (3 * x * gridTime g k)).le
  rw [← hZs]
  rw [hN] at hG
  linarith

/-! ### Pathwise closing of the two sums of (13.7) -/

set_option maxHeartbeats 1000000 in
/-- The two sums of (13.7) close pathwise (§13.8): at a good node `k` such that every node
`j < k` is good with `ε ≤ C_εe^{−s}/Y²` and the decay (13.35)
`‖v‖_∞ ≤ C_dY^{−1/2}(e^{−s}(1 + log Y)⁶ + e^{−.54s} + e^{−.02s})`, the sums over the nodes
`j ≤ k` are at most `Y^{−.45}/2` and `Y^{−1.3}/2`. The node `k` uses the crude caps and the
mesh. -/
theorem lowImproveSteps_intsPath (aE cg Cg CL CT aρ Ce Cd : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 ≤ Ce → 0 ≤ Cd →
    ∃ Ab 𝔪₁ : ℝ, 0 ≤ Ab ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * Ab + 6)) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ (ω : GridSpace (Site l) n Ωs) (k : ℕ),
    comparisonStep_good E 𝔪 cg ρ m g ω k →
    (∀ j < k, comparisonStep_good E 𝔪 cg ρ m g ω j ∧
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m ≤
        Ce * Real.exp (-gridTime g j) / m.im ^ 2 ∧
      supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).v ≤ Cd * m.im ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-gridTime g j) * (1 + Real.log m.im) ^ 6 +
          Real.exp (-(0.54 : ℝ) * gridTime g j) + Real.exp (-(0.02 : ℝ) * gridTime g j))) →
    (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).1 ≤ m.im ^ (-(0.45 : ℝ)) / 2 ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).2 ≤ m.im ^ (-(1.3 : ℝ)) / 2 := by
  intro haE hcg hCL hCT haρ hCe hCd
  obtain ⟨Cc, Ac, 𝔪c, hCc, hAc, hcrude⟩ :=
    typicalImproveSteps_crude aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Y₁, -, hY₁⟩ := lowImproveSteps_eventually (show (-(1 / 2) : ℝ) < -(0.45 : ℝ) by norm_num)
    (4 * (6 * Real.sqrt Ce + 159 * Cd)) 6
  obtain ⟨Y₂, -, hY₂⟩ := typicalImproveSteps_eventually (show (-(4 / 3) : ℝ) < -1.3 by norm_num)
    (4 * (5 * Ce ^ (2 / 3 : ℝ) + 3 * Ce))
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE (max Y₁ Y₂)
  refine ⟨Ac, max (max 𝔪c 𝔪y) (max (4 * Cc) 3), hAc, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT hmesh ρ hρ ω k hgoodk hnode
  subst hρ
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪C : 4 * Cc ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪3 : 3 ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYlog, -, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hYY₁ : Y₁ ≤ m.im := le_trans (le_max_left _ _) hYY
  have hYY₂ : Y₂ ≤ m.im := le_trans (le_max_right _ _) hYY
  have hY𝔪 : m.im ≤ 𝔪 := hYlog.trans ((Real.log_le_sub_one_of_pos h𝔪0).trans (by linarith))
  have h𝔪8 : 𝔪 ^ 8 ≤ (l : ℝ) ^ 2 := by
    have : (𝔪 ^ 4) ^ 2 ≤ (l : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := this
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hm1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hmt := typicalImproveSteps_meshTerm h𝔪3 h𝔪C hCc hAc h𝔪8 hY1 hY𝔪 hmesh
  have hcr : ∀ j, comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j →
      Real.sqrt ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v ≤ Cc * 𝔪 ^ Ac ∧
      ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m ≤ Cc * 𝔪 ^ Ac ∧
      0 ≤ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m :=
    fun j hg => hcrude 𝔪 h𝔪c l hl hlC E hE m hm hgap _ _ (typicalImproveSteps_time g j).1
      ((typicalImproveSteps_time g j).2.1.trans hT) hg.2
  obtain ⟨hk1, hk2, -⟩ := hcr k hgoodk
  have hΔk := typicalImproveSteps_time g k
  have hkterm : ∀ {u : ℝ}, u ≤ Cc * 𝔪 ^ Ac →
      (gridTime g (k + 1) - gridTime g k) * u ≤ m.im ^ (-1.3 : ℝ) / 4 := fun {u} hu => by
    have h0 : 0 ≤ Cc * 𝔪 ^ Ac := by positivity
    calc (gridTime g (k + 1) - gridTime g k) * u ≤ (gridTime g (k + 1) - gridTime g k) *
          (Cc * 𝔪 ^ Ac) := mul_le_mul_of_nonneg_left hu hΔk.2.2.1
      _ ≤ g.mesh * (Cc * 𝔪 ^ Ac) := mul_le_mul_of_nonneg_right hΔk.2.2.2.1 h0
      _ ≤ _ := hmt
  have m13 : m.im ^ (-1.3 : ℝ) ≤ m.im ^ (-(0.45 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  constructor
  · show ∑ j ∈ Finset.range (k + 1), (gridTime g (j + 1) - gridTime g j) *
        (Real.sqrt ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v) ≤ _
    rw [Finset.sum_range_succ]
    set P : ℝ := m.im ^ (-(1 / 2 : ℝ)) with hP
    set Lg : ℝ := (1 + Real.log m.im) ^ 6 with hLg
    have hP0 : 0 ≤ P := Real.rpow_nonneg hY0.le _
    have hLg1 : 1 ≤ Lg := one_le_pow₀ (by linarith [Real.log_nonneg hY1])
    have hYP : 1 / m.im ≤ P := by
      rw [hP, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    set a₁ : ℝ := Real.sqrt Ce / m.im with ha₁
    set a₂ : ℝ := Cd * P * Lg with ha₂
    set a₃ : ℝ := Cd * P with ha₃
    have ha₁0 : 0 ≤ a₁ := by positivity
    have ha₂0 : 0 ≤ a₂ := by positivity
    have ha₃0 : 0 ≤ a₃ := by positivity
    have hR : ∀ p : ℝ, 0 < p → p ≤ 1 → ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
        Real.exp (-(p * gridTime g j)) ≤ 3 / p := fun p hp hp1 =>
      lowImproveSteps_riemann g hm1 hp hp1 k
    have hsum : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
        (Real.sqrt ((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) +
        supNorm (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).v) ≤
        ∑ j ∈ Finset.range k, (a₁ * ((gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(1 / 2 * gridTime g j))) +
          a₂ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(1 * gridTime g j))) +
          a₃ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.54 * gridTime g j))) +
          a₃ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.02 * gridTime g j)))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      obtain ⟨hgj, hεj, hvj⟩ := hnode j hj'
      have hε0 := (hcr j hgj).2.2
      have hΔ0 := (typicalImproveSteps_time g j).2.2.1
      have hsε := Real.sqrt_le_sqrt hεj
      rw [typicalImproveSteps_sqrtBound hCe hY0, ← Real.exp_half] at hsε
      have e1 : Real.sqrt Ce * Real.exp (-gridTime g j / 2) / m.im =
          a₁ * Real.exp (-(1 / 2 * gridTime g j)) := by
        rw [ha₁]
        have : -gridTime g j / 2 = -(1 / 2 * gridTime g j) := by ring
        rw [this]
        ring
      have e2 : Cd * m.im ^ (-(1 / 2 : ℝ)) * (Real.exp (-gridTime g j) * (1 + Real.log m.im) ^ 6 +
          Real.exp (-(0.54 : ℝ) * gridTime g j) + Real.exp (-(0.02 : ℝ) * gridTime g j)) =
          a₂ * Real.exp (-(1 * gridTime g j)) + a₃ * Real.exp (-(0.54 * gridTime g j)) +
            a₃ * Real.exp (-(0.02 * gridTime g j)) := by
        rw [ha₂, ha₃, hP, hLg, one_mul, neg_mul, neg_mul]
        ring
      rw [e1] at hsε
      rw [e2] at hvj
      have key := add_le_add hsε hvj
      have := mul_le_mul_of_nonneg_left key hΔ0
      linarith
    have hsplit : ∑ j ∈ Finset.range k, (a₁ * ((gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(1 / 2 * gridTime g j))) +
          a₂ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(1 * gridTime g j))) +
          a₃ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.54 * gridTime g j))) +
          a₃ * ((gridTime g (j + 1) - gridTime g j) * Real.exp (-(0.02 * gridTime g j)))) =
        a₁ * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(1 / 2 * gridTime g j))) +
        a₂ * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(1 * gridTime g j))) +
        a₃ * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(0.54 * gridTime g j))) +
        a₃ * (∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) *
          Real.exp (-(0.02 * gridTime g j))) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have r1 := mul_le_mul_of_nonneg_left (hR (1 / 2) (by norm_num) (by norm_num)) ha₁0
    have r2 := mul_le_mul_of_nonneg_left (hR 1 one_pos le_rfl) ha₂0
    have r3 := mul_le_mul_of_nonneg_left (hR 0.54 (by norm_num) (by norm_num)) ha₃0
    have r4 := mul_le_mul_of_nonneg_left (hR 0.02 (by norm_num) (by norm_num)) ha₃0
    have hb := hY₁ m.im hYY₁
    have hc : a₁ * (3 / (1 / 2)) + a₂ * (3 / 1) + a₃ * (3 / 0.54) + a₃ * (3 / 0.02) ≤
        (6 * Real.sqrt Ce + 159 * Cd) * P * Lg := by
      have h1 : a₁ ≤ Real.sqrt Ce * P * Lg := by
        rw [ha₁, div_eq_mul_one_div]
        have := mul_le_mul_of_nonneg_left hYP (Real.sqrt_nonneg Ce)
        have h2 : Real.sqrt Ce * P ≤ Real.sqrt Ce * P * Lg :=
          le_mul_of_one_le_right (by positivity) hLg1
        linarith
      have h3 : a₃ ≤ Cd * P * Lg := le_mul_of_one_le_right ha₃0 hLg1
      have e : a₂ = Cd * P * Lg := ha₂
      norm_num
      nlinarith
    have hkt := hkterm hk1
    have hfin : (6 * Real.sqrt Ce + 159 * Cd) * P * Lg ≤ m.im ^ (-(0.45 : ℝ)) / 4 := by
      have e : 4 * (6 * Real.sqrt Ce + 159 * Cd) * m.im ^ (-(1 / 2) : ℝ) *
          (1 + Real.log m.im) ^ 6 = 4 * ((6 * Real.sqrt Ce + 159 * Cd) * P * Lg) := by
        rw [hP, hLg]; ring
      rw [e] at hb
      linarith
    linarith
  · show ∑ j ∈ Finset.range (k + 1), (gridTime g (j + 1) - gridTime g j) *
        (((clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ≤ _
    rw [Finset.sum_range_succ]
    have hsum := typicalImproveSteps_expSum g hm1 k (fun j => ((clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m) ^ (2 / 3 : ℝ) +
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).J 0 /
          (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)).m)
      (c₁ := 0) (c₂ := Ce / m.im ^ 2) (c₃ := (Ce / m.im ^ 2) ^ (2 / 3 : ℝ))
      le_rfl (by positivity) (by positivity) (by
        intro j hj
        obtain ⟨hg, hε, -⟩ := hnode j hj
        have hε0 := (hcr j hg).2.2
        have h23 := Real.rpow_le_rpow hε0 hε (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [typicalImproveSteps_powBound hCe] at h23
        have e : Ce * Real.exp (-gridTime g j) / m.im ^ 2 =
            Ce / m.im ^ 2 * Real.exp (-gridTime g j) := by ring
        rw [e] at hε
        linarith)
    have hb := hY₂ m.im hYY₂
    have hc : 6 * 0 + 3 * (Ce / m.im ^ 2) + 5 * (Ce / m.im ^ 2) ^ (2 / 3 : ℝ) ≤
        (5 * Ce ^ (2 / 3 : ℝ) + 3 * Ce) * m.im ^ (-(4 / 3) : ℝ) := by
      have e1 : (Ce / m.im ^ 2) ^ (2 / 3 : ℝ) = Ce ^ (2 / 3 : ℝ) * m.im ^ (-(4 / 3) : ℝ) := by
        rw [Real.div_rpow hCe (sq_nonneg _), show (m.im ^ 2 : ℝ) = m.im ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hY0.le, Real.rpow_neg hY0.le, div_eq_mul_inv]
        norm_num
      have e2 : Ce / m.im ^ 2 = Ce * m.im ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hY0.le, div_eq_mul_inv]; norm_cast
      have m2 : m.im ^ (-2 : ℝ) ≤ m.im ^ (-(4 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left m2 hCe
      nlinarith
    have hkt := hkterm hk2
    linarith


/-! ### The martingale and chaos parts stopped at a stopping index -/

set_option maxHeartbeats 1000000 in
/-- The site maxima of the martingale parts of `ν̃/Y` (§13.8): stopped at a stopping index
before which every node is good with `ε ≤ C_εe^{−s}/Y²`, some site and part reaches
`Y^{−.3}/16` with probability at most `𝔪^{−D_*−1}` (bracket `≤ C₂ε`). -/
theorem lowImproveSteps_nuMartProb (aE cg Cg CL CT aρ DS Ce : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < DS → 0 < Ce →
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ 1 →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (∀ ω j, j < τ ω → comparisonStep_good E 𝔪 cg ρ m g ω j ∧
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
        (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m ≤
        Ce * Real.exp (-gridTime g j) / m.im ^ 2) →
    (gridMeasure P).real {ω | ∃ c : Site l × Bool, ∃ k ≤ n, m.im ^ (-0.3 : ℝ) / 16 ≤
      |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        ∑ y, typicalImproveSteps_nuLin E 𝔪 cg ρ m g τ c j ω y * drawAt ω j y|} ≤
      𝔪 ^ (-(DS + 1)) := by
  intro haE hcg hCL hCT haρ hDS hC
  obtain ⟨Cq, Aq, C₂, 𝔪q, -, -, hC₂, hcaps⟩ :=
    comparisonStep_procCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cc, Ac, 𝔪c, -, -, hcrude⟩ :=
    typicalImproveSteps_crude aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hmeas⟩ := comparisonStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  have hcY0 : 0 < min aE 1 / (4 * Real.pi) := by
    have := lt_min haE one_pos
    positivity
  obtain ⟨Y₀, -, htail⟩ := typicalImproveSteps_expTail (p := 1.4) (K := 1536 * (C₂ * Ce)) (B := 4)
    (A := 2 * CL) (D := DS + 1) (by norm_num) (by positivity) (by norm_num) (by linarith)
    (by linarith) hcY0
  obtain ⟨𝔪y, h𝔪y2, hlarge⟩ := typicalImproveSteps_largeY aE haE Y₀
  refine ⟨max (max 1 𝔪q) (max 𝔪c (max 𝔪s 𝔪y)), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hm1 ρ hρ τ hτ htests
  subst hρ
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪c : 𝔪c ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, -, hlogY, -⟩ := hlarge 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  set σ : ℝ := Real.sqrt (3 * (C₂ * Ce)) / m.im with hσdef
  have hσ : 0 < σ := by positivity
  have hσ2 : σ ^ 2 = 3 * (C₂ * Ce) / m.im ^ 2 := by
    rw [hσdef, div_pow, Real.sq_sqrt (by positivity)]
  have ha : ∀ (c : Site l × Bool) j, Measurable[gridPast j]
      (typicalImproveSteps_nuLin (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j) := by
    intro c j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := ((hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT j).2 (fun d => diagonal d.ν)
      (by simp [comparisonNode_obs])).1
    refine measurable_pi_iff.mpr fun y => ?_
    have h1 : Measurable[gridPast j] fun ω => typicalImproveSteps_part c.2
        (comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g (fun d => diagonal d.ν) j y ω
          c.1 c.1) :=
      (typicalImproveSteps_part c.2).continuous.measurable.comp
        ((measurable_pi_apply c.1).comp ((measurable_pi_apply c.1).comp (hB y)))
    exact typicalImproveSteps_stopMeas hτ j h1
  have hcap : ∀ (c : Site l × Bool) ω, ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y ^ 2 ≤ σ ^ 2 := by
    intro c ω
    have hterm : ∀ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) * (C₂ * Ce / m.im ^ 2 * Real.exp (-gridTime g j)) := by
      intro j _
      have hΔ0 := (typicalImproveSteps_time g j).2.2.1
      have hv0 := (typicalImproveSteps_stepVar g hγ.le j).1
      by_cases hjτ : j < τ ω
      · have ht := htests ω j hjτ
        have hgood := ht.1
        have hcapj := (hcaps 𝔪 h𝔪q l hl hlC E hE m hm hgap n Ωs g hT ω j).2.1
        have hε0 := (hcrude 𝔪 h𝔪c l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
          (typicalImproveSteps_time g j).1 ((typicalImproveSteps_time g j).2.1.trans hT)
          hgood.2).2.2
        have hdb := typicalImproveSteps_diagBracket hv0 (mul_nonneg (mul_nonneg hC₂.le hΔ0) hε0)
          (fun y => comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
            (fun d => diagonal d.ν) j y ω) hcapj c.1
        have hle : ∑ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y ^ 2
            ≤ ∑ y, ‖comparisonStep_linProc E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
              (fun d => diagonal d.ν) j y ω c.1 c.1‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          simp only [typicalImproveSteps_nuLin, hjτ, ↓reduceIte]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((typicalImproveSteps_part_facts c.2).1 _) 2
        have hεb := ht.2
        have h1 := mul_le_mul_of_nonneg_left hle hv0
        have h2 := mul_le_mul_of_nonneg_left hεb (mul_nonneg hC₂.le hΔ0)
        have e : C₂ * (gridTime g (j + 1) - gridTime g j) * (Ce * Real.exp (-gridTime g j) /
            m.im ^ 2) = (gridTime g (j + 1) - gridTime g j) *
            (C₂ * Ce / m.im ^ 2 * Real.exp (-gridTime g j)) := by ring
        linarith
      · have h0 : ∀ y, typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y = 0 :=
          fun y => by simp only [typicalImproveSteps_nuLin, hjτ, ↓reduceIte]
        simp only [h0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    have hs := typicalImproveSteps_expSum g hm1 n
      (fun j => C₂ * Ce / m.im ^ 2 * Real.exp (-gridTime g j)) (c₁ := 0)
      (c₂ := C₂ * Ce / m.im ^ 2) (c₃ := 0) le_rfl (by positivity) le_rfl
      (fun j _ => by simp)
    rw [hσ2]
    have e : 6 * 0 + 3 * (C₂ * Ce / m.im ^ 2) + 5 * 0 = 3 * (C₂ * Ce) / m.im ^ 2 := by ring
    linarith
  have hmart := typicalImproveSteps_mart P g hγ
    (fun c j ω y => typicalImproveSteps_nuLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ c j ω y)
    ha hσ (r := m.im ^ (-0.3 : ℝ) / 16) (by positivity) hcap
  refine hmart.trans ?_
  rw [typicalImproveSteps_cardFam]
  have hr : -(m.im ^ (-0.3 : ℝ) / 16) ^ 2 / (2 * σ ^ 2) =
      -(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * Ce))) := by
    have e1 : (m.im ^ (-0.3 : ℝ)) ^ 2 * m.im ^ 2 = m.im ^ (1.4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
      norm_num
    rw [hσ2, ← e1]
    field_simp
    ring
  rw [hr]
  have hV := typicalImproveSteps_Vle h𝔪0.le hlC
  have ht := htail m.im hYY 𝔪 (by linarith) hlogY
  have hexp0 := Real.exp_pos (-(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * Ce))))
  calc 2 * (2 * (l : ℝ) ^ 2) * Real.exp (-(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * Ce))))
      ≤ 4 * 𝔪 ^ (2 * CL) * Real.exp (-(m.im ^ (1.4 : ℝ) / (1536 * (C₂ * Ce)))) := by
        nlinarith
    _ ≤ _ := ht

set_option maxHeartbeats 1000000 in
/-- The site maxima of the martingale parts `M_i` of `Z'` (§13.8, (13.19)): stopped at a
stopping index before which the bracket of `Z'_i` over each step is at most `Δs_j b_j`, with
`b_j ≥ 0` and `∑_j Δs_j b_j ≤ S`, some site reaches `r` with probability at most
`2V exp(−r²/(2S))`. -/
theorem lowImproveSteps_zMartProb (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ →
    ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    ∀ (b : ℕ → ℝ) (S r : ℝ), 0 < S → 0 ≤ r → (∀ j, 0 ≤ b j) →
    (∀ ω j, j < τ ω → ∀ i, g.stepVarN (1 / 𝔪) j *
      ∑ y, typicalImproveSteps_zLin E 𝔪 cg ρ m g i j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) * b j) →
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) * b j ≤ S →
    (gridMeasure P).real {ω | ∃ i : Site l, ∃ k ≤ n, r ≤
      |∑ j ∈ Finset.range k, Real.sqrt (g.stepVarN (1 / 𝔪) j) *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg ρ m g τ i j ω y * drawAt ω j y|} ≤
      2 * (l : ℝ) ^ 2 * Real.exp (-r ^ 2 / (2 * S)) := by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hzmeas⟩ := typicalImproveSteps_zMeas aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨max 𝔪s 1, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT ρ hρ τ hτ b S r hS hr hb hbr hsum
  subst hρ
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_max_left _ _) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have hγ : (0 : ℝ) < 1 / 𝔪 := by
    have : (0 : ℝ) < 𝔪 := by linarith
    positivity
  set σ : ℝ := Real.sqrt S with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr hS
  have hσ2 : σ ^ 2 = S := Real.sq_sqrt hS.le
  have ha : ∀ (i : Site l) j, Measurable[gridPast j]
      (typicalImproveSteps_zLinS (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j) := by
    intro i j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := (hzmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT i j).1
    refine measurable_pi_iff.mpr fun y => ?_
    exact typicalImproveSteps_stopMeas hτ j (hB y)
  have hcap : ∀ (i : Site l) ω, ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
      ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y ^ 2 ≤
        σ ^ 2 := by
    intro i ω
    have hterm : ∀ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j *
        ∑ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y ^ 2 ≤
        (gridTime g (j + 1) - gridTime g j) * b j := by
      intro j _
      have hΔ0 := (typicalImproveSteps_time g j).2.2.1
      by_cases hjτ : j < τ ω
      · have e : ∀ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y =
            typicalImproveSteps_zLin E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω y := fun y => by
          simp only [typicalImproveSteps_zLinS, hjτ, ↓reduceIte]
        simp only [e]
        exact hbr ω j hjτ i
      · have h0 : ∀ y, typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y =
            0 := fun y => by simp only [typicalImproveSteps_zLinS, hjτ, ↓reduceIte]
        simp only [h0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
          mul_zero]
        exact mul_nonneg hΔ0 (hb j)
    rw [hσ2]
    exact (Finset.sum_le_sum hterm).trans hsum
  have hmart := typicalImproveSteps_mart P g hγ
    (fun i j ω y => typicalImproveSteps_zLinS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω y)
    ha hσ (r := r) hr hcap
  refine hmart.trans (le_of_eq ?_)
  rw [typicalImproveSteps_cardSite, hσ2]

set_option maxHeartbeats 1000000 in
/-- The chaos parts of `Z'` (§13.8): stopped at a stopping index, some site reaches a threshold
`r` with `r^{−2} ≤ 256V` with probability at most `𝔪^{−D_*−1}` once `δ_g ≤ V^{−A}`. -/
theorem lowImproveSteps_zChaosProb (aE cg Cg CL CT aρ DS : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → 0 < DS →
    ∃ Ac 𝔪₁ : ℝ, 0 ≤ Ac ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ac) →
    ∀ ρ : ℝ, ρ = ((l : ℝ) ^ 2) ^ (-aρ) →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    ∀ r : ℝ, 0 < r → 1 / r ^ 2 ≤ 256 * (l : ℝ) ^ 2 →
    (gridMeasure P).real {ω | ∃ i : Site l, ∃ k ≤ n, r ≤
      |∑ j ∈ Finset.range k, g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g τ i j ω *ᵥ drawAt ω j) -
          (typicalImproveSteps_zQuadS E 𝔪 cg ρ m g τ i j ω).trace)|} ≤ 𝔪 ^ (-(DS + 1)) := by
  intro haE hcg hCL hCT haρ hDS
  obtain ⟨Cq, Aq, 𝔪q, hCq, hAq, hzcaps⟩ :=
    typicalImproveSteps_zCaps aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hzmeas⟩ := typicalImproveSteps_zMeas aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨6 + 2 * Aq + (DS + 1) + 1, max (max 𝔪q 𝔪s) (max 2 (3072 * Cq ^ 2)), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh ρ hρ τ hτ r hr hr2
  subst hρ
  have h𝔪q : 𝔪q ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪K : 3072 * Cq ^ 2 ≤ 𝔪 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h𝔪)
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : (0 : ℝ) < (l : ℝ) ^ 2 := by linarith
  have h𝔪V : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h1 : 𝔪 ≤ 𝔪 ^ 4 := by
      have : (1 : ℝ) ≤ 𝔪 ^ 3 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 3]
    have h2 : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hHm : ∀ (i : Site l) j, Measurable[gridPast j]
      (typicalImproveSteps_zQuadS (Ωs := Ωs) E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j) := by
    intro i j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have hB := (hzmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT i j).2
    have h1 : Measurable[gridPast j] fun ω => typicalImproveSteps_zQuad E 𝔪 cg
        (((l : ℝ) ^ 2) ^ (-aρ)) m g i j ω :=
      measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun y' => hB y y'
    exact typicalImproveSteps_stopMeas hτ j h1
  have hcapH : ∀ (i : Site l) j ω a b,
      |typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g τ i j ω a b| ≤
        Cq * ((l : ℝ) ^ 2) ^ Aq := by
    intro i j ω a b
    have hC0 : 0 ≤ Cq * ((l : ℝ) ^ 2) ^ Aq := by
      have : 0 < Cq := by linarith
      positivity
    by_cases hjτ : j < τ ω
    · by_cases hg : comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j
      · simp only [typicalImproveSteps_zQuadS, hjτ, ↓reduceIte, typicalImproveSteps_zQuad, hg,
          Matrix.of_apply]
        have hc := hzcaps 𝔪 h𝔪q l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) j ω, gridTime g j)
          ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω j).getD 0)
          (typicalImproveSteps_time g j).1 ((typicalImproveSteps_time g j).2.1.trans hT) hg.2
        obtain ⟨-, hc⟩ := hc
        obtain ⟨hcd, hcb⟩ := hc i
        have hr0 : 0 < 1 / Cq * ((l : ℝ) ^ 2) ^ (-Aq) := by
          have : 0 < Cq := by linarith
          positivity
        have hmem : (gridX g (1 / 𝔪) j ω, gridTime g j) ∈ {q : (Site l → ℝ) × ℝ |
            ‖q.1 - (gridX g (1 / 𝔪) j ω, gridTime g j).1‖ +
              |q.2 - (gridX g (1 / 𝔪) j ω, gridTime g j).2| <
              1 / Cq * ((l : ℝ) ^ 2) ^ (-Aq)} := by
          simp only [Set.mem_setOf_eq, sub_self, norm_zero, abs_zero, add_zero]
          exact hr0
        have hql :=
          typicalImproveSteps_quad_le (isOpen_lt (by fun_prop) continuous_const) hcd hmem a b
        have hb2 := hcb _ hmem 2 (by simp)
        exact (Complex.abs_re_le_norm _).trans (hql.trans hb2)
      · simp only [typicalImproveSteps_zQuadS, hjτ, ↓reduceIte, typicalImproveSteps_zQuad, hg,
          Matrix.zero_apply, abs_zero]
        exact hC0
    · simp only [typicalImproveSteps_zQuadS, hjτ, ↓reduceIte, Matrix.zero_apply, abs_zero]
      exact hC0
  have hch := typicalImproveSteps_chaos P g (γ := 1 / 𝔪) (r := r)
    hr (fun i j ω => typicalImproveSteps_zQuadS E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g
      τ i j ω) hHm hcapH
  refine hch.trans ?_
  rw [typicalImproveSteps_cardSite]
  have hsv := (stepVar_sum_pow_le g hγ).1
  have hγ1 : (1 / 𝔪) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
  have hm0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have hsv' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ ((l : ℝ) ^ 2) ^
      (-(6 + 2 * Aq + (DS + 1) + 1)) := by
    refine hsv.trans ?_
    calc (1 / 𝔪) ^ 2 * g.mesh ≤ 1 * g.mesh := mul_le_mul_of_nonneg_right hγ1 hm0
      _ = g.mesh := one_mul _
      _ ≤ _ := hmesh
  have hvt := typicalImproveSteps_vtail (K := 3072 * Cq ^ 2) (a := 6 + 2 * Aq)
    (b := 6 + 2 * Aq + (DS + 1) + 1) (D := DS + 1) (by linarith) h𝔪V
    (h𝔪K.trans h𝔪V) (by linarith) le_rfl
  have hpowV : ((l : ℝ) ^ 2) ^ (6 + 2 * Aq) =
      ((l : ℝ) ^ 2) ^ 6 * (((l : ℝ) ^ 2) ^ Aq) ^ 2 := by
    rw [Real.rpow_add hV0, show 2 * Aq = Aq * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hV0.le]
    norm_cast
  set W : ℝ := (l : ℝ) ^ 2 with hW
  set S : ℝ := ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 with hS
  set R : ℝ := r ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hstep : W * (12 * W ^ 4 * (Cq * W ^ Aq) ^ 2 * S / R) ≤
      3072 * Cq ^ 2 * W ^ (6 + 2 * Aq) * W ^ (-(6 + 2 * Aq + (DS + 1) + 1)) := by
    rw [hpowV]
    have e1 : W * (12 * W ^ 4 * (Cq * W ^ Aq) ^ 2 * S / R) =
        12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * S * (1 / R) := by ring
    rw [e1]
    have hW5 : 0 ≤ 12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 := by positivity
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    calc 12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * S * (1 / R)
        ≤ 12 * Cq ^ 2 * W ^ 5 * (W ^ Aq) ^ 2 * W ^ (-(6 + 2 * Aq + (DS + 1) + 1)) *
            (256 * W) := mul_le_mul (mul_le_mul_of_nonneg_left hsv' hW5) hr2
              (by positivity) (by positivity)
      _ = _ := by ring
  linarith

end Anderson2D.Evol
