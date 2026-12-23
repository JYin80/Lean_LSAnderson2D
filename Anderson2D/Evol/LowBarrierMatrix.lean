module

public import Anderson2D.Evol.LowBarrierRates
public import Anderson2D.Evol.LowBarrierMatrixProc

/-!
# The barriers of the columns after `T₀`, §13.8

The scalar barrier event from deterministic node bounds, the barrier events of the two scalar
column processes, and the closing of the barriers (13.34): in the window and the low ratio, the
three column quantities stay below `.9` times the barriers at every node after `T₀` before `τ₂`,
outside a small probability.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The scalar barrier events from the node pins -/

/-- `‖f‖_{p,μ} ≥ 0` for `η ≥ 0`. -/
private theorem chain_muNorm_nonneg {η : ℝ} (hη : 0 ≤ η) (p : ℝ) (f : Site l → ℂ) :
    0 ≤ muNorm l η p f :=
  Real.rpow_nonneg (mul_nonneg hη (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
    (norm_nonneg _) _)) _

/-- The node times increase along `ℕ`. -/
private theorem chain_gridTime_mono {n : ℕ} (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b := by
  simp only [gridTime]
  refine g.strictMono.monotone ?_
  rw [Fin.mk_le_mk]
  exact min_le_min_right n h

/-- `k_{T₀} ≤ n`. -/
private theorem chain_nodeT0_le {n : ℕ} (g : GridNodes n) (T₀ : ℝ) : nodeT0 g T₀ ≤ n := by
  unfold nodeT0
  refine Finset.sup_le fun k hk => ?_
  have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
  simp only [id]
  omega

/-- A node with `s_k > log T₀` comes after `k_{T₀}`, for `T₀ ≥ 1`. -/
private theorem chain_nodeT0_lt {n : ℕ} (g : GridNodes n) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {k : ℕ}
    (hk : Real.log T₀ < gridTime g k) : nodeT0 g T₀ < k := by
  by_contra h
  push Not at h
  exact absurd (typicalImproveSteps_nodeT0 g hT₀ h) (not_le.2 hk)

/-- If `k_{T₀} < n`, the node after `k_{T₀}` has `s > log T₀`. -/
private theorem chain_nodeT0_next {n : ℕ} (g : GridNodes n) (T₀ : ℝ) (h : nodeT0 g T₀ < n) :
    Real.log T₀ < gridTime g (nodeT0 g T₀ + 1) := by
  by_contra hc
  push Not at hc
  have hmem : nodeT0 g T₀ + 1 ∈
      (Finset.range (n + 1)).filter fun k => gridTime g k ≤ Real.log T₀ :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc⟩
  have hle : nodeT0 g T₀ + 1 ≤ nodeT0 g T₀ := Finset.le_sup (f := id) hmem
  omega

/-- Each barrier (13.34) [cl:barriers] is at least `1` for `T₀, T ≥ 1`. -/
private theorem chain_bar_one {T₀ T : ℝ} (hT₀ : 1 ≤ T₀) (hT : 1 ≤ T) :
    1 ≤ barL T₀ T ∧ 1 ≤ barH T₀ T ∧ 1 ≤ barU T₀ T := by
  have h0 : 0 < T₀ := by linarith
  have key : ∀ a c : ℝ, 0 ≤ c → c ≤ a → 1 ≤ T₀ ^ a * (T / T₀) ^ c := by
    intro a c hc hca
    have h1 : T₀ ^ a * (T / T₀) ^ c = T₀ ^ (a - c) * T ^ c := by
      rw [Real.div_rpow (by linarith) h0.le, Real.rpow_sub h0]
      field_simp
    rw [h1]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hT₀ (by linarith))
      (Real.one_le_rpow hT hc)
  exact ⟨key _ _ (by norm_num) (by norm_num), key _ _ (by norm_num) (by norm_num),
    key _ _ (by norm_num) (by norm_num)⟩

/-- The barriers `L_b`, `H_b` of (13.34) [cl:barriers] increase in `T`. -/
private theorem chain_bar_mono {T₀ T T' : ℝ} (hT₀ : 0 < T₀) (hT : 0 ≤ T) (hTT : T ≤ T') :
    barL T₀ T ≤ barL T₀ T' ∧ barH T₀ T ≤ barH T₀ T' := by
  have key : ∀ a c : ℝ, 0 ≤ c → T₀ ^ a * (T / T₀) ^ c ≤ T₀ ^ a * (T' / T₀) ^ c := fun a c hc =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hT hT₀.le)
      (div_le_div_of_nonneg_right hTT hT₀.le) hc) (Real.rpow_nonneg hT₀.le _)
  exact ⟨key _ _ (by norm_num), key _ _ (by norm_num)⟩

/-- The column levels of §13.8 are at least `1` for `L₁, T₀ ≥ 1` and `s ≥ 0`. -/
private theorem chain_lowBar_one {L₁ T₀ s : ℝ} (hL₁ : 1 ≤ L₁) (hT₀ : 1 ≤ T₀) (hs : 0 ≤ s) :
    1 ≤ lowBar L₁ T₀ barL s ∧ 1 ≤ lowBar L₁ T₀ barH s ∧ 1 ≤ lowBar L₁ T₀ barU s := by
  obtain ⟨h1, h2, h3⟩ := chain_bar_one hT₀ (Real.one_le_exp hs)
  by_cases h : s ≤ Real.log T₀
  · simp only [lowBar, h, ↓reduceIte]
    exact ⟨hL₁, hL₁, hL₁⟩
  · simp only [lowBar, h, ↓reduceIte]
    exact ⟨h1, h2, h3⟩

/-- `|F_ab| ≤ 2/η` and `|p_o(j)| ≤ 2/η` for `0 < η = Im z ≤ 1`. -/
private theorem chain_kernel_profile {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) :
    (∀ a b : Site l, ‖freeKernel l z a b‖ ≤ 2 / z.im) ∧
      ∀ o j : Site l, |colProfile l z o j| ≤ 2 / z.im := by
  refine ⟨fun a b => ?_, fun o j => ?_⟩
  · refine (freeKernel_norm_le_exp z hz hz1 a b).trans ?_
    have h1 : Real.exp (-(z.im / 16) *
        ((cyclicDist a.1 b.1 + cyclicDist a.2 b.2 : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ ((cyclicDist a.1 b.1 + cyclicDist a.2 b.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : 0 ≤ z.im / 16 := by positivity
      nlinarith
    calc 2 / z.im * _ ≤ 2 / z.im * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 / z.im := mul_one _
  · have hw : 1 ≤ crossWeight l j o := by
      unfold crossWeight
      have h1 : (0 : ℝ) ≤ (cyclicDist (j.1 + j.2) (o.1 + o.2) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (cyclicDist (j.1 - j.2) (o.1 - o.2) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have ht0 : 0 < z.im * crossWeight l j o := by positivity
    have hzt : z.im ≤ z.im * crossWeight l j o := by nlinarith
    have hR : 0 < kernelRatio z := by unfold kernelRatio; positivity
    obtain ⟨hlo, hhi⟩ := convProfile_bounds (kernelRatio z) hR _ ht0 (1 / 2)
      ⟨by norm_num, by norm_num⟩
    have hp : colProfile l z o j = convProfile (kernelRatio z) (z.im * crossWeight l j o) := rfl
    have hpos : 0 ≤ convProfile (kernelRatio z) (z.im * crossWeight l j o) :=
      le_trans (le_min (Real.rpow_nonneg ht0.le _) (inv_nonneg.2 ht0.le)) hlo
    rw [hp, abs_of_nonneg hpos]
    calc _ ≤ (z.im * crossWeight l j o) ^ (-(1 / 2 : ℝ)) := hhi
      _ ≤ z.im ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hz hzt (by norm_num)
      _ ≤ z.im ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hz hz1 (by norm_num)
      _ = 1 / z.im := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 2 / z.im := div_le_div_of_nonneg_right (by norm_num) hz.le

/-- The real part of the second-order term of a step: for a real draw `w`, a real `v` and
`c ≠ 0`, `Re((v/2)(wᵀHw − tr H)) = c(v/2)(wᵀH′w − tr H′)` with `H′ = Re H/c`. -/
private theorem chain_re_quad (H : Matrix (Site l) (Site l) ℂ) (w : Site l → ℝ) (v c : ℝ)
    (hc : c ≠ 0) :
    (((v / 2 : ℝ) : ℂ) * ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace)).re =
      c * (v / 2 * (w ⬝ᵥ ((of fun y y' => (H y y').re / c) *ᵥ w) -
        (of fun y y' => (H y y').re / c).trace)) := by
  simp only [Complex.re_ofReal_mul, Complex.sub_re, dotProduct, mulVec, trace, diag, of_apply,
    Complex.re_sum, Complex.re_mul_ofReal]
  have e1 : ∑ y, w y * ∑ y', (H y y').re / c * w y' =
      (∑ y, w y * ∑ y', (H y y').re * w y') / c := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    ring
  have e2 : ∑ y, (H y y).re / c = (∑ y, (H y y).re) / c := (Finset.sum_div _ _ _).symm
  have e3 : ∑ y, ((w y : ℂ) * ∑ y', H y y' * (w y' : ℂ)).re =
      ∑ y, w y * ∑ y', (H y y').re * w y' := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.re_mul_ofReal]
  rw [e1, e2]
  field_simp

/-- `V · V^a · V^b = V^{1+a+b}` for `V > 0`. -/
private theorem chain_rpow3 {V : ℝ} (hV : 0 < V) (a b : ℝ) :
    V * V ^ a * V ^ b = V ^ (1 + a + b) := by
  rw [Real.rpow_add hV, Real.rpow_add hV, Real.rpow_one]

set_option maxHeartbeats 1000000 in -- the expansion, the tails and the union bound in one proof
/-- One scalar barrier event of §13.8 from the node pins: in the window, for a
`C³` function `Φ` of `G̃` with derivative caps `C_Φηl²R⁴` on the balls of radius
`R ≥ max(1, 2/η)`, weights `b_j ≥ 1` increasing, and deterministic node bounds `R_j` of the
squared noise rate and `D_j ≥ 0` of the real part of the generator (the latter under a pathwise
clause `Extra`) at the nodes `k_{T₀} ≤ j < n` with `s_j ≤ 3 log Y` passing the state tests of
§13.8, whose normalized sums are at most `1/(10⁴(D_* + 2)log 𝔪)` and `1/100`: for every stopping
index `τ`, outside probability `𝔪^{−D_*}` no path has `Re Φ(G̃) ≤ c₀` at `k_{T₀}`, `Extra` at every
node `k ≤ min(τ, τ₂, n)`, and `Re Φ(G̃) > c₀ + .3b_k` at some such node with `s_k > log T₀`. -/
theorem lowBarrierScalar_event (aE cg Cg CL CT aρ CΦ DS : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (hCT : CT ≤ 7) (haρ : 19 ≤ aρ) (hCΦ : 0 < CΦ) (hDS : 0 < DS) :
    ∃ Ag 𝔪₁ : ℝ, 0 ≤ Ag ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ L₁ T₀ c₀ : ℝ, 1 ≤ T₀ →
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    ∀ Φ : (Site l → Site l → ℂ) → ℂ, ContDiff ℝ 3 Φ →
    (∀ R : ℝ, 1 ≤ R → 2 / z.im ≤ R → ∀ M : Site l → Site l → ℂ, ‖M‖ ≤ R → ∀ i ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ i Φ M‖ ≤ CΦ * z.im * (l : ℝ) ^ 2 * R ^ 4) →
    ∀ b D R : ℕ → ℝ, (∀ j, 1 ≤ b j) → Monotone b → (∀ j, 0 ≤ D j) → (∀ j, 0 ≤ R j) →
    ∀ Extra : GridSpace (Site l) n Ωs → ℕ → Prop,
    (∀ ω j, nodeT0 g T₀ ≤ j → j < n → gridTime g j ≤ 3 * Real.log m.im →
      lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
        (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j →
      remVar (1 / 𝔪) (gridTime g j) * ∑ y, ‖lowBarrierGrid_d1 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q)) (gridX g (1 / 𝔪) j ω, gridTime g j) y‖ ^ 2
        ≤ R j ∧
      (Extra ω j → (gen (1 / 𝔪) (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q)) (gridX g (1 / 𝔪) j ω, gridTime g j)).re
        ≤ D j)) →
    (∑ j ∈ (Finset.range n).filter (fun j => nodeT0 g T₀ ≤ j ∧ gridTime g j ≤ 3 * Real.log m.im),
      (gridTime g (j + 1) - gridTime g j) * R j / b j ^ 2) * (10000 * (DS + 2) * Real.log 𝔪) ≤ 1 →
    ∑ j ∈ (Finset.range n).filter (fun j => nodeT0 g T₀ ≤ j ∧ gridTime g j ≤ 3 * Real.log m.im),
      (gridTime g (j + 1) - gridTime g j) * D j / b j ≤ 1 / 100 →
    (gridMeasure P).real {ω |
      (Φ (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G).re ≤ c₀ ∧
      (∀ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n → Extra ω k) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧ c₀ + 0.3 * b k < (Φ (typData E 𝔪 ρ m g ω k).G).re} ≤
      𝔪 ^ (-DS) := by
  obtain ⟨C₁, A₁, 𝔪e, hC₁, hA₁, hexp⟩ :=
    lowBarrierGrid_expand aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪m, hmeas⟩ := lowBarrierGrid_measurable aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪s, hstop⟩ := lowStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  set A₂ : ℝ := 5 * A₁ + 6 with hA₂
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; linarith
  obtain ⟨Ab, 𝔪b, hAb, hball⟩ := typicalImproveSteps_ballProb C₁ A₂ DS hC₁ hA₂0 hDS
  obtain ⟨𝔪y, h𝔪y2, hY⟩ := typicalImproveSteps_largeY aE haE 1
  set Ac : ℝ := CΦ * C₁ * (C₁ + 1) ^ 4 + 30000 + 7 * C₁ with hAc
  set Ag : ℝ := max Ab (4 * A₂ + 2 * DS + 10) with hAg
  refine ⟨Ag, max (max (max 𝔪e 𝔪m) (max 𝔪s 𝔪b)) (max 𝔪y Ac),
    le_trans hAb (le_max_left _ _), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT hmesh z ρ L₁ T₀ c₀ hT₀ τ hτ Φ hΦ hcaps
    b D R hb1 hbm hD0 hR0 Extra hnode hsumR hsumD
  have h𝔪e : 𝔪e ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪m : 𝔪m ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪s : 𝔪s ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪b : 𝔪b ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪A : Ac ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hAc1 : CΦ * C₁ * (C₁ + 1) ^ 4 ≤ 𝔪 := by
    have : 0 ≤ 7 * C₁ := by linarith
    linarith
  have h𝔪30 : 30000 ≤ 𝔪 := by
    have : 0 ≤ CΦ * C₁ * (C₁ + 1) ^ 4 := by positivity
    linarith
  have h𝔪7 : 7 * C₁ ≤ 𝔪 := by
    have : 0 ≤ CΦ * C₁ * (C₁ + 1) ^ 4 := by positivity
    linarith
  obtain ⟨-, hY1, hYlog, -, -⟩ := hY 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hlog0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV1 : 1 ≤ V :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hV0 : 0 < V := by linarith
  have h𝔪8 : 𝔪 ^ 8 ≤ V := by
    have h := pow_le_pow_left₀ (by positivity) hl 2
    calc 𝔪 ^ 8 = (𝔪 ^ 4) ^ 2 := by ring
      _ ≤ _ := h
  have h𝔪V : 𝔪 ≤ V := by
    have : 𝔪 ≤ 𝔪 ^ 8 := by
      have h1 : (1 : ℝ) ≤ 𝔪 ^ 7 := one_le_pow₀ (by linarith)
      nlinarith [pow_succ 𝔪 7]
    linarith
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hz0 : 0 < z.im := by rw [hzim]; positivity
  have h2z : 2 / z.im ≤ V := by
    have e : 2 / z.im = 2 * 𝔪 / m.im := by rw [hzim]; field_simp
    rw [e, div_le_iff₀ hY0]
    have h1 : 2 * 𝔪 ≤ 𝔪 ^ 8 := by
      have h1 : (2 : ℝ) ≤ 𝔪 ^ 7 :=
        h𝔪2.trans (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith [pow_succ 𝔪 7]
    nlinarith
  -- the cap `K` on the step ball and its size
  have hVA1 : 1 ≤ V ^ A₁ := Real.one_le_rpow hV1 hA₁
  set Rb : ℝ := C₁ * V ^ A₁ + 2 / z.im with hRb
  set K : ℝ := CΦ * z.im * (l : ℝ) ^ 2 * Rb ^ 4 with hK
  have h2z0 : 0 ≤ 2 / z.im := by positivity
  have hC1VA : 1 ≤ C₁ * V ^ A₁ := by nlinarith
  have hRb1 : 1 ≤ Rb := by rw [hRb]; linarith
  have hcapK : ∀ M : Site l → Site l → ℂ, ‖M‖ ≤ C₁ * V ^ A₁ → ∀ i ≤ (3 : ℕ),
      ‖iteratedFDeriv ℝ i Φ M‖ ≤ K :=
    fun M hM i hi => hcaps Rb hRb1 (by rw [hRb]; linarith) M (by rw [hRb]; linarith) i hi
  have hK0 : 0 ≤ K := by positivity
  have hKV : K * (C₁ * V ^ A₁) ≤ V ^ A₂ := by
    have hz1 : z.im ≤ 1 := by
      rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
      have := Real.log_le_sub_one_of_pos h𝔪0
      linarith
    have hVa : V ^ A₁ ≤ V ^ (A₁ + 1) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have hVb : V ≤ V ^ (A₁ + 1) := by
      calc V = V ^ (1 : ℝ) := (Real.rpow_one V).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have hRbB : Rb ≤ (C₁ + 1) * V ^ (A₁ + 1) := by
      have : C₁ * V ^ A₁ ≤ C₁ * V ^ (A₁ + 1) := mul_le_mul_of_nonneg_left hVa hC₁0.le
      nlinarith
    have e4 : ((C₁ + 1) * V ^ (A₁ + 1)) ^ 4 = (C₁ + 1) ^ 4 * V ^ ((A₁ + 1) * 4) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hV0.le]
      norm_num
    calc K * (C₁ * V ^ A₁) = CΦ * z.im * V * Rb ^ 4 * (C₁ * V ^ A₁) := by rw [hK]
      _ ≤ CΦ * 1 * V * ((C₁ + 1) * V ^ (A₁ + 1)) ^ 4 * (C₁ * V ^ A₁) := by gcongr
      _ = CΦ * C₁ * (C₁ + 1) ^ 4 * (V * V ^ ((A₁ + 1) * 4) * V ^ A₁) := by rw [e4]; ring
      _ = CΦ * C₁ * (C₁ + 1) ^ 4 * V ^ (5 * A₁ + 5) := by
          rw [chain_rpow3 hV0]; ring_nf
      _ ≤ V * V ^ (5 * A₁ + 5) := by
          gcongr
          linarith
      _ = V ^ A₂ := by
          rw [hA₂, show 5 * A₁ + 6 = 1 + (5 * A₁ + 5) by ring, Real.rpow_add hV0 1 (5 * A₁ + 5),
            Real.rpow_one]
  -- the mesh
  have hmesh0 : 0 ≤ g.mesh := le_trans (typicalImproveSteps_time g 0).2.2.1
    (typicalImproveSteps_time g 0).2.2.2.1
  have hmeshAb : g.mesh ≤ V ^ (-Ab) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hmeshA2 : g.mesh ≤ V ^ (-(2 * A₂ + 6)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg
      ((by linarith : 2 * A₂ + 6 ≤ 4 * A₂ + 2 * DS + 10).trans (le_max_right _ _))))
  -- the stops
  set k₀ := nodeT0 g T₀ with hk₀
  set τ₂ : GridSpace (Site l) n Ωs → ℕ := secondStop E 𝔪 cg ρ m g L₁ T₀ with hτ₂
  have hτ₂s : IsStopIdx (ι := Site l) 0 τ₂ :=
    (hstop 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT L₁ T₀ (m.im ^ (3 : ℝ)) (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
      (m.im ^ (-(1.3 : ℝ)))).2
  have hstp : ∀ ω j, j < τ₂ ω → j < n ∧ gridTime g j ≤ 3 * Real.log m.im ∧
      lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
        (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j := by
    intro ω j hj
    obtain ⟨hpre1, hpre2, -⟩ := lowStop_prefix E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (3 : ℝ))
      (m.im ^ (0.8 : ℝ)) (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ)))
      (m.im ^ (-(1.3 : ℝ))) ω
    have hjT : j ≤ nodeT0 g (m.im ^ (3 : ℝ)) := (le_of_lt hj).trans hpre1
    refine ⟨lt_of_lt_of_le hj (hpre1.trans (chain_nodeT0_le g _)), ?_, hpre2 j hj⟩
    have h3 := typicalImproveSteps_nodeT0 g (Real.one_le_rpow hY1 (by norm_num)) hjT
    rwa [Real.log_rpow hY0] at h3
  -- the stopped coefficients
  classical
  let aB : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun j ω y =>
    if k₀ ≤ j then (lowBarrierGrid_lin E 𝔪 cg ρ m g Φ j y ω).re / b j else 0
  let a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun j ω =>
    if j < τ ω then (if j < τ₂ ω then aB j ω else 0) else 0
  let HB : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ := fun j ω =>
    if k₀ ≤ j then of fun y y' => (lowBarrierGrid_quad E 𝔪 cg ρ m g Φ j ω y y').re / b j else 0
  let H : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ := fun j ω =>
    if j < τ ω then (if j < τ₂ ω then HB j ω else 0) else 0
  have ha : ∀ j, Measurable[gridPast j] (a j) := by
    intro j
    have hlin := (hmeas 𝔪 h𝔪m l hl hlC E hE m hm hgap n Ωs g hT Φ hΦ j).1
    have h1 : Measurable[gridPast j] (aB j) := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
      refine measurable_pi_iff.mpr fun y => ?_
      by_cases hj : k₀ ≤ j
      · simp only [aB, hj, ↓reduceIte]
        exact (Complex.measurable_re.comp (hlin y)).div_const _
      · simp only [aB, hj, ↓reduceIte]
        exact measurable_const
    exact typicalImproveSteps_stopMeas hτ j (typicalImproveSteps_stopMeas hτ₂s j h1)
  have hHm : ∀ j, Measurable[gridPast j] (H j) := by
    intro j
    have hquad := (hmeas 𝔪 h𝔪m l hl hlC E hE m hm hgap n Ωs g hT Φ hΦ j).2
    have h1 : Measurable[gridPast j] (HB j) := by
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
      by_cases hj : k₀ ≤ j
      · simp only [HB, hj, ↓reduceIte]
        refine measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun y' => ?_
        have hq : Measurable fun ω => lowBarrierGrid_quad E 𝔪 cg ρ m g Φ j ω y y' :=
          measurable_pi_iff.mp (measurable_pi_iff.mp hquad y) y'
        exact (Complex.measurable_re.comp hq).div_const _
      · simp only [HB, hj, ↓reduceIte]
        exact measurable_const
    exact typicalImproveSteps_stopMeas hτ j (typicalImproveSteps_stopMeas hτ₂s j h1)
  -- the node step from the pins
  have hgood : ∀ (ω : GridSpace (Site l) n Ωs) j, lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
      (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j →
      comparisonStep_good E 𝔪 cg ρ m g ω j := by
    intro ω j htest
    obtain ⟨⟨hg, -⟩, -⟩ := htest
    exact hg
  have hHcap : ∀ j ω y y', |H j ω y y'| ≤ V ^ A₂ := by
    intro j ω y y'
    have hA0 : 0 ≤ V ^ A₂ := Real.rpow_nonneg hV0.le _
    by_cases hc : j < τ ω ∧ j < τ₂ ω ∧ k₀ ≤ j
    · obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨hjn, -, htest⟩ := hstp ω j h2
      have hg := hgood ω j htest
      have hHe := (hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT Φ K hΦ hcapK ω j hjn hg).1 y y'
      simp only [H, HB, h1, h2, h3, ↓reduceIte, of_apply, lowBarrierGrid_quad, hg]
      rw [abs_div, abs_of_pos (by linarith [hb1 j] : 0 < b j)]
      calc _ ≤ |(lowBarrierGrid_d2 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
              (gridX g (1 / 𝔪) j ω, gridTime g j) y y').re| :=
            div_le_self (abs_nonneg _) (hb1 j)
        _ ≤ ‖lowBarrierGrid_d2 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
              ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
              (gridX g (1 / 𝔪) j ω, gridTime g j) y y'‖ := Complex.abs_re_le_norm _
        _ ≤ K * (C₁ * V ^ A₁) := hHe
        _ ≤ _ := hKV
    · have h0 : H j ω = 0 := by
        simp only [H]
        split_ifs with h1 h2
        · simp only [HB]
          simp only [show ¬ k₀ ≤ j from fun h3 => hc ⟨h1, h2, h3⟩, ↓reduceIte]
        · rfl
        · rfl
      rw [h0]
      simpa using hA0
  -- the bracket cap
  set σ : ℝ := 1 / (100 * Real.sqrt ((DS + 2) * Real.log 𝔪)) with hσ
  have hσ0 : 0 < σ := by
    have : 0 < (DS + 2) * Real.log 𝔪 := by positivity
    positivity
  have hσ2 : σ ^ 2 = 1 / (10000 * (DS + 2) * Real.log 𝔪) := by
    rw [hσ, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, a j ω y ^ 2 ≤ σ ^ 2 := by
    intro ω
    have hterm : ∀ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, a j ω y ^ 2 ≤
        if k₀ ≤ j ∧ gridTime g j ≤ 3 * Real.log m.im then
          (gridTime g (j + 1) - gridTime g j) * R j / b j ^ 2 else 0 := by
      intro j _
      have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j := (typicalImproveSteps_time g j).2.2.1
      have hb0 : 0 < b j := by linarith [hb1 j]
      by_cases hc : j < τ ω ∧ j < τ₂ ω ∧ k₀ ≤ j
      · obtain ⟨h1, h2, h3⟩ := hc
        obtain ⟨hjn, hs3, htest⟩ := hstp ω j h2
        have hg := hgood ω j htest
        simp only [h3, hs3, and_self, ↓reduceIte]
        have hRj := (hnode ω j h3 hjn hs3 htest).1
        have hsum : ∑ y, a j ω y ^ 2 ≤ (∑ y, ‖lowBarrierGrid_d1 (fun q => Φ
            (lowBarrierGrid_fn E 𝔪 ρ ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
            (gridX g (1 / 𝔪) j ω, gridTime g j) y‖ ^ 2) / b j ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun y _ => ?_
          simp only [a, aB, h1, h2, h3, ↓reduceIte, lowBarrierGrid_lin, hg]
          rw [div_pow]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        obtain ⟨hv0, hvle, -⟩ := typicalImproveSteps_stepVar g hγ.le j
        have hrv : 0 ≤ remVar (1 / 𝔪) (gridTime g j) := by unfold remVar; positivity
        calc g.stepVarN (1 / 𝔪) j * ∑ y, a j ω y ^ 2
            ≤ (remVar (1 / 𝔪) (gridTime g j) * (gridTime g (j + 1) - gridTime g j)) *
              ((∑ y, ‖lowBarrierGrid_d1 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
                ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
                (gridX g (1 / 𝔪) j ω, gridTime g j) y‖ ^ 2) / b j ^ 2) :=
              mul_le_mul hvle hsum (Finset.sum_nonneg fun y _ => sq_nonneg _)
                (mul_nonneg hrv hΔ0)
          _ = (gridTime g (j + 1) - gridTime g j) * (remVar (1 / 𝔪) (gridTime g j) *
              ∑ y, ‖lowBarrierGrid_d1 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
                ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
                (gridX g (1 / 𝔪) j ω, gridTime g j) y‖ ^ 2) / b j ^ 2 := by ring
          _ ≤ (gridTime g (j + 1) - gridTime g j) * R j / b j ^ 2 := by gcongr
      · have h0 : a j ω = 0 := by
          simp only [a]
          split_ifs with h1 h2
          · funext y
            simp only [aB]
            simp only [show ¬ k₀ ≤ j from fun h3 => hc ⟨h1, h2, h3⟩, ↓reduceIte]
            rfl
          · rfl
          · rfl
        rw [h0]
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, mul_zero]
        split_ifs
        · exact div_nonneg (mul_nonneg hΔ0 (hR0 j)) (sq_nonneg _)
        · exact le_rfl
    calc _ ≤ ∑ j ∈ Finset.range n, (if k₀ ≤ j ∧ gridTime g j ≤ 3 * Real.log m.im then
          (gridTime g (j + 1) - gridTime g j) * R j / b j ^ 2 else 0) := Finset.sum_le_sum hterm
      _ = ∑ j ∈ (Finset.range n).filter (fun j => k₀ ≤ j ∧ gridTime g j ≤ 3 * Real.log m.im),
          (gridTime g (j + 1) - gridTime g j) * R j / b j ^ 2 := (Finset.sum_filter _ _).symm
      _ ≤ σ ^ 2 := by
          rw [hσ2, le_div_iff₀ (by positivity)]
          linarith
  -- the three bad events
  have hP : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have htail := lowBarrierGrid_scalarTail P g hγ a ha H hHm hσ0 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 50) hcap hHcap b (fun j => by linarith [hb1 j]) hbm
  obtain ⟨hB1, hB2⟩ := hball 𝔪 h𝔪b l hl n Ωs P g hmeshAb
  set Bt : Set (GridSpace (Site l) n Ωs) := {ω | ∃ (k₀ k : ℕ) (F e : ℕ → ℝ), k₀ ≤ k ∧ k ≤ n ∧
        (∀ j, k₀ ≤ j → j < k → 0 ≤ e j ∧
          F (j + 1) - F j ≤ b j * (Real.sqrt (g.stepVarN (1 / 𝔪) j) *
            (∑ y, a j ω y * drawAt ω j y) + g.stepVarN (1 / 𝔪) j / 2 *
              (drawAt ω j ⬝ᵥ (H j ω *ᵥ drawAt ω j) - (H j ω).trace)) + e j) ∧
        F k₀ + b k * (4 * (1 / 20) + 2 * (1 / 50) + ∑ j ∈ Finset.Ico k₀ k, e j / b j) < F k}
    with hBt
  set Bb : Set (GridSpace (Site l) n Ωs) := {ω | ∃ k : Fin n,
        1 / C₁ * V ^ (-A₂) ≤ ‖gridX g (1 / 𝔪) ((k : ℕ) + 1) ω - gridX g (1 / 𝔪) k ω‖ +
          (g.time k.succ - g.time k.castSucc)} with hBb
  set Bc : Set (GridSpace (Site l) n Ωs) := {ω | V ^ (-A₂ - 1) / C₁ ≤
        ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3} with hBc
  have hsub : {ω : GridSpace (Site l) n Ωs |
      (Φ (typData E 𝔪 ρ m g ω k₀).G).re ≤ c₀ ∧
      (∀ k : ℕ, k ≤ min (min (τ ω) (τ₂ ω)) n → Extra ω k) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (τ₂ ω)) n ∧
        Real.log T₀ < gridTime g k ∧ c₀ + 0.3 * b k < (Φ (typData E 𝔪 ρ m g ω k).G).re} ⊆
      (Bt ∪ Bb) ∪ Bc := by
    rintro ω ⟨hstart, hEx, k, hk, hsk, hcon⟩
    by_cases hBb' : ω ∈ Bb
    · exact Or.inl (Or.inr hBb')
    by_cases hBc' : ω ∈ Bc
    · exact Or.inr hBc'
    refine Or.inl (Or.inl ?_)
    have hkτ : k ≤ τ ω := hk.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hkτ₂ : k ≤ τ₂ ω := hk.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hkn : k ≤ n := hk.trans (min_le_right _ _)
    have hk₀k : k₀ < k := chain_nodeT0_lt g hT₀ hsk
    have hj : ∀ j, k₀ ≤ j → j < k → j < τ ω ∧ j < τ₂ ω ∧ j < n ∧
        gridTime g j ≤ 3 * Real.log m.im ∧ lowTests E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (0.8 : ℝ))
          (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) ω j := by
      intro j _ hjk
      have h2 : j < τ₂ ω := lt_of_lt_of_le hjk hkτ₂
      obtain ⟨hjn, hs3, htest⟩ := hstp ω j h2
      exact ⟨lt_of_lt_of_le hjk hkτ, h2, hjn, hs3, htest⟩
    set rem : ℕ → ℝ := fun j => K * (C₁ * V ^ A₁ *
      (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
        (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ))) with hrem
    have hrem0 : ∀ j, 0 ≤ rem j := by
      intro j
      have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j := (typicalImproveSteps_time g j).2.2.1
      have : 0 ≤ (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hΔ0 _
      simp only [hrem]
      positivity
    refine ⟨k₀, k, fun j => (Φ (typData E 𝔪 ρ m g ω j).G).re,
      fun j => (gridTime g (j + 1) - gridTime g j) * D j + rem j, hk₀k.le, hkn,
      fun j hj0 hjk => ?_, ?_⟩
    · obtain ⟨h1, h2, hjn, hs3, htest⟩ := hj j hj0 hjk
      have hg := hgood ω j htest
      have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j := (typicalImproveSteps_time g j).2.2.1
      have hb0 : 0 < b j := by linarith [hb1 j]
      refine ⟨add_nonneg (mul_nonneg hΔ0 (hD0 j)) (hrem0 j), ?_⟩
      have hgen := (hnode ω j hj0 hjn hs3 htest).2
        (hEx j (le_trans (le_of_lt hjk) hk))
      obtain ⟨-, hstep⟩ := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap n Ωs g hT Φ K hΦ hcapK ω j hjn hg
      have hballj : ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
          (gridTime g (j + 1) - gridTime g j) < 1 / C₁ * V ^ (-A₁) := by
        have et : gridTime g (j + 1) - gridTime g j =
            g.time (⟨j, hjn⟩ : Fin n).succ - g.time (⟨j, hjn⟩ : Fin n).castSucc := by
          simp only [gridTime, Fin.succ_mk, Fin.castSucc_mk]
          congr 2
          · ext; simp only; omega
          · ext; simp only; omega
        have hnot : ¬ (1 / C₁ * V ^ (-A₂) ≤ ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
            (g.time (⟨j, hjn⟩ : Fin n).succ - g.time (⟨j, hjn⟩ : Fin n).castSucc)) :=
          fun h => hBb' ⟨⟨j, hjn⟩, h⟩
        rw [et]
        exact typicalImproveSteps_ballMono hV1 hC₁0 le_rfl (by rw [hA₂]; linarith)
          (not_le.1 hnot)
      obtain ⟨hG0, hG1, hremj⟩ := hstep hballj
      have hΔZ := gridX_succ_sub g (1 / 𝔪) j hjn ω
      have hlinRe : (∑ y, ((gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω) y : ℂ) *
          lowBarrierGrid_d1 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
            ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q)) (gridX g (1 / 𝔪) j ω, gridTime g j) y).re =
          b j * (Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, a j ω y * drawAt ω j y) := by
        rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hΔZ, Complex.re_ofReal_mul]
        simp only [a, aB, h1, h2, hj0, ↓reduceIte, lowBarrierGrid_lin, hg]
        field_simp
      have hHj : H j ω = of fun y y' => (lowBarrierGrid_d2 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
          (gridX g (1 / 𝔪) j ω, gridTime g j) y y').re / b j := by
        simp only [H, HB, h1, h2, hj0, ↓reduceIte, lowBarrierGrid_quad, hg]
      have hquadRe := chain_re_quad (lowBarrierGrid_d2 (fun q => Φ (lowBarrierGrid_fn E 𝔪 ρ
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q)) (gridX g (1 / 𝔪) j ω, gridTime g j))
        (drawAt ω j) (g.stepVarN (1 / 𝔪) j) (b j) hb0.ne'
      rw [← hHj] at hquadRe
      have hre := (Complex.re_le_norm _).trans hremj
      rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, hquadRe,
        Complex.re_ofReal_mul, hlinRe] at hre
      have hgD : (gridTime g (j + 1) - gridTime g j) * (gen (1 / 𝔪) (fun q => Φ
          (lowBarrierGrid_fn E 𝔪 ρ ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) q))
          (gridX g (1 / 𝔪) j ω, gridTime g j)).re ≤ (gridTime g (j + 1) - gridTime g j) * D j :=
        mul_le_mul_of_nonneg_left hgen hΔ0
      simp only
      rw [hG0, hG1]
      simp only [hrem]
      linarith
    · -- the contact against the normalized bound
      have hsplit : ∑ j ∈ Finset.Ico k₀ k,
          ((gridTime g (j + 1) - gridTime g j) * D j + rem j) / b j =
          (∑ j ∈ Finset.Ico k₀ k, (gridTime g (j + 1) - gridTime g j) * D j / b j) +
            ∑ j ∈ Finset.Ico k₀ k, rem j / b j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_div _ _ _
      have hsubS : Finset.Ico k₀ k ⊆
          (Finset.range n).filter (fun j => k₀ ≤ j ∧ gridTime g j ≤ 3 * Real.log m.im) := by
        intro j hjI
        obtain ⟨hj0, hjk⟩ := Finset.mem_Ico.1 hjI
        obtain ⟨-, -, hjn, hs3, -⟩ := hj j hj0 hjk
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn, hj0, hs3⟩
      have hD1 : ∑ j ∈ Finset.Ico k₀ k, (gridTime g (j + 1) - gridTime g j) * D j / b j ≤
          1 / 100 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubS fun j _ _ => ?_) hsumD
        exact div_nonneg (mul_nonneg (typicalImproveSteps_time g j).2.2.1 (hD0 j))
          (by linarith [hb1 j])
      have hcube : ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 <
          V ^ (-A₂ - 1) / C₁ := not_le.1 hBc'
      have hT7 : g.time (Fin.last n) ≤ 7 * Real.log 𝔪 :=
        hT.trans (mul_le_mul_of_nonneg_right hCT hlog0.le)
      have hrs := typicalImproveSteps_remSum g hC₁ h𝔪7 h𝔪8 hT7 hmeshA2
        (fun j => ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖) (fun j => norm_nonneg _)
        hcube hkn
      have hR1 : ∑ j ∈ Finset.Ico k₀ k, rem j / b j ≤ 1 / 100 := by
        have h1 : ∑ j ∈ Finset.Ico k₀ k, rem j / b j ≤ ∑ j ∈ Finset.range k, rem j := by
          refine le_trans (Finset.sum_le_sum fun j _ => div_le_self (hrem0 j) (hb1 j)) ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hrem0 j
          intro j hjI
          exact Finset.mem_range.2 (Finset.mem_Ico.1 hjI).2
        have h2 : ∑ j ∈ Finset.range k, rem j ≤ ∑ j ∈ Finset.range k, C₁ * V ^ A₂ *
            (‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
              (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hΔ0 : 0 ≤ gridTime g (j + 1) - gridTime g j := (typicalImproveSteps_time g j).2.2.1
          have hX0 : 0 ≤ ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 +
              (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) :=
            add_nonneg (by positivity) (Real.rpow_nonneg hΔ0 _)
          have hVA : V ^ A₂ ≤ C₁ * V ^ A₂ :=
            le_mul_of_one_le_left (Real.rpow_nonneg hV0.le _) hC₁
          simp only [hrem]
          calc K * (C₁ * V ^ A₁ * _) = K * (C₁ * V ^ A₁) * _ := by ring
            _ ≤ V ^ A₂ * _ := mul_le_mul_of_nonneg_right hKV hX0
            _ ≤ C₁ * V ^ A₂ * _ := mul_le_mul_of_nonneg_right hVA hX0
        have h3 : 2 * V⁻¹ ≤ 1 / 100 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hV0 (by norm_num)]
          linarith
        linarith
      have hbk : 0 < b k := by linarith [hb1 k]
      simp only
      rw [hsplit]
      nlinarith
  have hfin : 4 * 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) := by
    have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) * 𝔪⁻¹ := by
      rw [show -(DS + 1) = -DS + -1 by ring, Real.rpow_add h𝔪0, Real.rpow_neg_one]
    rw [e]
    have h1 : 𝔪⁻¹ ≤ 1 / 4 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
    nlinarith
  have htailexp : 2 * Real.exp (-(1 / 20 : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ 𝔪 ^ (-(DS + 1)) := by
    have e1 : -(1 / 20 : ℝ) ^ 2 / (2 * σ ^ 2) = Real.log 𝔪 * (-(12.5 * (DS + 2))) := by
      rw [hσ2]
      field_simp
      ring
    rw [e1, ← Real.rpow_def_of_pos h𝔪0]
    have e2 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-(12.5 * (DS + 2))) * 𝔪 ^ (11.5 * DS + 24) := by
      rw [← Real.rpow_add h𝔪0]
      ring_nf
    rw [e2]
    have h3 : (2 : ℝ) ≤ 𝔪 ^ (11.5 * DS + 24) := by
      calc (2 : ℝ) ≤ 𝔪 := h𝔪2
        _ = 𝔪 ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h4 : 0 ≤ 𝔪 ^ (-(12.5 * (DS + 2))) := Real.rpow_nonneg h𝔪0.le _
    nlinarith
  have hchaos : 12 * (Fintype.card (Site l) : ℝ) ^ 4 * (V ^ A₂) ^ 2 *
      (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) / (1 / 50) ^ 2 ≤ 𝔪 ^ (-(DS + 1)) := by
    rw [typicalImproveSteps_cardSite]
    have hS : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ V ^ (-Ag) := by
      refine (stepVar_sum_pow_le g hγ).1.trans ?_
      have hγ1 : (1 / 𝔪) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
      calc (1 / 𝔪) ^ 2 * g.mesh ≤ 1 * g.mesh := mul_le_mul_of_nonneg_right hγ1 hmesh0
        _ = g.mesh := one_mul _
        _ ≤ _ := hmesh
    have hvt := typicalImproveSteps_vtail (K := 30000) (a := 4 + 2 * A₂) (b := Ag)
      (D := DS + 1) (by linarith) h𝔪V (h𝔪30.trans h𝔪V) (by linarith)
      (by rw [hAg]; exact le_trans (by linarith) (le_max_right _ _))
    have e : V ^ 4 * (V ^ A₂) ^ 2 = V ^ (4 + 2 * A₂) := by
      rw [← Real.rpow_natCast V 4, ← Real.rpow_mul_natCast hV0.le, ← Real.rpow_add hV0]
      congr 1
      push_cast
      ring
    have hS0 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    calc 12 * V ^ 4 * (V ^ A₂) ^ 2 * (∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2) /
          (1 / 50) ^ 2
        = 30000 * (V ^ 4 * (V ^ A₂) ^ 2) * ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 := by
          ring
      _ ≤ 30000 * (V ^ 4 * (V ^ A₂) ^ 2) * V ^ (-Ag) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 30000 * V ^ (4 + 2 * A₂) * V ^ (-Ag) := by rw [e]
      _ ≤ _ := hvt
  calc _ ≤ (gridMeasure P).real ((Bt ∪ Bb) ∪ Bc) := measureReal_mono hsub
    _ ≤ (gridMeasure P).real (Bt ∪ Bb) + (gridMeasure P).real Bc := measureReal_union_le _ _
    _ ≤ ((gridMeasure P).real Bt + (gridMeasure P).real Bb) + (gridMeasure P).real Bc := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ (2 * 𝔪 ^ (-(DS + 1)) + 𝔪 ^ (-(DS + 1))) + 𝔪 ^ (-(DS + 1)) := by
        gcongr
        exact htail.trans (by linarith)
    _ = 4 * 𝔪 ^ (-(DS + 1)) := by ring
    _ ≤ _ := hfin

/-- The barrier `L_b` of (13.34) for `‖w_x‖_{4,μ}`: in the window and the low
ratio, with `T₀ = Y^δ` for small `δ`, for every stopping index `τ` and site `x`, outside
probability `𝔪^{−D_*}` the following do not occur together: `‖w_x‖_{4,μ} ≤ L₁` at `k_{T₀}`;
(13.3) with error `C_*Δ` and inverse cap `C_a` at every node
`k ≤ min(τ, τ₂, n)`; and some node `k ≤ min(τ, τ₂, n)` with `s_k > log T₀` has
`‖w_x‖⁴_{4,μ} > L₁⁴ + .3L_b⁴` at `T = e^{s_k}`. -/
theorem lowBarrier_L (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ Ca Cs : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    0 < Ca → 0 < Cs →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    let Δ := m.im ^ (-(0.45 : ℝ)) +
      Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → ∀ x : Site l,
    (gridMeasure P).real {ω |
      muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G x) ≤ L₁ ∧
      (∀ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n →
        LowClause E 𝔪 ρ Ca Cs Δ m g ω k) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        L₁ ^ 4 + 0.3 * barL T₀ (Real.exp (gridTime g k)) ^ 4 <
          muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4} ≤
      𝔪 ^ (-DS) := by
  intro CL DS CT aρ L₁ Ca Cs hCL hDS hCT0 hCT haρ hL₁ hCa hCs
  obtain ⟨CΦ, hCΦ, hcapsP⟩ := lowBarrierProc_caps
  obtain ⟨Ag, 𝔪g, hAg, hgen⟩ :=
    lowBarrierScalar_event aE cg Cg CL CT aρ CΦ DS haE hcg hCL hCT haρ hCΦ hDS
  obtain ⟨Cr, 𝔪r, hCr, hrate⟩ := lowBarrierRates_rate aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cd, 𝔪d, hCd, hdrift⟩ := lowBarrierRates_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪n, hnodeP⟩ := lowBarrierProc_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Ci, hCi, hinj⟩ :=
    lowBarrierRates_injectL aE cg Cg haE hcg hCg CL CT aρ Cs hCL hCT haρ hCs
  obtain ⟨Cz, 𝔪z, hCz, hZ⟩ := cl_compactZ aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT haρ hL₁
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  refine ⟨1 / 4, Ag, by norm_num, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨𝔪i, hinj'⟩ := hinj δ hδ0 hδ
  obtain ⟨Y₀, hrows⟩ :=
    lowBarrierRates_rowsL cY L₁ DS Cr Cd Ci Cz hcY0 hL₁ hDS hCr hCd hCi hCz δ hδ0 hδ
  obtain ⟨𝔪y, h𝔪y2, hY⟩ := typicalImproveSteps_largeY aE haE (max Y₀ (Real.exp (2 / δ)))
  refine ⟨max (max (max 𝔪g 𝔪r) (max 𝔪d 𝔪n)) (max (max 𝔪i 𝔪z) 𝔪y), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ Δ τ hτ x
  have h𝔪g : 𝔪g ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪r : 𝔪r ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪i : 𝔪i ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYlog, hlogY, -⟩ := hY 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hT₀ : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ0.le
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hz0 : 0 < z.im := by rw [hzim]; positivity
  have hz1 : z.im ≤ 1 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
    have := Real.log_le_sub_one_of_pos h𝔪0
    linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hmesh1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hkp := chain_kernel_profile (l := l) hz0 hz1
  have hlarge : 1 ≤ δ / 2 * Real.log m.im := by
    have h1 : Real.exp (2 / δ) ≤ m.im := le_trans (le_max_right _ _) hYY
    have h2 : 2 / δ ≤ Real.log m.im := by
      rw [← Real.log_exp (2 / δ)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have h3 : δ / 2 * (2 / δ) = 1 := by field_simp
    nlinarith
  obtain ⟨hrowR, hrowD⟩ := hrows 𝔪 m.im (le_trans (le_max_left _ _) hYY) hYlog hlogY n g hmesh1
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono ?_) (hgen 𝔪 h𝔪g l hl hlC E hE m hm hgap n Ωs P g hT hmesh
    L₁ T₀ (L₁ ^ 4) hT₀ τ hτ (lowBarrierProc_L z x) (hcapsP l z x x).1
    (fun R hR1 hR2 M hM i hi => ((hcapsP l z x x).2.2 R hz0.le hR1
      (fun a b => (hkp.1 a b).trans hR2) (fun j => (hkp.2 x j).trans hR2)
      M hM i hi).1)
    (fun j => barL T₀ (Real.exp (gridTime g j)) ^ 4)
    (fun j => Cd * lowBar L₁ T₀ barL (gridTime g j) ^ 3 *
        Real.sqrt (Real.exp (gridTime g j) ^ (1 / 3 : ℝ) *
          lowBar L₁ T₀ barL (gridTime g j) ^ (2 / 3 : ℝ) * m.im) *
        (Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
          ((1 + lowBar L₁ T₀ barH (gridTime g j)) / Real.exp (gridTime g j) +
            (1 + lowBar L₁ T₀ barL (gridTime g j) ^ 2) / Real.sqrt (Real.exp (gridTime g j)))) +
      Ci * (m.im ^ (-(δ / 4)) * lowBar L₁ T₀ barL (gridTime g j) ^ 4 +
        𝔪 ^ (-(1 / 4 : ℝ)) * (Real.exp (gridTime g j) * m.im) ^ 2 +
        lowBar L₁ T₀ barL (gridTime g j) ^ 2 *
          (Real.sqrt m.im + m.im * lowBar L₁ T₀ barL (gridTime g j) ^ 2) /
          (Real.exp (gridTime g j) * m.im)))
    (fun j => Cr * lowBar L₁ T₀ barL (gridTime g j) ^ 6 *
      (lowBar L₁ T₀ barH (gridTime g j) ^ (1 / 2 : ℝ) *
          (Real.exp (gridTime g j) * lowBar L₁ T₀ barU (gridTime g j)) ^ (1 / 4 : ℝ) +
        Real.exp (gridTime g j) ^ (1 / 3 : ℝ) * lowBar L₁ T₀ barL (gridTime g j) ^ (2 / 3 : ℝ) *
          lowBar L₁ T₀ barL (gridTime g j)) ^ 2 / (Real.exp (gridTime g j) * m.im))
    (fun j => one_le_pow₀ (chain_bar_one hT₀
      (Real.one_le_exp (typicalImproveSteps_time g j).1)).1)
    (fun i j hij => pow_le_pow_left₀ (by linarith [(chain_bar_one hT₀
      (Real.one_le_exp (typicalImproveSteps_time g i).1)).1])
      (chain_bar_mono (by linarith) (Real.exp_pos _).le
        (Real.exp_le_exp.2 (chain_gridTime_mono g hij))).1 4)
    (fun j => ?_) (fun j => ?_) (LowClause E 𝔪 ρ Ca Cs Δ m g) ?_ hrowR hrowD)
  · -- the event of `‖w_x‖⁴` lies in the event of the scalar step
    intro ω hω
    obtain ⟨hst, hLC, k, hk, hs, hc⟩ := hω
    refine ⟨?_, hLC, k, hk, hs, ?_⟩
    · rw [(lowBarrierProc_value z hz0.le _ x x).1, Complex.ofReal_re]
      exact pow_le_pow_left₀ (chain_muNorm_nonneg hz0.le _ _) hst 4
    · rw [(lowBarrierProc_value z hz0.le _ x x).1, Complex.ofReal_re]
      exact hc
  · obtain ⟨hℓL, hℓH, hℓU⟩ := chain_lowBar_one (s := gridTime g j) hL₁ hT₀
      (typicalImproveSteps_time g j).1
    positivity
  · obtain ⟨hℓL, hℓH, hℓU⟩ := chain_lowBar_one (s := gridTime g j) hL₁ hT₀
      (typicalImproveSteps_time g j).1
    positivity
  · -- the node pins at a node before `τ₂`
    intro ω j hj0 hjn hs3 htest
    have hs0 : 0 ≤ gridTime g j := (typicalImproveSteps_time g j).1
    have hsT : gridTime g j ≤ CT * Real.log 𝔪 := (typicalImproveSteps_time g j).2.1.trans hT
    have htest' := htest
    obtain ⟨⟨⟨-, hmarg⟩, hcol⟩, -, -⟩ := htest'
    obtain ⟨hℓL, hℓH, hℓU⟩ := chain_lowBar_one (s := gridTime g j) hL₁ hT₀ hs0
    refine ⟨(hrate 𝔪 h𝔪r l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _ hℓL hℓH hℓU
      hcol x x).1, fun hLC => ?_⟩
    have hzb := hZ 𝔪 h𝔪z l hl hlC E hE m hm hgap hlow n Ωs g ω δ j hδ0.le (by linarith) hsT hs3
      htest
    have hzb0 : 0 ≤ Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
        ((1 + lowBar L₁ (m.im ^ δ) barH (gridTime g j)) / Real.exp (gridTime g j) +
          (1 + lowBar L₁ (m.im ^ δ) barL (gridTime g j) ^ 2) /
            Real.sqrt (Real.exp (gridTime g j))) := by
      positivity
    have hdr := (hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _ _ hℓL hℓH hℓU
      hzb0 hcol hzb x x).1
    obtain ⟨-, -, ⟨J, hJ, -, hJ1⟩, -⟩ :=
      hnodeP 𝔪 h𝔪n l hl hlC E hE m hm hgap _ _ hs0 hsT hmarg x x
    -- the first step straddles `log T₀`
    have hsδ : Real.log (m.im ^ (δ / 2)) ≤ gridTime g j := by
      have hk₀n : nodeT0 g T₀ < n := lt_of_le_of_lt hj0 hjn
      have hnext := chain_nodeT0_next g T₀ hk₀n
      have hst := (typicalImproveSteps_time g (nodeT0 g T₀)).2.2.2.1
      have hmono := chain_gridTime_mono g hj0
      have hlogT₀ : Real.log T₀ = δ * Real.log m.im := Real.log_rpow hY0 δ
      rw [Real.log_rpow hY0]
      linarith
    obtain ⟨-, herr, -, -, hL1, hL2⟩ := hLC
    have hin := hinj' 𝔪 h𝔪i l hl hlC E hE m hm hgap hlow _ _ hsδ hsT hmarg herr hL1 hL2 _ _ _
      hℓL hℓH hℓU hcol x
    rw [hJ, Complex.ofReal_re]
    have hdr' := (le_abs_self _).trans hdr
    linarith

/-- The barrier `H_b` of (13.34) for `‖p_ow_x‖_{2,μ}`: in the window and the low
ratio, with `T₀ = Y^δ` for small `δ`, for every stopping index `τ` and sites `o, x`, outside
probability `𝔪^{−D_*}` the following do not occur together: `‖p_ow_x‖_{2,μ} ≤ L₁` at
`k_{T₀}`; and some node `k ≤ min(τ, τ₂, n)` with `s_k > log T₀` has
`‖p_ow_x‖²_{2,μ} > L₁² + .3H_b²` at `T = e^{s_k}`. -/
theorem lowBarrier_H (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ → ∀ o x : Site l,
    (gridMeasure P).real {ω |
      muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
        wCol l z (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G x j) ≤ L₁ ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        L₁ ^ 2 + 0.3 * barH T₀ (Real.exp (gridTime g k)) ^ 2 <
          muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
            wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2} ≤
      𝔪 ^ (-DS) := by
  intro CL DS CT aρ L₁ hCL hDS hCT0 hCT haρ hL₁
  obtain ⟨CΦ, hCΦ, hcapsP⟩ := lowBarrierProc_caps
  obtain ⟨Ag, 𝔪g, hAg, hgen⟩ :=
    lowBarrierScalar_event aE cg Cg CL CT aρ CΦ DS haE hcg hCL hCT haρ hCΦ hDS
  obtain ⟨Cr, 𝔪r, hCr, hrate⟩ := lowBarrierRates_rate aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cd, 𝔪d, hCd, hdrift⟩ := lowBarrierRates_drift aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨𝔪n, hnodeP⟩ := lowBarrierProc_node aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Ci, 𝔪i, hCi, hinj⟩ := lowBarrierRates_injectH aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  obtain ⟨Cz, 𝔪z, hCz, hZ⟩ := cl_compactZ aE cg Cg haE hcg hCg CL CT aρ L₁ hCL hCT haρ hL₁
  set cY : ℝ := min aE 1 / (4 * Real.pi) with hcY
  have hcY0 : 0 < cY := by
    have := lt_min haE one_pos
    positivity
  refine ⟨1 / 4, Ag, by norm_num, ?_⟩
  intro δ hδ0 hδ
  obtain ⟨Y₀, hrows⟩ :=
    lowBarrierRates_rowsH cY L₁ DS Cr Cd Ci Cz hcY0 hL₁ hDS hCr hCd hCi hCz δ hδ0 hδ
  obtain ⟨𝔪y, h𝔪y2, hY⟩ := typicalImproveSteps_largeY aE haE Y₀
  refine ⟨max (max (max 𝔪g 𝔪r) (max 𝔪d 𝔪n)) (max (max 𝔪i 𝔪z) 𝔪y), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ τ hτ o x
  have h𝔪g : 𝔪g ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪r : 𝔪r ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) h𝔪
  have h𝔪d : 𝔪d ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪n : 𝔪n ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_left _ _))) h𝔪
  have h𝔪i : 𝔪i ≤ 𝔪 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪z : 𝔪z ≤ 𝔪 := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) h𝔪
  have h𝔪y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hYY, hY1, hYlog, hlogY, -⟩ := hY 𝔪 h𝔪y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hT₀ : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ0.le
  have hzim : z.im = 1 / 𝔪 * m.im := by simp [z]
  have hz0 : 0 < z.im := by rw [hzim]; positivity
  have hz1 : z.im ≤ 1 := by
    rw [hzim, div_mul_eq_mul_div, one_mul, div_le_one h𝔪0]
    have := Real.log_le_sub_one_of_pos h𝔪0
    linarith
  have hV1 : 1 ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l))
  have hmesh1 : g.mesh ≤ 1 := hmesh.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hkp := chain_kernel_profile (l := l) hz0 hz1
  obtain ⟨hrowR, hrowD⟩ := hrows 𝔪 m.im hYY hYlog hlogY n g hmesh1
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  refine le_trans (measureReal_mono ?_) (hgen 𝔪 h𝔪g l hl hlC E hE m hm hgap n Ωs P g hT hmesh
    L₁ T₀ (L₁ ^ 2) hT₀ τ hτ (lowBarrierProc_H z o x) (hcapsP l z o x).2.1
    (fun R hR1 hR2 M hM i hi => ((hcapsP l z o x).2.2 R hz0.le hR1
      (fun a b => (hkp.1 a b).trans hR2) (fun j => (hkp.2 o j).trans hR2) M hM i hi).2)
    (fun j => barH T₀ (Real.exp (gridTime g j)) ^ 2)
    (fun j => Cd * lowBar L₁ T₀ barH (gridTime g j) *
        Real.sqrt (lowBar L₁ T₀ barU (gridTime g j) * m.im) *
        (Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
          ((1 + lowBar L₁ T₀ barH (gridTime g j)) / Real.exp (gridTime g j) +
            (1 + lowBar L₁ T₀ barL (gridTime g j) ^ 2) / Real.sqrt (Real.exp (gridTime g j)))) +
      Ci * (1 + lowBar L₁ T₀ barH (gridTime g j) ^ 2 + lowBar L₁ T₀ barL (gridTime g j) ^ 4) /
        Real.exp (gridTime g j))
    (fun j => Cr * lowBar L₁ T₀ barH (gridTime g j) ^ 2 *
      (lowBar L₁ T₀ barU (gridTime g j) +
        lowBar L₁ T₀ barH (gridTime g j) ^ (1 / 2 : ℝ) *
          (Real.exp (gridTime g j) * lowBar L₁ T₀ barU (gridTime g j)) ^ (1 / 4 : ℝ) *
          lowBar L₁ T₀ barL (gridTime g j)) ^ 2 / (Real.exp (gridTime g j) * m.im))
    (fun j => one_le_pow₀ (chain_bar_one hT₀
      (Real.one_le_exp (typicalImproveSteps_time g j).1)).2.1)
    (fun i j hij => pow_le_pow_left₀ (by linarith [(chain_bar_one hT₀
      (Real.one_le_exp (typicalImproveSteps_time g i).1)).2.1])
      (chain_bar_mono (by linarith) (Real.exp_pos _).le
        (Real.exp_le_exp.2 (chain_gridTime_mono g hij))).2 2)
    (fun j => ?_) (fun j => ?_) (fun _ _ => True) ?_ hrowR hrowD)
  · -- the event of `‖p_ow_x‖²` lies in the event of the scalar step
    intro ω hω
    obtain ⟨hst, k, hk, hs, hc⟩ := hω
    refine ⟨?_, fun _ _ => trivial, k, hk, hs, ?_⟩
    · rw [(lowBarrierProc_value z hz0.le _ o x).2, Complex.ofReal_re]
      exact pow_le_pow_left₀ (chain_muNorm_nonneg hz0.le _ _) hst 2
    · rw [(lowBarrierProc_value z hz0.le _ o x).2, Complex.ofReal_re]
      exact hc
  · obtain ⟨hℓL, hℓH, hℓU⟩ := chain_lowBar_one (s := gridTime g j) hL₁ hT₀
      (typicalImproveSteps_time g j).1
    positivity
  · obtain ⟨hℓL, hℓH, hℓU⟩ := chain_lowBar_one (s := gridTime g j) hL₁ hT₀
      (typicalImproveSteps_time g j).1
    positivity
  · -- the node pins at a node before `τ₂`
    intro ω j hj0 hjn hs3 htest
    have hs0 : 0 ≤ gridTime g j := (typicalImproveSteps_time g j).1
    have hsT : gridTime g j ≤ CT * Real.log 𝔪 := (typicalImproveSteps_time g j).2.1.trans hT
    have htest' := htest
    obtain ⟨⟨⟨-, hmarg⟩, hcol⟩, -, -⟩ := htest'
    obtain ⟨hℓL, hℓH, hℓU⟩ := chain_lowBar_one (s := gridTime g j) hL₁ hT₀ hs0
    refine ⟨(hrate 𝔪 h𝔪r l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _ hℓL hℓH hℓU
      hcol o x).2, fun _ => ?_⟩
    have hzb := hZ 𝔪 h𝔪z l hl hlC E hE m hm hgap hlow n Ωs g ω δ j hδ0.le (by linarith) hsT hs3
      htest
    have hzb0 : 0 ≤ Cz * m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
        ((1 + lowBar L₁ (m.im ^ δ) barH (gridTime g j)) / Real.exp (gridTime g j) +
          (1 + lowBar L₁ (m.im ^ δ) barL (gridTime g j) ^ 2) /
            Real.sqrt (Real.exp (gridTime g j))) := by
      positivity
    have hdr := (hdrift 𝔪 h𝔪d l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _ _ hℓL hℓH hℓU
      hzb0 hcol hzb o x).2
    obtain ⟨-, -, -, J, hJ, -, hJ1⟩ :=
      hnodeP 𝔪 h𝔪n l hl hlC E hE m hm hgap _ _ hs0 hsT hmarg o x
    have hin := hinj 𝔪 h𝔪i l hl hlC E hE m hm hgap hlow _ _ hs0 hsT hmarg _ _ _
      hℓL hℓH hℓU hcol o x
    rw [hJ, Complex.ofReal_re]
    have hdr' := (le_abs_self _).trans hdr
    linarith

/-! ### The closing of the barriers from the one-process events -/

/-- A bound of an integral operator in `μ` by `C` is a bound by any `C' ≥ C`. -/
private theorem chain_muBounded_mono {η C C' : ℝ} {K : Matrix (Site l) (Site l) ℂ}
    (hη : 0 ≤ η) (h : MuBounded l η 2 2 C K) (hC : C ≤ C') : MuBounded l η 2 2 C' K :=
  fun f => (h f).trans (mul_le_mul_of_nonneg_right hC (chain_muNorm_nonneg hη _ _))

/-- For `T₀ ≥ 1` and `T ≥ T₀`, each barrier (13.34) [cl:barriers] is at least `T₀^{.24}`. -/
private theorem chain_bar_ge {T₀ T : ℝ} (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T) :
    T₀ ^ (0.24 : ℝ) ≤ barL T₀ T ∧ T₀ ^ (0.24 : ℝ) ≤ barH T₀ T ∧
      T₀ ^ (0.24 : ℝ) ≤ barU T₀ T := by
  have h0 : 0 < T₀ := by linarith
  have hr : 1 ≤ T / T₀ := by rw [le_div_iff₀ h0]; linarith
  have key : ∀ a b : ℝ, 0.24 ≤ a → 0 ≤ b → T₀ ^ (0.24 : ℝ) ≤ T₀ ^ a * (T / T₀) ^ b := by
    intro a b ha hb
    calc T₀ ^ (0.24 : ℝ) ≤ T₀ ^ a := Real.rpow_le_rpow_of_exponent_le hT₀ ha
      _ = T₀ ^ a * 1 := (mul_one _).symm
      _ ≤ T₀ ^ a * (T / T₀) ^ b :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hr hb) (Real.rpow_nonneg h0.le _)
  exact ⟨key _ _ le_rfl (by norm_num), key _ _ (by norm_num) (by norm_num),
    key _ _ (by norm_num) (by norm_num)⟩

/-- The barriers (13.34) close, by the injection, noise and drift estimates
(13.37), (13.38), (13.39): in the window and the
low ratio, with `T₀ = Y^δ` for small `δ` and the cap `L₁ ≥ 1`, for every stopping index `τ`,
outside probability `𝔪^{−D_*}` the following do not occur together: the three column tests
hold at level `L₁` at `k_{T₀}`; (13.3) holds with error `C_*Δ` and inverse cap
`C_a` at every node `k ≤ min(τ, τ₂, n)`; and some node `k ≤ min(τ, τ₂, n)` with `s_k > log T₀`
fails the column tests at `.9` times the barriers at `T = e^{s_k}`. -/
theorem cl_barriers (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∀ CL DS CT aρ L₁ Ca Cs : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ → 1 ≤ L₁ →
    0 < Ca → 0 < Cs →
    ∃ δ₀ Ag : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    let z : ℂ := E + ((1 / 𝔪 : ℝ) : ℂ) * m
    |E| / z.im ≤ Real.log 𝔪 ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let T₀ := m.im ^ δ
    let Δ := m.im ^ (-(0.45 : ℝ)) +
      Real.sqrt ((m.im ^ (-(1.3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * Real.log 𝔪)
    ∀ τ : GridSpace (Site l) n Ωs → ℕ, IsStopIdx 0 τ →
    (gridMeasure P).real {ω |
      ColTests l z (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G L₁ L₁ L₁ ∧
      (∀ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n →
        LowClause E 𝔪 ρ Ca Cs Δ m g ω k) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        ¬ ColTests l z (typData E 𝔪 ρ m g ω k).G (0.9 * barL T₀ (Real.exp (gridTime g k)))
          (0.9 * barH T₀ (Real.exp (gridTime g k))) (0.9 * barU T₀ (Real.exp (gridTime g k)))} ≤
      𝔪 ^ (-DS) := by
  intro CL DS CT aρ L₁ Ca Cs hCL hDS hCT0 hCT haρ hL₁ hCa hCs
  set DS' : ℝ := DS + 4 * CL + 2 with hDS'
  have hDS'0 : 0 < DS' := by rw [hDS']; linarith
  obtain ⟨δL, AL, hδL, hL⟩ := lowBarrier_L aE cg Cg haE hcg hCg CL DS' CT aρ L₁ Ca Cs hCL
    hDS'0 hCT0 hCT haρ hL₁ hCa hCs
  obtain ⟨δH, AH, hδH, hH⟩ := lowBarrier_H aE cg Cg haE hcg hCg CL DS' CT aρ L₁ hCL
    hDS'0 hCT0 hCT haρ hL₁
  obtain ⟨δU, AU, hδU, hU⟩ := lowBarrier_U aE cg Cg haE hcg hCg CL DS' CT aρ L₁ hCL
    hDS'0 hCT0 hCT haρ hL₁
  refine ⟨min δL (min δH δU), max AL (max AH AU), lt_min hδL (lt_min hδH hδU), ?_⟩
  intro δ hδ0 hδ
  have hδL' : δ ≤ δL := hδ.trans (min_le_left _ _)
  have hδH' : δ ≤ δH := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδU' : δ ≤ δU := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨𝔪L, hL'⟩ := hL δ hδ0 hδL'
  obtain ⟨𝔪H, hH'⟩ := hH δ hδ0 hδH'
  obtain ⟨𝔪U, hU'⟩ := hU δ hδ0 hδU'
  obtain ⟨𝔪y, h𝔪y2, hY⟩ := typicalImproveSteps_largeY aE haE ((2 * L₁) ^ (1 / (0.24 * δ)))
  refine ⟨max (max 𝔪L 𝔪H) (max 𝔪U 𝔪y), ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap z hlow n Ωs _ P _ g hT hmesh ρ T₀ Δ τ hτ
  have h𝔪L : 𝔪L ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪H : 𝔪H ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪U : 𝔪U ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h𝔪
  have h𝔪Y : 𝔪y ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := le_trans h𝔪y2 h𝔪Y
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hY₀, hY1, -, -, -⟩ := hY 𝔪 h𝔪Y l hl E hE m hm
  have hY0 : 0 < m.im := by linarith
  -- the mesh at the three exponents
  have hV1 : 1 ≤ (l : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ 𝔪 ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have hmesh' : ∀ A : ℝ, A ≤ max AL (max AH AU) → g.MeshCond ((l : ℝ) ^ 2) A := fun A hA =>
    le_trans hmesh (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
  have hbL := hL' 𝔪 h𝔪L l hl hlC E hE m hm hgap hlow n Ωs P g hT
    (hmesh' AL (le_max_left _ _)) τ hτ
  have hbH := hH' 𝔪 h𝔪H l hl hlC E hE m hm hgap hlow n Ωs P g hT
    (hmesh' AH ((le_max_left _ _).trans (le_max_right _ _))) τ hτ
  have hbU := hU' 𝔪 h𝔪U l hl hlC E hE m hm hgap hlow n Ωs P g hT
    (hmesh' AU ((le_max_right _ _).trans (le_max_right _ _))) τ hτ
  -- the cap is at most half of every barrier after `T₀`
  have hT₀1 : 1 ≤ T₀ := Real.one_le_rpow hY1 hδ0.le
  have hcap : 2 * L₁ ≤ T₀ ^ (0.24 : ℝ) := by
    have h1 : (2 * L₁) = ((2 * L₁) ^ (1 / (0.24 * δ))) ^ (δ * 0.24) := by
      rw [← Real.rpow_mul (by linarith)]
      have : 1 / (0.24 * δ) * (δ * 0.24) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have h2 : T₀ ^ (0.24 : ℝ) = m.im ^ (δ * 0.24) := by
      change (m.im ^ δ) ^ (0.24 : ℝ) = _
      rw [← Real.rpow_mul hY0.le]
    rw [h2, h1]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hY₀ (by positivity)
  have hz0 : 0 ≤ z.im := by
    change 0 ≤ ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    positivity
  -- the inclusion into the union of the one-process events
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set SL : Site l → Set (GridSpace (Site l) n Ωs) := fun x => {ω |
      muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G x) ≤ L₁ ∧
      (∀ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n →
        LowClause E 𝔪 ρ Ca Cs Δ m g ω k) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        L₁ ^ 4 + 0.3 * barL T₀ (Real.exp (gridTime g k)) ^ 4 <
          muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ^ 4} with hSL
  set SH : Site l → Site l → Set (GridSpace (Site l) n Ωs) := fun o x => {ω |
      muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
        wCol l z (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G x j) ≤ L₁ ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        L₁ ^ 2 + 0.3 * barH T₀ (Real.exp (gridTime g k)) ^ 2 <
          muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
            wCol l z (typData E 𝔪 ρ m g ω k).G x j) ^ 2} with hSH
  set SU : Site l → Site l → Set (GridSpace (Site l) n Ωs) := fun o x => {ω |
      MuBounded l z.im 2 2 L₁ (weightedKernel l (colProfile l z o) (colProfile l z x)
        (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        ¬ MuBounded l z.im 2 2 (L₁ + 0.3 * barU T₀ (Real.exp (gridTime g k)))
          (weightedKernel l (colProfile l z o) (colProfile l z x) (typData E 𝔪 ρ m g ω k).G)}
    with hSU
  have hsub : {ω : GridSpace (Site l) n Ωs |
      ColTests l z (typData E 𝔪 ρ m g ω (nodeT0 g T₀)).G L₁ L₁ L₁ ∧
      (∀ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n →
        LowClause E 𝔪 ρ Ca Cs Δ m g ω k) ∧
      ∃ k : ℕ, k ≤ min (min (τ ω) (secondStop E 𝔪 cg ρ m g L₁ T₀ ω)) n ∧
        Real.log T₀ < gridTime g k ∧
        ¬ ColTests l z (typData E 𝔪 ρ m g ω k).G (0.9 * barL T₀ (Real.exp (gridTime g k)))
          (0.9 * barH T₀ (Real.exp (gridTime g k))) (0.9 * barU T₀ (Real.exp (gridTime g k)))} ⊆
      ((⋃ x, SL x) ∪ ⋃ o, ⋃ x, SH o x) ∪ ⋃ o, ⋃ x, SU o x := by
    intro ω hω
    obtain ⟨hstart, hLC, k, hk, hs, hnot⟩ := hω
    have hTk : T₀ ≤ Real.exp (gridTime g k) := by
      have := (Real.log_lt_iff_lt_exp (by linarith)).1 hs
      linarith
    obtain ⟨gL, gH, gU⟩ := chain_bar_ge hT₀1 hTk
    set bL := barL T₀ (Real.exp (gridTime g k))
    set bH := barH T₀ (Real.exp (gridTime g k))
    set bU := barU T₀ (Real.exp (gridTime g k))
    by_cases hA : ∀ x, muNorm l z.im 4 (wCol l z (typData E 𝔪 ρ m g ω k).G x) ≤ 0.9 * bL
    · by_cases hB : ∀ o x, muNorm l z.im 2 (fun j => (colProfile l z o j : ℂ) *
          wCol l z (typData E 𝔪 ρ m g ω k).G x j) ≤ 0.9 * bH
      · have hC : ¬ ∀ o x, MuBounded l z.im 2 2 (0.9 * bU)
            (weightedKernel l (colProfile l z o) (colProfile l z x)
              (typData E 𝔪 ρ m g ω k).G) := fun hC => hnot ⟨hA, hB, hC⟩
        push Not at hC
        obtain ⟨o, x, hox⟩ := hC
        refine Or.inr (Set.mem_iUnion.2 ⟨o, Set.mem_iUnion.2 ⟨x, ?_⟩⟩)
        refine ⟨hstart.2.2 o x, k, hk, hs, fun hM => hox (chain_muBounded_mono hz0 hM ?_)⟩
        linarith
      · push Not at hB
        obtain ⟨o, x, hox⟩ := hB
        refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨o, Set.mem_iUnion.2 ⟨x, ?_⟩⟩))
        refine ⟨hstart.2.1 o x, k, hk, hs, ?_⟩
        have hb0 : 0 ≤ bH := by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T₀) 0.24]
        have h1 : L₁ ^ 2 ≤ (bH / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h2 : (0.9 * bH) ^ 2 < _ := pow_lt_pow_left₀ hox (by positivity) (by norm_num)
        have e1 : (bH / 2) ^ 2 = bH ^ 2 / 4 := by ring
        have e2 : (0.9 * bH) ^ 2 = 0.81 * bH ^ 2 := by ring
        have e3 : 0 ≤ bH ^ 2 := by positivity
        linarith
    · push Not at hA
      obtain ⟨x, hx⟩ := hA
      refine Or.inl (Or.inl (Set.mem_iUnion.2 ⟨x, ?_⟩))
      refine ⟨hstart.1 x, hLC, k, hk, hs, ?_⟩
      have hb0 : 0 ≤ bL := by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T₀) 0.24]
      have h1 : L₁ ^ 4 ≤ (bL / 2) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h2 : (0.9 * bL) ^ 4 < _ := pow_lt_pow_left₀ hx (by positivity) (by norm_num)
      have e1 : (bL / 2) ^ 4 = bL ^ 4 / 16 := by ring
      have e2 : (0.9 * bL) ^ 4 = 0.6561 * bL ^ 4 := by ring
      have e3 : 0 ≤ bL ^ 4 := by positivity
      linarith
  -- the union bound
  set q : ℝ := 𝔪 ^ (-DS') with hq
  have hN : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, Fintype.card_prod, ZMod.card, sq]
  have hl1 : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ 𝔪 ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hq0 : 0 ≤ q := Real.rpow_nonneg h𝔪0.le _
  have hl4 : (l : ℝ) ^ 4 ≤ 𝔪 ^ (4 * CL) := by
    have h := pow_le_pow_left₀ (by linarith) hlC 4
    rwa [← Real.rpow_natCast (𝔪 ^ CL), ← Real.rpow_mul h𝔪0.le, mul_comm] at h
  have hfin : 3 * (l : ℝ) ^ 4 * q ≤ 𝔪 ^ (-DS) := by
    have e1 : q = 𝔪 ^ (-DS) * 𝔪 ^ (-(4 * CL)) * 𝔪 ^ (-(2 : ℝ)) := by
      rw [hq, hDS', ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      ring_nf
    have e2 : (l : ℝ) ^ 4 * 𝔪 ^ (-(4 * CL)) ≤ 1 := by
      rw [Real.rpow_neg h𝔪0.le]
      have hp : 0 < 𝔪 ^ (4 * CL) := Real.rpow_pos_of_pos h𝔪0 _
      rw [← div_eq_mul_inv, div_le_one hp]
      exact hl4
    have e3 : 𝔪 ^ (-(2 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg h𝔪0.le, Real.rpow_two]
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    have hD0 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
    have hC0 : 0 ≤ 𝔪 ^ (-(4 * CL)) := Real.rpow_nonneg h𝔪0.le _
    have h20 : 0 ≤ 𝔪 ^ (-(2 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
    rw [e1]
    calc 3 * (l : ℝ) ^ 4 * (𝔪 ^ (-DS) * 𝔪 ^ (-(4 * CL)) * 𝔪 ^ (-(2 : ℝ)))
        = 3 * ((l : ℝ) ^ 4 * 𝔪 ^ (-(4 * CL))) * 𝔪 ^ (-(2 : ℝ)) * 𝔪 ^ (-DS) := by ring
      _ ≤ 3 * 1 * (1 / 4) * 𝔪 ^ (-DS) := by gcongr
      _ ≤ 𝔪 ^ (-DS) := by linarith
  calc _ ≤ (gridMeasure P).real (((⋃ x, SL x) ∪ ⋃ o, ⋃ x, SH o x) ∪ ⋃ o, ⋃ x, SU o x) :=
        measureReal_mono hsub
    _ ≤ (gridMeasure P).real ((⋃ x, SL x) ∪ ⋃ o, ⋃ x, SH o x) +
          (gridMeasure P).real (⋃ o, ⋃ x, SU o x) := measureReal_union_le _ _
    _ ≤ ((gridMeasure P).real (⋃ x, SL x) + (gridMeasure P).real (⋃ o, ⋃ x, SH o x)) +
          (gridMeasure P).real (⋃ o, ⋃ x, SU o x) := by
        gcongr; exact measureReal_union_le _ _
    _ ≤ (∑ x, (gridMeasure P).real (SL x)) +
          (∑ o, ∑ x, (gridMeasure P).real (SH o x)) +
          (∑ o, ∑ x, (gridMeasure P).real (SU o x)) := by
        gcongr
        · exact measureReal_iUnion_fintype_le _
        · exact (measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun o _ => measureReal_iUnion_fintype_le _)
        · exact (measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun o _ => measureReal_iUnion_fintype_le _)
    _ ≤ (∑ _x : Site l, q) + (∑ _o : Site l, ∑ _x : Site l, q) +
          (∑ _o : Site l, ∑ _x : Site l, q) := by
        refine add_le_add (add_le_add (Finset.sum_le_sum fun x _ => hbL x)
          (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun x _ => hbH o x))
          (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun x _ => hbU o x)
    _ = ((l : ℝ) ^ 2 + 2 * ((l : ℝ) ^ 2) ^ 2) * q := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
        ring
    _ ≤ 3 * (l : ℝ) ^ 4 * q := by
        apply mul_le_mul_of_nonneg_right _ hq0
        have : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
        nlinarith
    _ ≤ 𝔪 ^ (-DS) := hfin

end Anderson2D.Evol
