module

public import AndersonEdge.Chart.Interface
public import AndersonEdge.Chart.Response
public import AndersonEdge.Density.FlowRate
public import AndersonEdge.Density.ShiftLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The effective shift, and one square with its flow

(39.2) [eq:D9]: along the flow the boundary matrix changes by `−q v vᵀ`, `q = ∫c²`. This is the
change by a point perturbation at the center with the size `q/(1 − gq)`, and the row is multiplied
by a factor `1 + o(1)`.

§39 [sec:determinant] treats the fine case and the literal case together: a square about each
site, a
flow of the field on the square, and the effective shift of (39.2) [eq:D9]. In the literal case the
square is one site, the flow is the translation of its field, and the shift is exact.
-/

@[expose] public section

open MeasureTheory Matrix Anderson2D.Grid
open AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- The square integral `∫₀ᵗ c²`, §39.2 [inw:33.2]. -/
def sqInt (c : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, c r ^ 2

/-- **(39.2) [eq:D9]**: the effective shift `x = −q/(1 − gq)`, `q = ∫₀ᵗc²`, as a change of the
diagonal of `H` in `E − H`. -/
def effShift (g : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ := -(sqInt c t / (1 - g * sqInt c t))

/-! ### The path `c` on `|t| ≤ ρ`, §39.2 [inw:33.2] -/

/-- A path with `|g| ≤ G` on `|t| ≤ ρ` agrees there with a continuous path with `|g| ≤ G` at all
times, and `c` and `q` agree on `|t| ≤ ρ`, §39.2 [inw:33.2]. -/
private lemma effShift_extend {γ : ℝ → ℝ} {G ρ : ℝ} (hγ : ContinuousOn γ (Set.Icc (-ρ) ρ))
    (hG : ∀ t : ℝ, |t| ≤ ρ → |γ t| ≤ G) (hρ : 0 ≤ ρ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, |g t| ≤ G) ∧ g 0 = γ 0 ∧
      ∀ t : ℝ, |t| ≤ ρ → pathC γ t = pathC g t ∧ sqInt (pathC γ) t = sqInt (pathC g) t := by
  have hclamp : ∀ t, max (-ρ) (min t ρ) ∈ Set.Icc (-ρ) ρ := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have heq : ∀ t : ℝ, |t| ≤ ρ → max (-ρ) (min t ρ) = t := fun t ht => by
    rw [min_eq_left (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => γ (max (-ρ) (min t ρ)) := ⟨_, rfl⟩
  have hgeq : ∀ t : ℝ, |t| ≤ ρ → g t = γ t := fun t ht => by simp only [hg, heq t ht]
  have htime : ∀ t : ℝ, |t| ≤ ρ → ∀ r ∈ Set.uIcc 0 t, |r| ≤ ρ := fun t ht r hr => by
    have h := Set.abs_sub_left_of_mem_uIcc hr
    rw [sub_zero, sub_zero] at h
    exact h.trans ht
  have hc : ∀ t : ℝ, |t| ≤ ρ → pathC γ t = pathC g t := fun t ht => by
    unfold pathC
    rw [intervalIntegral.integral_congr (f := γ) (g := g)
      fun s hs => (hgeq s (htime t ht s hs)).symm]
  refine ⟨g, ?_, fun t => ?_, hgeq 0 (by rwa [abs_zero]), fun t ht => ⟨hc t ht, ?_⟩⟩
  · rw [hg]
    exact hγ.comp_continuous (by fun_prop) hclamp
  · rw [hg]
    exact hG _ (abs_le.2 (hclamp t))
  · unfold sqInt
    exact intervalIntegral.integral_congr fun r hr => by simp only [hc r (htime t ht r hr)]

/-- For `16Gρ ≤ 1` and `|t| ≤ ρ`: `1 − gq > 0` and `(c/(1 − gq))²` is within `16Gρ` of one,
§39.2 [inw:33.2]. -/
private lemma effShift_sq {g : ℝ → ℝ} {G ρ : ℝ} (hG : ∀ t, |g t| ≤ G) (hs : 16 * (G * ρ) ≤ 1)
    {t : ℝ} (ht : |t| ≤ ρ) :
    0 < 1 - g 0 * sqInt (pathC g) t ∧
      |(pathC g t / (1 - g 0 * sqInt (pathC g) t)) ^ 2 - 1| ≤ 16 * (G * ρ) := by
  have hρ : 0 ≤ ρ := (abs_nonneg t).trans ht
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hη : 0 ≤ G * ρ := mul_nonneg hG0 hρ
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - 2 * (G * ρ) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; linarith
  have hlog : ∀ r : ℝ, |r| ≤ ρ → |∫ s in (0 : ℝ)..r, g s| ≤ G * ρ := by
    intro r hr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r) (f := g)
      (C := G) fun s _ => hG s
    rw [Real.norm_eq_abs, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hr hG0)
  have hsq : ∀ r : ℝ, |r| ≤ ρ → D ≤ pathC g r ^ 2 ∧ pathC g r ^ 2 ≤ D⁻¹ := by
    intro r hr
    have h := abs_le.1 (hlog r hr)
    have e : pathC g r ^ 2 = Real.exp (-(2 * ∫ s in (0 : ℝ)..r, g s)) := by
      unfold pathC
      rw [sq, ← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    rw [e]
    constructor
    · refine le_trans ?_ (Real.exp_le_exp.2
        (show -(2 * (G * ρ)) ≤ -(2 * ∫ s in (0 : ℝ)..r, g s) by linarith [h.2]))
      linarith [Real.add_one_le_exp (-(2 * (G * ρ)))]
    · refine (Real.exp_le_exp.2
        (show -(2 * ∫ s in (0 : ℝ)..r, g s) ≤ 2 * (G * ρ) by linarith [h.1])).trans ?_
      rw [hD, inv_eq_one_div]
      exact Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
  have hq : |sqInt (pathC g) t| ≤ D⁻¹ * ρ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun r => pathC g r ^ 2) (C := D⁻¹) fun r hr => by
        have h1 := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hr)
        rw [sub_zero, sub_zero] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hsq r (h1.trans ht)).2
    rw [Real.norm_eq_abs, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hD0.le))
  have hgq : |g 0 * sqInt (pathC g) t * D| ≤ G * ρ := by
    rw [abs_mul, abs_mul, abs_of_pos hD0]
    calc |g 0| * |sqInt (pathC g) t| * D ≤ G * (D⁻¹ * ρ) * D := by
          gcongr
          exact hG 0
      _ = G * ρ := by field_simp
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - g 0 * sqInt (pathC g) t := ⟨_, rfl⟩
  have e : w * D = D - g 0 * sqInt (pathC g) t * D := by rw [hw]; ring
  have hW1 : 1 - 3 * (G * ρ) ≤ w * D := by linarith [(abs_le.1 hgq).2]
  have hW2 : w * D ≤ 1 - G * ρ := by linarith [(abs_le.1 hgq).1]
  have hw0 : 0 < w := pos_of_mul_pos_left (show 0 < w * D by linarith) hD0.le
  obtain ⟨hc1, hc2⟩ := hsq t ht
  have hc2' : pathC g t ^ 2 * D ≤ 1 := by
    rw [← le_div_iff₀ hD0, one_div]
    exact hc2
  have hU : pathC g t ^ 2 ≤ (1 + 16 * (G * ρ)) * w ^ 2 := by
    have h1 : D ≤ (1 + 16 * (G * ρ)) * (1 - 3 * (G * ρ)) ^ 2 := by
      rw [hD]
      nlinarith [mul_nonneg hη (show 0 ≤ 12 - 87 * (G * ρ) by linarith), pow_nonneg hη 3]
    have h2 : (1 - 3 * (G * ρ)) ^ 2 ≤ (w * D) ^ 2 := pow_le_pow_left₀ (by linarith) hW1 2
    have h3 : pathC g t ^ 2 * D ^ 2 ≤ D := by
      have := mul_le_mul_of_nonneg_right hc2' hD0.le
      linarith
    have h4 : pathC g t ^ 2 * D ^ 2 ≤ (1 + 16 * (G * ρ)) * w ^ 2 * D ^ 2 := by
      refine h3.trans (h1.trans ?_)
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 16 * (G * ρ) by linarith)
      linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hL : (1 - 16 * (G * ρ)) * w ^ 2 ≤ pathC g t ^ 2 := by
    have h1 : (1 - 16 * (G * ρ)) * (1 - G * ρ) ^ 2 ≤ D ^ 3 := by
      rw [hD]
      nlinarith [mul_nonneg hη (show 0 ≤ 12 - 21 * (G * ρ) by linarith), pow_nonneg hη 3]
    have h2 : (w * D) ^ 2 ≤ (1 - G * ρ) ^ 2 := pow_le_pow_left₀ (mul_pos hw0 hD0).le hW2 2
    have h4 : (1 - 16 * (G * ρ)) * w ^ 2 * D ^ 2 ≤ D * D ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - 16 * (G * ρ) by linarith)
      linarith
    exact (le_of_mul_le_mul_right h4 (by positivity)).trans hc1
  rw [← hw]
  refine ⟨hw0, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [div_pow, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith
  · rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith

/-- `x(z)` is `−(z − z^a)` up to a term with the Lipschitz constant `16Gρ`: `|x'| = 1 + O(σU^C)`,
§39.2 [inw:33.2], for a path with `|g| ≤ G` on `|t| ≤ ρ`. -/
theorem effShift_ok {γ : ℝ → ℝ} {G ρ : ℝ} (hγ : ContinuousOn γ (Set.Icc (-ρ) ρ))
    (hG : ∀ t : ℝ, |t| ≤ ρ → |γ t| ≤ G) (hρ : 0 ≤ ρ) (hs : 16 * (G * ρ) ≤ 1) :
    ShiftOk ρ (16 * (G * ρ)) (effShift (γ 0) (pathC γ)) := by
  obtain ⟨g, hg, hgG, h0, heq⟩ := effShift_extend hγ hG hρ
  have hc : Continuous (pathC g) := by
    unfold pathC
    exact Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0).neg
  refine ⟨by simp [effShift, sqInt], fun r t hr ht => ?_⟩
  have hx : ∀ u : ℝ, |u| ≤ ρ → effShift (γ 0) (pathC γ) u = effShift (g 0) (pathC g) u := by
    intro u hu
    unfold effShift
    rw [(heq u hu).2, h0]
  rw [hx r hr, hx t ht]
  have hd : ∀ u ∈ Set.Icc (-ρ) ρ, HasDerivWithinAt (fun u => effShift (g 0) (pathC g) u + u)
      (1 - (pathC g u / (1 - g 0 * sqInt (pathC g) u)) ^ 2) (Set.Icc (-ρ) ρ) u := by
    intro u hu
    have hw := (effShift_sq hgG hs (abs_le.2 hu)).1
    have hq : HasDerivAt (sqInt (pathC g)) (pathC g u ^ 2) u :=
      ((hc.pow 2).integral_hasStrictDerivAt 0 u).hasDerivAt
    have h := ((hq.div ((hq.const_mul (g 0)).const_sub 1) hw.ne').neg).add (hasDerivAt_id u)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    field_simp
    ring
  exact (convex_Icc (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 16 * (G * ρ)) hd
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (effShift_sq hgG hs (abs_le.2 hu)).2) (abs_le.1 hr) (abs_le.1 ht)

/-- The two multipliers of the row at the center, §39.2 [inw:33.2]: the factor `c(t)` of the flow
and the factor `1 − gq` of the point perturbation are `1 + O(σU^C)`. -/
theorem effShift_row {γ : ℝ → ℝ} {G ρ : ℝ} (hγ : ContinuousOn γ (Set.Icc (-ρ) ρ))
    (hG : ∀ t : ℝ, |t| ≤ ρ → |γ t| ≤ G) (hρ : 0 ≤ ρ) (hs : 16 * (G * ρ) ≤ 1) :
    ∀ t : ℝ, |t| ≤ ρ → 0 < 1 - γ 0 * sqInt (pathC γ) t ∧
      |pathC γ t / (1 - γ 0 * sqInt (pathC γ) t) - 1| ≤ 16 * (G * ρ) := by
  obtain ⟨g, -, hgG, h0, heq⟩ := effShift_extend hγ hG hρ
  intro t ht
  obtain ⟨hc, hq⟩ := heq t ht
  obtain ⟨h1, h2⟩ := effShift_sq hgG hs ht
  rw [hq, hc, ← h0]
  refine ⟨h1, le_trans ?_ h2⟩
  have hy : 0 ≤ pathC g t / (1 - g 0 * sqInt (pathC g) t) := div_nonneg (Real.exp_pos _).le h1.le
  generalize pathC g t / (1 - g 0 * sqInt (pathC g) t) = y at hy ⊢
  rw [show y ^ 2 - 1 = (y + 1) * (y - 1) by ring, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith)

/-- **The boundary matrix of a point of the section**, (39.2) [eq:D9]: if `S_t = S − qvvᵀ` and
`v_t = cv` up to `δ`, then the boundary matrix and the row at the center are those of
`A − x e_o e_oᵀ`, the row up to its multiplier. -/
theorem effShift_matrix {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] (A : Matrix σ σ ℝ)
    (B : Matrix σ β ℝ) (o : σ) (hs : Aᵀ = A) (hA : IsUnit A.det) {c : ℝ → ℝ} {t δ : ℝ}
    (hq : 0 < 1 - A⁻¹ o o * sqInt c t) {St : Matrix β β ℝ} {vt : β → ℝ}
    (h1 : OpLe (St - (schurS B A - sqInt c t • vecMulVec (schurV B A o) (schurV B A o))) δ)
    (h2 : vlen (vt - c t • schurV B A o) ≤ δ) :
    let A' := A - effShift (A⁻¹ o o) c t • single o o (1 : ℝ)
    IsUnit A'.det ∧ OpLe (St - schurS B A') δ ∧
      vlen (vt - (c t / (1 - A⁻¹ o o * sqInt c t)) • schurV B A' o) ≤ δ := by
  intro A'
  obtain ⟨g, hg⟩ : ∃ g, g = A⁻¹ o o := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = sqInt c t := ⟨_, rfl⟩
  have hw : 0 < 1 - g * q := by rw [hg, hqd]; exact hq
  obtain ⟨y, hy⟩ : ∃ y, y = q / (1 - g * q) := ⟨_, rfl⟩
  have hA' : A' = A + y • single o o (1 : ℝ) := by
    simp only [A', effShift, neg_smul, sub_neg_eq_add, ← hg, ← hqd, ← hy]
  have h1y : 1 + y * g = (1 - g * q)⁻¹ := by
    have : 1 - q * g ≠ 0 := by
      rw [mul_comm]
      exact hw.ne'
    rw [hy]
    field_simp
    ring
  obtain ⟨hu, hS⟩ := schur_rank_one A B o (y := y) hs hA
    (by rw [← hg, h1y]; exact inv_ne_zero hw.ne')
  rw [← hA'] at hu hS
  have hk : y / (1 + y * A⁻¹ o o) = q := by
    rw [← hg, h1y, div_inv_eq_mul, hy, div_mul_cancel₀ _ hw.ne']
  have hinv : A⁻¹ = A'⁻¹ + y • (A'⁻¹ * single o o (1 : ℝ) * A⁻¹) := by
    have h3 : A' * A⁻¹ = 1 + y • (single o o (1 : ℝ) * A⁻¹) := by
      rw [hA', Matrix.add_mul, mul_nonsing_inv _ hA, Matrix.smul_mul]
    calc A⁻¹ = A'⁻¹ * (A' * A⁻¹) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [h3, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
  have hcol : ∀ i, A'⁻¹ i o = (1 - g * q) * A⁻¹ i o := by
    intro i
    have h4 : (A'⁻¹ * single o o (1 : ℝ) * A⁻¹) i o = A'⁻¹ i o * g := by
      rw [Matrix.mul_apply, Finset.sum_eq_single o
        (fun k _ hk => by rw [mul_single_apply_of_ne (hbj := hk), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), mul_single_apply_same, mul_one, hg]
    have h5 : A⁻¹ i o = A'⁻¹ i o * (1 + y * g) := by
      have h6 := congrFun (congrFun hinv i) o
      rw [Matrix.add_apply, Matrix.smul_apply, h4, smul_eq_mul] at h6
      rw [h6]
      ring
    rw [h5, h1y, mul_left_comm, mul_inv_cancel₀ hw.ne', mul_one]
  have hv : schurV B A' o = (1 - g * q) • schurV B A o := by
    funext e
    unfold schurV
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hcol i, mul_left_comm]
  refine ⟨hu, ?_, ?_⟩
  · rw [hS, hk, hqd]
    exact h1
  · rw [hv, smul_smul, ← hg, ← hqd, div_mul_cancel₀ _ hw.ne']
    exact h2

/-- A square of `side × side` sites with a flow, §39.1 [inw:33.1]. -/
structure FlowCell where
  /-- The number of sites on a side. -/
  side : ℕ
  /-- The reach of the square with its collar about the center. -/
  rad : ℕ
  /-- The center, which lies over the site of the label. -/
  ctr : Sq side
  /-- The retained fields at the time `i`, §36.1 [inw:30.1]. -/
  Ret : Set (Sq side → ℝ)
  /-- The outputs with the tests of the square. -/
  Dom : Set (Sq side → ℝ)
  /-- The field. -/
  b : (Sq side → ℝ) → Sq side → ℝ
  /-- The flow. -/
  Φ : ℝ → (Sq side → ℝ) → Sq side → ℝ
  /-- The effective shift of the output `Φ_t w` relative to the output `w`, (39.2) [eq:D9]. -/
  x : ℝ → (Sq side → ℝ) → ℝ

/-- The bounds of a square for the times `|t| ≤ ρ`, with one constant `Λ`. -/
structure FlowCell.Ok (D : FlowCell) (ρ Λ : ℝ) : Prop where
  /-- The retained set is measurable. -/
  meas_ret : MeasurableSet D.Ret
  /-- The flow. -/
  flow : FlowOk ρ Λ D.Dom D.b D.Φ
  /-- The effective shift. -/
  shift : ∀ w ∈ D.Dom, ShiftOk ρ (ρ * Λ) fun t => D.x t w

/-- The only site of the square of side one. -/
def litPt : Sq 1 := (0, 0)

/-- The square of the literal case at the parameter `M'`: one site, the outputs `|X'| ≤ 2u²`, the
translation `X' ↦ X' − √M't`, and the exact shift `x = −t`, §39.1 [inw:33.1]. -/
def litCell (M u : ℝ) : FlowCell where
  side := 1
  rad := 0
  ctr := litPt
  Ret := Set.univ
  Dom := {w | |w litPt| ≤ 2 * u ^ 2}
  b _ := Pi.single litPt (-√M)
  Φ t w := w - Pi.single litPt (√M * t)
  x t _ := -t

/-- The flow of the literal case, the translation of one coordinate, satisfies the bounds of a flow,
§39.1 [inw:33.1]. -/
private lemma litCell_flow {n : ℕ} (o : Sq n) {M B ρ Λ : ℝ}
    (h1 : √M * (B + √M * ρ) ≤ Λ) (h2 : √M ≤ Λ) :
    FlowOk ρ Λ {w : Sq n → ℝ | |w o| ≤ B} (fun _ => Pi.single o (-√M))
      (fun t w => w - Pi.single o (√M * t)) := by
  have hs : 0 ≤ √M := Real.sqrt_nonneg _
  have hΛ : 0 ≤ Λ := hs.trans h2
  have hv : vlen (Pi.single o (-√M) : Sq n → ℝ) = √M := by
    unfold vlen
    rw [Finset.sum_eq_single o (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, Real.sqrt_sq (norm_nonneg _),
      norm_neg, Real.norm_eq_abs, abs_of_nonneg hs]
  have hdiv : ∀ w : Sq n → ℝ,
      gaussDiv (fun _ : Sq n → ℝ => (Pi.single o (-√M) : Sq n → ℝ)) w = √M * w o := by
    intro w
    unfold gaussDiv
    rw [Finset.sum_eq_single o (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [mul_comm]
  have hΦ : ∀ t (w : Sq n → ℝ), (w - Pi.single o (√M * t) : Sq n → ℝ) o = w o - √M * t := by
    intro t w
    rw [Pi.sub_apply, Pi.single_eq_same]
  refine ⟨?_, measurable_const, ?_, fun w _ => ?_, fun w hw t ht => ⟨?_, hv.trans_le h2,
    differentiableAt_const _, ?_⟩, fun w _ r t _ _ => ?_, fun w _ r t _ => ?_,
    fun t ht => ⟨fun x _ y _ h => ?_, fun A hA hAm => ?_⟩⟩
  · exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply o))
      measurable_const
  · refine Measurable.of_eval fun i => ?_
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  · simp
  · refine hasDerivAt_pi.2 fun i => ?_
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with hi
    · simpa using ((hasDerivAt_id t).const_mul √M).const_sub (w i)
    · simpa using hasDerivAt_const t (w i)
  · rw [hdiv, hΦ, abs_mul, abs_of_nonneg hs]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs) h1
    refine (abs_sub _ _).trans (add_le_add hw ?_)
    rw [abs_mul, abs_of_nonneg hs]
    gcongr
  · have h0 : vlen (0 : Sq n → ℝ) = 0 := by unfold vlen; simp
    rw [sub_self, h0]
    positivity
  · rw [sub_sub, ← Pi.single_add, mul_add]
  · exact sub_left_injective h
  · rw [literal_density o M t hAm]
    refine lintegral_congr fun X => ?_
    simp only [hdiv, hΦ]
    refine congrArg (fun a => ENNReal.ofReal (Real.exp a)) ?_
    have h3 : ∀ r : ℝ, √M * (X o - √M * r) = √M * X o - √M ^ 2 * r := fun r => by ring
    simp only [h3]
    rw [intervalIntegral.integral_sub (by simp) (by
      exact (continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    ring

/-- The bounds of the literal case: `L_b = √M'X'`, and the shift is exact, §39.1 [inw:33.1]. -/
theorem litCell_ok {M u ρ Λ : ℝ} (hρ : 0 ≤ ρ) (h1 : √M * (2 * u ^ 2 + √M * ρ) ≤ Λ)
    (h2 : √M ≤ Λ) : (litCell M u).Ok ρ Λ := by
  refine ⟨MeasurableSet.univ, litCell_flow litPt h1 h2, fun w _ => ?_⟩
  have hx : ∀ t, (litCell M u).x t w = -t := fun t => by simp only [litCell]
  refine ⟨by rw [hx, neg_zero], fun r t _ _ => ?_⟩
  have hΛ : 0 ≤ Λ := (Real.sqrt_nonneg M).trans h2
  rw [hx, hx, neg_add_cancel, neg_add_cancel, sub_self, abs_zero]
  positivity

/-- The change of the operator in the literal case is the point change with the size `x` exactly,
§39.2 [inw:33.2]: `X'/√M'` is the diagonal of `H` at the site. -/
theorem litCell_field {M u : ℝ} (hM : 0 < M) (t : ℝ) (w : Sq 1 → ℝ) :
    (√M)⁻¹ * (litCell M u).Φ t w litPt =
      (√M)⁻¹ * w litPt + (litCell M u).x t w := by
  have h : 0 < √M := Real.sqrt_pos.2 hM
  simp only [litCell, Pi.sub_apply, Pi.single_eq_same]
  field_simp
  ring

end AndersonEdge
