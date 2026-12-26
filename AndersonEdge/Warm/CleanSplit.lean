module

public import AndersonEdge.Warm.CleanCompare
public import AndersonEdge.Warm.CleanHeatStep
public import AndersonEdge.Warm.CleanHeat

/-!
# The smoothing (17.8) [eq:W8] from the flow of `𝒫^♮`, deterministic part
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### The reference flow as a series -/

open scoped Matrix.Norms.L2Operator in
private theorem cleanSplit_series {L : ℕ} [NeZero L] (A : Matrix (Site L) (Site L) ℂ)
    (hA : ‖A‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ => ((Real.exp (-t) * (1 - Real.exp (-t)) ^ j : ℝ) : ℂ) • A ^ (j + 1))
      (refQ A t) := by
  have he0 : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hr0 : 0 ≤ 1 - Real.exp (-t) := by linarith
  have hr1 : 1 - Real.exp (-t) < 1 := by linarith
  have hB : ‖((1 - Real.exp (-t) : ℝ) : ℂ) • A‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr0 hA) hr1
  have h := (hasSum_geom_series_inverse _ hB).mul_left (((Real.exp (-t) : ℝ) : ℂ) • A)
  rw [← Matrix.nonsing_inv_eq_ringInverse] at h
  have e : (fun j : ℕ => ((Real.exp (-t) * (1 - Real.exp (-t)) ^ j : ℝ) : ℂ) • A ^ (j + 1)) =
      fun j => (((Real.exp (-t) : ℝ) : ℂ) • A) * (((1 - Real.exp (-t) : ℝ) : ℂ) • A) ^ j := by
    funext j
    rw [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [e]
  exact h

/-- The reference flow of §17.4 over a gap `t ≥ 0`, applied to a contraction `A`, is the geometric
series in `A^j`, `j ≥ 1`, with weights `e^{−t}(1 − e^{−t})^{j−1}`. -/
theorem edgeSplit_refFlow {L : ℕ} [NeZero L] (A : Matrix (Site L) (Site L) ℂ)
    (hA : OpNormLe A 1) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ => ((Real.exp (-t) * (1 - Real.exp (-t)) ^ j : ℝ) : ℂ) • A ^ (j + 1))
      (refQ A t) :=
  cleanSplit_series A ((lateSmoothSteps_opNormLe_iff zero_le_one).1 hA) ht

open scoped Matrix.Norms.L2Operator in
/-- The reference flow of a matrix of norm at most `1/2` has norm at most `e^{−t}`. -/
private theorem cleanSplit_refQ_half {L : ℕ} [NeZero L] {A : Matrix (Site L) (Site L) ℂ}
    (hA : ‖A‖ ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) : ‖refQ A t‖ ≤ Real.exp (-t) := by
  have hA1 : ‖A‖ ≤ 1 := hA.trans (by norm_num)
  have hg : HasSum (fun j : ℕ => Real.exp (-t) / 2 * (1 / 2 : ℝ) ^ j) (Real.exp (-t)) := by
    have h := hasSum_geometric_two.mul_left (Real.exp (-t) / 2)
    rwa [show Real.exp (-t) / 2 * 2 = Real.exp (-t) by ring] at h
  refine (edgeSplit_refFlow A ((lateSmoothSteps_opNormLe_iff zero_le_one).2 hA1) ht
    ).norm_le_of_bounded hg fun j => ?_
  have he0 : 0 < Real.exp (-t) := Real.exp_pos _
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hr0 : 0 ≤ 1 - Real.exp (-t) := by linarith
  have hr1 : 1 - Real.exp (-t) ≤ 1 := by linarith
  have h0 : 0 ≤ Real.exp (-t) * (1 - Real.exp (-t)) ^ j :=
    mul_nonneg he0.le (pow_nonneg hr0 _)
  have h1 : ‖A ^ (j + 1)‖ ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    (norm_pow_le' A j.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
  have h2 : Real.exp (-t) * (1 - Real.exp (-t)) ^ j ≤ Real.exp (-t) :=
    mul_le_of_le_one_right he0.le (pow_le_one₀ hr0 hr1)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
  refine (mul_le_mul h2 h1 (norm_nonneg _) he0.le).trans (le_of_eq ?_)
  rw [pow_succ]
  ring

/-! ### Scalar bounds -/

/-- Polynomial times exponential decay: for `c > 0`, `K(1 + x)³e^{−cx} ≤ 1` for large `x`. -/
private theorem cleanSplit_poly {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → K * (1 + x) ^ 3 * Real.exp (-(c * x)) ≤ 1 := by
  refine ⟨max 1 (192 * (|K| + 1) / c ^ 4), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : 192 * (|K| + 1) / c ^ 4 ≤ x := le_trans (le_max_right _ _) hx
  have hc4 : 0 < c ^ 4 := by positivity
  rw [div_le_iff₀ hc4] at hxK
  have he : (c * x) ^ 4 / 24 ≤ Real.exp (c * x) := by
    have := Real.pow_div_factorial_le_exp (x := c * x) (by positivity) 4
    simpa [Nat.factorial] using this
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have h1 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
    have h2 : 1 + x ≤ 2 * x := by linarith
    calc (1 + x) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) h2 3
      _ = 8 * x ^ 3 := by ring
  have h2 : K * (1 + x) ^ 3 ≤ (|K| + 1) * (8 * x ^ 3) :=
    mul_le_mul hK h1 (by positivity) (by positivity)
  have h3 : (|K| + 1) * (8 * x ^ 3) * 24 ≤ (c * x) ^ 4 := by
    have e : (c * x) ^ 4 = c ^ 4 * x * x ^ 3 := by ring
    have h4 : 192 * (|K| + 1) ≤ c ^ 4 * x := by linarith [mul_comm x (c ^ 4)]
    have hx3 : 0 ≤ x ^ 3 := by positivity
    rw [e]
    calc (|K| + 1) * (8 * x ^ 3) * 24 = 192 * (|K| + 1) * x ^ 3 := by ring
      _ ≤ c ^ 4 * x * x ^ 3 := mul_le_mul_of_nonneg_right h4 hx3
  linarith

/-- The count of the window comparison of §17.4, `x = log 𝔟`: with a gap `t ≤ dExp x/2000 + 1`,
martingale maxima `λ`, drift defects `D` and polynomial errors `W` of size `e^{−0.33x}` up to
linear factors, the bound of the flow comparison is at most `e^{−dExp x/3000}`. -/
private theorem cleanSplit_windowNum (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x t lam Dv W : ℝ, x₀ ≤ x → 0 ≤ t → t ≤ dExp * x / 2000 + 1 → 0 ≤ lam →
      lam ≤ K₁ * (1 + x) * Real.exp (-(0.33 * x)) → 0 ≤ Dv →
      Dv ≤ K₂ * (1 + x) * Real.exp (-(0.33 * x)) → 0 ≤ W → W ≤ 2 * Real.exp (-(0.33 * x)) →
      2 * (lam + W) + (3 * (2 * (lam + W)) * t + 2 * W + t * Dv + 6 * W * t) * Real.exp (3 * t) ≤
        Real.exp (-(dExp / 3000 * x)) := by
  obtain ⟨x₀, hx₀, h⟩ := cleanSplit_poly (c := 0.3) (by norm_num)
    ((2 * (K₁ + 2) + (6 * K₁ + K₂ + 28)) * Real.exp 3)
  refine ⟨x₀, hx₀, fun x t lam Dv W hx ht0 ht hl0 hl hD0 hD hW0 hW => ?_⟩
  have hx1 : 1 ≤ x := hx₀.trans hx
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hd1 : dExp ≤ 1 / 1000 := by unfold dExp; norm_num
  have hdx : dExp * x ≤ x := mul_le_of_le_one_left (by linarith) (hd1.trans (by norm_num))
  have hpoly := h x hx
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-(0.33 * x)) := ⟨_, rfl⟩
  rw [← he] at hl hD hW
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have h1x : 1 ≤ 1 + x := by linarith
  have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith
  have h12 : 1 ≤ (1 + x) ^ 2 := h1x.trans h1x2
  have htx : t ≤ 1 + x := by linarith
  have hP : lam + W ≤ (K₁ + 2) * (1 + x) * e := by
    have h2 : W ≤ 2 * (1 + x) * e := hW.trans (by nlinarith)
    linarith
  have hP0 : 0 ≤ (K₁ + 2) * (1 + x) * e :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) he0.le
  have hW1 : W ≤ 2 * (1 + x) ^ 2 * e := hW.trans (by nlinarith)
  have hinner : 3 * (2 * (lam + W)) * t + 2 * W + t * Dv + 6 * W * t ≤
      (6 * K₁ + K₂ + 28) * (1 + x) ^ 2 * e := by
    have a1 : 3 * (2 * (lam + W)) * t ≤ 6 * ((K₁ + 2) * (1 + x) * e) * (1 + x) := by
      have := mul_le_mul hP htx ht0 hP0
      nlinarith
    have a2 : t * Dv ≤ (1 + x) * (K₂ * (1 + x) * e) := mul_le_mul htx hD hD0 (by linarith)
    have a3 : 6 * W * t ≤ 6 * (2 * e) * (1 + x) := by
      have := mul_le_mul hW htx ht0 (by positivity)
      nlinarith
    have a4 : 6 * (2 * e) * (1 + x) ≤ 12 * (1 + x) ^ 2 * e := by
      have := mul_le_mul_of_nonneg_left h1x2 (show 0 ≤ 12 * e by positivity)
      nlinarith
    have e1 : 6 * ((K₁ + 2) * (1 + x) * e) * (1 + x) = 6 * (K₁ + 2) * (1 + x) ^ 2 * e := by ring
    have e2 : (1 + x) * (K₂ * (1 + x) * e) = K₂ * (1 + x) ^ 2 * e := by ring
    linarith
  have houter : 2 * (lam + W) ≤ 2 * (K₁ + 2) * (1 + x) ^ 2 * e := by
    have := mul_le_mul_of_nonneg_left h1x2 (show 0 ≤ 2 * (K₁ + 2) * e by
      exact mul_nonneg (by linarith) he0.le)
    nlinarith
  have hE1 : 1 ≤ Real.exp (3 * t) := Real.one_le_exp (by linarith)
  have hE : Real.exp (3 * t) ≤ Real.exp 3 * Real.exp (3 * (dExp * x) / 2000) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hsum : 2 * (lam + W) + (3 * (2 * (lam + W)) * t + 2 * W + t * Dv + 6 * W * t) *
      Real.exp (3 * t) ≤
      (2 * (K₁ + 2) + (6 * K₁ + K₂ + 28)) * (1 + x) ^ 2 * e * Real.exp (3 * t) := by
    have h0 : 0 ≤ 2 * (K₁ + 2) * (1 + x) ^ 2 * e :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) he0.le
    have h2 := mul_le_mul_of_nonneg_right hinner (Real.exp_pos (3 * t)).le
    have h3 := houter.trans (le_mul_of_one_le_right h0 hE1)
    have e1 : (2 * (K₁ + 2) + (6 * K₁ + K₂ + 28)) * (1 + x) ^ 2 * e * Real.exp (3 * t) =
        2 * (K₁ + 2) * (1 + x) ^ 2 * e * Real.exp (3 * t) +
          (6 * K₁ + K₂ + 28) * (1 + x) ^ 2 * e * Real.exp (3 * t) := by ring
    rw [e1]
    exact add_le_add h3 h2
  have hK : 0 ≤ 2 * (K₁ + 2) + (6 * K₁ + K₂ + 28) := by linarith
  have h3 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ h1x (by norm_num)
  have he03 : e = Real.exp (-(0.3 * x)) * Real.exp (-(0.03 * x)) := by
    rw [he, ← Real.exp_add]
    ring_nf
  refine hsum.trans ?_
  calc (2 * (K₁ + 2) + (6 * K₁ + K₂ + 28)) * (1 + x) ^ 2 * e * Real.exp (3 * t)
      ≤ (2 * (K₁ + 2) + (6 * K₁ + K₂ + 28)) * (1 + x) ^ 3 * e *
          (Real.exp 3 * Real.exp (3 * (dExp * x) / 2000)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK) he0.le) hE
          (Real.exp_pos _).le (mul_nonneg (mul_nonneg hK (by positivity)) he0.le)
    _ = ((2 * (K₁ + 2) + (6 * K₁ + K₂ + 28)) * Real.exp 3 * (1 + x) ^ 3 *
          Real.exp (-(0.3 * x))) *
          (Real.exp (-(0.03 * x)) * Real.exp (3 * (dExp * x) / 2000)) := by
        rw [he03]; ring
    _ ≤ 1 * (Real.exp (-(0.03 * x)) * Real.exp (3 * (dExp * x) / 2000)) :=
        mul_le_mul_of_nonneg_right hpoly (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ ≤ Real.exp (-(dExp / 3000 * x)) := by
        rw [one_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ x by linarith)
        linarith

/-! ### The data at a positive root -/

/-- At a positive root the field, `β` and `K` of the data of §17.2 are positive, `𝒫` is
nonnegative, reversible for the masses and has row sums `1`. -/
private theorem cleanSplit_state {L : ℕ} [NeZero L] {E u γ Y : ℝ} (hu : 0 < u) (hγ : 0 < γ)
    (hY : 0 < Y) {p : (Site L → ℝ) × ℝ} {ν : Site L → ℂ}
    (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν) :
    0 < (clData E u γ Y p ν).m ∧ 0 < (clData E u γ Y p ν).β ∧
      (∀ a, 0 < (clData E u γ Y p ν).y a) ∧
      (∀ a b, 0 ≤ (clData E u γ Y p ν).P a b) ∧
      (∀ a b, (clData E u γ Y p ν).mass a * (clData E u γ Y p ν).P a b =
        (clData E u γ Y p ν).mass b * (clData E u γ Y p ν).P b a) ∧
      ∀ a, ∑ b, (clData E u γ Y p ν).P a b = 1 := by
  obtain ⟨hy, hmass, -, -, hP0, hrev, hrow, -⟩ := highRatioSteps_node hγ hY hr
  set d := clData E u γ Y p ν with hd
  set d' := Anderson2D.Evol.clData E γ Y p ν with hd'
  have hm : d.m = u / Y := by simp only [hd, clData]
  have hm' : d'.m = 1 / (γ * Y) := by simp only [hd', Anderson2D.Evol.clData]
  have hm0 : 0 < d.m := by rw [hm]; positivity
  have hβ : 0 < d.β := by
    have e : d.β = Y ^ 2 * remVar γ p.2 := by simp only [hd, clData]
    rw [e]
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  have hyy : ∀ a, d.y a = d'.y a := fun a => by
    simp only [hd, hd', RespData.y, clData, Anderson2D.Evol.clData]
  have hC : d.C = d'.C := by
    ext a b
    simp only [hd, hd', RespData.C, RespData.y, of_apply, clData, Anderson2D.Evol.clData]
  have hmr : ∀ a, d.mass a = d'.mass a / (γ * u) := fun a => by
    simp only [hd, hd', RespData.mass, RespData.h, RespData.y, clData, Anderson2D.Evol.clData]
    field_simp
  have hPP : ∀ a b, d.P a b = d'.P a b := fun a b => by
    have h1 : 0 < d'.mass a := hmass a
    have h2 : 0 < d'.mass b := hmass b
    simp only [RespData.P, RespData.D, hC, hm, hm', hmr]
    field_simp
  refine ⟨hm0, hβ, fun a => ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · rw [hyy]; exact hy a
  · rw [hPP]; exact hP0 a b
  · rw [hmr, hmr, hPP, hPP, div_mul_eq_mul_div, div_mul_eq_mul_div, hrev a b]
  · rw [Finset.sum_congr rfl fun b _ => hPP a b]
    exact hrow a

/-! ### The walk and the Nash iteration -/

/-- For a reversible Markov `𝒫` and `𝖯 = (I + 𝒫)/2`: `‖𝖯g‖_{L¹(c)} ≤ ‖g‖_{L¹(c)}`,
`‖𝖯g‖²_{L²(c)} ≤ ‖g‖²_{L²(c)} − ⟨g, (I − 𝖯)g⟩_c`, and `⟨g, (I − 𝖯)g⟩_c ≥ 0`. -/
private theorem cleanSplit_contr {l : ℕ} [NeZero l] (d : RespData l) (hm : ∀ x, 0 < d.mass x)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hP0 : ∀ a b, 0 ≤ d.P a b)
    (hrow : ∀ a, ∑ b, d.P a b = 1) (g : Site l → ℝ) :
    ∑ x, d.mass x * |(lazyP (of d.P) *ᵥ g) x| ≤ ∑ x, d.mass x * |g x| ∧
      ∑ x, d.mass x * (lazyP (of d.P) *ᵥ g) x ^ 2 ≤
        (∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x ∧
      0 ≤ ∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x := by
  obtain ⟨Pg, hPg⟩ : ∃ Pg : Site l → ℝ, Pg = fun x => ∑ b, d.P x b * g b := ⟨_, rfl⟩
  have hlz : ∀ x, (lazyP (of d.P) *ᵥ g) x = (g x + Pg x) / 2 := fun x => by
    have h1 : (lazyP (of d.P) *ᵥ g) x = (g x + ∑ b, d.P x b * g b) / 2 := by
      rw [lazyP, smul_mulVec, add_mulVec, one_mulVec]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec, dotProduct, of_apply]
      ring
    rw [h1, hPg]
  have hlz' : ∀ x, ((1 - lazyP (of d.P)) *ᵥ g) x = (g x - Pg x) / 2 := fun x => by
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, hlz]
    ring
  have hinv : ∀ h : Site l → ℝ, ∑ x, d.mass x * ∑ b, d.P x b * h b = ∑ b, d.mass b * h b := by
    intro h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ x, d.mass x * (d.P x b * h b) = ∑ x, d.mass b * d.P b x * h b :=
          Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, hrev x b]
      _ = d.mass b * h b := by rw [← Finset.sum_mul, ← Finset.mul_sum, hrow b, mul_one]
  have habs : ∀ x, |Pg x| ≤ ∑ b, d.P x b * |g b| := fun x => by
    rw [hPg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    rw [abs_mul, abs_of_nonneg (hP0 x b)]
  have hsq : ∀ x, Pg x ^ 2 ≤ ∑ b, d.P x b * g b ^ 2 := fun x => by
    have h0 : 0 ≤ ∑ b, d.P x b * (g b - Pg x) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hP0 x b) (sq_nonneg _)
    have e : ∑ b, d.P x b * (g b - Pg x) ^ 2 =
        (∑ b, d.P x b * g b ^ 2) - 2 * Pg x * (∑ b, d.P x b * g b) +
          Pg x ^ 2 * ∑ b, d.P x b := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    have e' : ∑ b, d.P x b * g b = Pg x := by rw [hPg]
    rw [e, e', hrow x] at h0
    linear_combination h0
  have h1 : ∑ x, d.mass x * Pg x ^ 2 ≤ ∑ x, d.mass x * g x ^ 2 := by
    rw [← hinv (fun b => g b ^ 2)]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsq x) (hm x).le
  refine ⟨?_, ?_, ?_⟩
  · have h1' : ∑ x, d.mass x * |Pg x| ≤ ∑ x, d.mass x * |g x| := by
      rw [← hinv (fun b => |g b|)]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (habs x) (hm x).le
    have h2 : ∀ x, d.mass x * |(lazyP (of d.P) *ᵥ g) x| ≤
        (d.mass x * |g x| + d.mass x * |Pg x|) / 2 := fun x => by
      rw [hlz, abs_div, abs_two, ← mul_add, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_add_le _ _) (hm x).le) (by norm_num)
    have h3 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h2 x
    rw [← Finset.sum_div, Finset.sum_add_distrib] at h3
    linarith
  · have e : (∑ x, d.mass x * g x ^ 2) - (∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x) -
        ∑ x, d.mass x * (lazyP (of d.P) *ᵥ g) x ^ 2 =
        ((∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * Pg x ^ 2) / 4 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [hlz, hlz']; ring
    linarith
  · have h2 : ∑ x, d.mass x * (g x * Pg x) ≤ ∑ x, d.mass x * g x ^ 2 := by
      have h3 : ∀ x, d.mass x * (g x * Pg x) ≤ (d.mass x * g x ^ 2 + d.mass x * Pg x ^ 2) / 2 := by
        intro x
        have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (g x) (Pg x)) (hm x).le
        nlinarith
      have h4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h3 x
      rw [← Finset.sum_div, Finset.sum_add_distrib] at h4
      linarith
    have e : ∑ x, d.mass x * g x * ((1 - lazyP (of d.P)) *ᵥ g) x =
        ((∑ x, d.mass x * g x ^ 2) - ∑ x, d.mass x * (g x * Pg x)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by rw [hlz']; ring
    rw [e]
    linarith

/-- The two phases of the scalar recursion `a_i ≤ C₁((θ² + ε) + θ⁻²(a_i − a_{i+1}))`, `0 < θ ≤ 1`:
if `a₀ ≤ Λ` and `Λ(1 − 1/(2C₁))^{j₁} ≤ 4C₁` then `a_{j₁+i} ≤ max(4C₁ε, 8C₁²/(i + 2C₁))`. -/
private theorem cleanSplit_seq (C₁ ε Λ : ℝ) (hC : 1 ≤ C₁) (hε : 0 ≤ ε) (a : ℕ → ℝ)
    (hmono : ∀ i, a (i + 1) ≤ a i)
    (hstep : ∀ i (θ : ℝ), 0 < θ → θ ≤ 1 →
      a i ≤ C₁ * ((θ ^ 2 + ε) + θ⁻¹ ^ 2 * (a i - a (i + 1))))
    (hstart : a 0 ≤ Λ) (j₁ : ℕ) (hj₁ : Λ * (1 - 1 / (2 * C₁)) ^ j₁ ≤ 4 * C₁) (i : ℕ) :
    a (j₁ + i) ≤ max (4 * C₁ * ε) (8 * C₁ ^ 2 / (i + 2 * C₁)) := by
  have hC0 : 0 < C₁ := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 - 1 / (2 * C₁) := ⟨_, rfl⟩
  rw [← hρ] at hj₁
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by linarith)]; linarith
  -- the geometric phase
  have big : ∀ i, 4 * C₁ ≤ a i → 4 * C₁ * ε < a i → a (i + 1) ≤ ρ * a i := by
    intro i h1 h2
    have h := hstep i 1 one_pos le_rfl
    simp only [one_pow, inv_one, one_mul] at h
    have h3 : a i / (2 * C₁) ≤ a i - a (i + 1) := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e : ρ * a i = a i - a i / (2 * C₁) := by rw [hρ]; ring
    linarith
  have ph1 : ∀ i, a i ≤ max (max (4 * C₁ * ε) (4 * C₁)) (Λ * ρ ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero, mul_one]; exact le_max_of_le_right hstart
    | succ n ih =>
      by_cases hT : a n ≤ max (4 * C₁ * ε) (4 * C₁)
      · exact (hmono n).trans (hT.trans (le_max_left _ _))
      · push Not at hT
        have h1 : 4 * C₁ ≤ a n := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hT)
        have h2 : 4 * C₁ * ε < a n := lt_of_le_of_lt (le_max_left _ _) hT
        have h3 : a n ≤ Λ * ρ ^ n := by
          rcases le_max_iff.mp ih with h | h
          · linarith
          · exact h
        refine le_max_of_le_right ?_
        calc a (n + 1) ≤ ρ * a n := big n h1 h2
          _ ≤ ρ * (Λ * ρ ^ n) := mul_le_mul_of_nonneg_left h3 hρ0
          _ = Λ * ρ ^ (n + 1) := by ring
  have hj : a j₁ ≤ max (4 * C₁ * ε) (4 * C₁) := by
    rcases le_max_iff.mp (ph1 j₁) with h | h
    · exact h
    · exact (h.trans hj₁).trans (le_max_right _ _)
  -- the algebraic phase
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 * C₁ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have alg : ∀ i : ℕ, 4 * C₁ * ε < a (j₁ + i) → a (j₁ + i) ≤ K / (i + 2 * C₁) := by
    intro i
    induction i with
    | zero =>
      intro h
      have e : K / (((0 : ℕ) : ℝ) + 2 * C₁) = 4 * C₁ := by
        rw [hK, Nat.cast_zero, zero_add]; field_simp; ring
      rw [Nat.add_zero] at h ⊢
      rcases le_max_iff.mp hj with h' | h'
      · linarith
      · rw [e]; exact h'
    | succ n ih =>
      intro h
      rw [show j₁ + (n + 1) = (j₁ + n) + 1 by omega] at h ⊢
      have hx : 4 * C₁ * ε < a (j₁ + n) := lt_of_lt_of_le h (hmono _)
      have hxb := ih hx
      obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = a (j₁ + n) := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (n : ℝ) + 2 * C₁ := ⟨_, rfl⟩
      rw [← hp, ← hxdef] at hxb
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hp2 : 2 ≤ p := by linarith
      have hp0 : 0 < p := by linarith
      have hxpos : 0 < x := by
        rw [hxdef]; exact lt_of_le_of_lt (by positivity) hx
      have hx4 : x ≤ 4 * C₁ := by
        refine hxb.trans ?_
        rw [div_le_iff₀ hp0, hK]
        have := mul_le_mul_of_nonneg_left (show 2 * C₁ ≤ p by linarith)
          (show 0 ≤ 4 * C₁ by linarith)
        linear_combination this
      -- one step with `θ² = x/(4C₁)`
      have hsmall : a (j₁ + n + 1) ≤ x - x ^ 2 / K := by
        obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (x / (4 * C₁)) := ⟨_, rfl⟩
        have hθ2 : θ ^ 2 = x / (4 * C₁) := by rw [hθ]; exact Real.sq_sqrt (by positivity)
        have hθ0 : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.mpr (by positivity)
        have hθ1 : θ ≤ 1 := by
          rw [hθ, Real.sqrt_le_one, div_le_one (by positivity)]; exact hx4
        have h1 := hstep (j₁ + n) θ hθ0 hθ1
        rw [inv_pow, hθ2, ← hxdef] at h1
        have e : C₁ * ((x / (4 * C₁) + ε) + (x / (4 * C₁))⁻¹ * (x - a (j₁ + n + 1))) =
            x / 4 + C₁ * ε + 4 * C₁ ^ 2 * (x - a (j₁ + n + 1)) / x := by
          field_simp
        rw [e] at h1
        have h2 : C₁ * ε ≤ x / 4 := by rw [hxdef]; linarith
        have h3 : x / 2 ≤ 4 * C₁ ^ 2 * (x - a (j₁ + n + 1)) / x := by linarith
        rw [le_div_iff₀ hxpos] at h3
        have h4 : x ^ 2 / K ≤ x - a (j₁ + n + 1) := by
          rw [div_le_iff₀ hK0, hK]; linear_combination 2 * h3
        linarith
      have hb : K / p ≤ K / 2 := div_le_div_of_nonneg_left hK0.le (by norm_num) hp2
      have hg : x - x ^ 2 / K ≤ K / p - (K / p) ^ 2 / K := by
        have e : K / p - (K / p) ^ 2 / K - (x - x ^ 2 / K) =
            (K / p - x) * (1 - (K / p + x) / K) := by
          field_simp; ring
        have h1 : 0 ≤ K / p - x := by linarith
        have h2 : 0 ≤ 1 - (K / p + x) / K := by
          rw [sub_nonneg, div_le_one hK0]
          linarith
        have := mul_nonneg h1 h2
        linarith
      have hgb : K / p - (K / p) ^ 2 / K ≤ K / (p + 1) := by
        have e : K / p - (K / p) ^ 2 / K = K * (p - 1) / p ^ 2 := by
          field_simp
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        linear_combination hK0.le
      have hcast : (((n + 1 : ℕ) : ℝ) + 2 * C₁) = p + 1 := by rw [hp]; push_cast; ring
      rw [hcast]
      exact (hsmall.trans hg).trans hgb
  by_cases h : a (j₁ + i) ≤ 4 * C₁ * ε
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (hK ▸ alg i (not_le.1 h))

/-- From the Nash inequality `‖g‖²_{L²(c)} ≤ C₁((θ² + e²)‖g‖²_{L¹(c)} + θ⁻²⟨g, (I − 𝖯)g⟩_c)` and
masses at least `c/2`: `‖𝖯^j f‖_{L²(c)} ≤ (C j^{−1/2} + C²e)‖f‖_{L¹(c)}`, `C = 4C₁`, once `j ≥ 2j₁`
with `(2/c)(1 − 1/(2C₁))^{j₁} ≤ 4C₁`. -/
private theorem cleanSplit_iter {l : ℕ} [NeZero l] (d : RespData l) (c C₁ e : ℝ) (hc : 0 < c)
    (hC : 1 ≤ C₁) (he : 0 ≤ e) (hmass : ∀ x, c / 2 ≤ d.mass x)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) (hP0 : ∀ a b, 0 ≤ d.P a b)
    (hrow : ∀ a, ∑ b, d.P a b = 1)
    (hNash : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ f : Site l → ℝ, ∑ x, d.mass x * f x ^ 2 ≤
      C₁ * ((θ ^ 2 + e ^ 2) * (∑ x, d.mass x * |f x|) ^ 2 +
        θ⁻¹ ^ 2 * ∑ x, d.mass x * f x * ((1 - lazyP (of d.P)) *ᵥ f) x))
    (j₁ : ℕ) (hj₁ : 2 / c * (1 - 1 / (2 * C₁)) ^ j₁ ≤ 4 * C₁)
    (j : ℕ) (hj : 2 * j₁ ≤ j) (hj1 : 1 ≤ j) (f : Site l → ℝ) :
    ∑ x, d.mass x * ((lazyP (of d.P) ^ j) *ᵥ f) x ^ 2 ≤
      (4 * C₁ * (j : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * C₁ * (4 * C₁ * e)) ^ 2 *
        (∑ x, d.mass x * |f x|) ^ 2 := by
  have hm : ∀ x, 0 < d.mass x := fun x => lt_of_lt_of_le (by positivity) (hmass x)
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℕ → Site l → ℝ, g 0 = f ∧
      ∀ i, g (i + 1) = lazyP (of d.P) *ᵥ g i := by
    refine ⟨fun i => (lazyP (of d.P) ^ i) *ᵥ f, ?_, fun i => ?_⟩
    · simp only [pow_zero, one_mulVec]
    · simp only [pow_succ', ← mulVec_mulVec]
  have hgj : (lazyP (of d.P) ^ j) *ᵥ f = g j := by
    have : ∀ i, (lazyP (of d.P) ^ i) *ᵥ f = g i := by
      intro i
      induction i with
      | zero => rw [hg0, pow_zero, one_mulVec]
      | succ n ih => rw [hg, pow_succ', ← mulVec_mulVec, ih]
    exact this j
  rw [hgj]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x, d.mass x * |f x| := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun i => ∑ x, d.mass x * g i x ^ 2 := ⟨_, rfl⟩
  have hAj : ∑ x, d.mass x * g j x ^ 2 = A j := by rw [hA]
  rw [hAj]
  have hN0 : 0 ≤ N := by
    rw [hN]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
  rcases hN0.lt_or_eq with hNpos | hNz
  swap
  · have hf : f = 0 := by
      funext x
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hm x).le
        (abs_nonneg (f x)))).mp (hN.symm.trans hNz.symm) x (Finset.mem_univ x)
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hm x).ne'
      · exact abs_eq_zero.mp h
    have hgj0 : g j = 0 := by rw [← hgj, hf, mulVec_zero]
    have hA0 : A j = 0 := by rw [hA]; simp [hgj0]
    rw [hA0]
    positivity
  have hcontr := fun i => cleanSplit_contr d hm hrev hP0 hrow (g i)
  have hNi : ∀ i, ∑ x, d.mass x * |g i x| ≤ N := by
    intro i
    induction i with
    | zero => rw [hg0, hN]
    | succ n ih => rw [hg]; exact (hcontr n).1.trans ih
  have hAi : ∀ i, A (i + 1) ≤
      A i - ∑ x, d.mass x * g i x * ((1 - lazyP (of d.P)) *ᵥ g i) x := by
    intro i
    rw [hA]
    simp only [hg]
    exact (hcontr i).2.1
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = e ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun i => A i / N ^ 2 := ⟨_, rfl⟩
  have hN2 : 0 < N ^ 2 := by positivity
  have hmono : ∀ i, a (i + 1) ≤ a i := fun i => by
    rw [ha]
    exact div_le_div_of_nonneg_right (by linarith [hAi i, (hcontr i).2.2]) hN2.le
  have hstep : ∀ i (θ : ℝ), 0 < θ → θ ≤ 1 →
      a i ≤ C₁ * ((θ ^ 2 + ε) + θ⁻¹ ^ 2 * (a i - a (i + 1))) := by
    intro i θ hθ0 hθ1
    have h1 := hNash θ hθ0 hθ1 (g i)
    have hNg0 : 0 ≤ ∑ x, d.mass x * |g i x| :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hm x).le (abs_nonneg _)
    have h2 : (∑ x, d.mass x * |g i x|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hNg0 (hNi i) 2
    have h3 : ∑ x, d.mass x * g i x * ((1 - lazyP (of d.P)) *ᵥ g i) x ≤ A i - A (i + 1) := by
      linarith [hAi i]
    have key : A i ≤ C₁ * ((θ ^ 2 + ε) * N ^ 2 + θ⁻¹ ^ 2 * (A i - A (i + 1))) := by
      have hAg : A i = ∑ x, d.mass x * g i x ^ 2 := by rw [hA]
      rw [hε]
      refine hAg.le.trans (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (by linarith)
    have e1 : C₁ * ((θ ^ 2 + ε) + θ⁻¹ ^ 2 * (a i - a (i + 1))) =
        C₁ * ((θ ^ 2 + ε) * N ^ 2 + θ⁻¹ ^ 2 * (A i - A (i + 1))) / N ^ 2 := by
      rw [ha]; field_simp
    have hai : a i = A i / N ^ 2 := by rw [ha]
    rw [e1, hai]
    exact div_le_div_of_nonneg_right key hN2.le
  have hstart : a 0 ≤ 2 / c := by
    have hpt : ∀ x, |f x| ≤ 2 / c * N := by
      intro x
      have h1 : d.mass x * |f x| ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun y => d.mass y * |f y|)
          (fun y _ => mul_nonneg (hm y).le (abs_nonneg _)) (Finset.mem_univ x)
      have h2 : c / 2 * |f x| ≤ N :=
        (mul_le_mul_of_nonneg_right (hmass x) (abs_nonneg _)).trans h1
      have e1 : |f x| = 2 / c * (c / 2 * |f x|) := by field_simp
      calc |f x| = 2 / c * (c / 2 * |f x|) := e1
        _ ≤ 2 / c * N := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hA0 : A 0 ≤ 2 / c * N ^ 2 := by
      have e0 : A 0 = ∑ x, d.mass x * |f x| * |f x| := by
        rw [hA]
        simp only [hg0]
        exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, ← sq, sq_abs]
      have e1 : ∑ x, d.mass x * |f x| * (2 / c * N) = 2 / c * N ^ 2 := by
        rw [← Finset.sum_mul, ← hN]; ring
      rw [e0, ← e1]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x)
        (mul_nonneg (hm x).le (abs_nonneg _))
    rw [ha]
    exact (div_le_iff₀ hN2).2 hA0
  have hseq := cleanSplit_seq C₁ ε (2 / c) hC (hε ▸ sq_nonneg _) a hmono hstep hstart j₁ hj₁
    (j - j₁)
  rw [show j₁ + (j - j₁) = j by omega] at hseq
  -- the final bound
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (j : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← ht]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.rpow_nonneg hj0.le _
  have ht2 : t ^ 2 = (j : ℝ)⁻¹ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    norm_num [Real.rpow_neg_one]
  have hmax : max (4 * C₁ * ε) (8 * C₁ ^ 2 / (((j - j₁ : ℕ) : ℝ) + 2 * C₁)) ≤
      (4 * C₁ * t + 4 * C₁ * (4 * C₁ * e)) ^ 2 := by
    have h4 : 4 ≤ 4 * C₁ := by linarith
    have hCe : 0 ≤ 4 * C₁ * (4 * C₁ * e) := by positivity
    have hCt : 0 ≤ 4 * C₁ * t := by positivity
    refine max_le ?_ ?_
    · have h5 : 4 * C₁ * ε ≤ (4 * C₁ * (4 * C₁ * e)) ^ 2 := by
        have h6 : 4 * C₁ ≤ (4 * C₁) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        have e2 : (4 * C₁ * (4 * C₁ * e)) ^ 2 = (4 * C₁) ^ 4 * e ^ 2 := by ring
        rw [e2, hε]
        exact mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      refine h5.trans (pow_le_pow_left₀ hCe ?_ 2)
      linarith
    · have hjj : ((j - j₁ : ℕ) : ℝ) = (j : ℝ) - j₁ := by
        rw [Nat.cast_sub (by omega)]
      have hj2 : (2 : ℝ) * j₁ ≤ j := by exact_mod_cast hj
      have hden : (j : ℝ) / 2 ≤ ((j - j₁ : ℕ) : ℝ) + 2 * C₁ := by rw [hjj]; linarith
      have h5 : 8 * C₁ ^ 2 / (((j - j₁ : ℕ) : ℝ) + 2 * C₁) ≤ (4 * C₁ * t) ^ 2 := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
          (le_of_eq ?_)
        rw [mul_pow, ht2]; field_simp; ring
      refine h5.trans (pow_le_pow_left₀ hCt ?_ 2)
      linarith
  have haj : a j * N ^ 2 = A j := by rw [ha]; field_simp
  rw [← haj]
  exact mul_le_mul_of_nonneg_right (hseq.trans hmax) hN2.le

/-! ### The norms of `Q` and `𝒫^♮` at a good node -/

open scoped Matrix.Norms.L2Operator in
/-- At a node satisfying the conditions of §17.3 at a time `s` with `e^{−s} ≤ 3 min(1, c)/8`,
`‖Q‖ ≤ 1/2`. -/
private theorem cleanSplit_Qnorm {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {p : (Site L → ℝ) × ℝ} {ν : Site L → ℂ}
    (hs : 0 ≤ p.2) (hmr : comparisonNode_margin E u γ c m p ν)
    (he : Real.exp (-p.2) ≤ 3 / 8 * min 1 c) :
    ‖analyticQ (clData E u γ m.im p ν).G (clData E u γ m.im p ν).β‖ ≤ 1 / 2 := by
  have hcc : 0 < min 1 c := lt_min one_pos hc
  have hcc8 : 0 ≤ min 1 c / 8 := by positivity
  have h4 := (lateSmoothSteps_opNormLe_iff hcc8).1 hmr.2.2.1
  have h5 := (lateSmoothSteps_opNormLe_iff (div_nonneg (Real.exp_pos _).le hcc.le)).1
    (edgeRefQ_le hc h p.2 hs)
  have h6 : Real.exp (-p.2) / min 1 c ≤ 3 / 8 := by
    rw [div_le_iff₀ hcc]; exact he
  have h7 : min 1 c ≤ 1 := min_le_left _ _
  refine (norm_le_norm_add_norm_sub' _ (refQ (analyticQ (clData (l := L) E u γ m.im (0, 0)
    (fun _ => m)).G (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).β) p.2)).trans ?_
  exact (add_le_add (h5.trans h6) h4).trans (by linarith)

open scoped Matrix.Norms.L2Operator in
/-- At such a node `‖X‖ ≤ 1` for `X = Q` and `X = 𝒫^♮`. -/
private theorem cleanSplit_Xnorm {c C Ab B₀ u γ 𝔟 : ℝ} {L : ℕ} [NeZero L] {E : ℝ} {m : ℂ}
    (hc : 0 < c) (hu : 0 < u) (h : EdgeClean Ab B₀ c C u γ 𝔟 L E m) {p : (Site L → ℝ) × ℝ}
    {ν : Site L → ℂ} (hs : 0 ≤ p.2) (hmr : comparisonNode_margin E u γ c m p ν)
    (he : Real.exp (-p.2) ≤ 3 / 8 * min 1 c) (X : RespData L → Matrix (Site L) (Site L) ℂ)
    (hX : (X = fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) :
    ‖X (clData E u γ m.im p ν)‖ ≤ 1 := by
  rcases hX with rfl | rfl
  · exact (cleanSplit_Qnorm hc h hs hmr he).trans (by norm_num)
  · have hγ : 0 < γ := h.base.1
    have hfree : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
    have h5 := cleanSplit_state (u := u) (p := p) hu hγ (edgeDefs_root_im hγ hfree) hmr.1
    exact lateSmoothSteps_pnat_le (clData E u γ m.im p ν) h5.1 h5.2.1 h5.2.2.1
      h5.2.2.2.2.1 h5.2.2.2.2.2

/-! ### The split at a node -/

open scoped Matrix.Norms.L2Operator in
/-- The split (17.8) [eq:W8] for two states `d` and `d_r`: the powers `j > 2j₁` of the walk of
`d_r` by the Nash iteration, the others by their weights `e^{−t}`, the flow errors of `Q` and `𝒫^♮`
at most `δ`. -/
private theorem cleanSplit_core {L : ℕ} [NeZero L] (d dr : RespData L)
    {t c₀ C₁ e δ tgt : ℝ} (j₁ : ℕ) (ht : 0 ≤ t) (hc₀ : 0 < c₀) (hC₁ : 1 ≤ C₁) (he : 0 ≤ e)
    (hL0 : 4 * C₁ * e ≤ Real.sqrt (Real.exp (-t)))
    (hd : 0 < d.m ∧ 0 < d.β ∧ (∀ a, 0 < d.y a) ∧
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a))
    (hr : 0 < dr.m ∧ 0 < dr.β ∧ (∀ a, 0 < dr.y a) ∧ (∀ a b, 0 ≤ dr.P a b) ∧
      (∀ a b, dr.mass a * dr.P a b = dr.mass b * dr.P b a) ∧ (∀ a, ∑ b, dr.P a b = 1))
    (hmass : ∀ x, c₀ / 2 ≤ dr.mass x) (hθ : ∀ a, dr.mass a ≤ 4 * Real.exp t * d.mass a)
    (hNash : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ f : Site L → ℝ, ∑ x, dr.mass x * f x ^ 2 ≤
      C₁ * ((θ ^ 2 + e ^ 2) * (∑ x, dr.mass x * |f x|) ^ 2 +
        θ⁻¹ ^ 2 * ∑ x, dr.mass x * f x * ((1 - lazyP (of dr.P)) *ᵥ f) x))
    (hj₁ : 2 / c₀ * (1 - 1 / (2 * C₁)) ^ j₁ ≤ 4 * C₁)
    (hQr : ‖analyticQ dr.G dr.β‖ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hflow : OpNormLe (pNat d - refQ (pNat dr) t) δ)
    (hQ : opNorm (analyticQ d.G d.β) ≤ δ) (hexp : Real.exp (-t) ≤ δ)
    (hfin : 4 * δ + Real.exp (-t) * (4 + 2 * ((2 * j₁ : ℕ) : ℝ)) ≤ tgt) :
    SmoothSplit d (16 * (4 * C₁)) tgt := by
  obtain ⟨hdm, hdβ, hdy, hdrev⟩ := hd
  obtain ⟨hrm, hrβ, hry, hrP, hrrev, hrrow⟩ := hr
  have hpnat : ‖pNat dr‖ ≤ 1 := lateSmoothSteps_pnat_le dr hrm hrβ hry hrrev hrrow
  have hQk : ‖analyticQ d.G d.β‖ ≤ δ := by rwa [lateSmoothSteps_opNorm_eq] at hQ
  have href : ‖refQ (analyticQ dr.G dr.β) t‖ ≤ δ := (cleanSplit_refQ_half hQr ht).trans hexp
  have hPk : ‖pNat d - refQ (pNat dr) t‖ ≤ 2 * δ :=
    ((lateSmoothSteps_opNormLe_iff hδ).1 hflow).trans (by linarith)
  have hQQ : ‖analyticQ d.G d.β - refQ (analyticQ dr.G dr.β) t‖ ≤ 2 * δ :=
    (norm_sub_le _ _).trans (by linarith)
  obtain ⟨T, R, err, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    lateSmoothSteps_split d dr (t := t) (η := 2 * δ) (C := 4 * C₁) (L0 := 4 * C₁ * e) (2 * j₁)
      ht (by positivity) (by positivity) hL0 hdm hdβ hdy hdrev hrm hrβ hry hrrev hpnat hQr hθ
      (fun j hj f => cleanSplit_iter dr c₀ C₁ e hc₀ hC₁ he hmass hrrev hrP hrrow hNash j₁ hj₁ j
        (by omega) (by omega) f)
      hPk hQQ
  exact ⟨T, R, err, h1, h2, h3, h4, h5, h6, h7, h8.trans (le_trans (by linarith) hfin)⟩

set_option maxHeartbeats 1000000 in
-- The proof chains the Nash inequality and both nodes; it exceeds the default limit.
/-- The split (17.8) [eq:W8] at a node `k` with `s_k ≥ s₀/2`: if the flow comparison holds from a
node `r` with `s₀/2000 ≤ s_k − s_r ≤ s₀/2000 + 1` and both nodes satisfy the node conditions, then
`𝒫 = 𝒯 + ℰ` with `‖𝒯‖_{L²(c)→∞} ≤ C_t` and `‖ℰ‖ + ‖Q‖ ≤ 𝔟^{−dExp/4000}`. -/
theorem edgeSplit_node (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∃ Ct : ℝ, 0 < Ct ∧
    ∀ Ab B₀ aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 19 ≤ aρ →
    ∃ u₁ : ℝ, ∀ u γ 𝔟 : ℝ, u₁ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    let s₀ := dExp * Real.log 𝔟
    ∀ (ω : GridSpace (Site L) n Ωs) (r k : ℕ), r ≤ k → k ≤ n → s₀ / 2 ≤ gridTime g k →
    s₀ / 2000 ≤ gridTime g k - gridTime g r → gridTime g k - gridTime g r ≤ s₀ / 2000 + 1 →
    EdgeNode E u γ 𝔟 c ρ m g ω r → EdgeNode E u γ 𝔟 c ρ m g ω k →
    OpNormLe (pNat (edgeDk E u γ ρ m g ω k) -
      refQ (pNat (edgeDk E u γ ρ m g ω r)) (gridTime g k - gridTime g r)) (𝔟 ^ (-(dExp / 3000))) →
    opNorm (analyticQ (edgeDk E u γ ρ m g ω k).G (edgeDk E u γ ρ m g ω k).β) ≤
      𝔟 ^ (-(dExp / 3000)) →
      SmoothSplit (edgeDk E u γ ρ m g ω k) Ct (𝔟 ^ (-(dExp / 4000))) := by
  obtain ⟨Ch, uN, hCh, hnash⟩ := edgeHeat_nash c C hc hC
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = max Ch 1 := ⟨_, rfl⟩
  have hC₁ : 1 ≤ C₁ := by rw [hC₁def]; exact le_max_right _ _
  have hChC : Ch ≤ C₁ := by rw [hC₁def]; exact le_max_left _ _
  refine ⟨16 * (4 * C₁), by positivity, ?_⟩
  intro Ab B₀ aρ hAb hB₀ haρ
  have hcc : 0 < min 1 c := lt_min one_pos hc
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hd1 : dExp ≤ 1 := by unfold dExp; norm_num
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = B₀ - 29 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; linarith
  obtain ⟨uS, hscale⟩ := edgeHeat_scale c C Ab B₀ hc hC
  obtain ⟨uL, hlarge⟩ := edgeStep_large C Ab (max (4 * C₁) (Real.exp 2)) hC hAb
    (lt_max_of_lt_right (Real.exp_pos 2))
  obtain ⟨x₁, -, h1⟩ := cleanSplit_poly (c := 3 * dExp / 8) (by positivity) (8 / (3 * min 1 c))
  obtain ⟨x₂, -, h2⟩ := cleanSplit_poly (c := dExp / 12000) (by positivity) 8
  obtain ⟨x₃, -, h3⟩ := cleanSplit_poly (c := dExp / 4000) (by positivity)
    (2 * (8 + 16 * A * C₁ * Ab))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = max (max x₁ x₂) (max x₃ (max (9 / dExp) 1)) := ⟨_, rfl⟩
  refine ⟨max (Real.exp (Ab * x₀)) (max uN (max uS (max uL 1))), fun u γ 𝔟 hu L _ E m h n Ωs _ g
    hg => ?_⟩
  intro ρ s₀ ω r k hrk hkn hsk ht1 ht2 hr hk hflow hQ
  simp only [max_le_iff] at hu
  obtain ⟨huE, huN, huS, huL, hu1⟩ := hu
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have h𝔟0 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟u : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hub : u ≤ 𝔟 ^ Ab := h.base.2.2.2.2.1
  have hlB : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
  have hfree : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hY : 0 < m.im := edgeDefs_root_im hγ hfree
  obtain ⟨hK, -, -, -, hslog, -⟩ := hlarge u 𝔟 huL h𝔟0 h𝔟u hub
  have hK1 : 4 * C₁ ≤ u := (le_max_left _ _).trans hK
  have hK2 : Real.exp 2 ≤ u := (le_max_right _ _).trans hK
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Real.log u := ⟨_, rfl⟩
  have hΛ2 : 2 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le hu0]; exact hK2
  have hexpΛ : Real.exp Λ = u := by rw [hΛ, Real.exp_log hu0]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log 𝔟 := ⟨_, rfl⟩
  have hΛx : Λ ≤ Ab * x := by
    have := Real.log_le_log hu0 hub
    rwa [Real.log_rpow h𝔟0, ← hx, ← hΛ] at this
  have hxx : x₀ ≤ x := by
    have h4 : Ab * x₀ ≤ Λ := by
      rw [hΛ, Real.le_log_iff_exp_le hu0]; exact huE
    exact le_of_mul_le_mul_left (h4.trans hΛx) (by linarith)
  rw [hx₀] at hxx
  simp only [max_le_iff] at hxx
  obtain ⟨⟨hxx1, hxx2⟩, hxx3, hxx9, hx1⟩ := hxx
  have hs₀x : s₀ = dExp * x := by rw [hx]
  have hs₀9 : 9 ≤ s₀ := by
    rw [div_le_iff₀ hdp] at hxx9
    linarith [mul_comm x dExp]
  have hs₀Λ : s₀ ≤ Λ := hΛ ▸ hslog
  have h𝔟e : ∀ y : ℝ, 𝔟 ^ (-y) = Real.exp (-(y * x)) := fun y => by
    rw [Real.rpow_def_of_pos h𝔟0, ← hx]; ring_nf
  have hgrid := lateSteps_grid g
  have hsmono : Monotone (gridTime g) := hgrid.2.2.2.2.2.1
  have hs0 : ∀ j, 0 ≤ gridTime g j := fun j => (hgrid.2.2.2.2.2.2 j).1
  have hsT : ∀ j, gridTime g j ≤ s₀ := fun j => (hgrid.2.2.2.2.2.2 j).2.trans hg.le
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = gridTime g k - gridTime g r := ⟨_, rfl⟩
  rw [← ht] at ht1 ht2 hflow
  have ht0 : 0 ≤ t := by rw [ht]; linarith [hsmono hrk]
  have hsr : 3 * s₀ / 8 ≤ gridTime g r := by linarith
  -- the two states
  have hmr : comparisonNode_margin E u γ c m (gridX g γ r ω, gridTime g r)
      ((rootPath E γ ρ m g ω r).getD 0) := hr.1.2
  have hmk : comparisonNode_margin E u γ c m (gridX g γ k ω, gridTime g k)
      ((rootPath E γ ρ m g ω k).getD 0) := hk.1.2
  have hstr := cleanSplit_state (u := u) (p := (gridX g γ r ω, gridTime g r)) hu0 hγ hY hmr.1
  have hstk := cleanSplit_state (u := u) (p := (gridX g γ k ω, gridTime g k)) hu0 hγ hY hmk.1
  obtain ⟨-, hmassB⟩ := edgeRef_scale hc hu0 h
  have hmbr := hmassB _ _ hmr
  have hmbk := hmassB _ _ hmk
  have hsym : 0 < symScale u γ m := div_pos (mul_pos (pow_pos hY 3) hγ) hu0
  -- the reference norm of `Q` at node `r`
  have hQr : ∀ y : ℝ, 3 * s₀ / 8 ≤ y → Real.exp (-y) ≤ 3 / 8 * min 1 c := by
    intro y hy
    have h4 := h1 x hxx1
    have h5 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
    have h6 : Real.exp (-y) ≤ Real.exp (-(3 * dExp / 8 * x)) := Real.exp_le_exp.2 (by
      rw [hs₀x] at hy; linarith)
    have h7 : 8 / (3 * min 1 c) * Real.exp (-(3 * dExp / 8 * x)) ≤ 1 := by
      refine le_trans ?_ h4
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact le_mul_of_one_le_right (by positivity) h5
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h7
    linarith
  -- the Nash inequality at node `r`
  have hsrΛ : gridTime g r ≤ Real.log u := by
    rw [← hΛ]; exact (hsT r).trans hs₀Λ
  have hℓ := hscale u γ 𝔟 huS L E m h (gridTime g r) (hs0 r) hsrΛ
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = (symScale u γ m * Real.exp (-gridTime g r)) ^ (-(1 / 2 : ℝ)) :=
    ⟨_, rfl⟩
  rw [← hℓdef] at hℓ
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = symScale u γ m * Real.exp (-gridTime g r) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀def]; exact mul_pos hsym (Real.exp_pos _)
  have hℓ0 : 0 ≤ ℓ := by rw [hℓdef, ← hc₀def]; exact Real.rpow_nonneg hc₀.le _
  have hℓ2 : ℓ ^ 2 = c₀⁻¹ := by
    rw [hℓdef, ← hc₀def, ← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]
    norm_num [Real.rpow_neg_one]
  have hl0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hu30 : u ^ (-30 : ℝ) ≤ u⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = ℓ / L := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [hedef]; positivity
  have he30 : e ≤ u ^ (-30 : ℝ) := by
    rw [hedef, div_le_iff₀ hl0]; linarith [mul_comm (L : ℝ) (u ^ (-30 : ℝ))]
  have hℓL : ℓ ≤ L := by
    have h4 : u ^ (-30 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
    exact hℓ.trans (mul_le_of_le_one_right hl0.le h4)
  have hLap : LoewnerLe ((1 / 2 : ℝ) • refL (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).Lap
      ((clData (l := L) E u γ m.im (0, 0) (fun _ => m)).β /
        (clData (l := L) E u γ m.im (0, 0) (fun _ => m)).m) (gridTime g r))
      (clData E u γ m.im (gridX g γ r ω, gridTime g r) ((rootPath E γ ρ m g ω r).getD 0)).Lap := by
    intro f
    have h4 := hmr.2.2.2.1 f
    have h5 := hmr.2.2.2.2 f
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h4 h5 ⊢
    linarith
  have hsc := (edgeRef_scale hc hu0 h).1
  have hnashr : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ f : Site L → ℝ,
      ∑ x, (edgeDk E u γ ρ m g ω r).mass x * f x ^ 2 ≤
        C₁ * ((θ ^ 2 + e ^ 2) * (∑ x, (edgeDk E u γ ρ m g ω r).mass x * |f x|) ^ 2 +
          θ⁻¹ ^ 2 * ∑ x, (edgeDk E u γ ρ m g ω r).mass x * f x *
            ((1 - lazyP (of (edgeDk E u γ ρ m g ω r).P)) *ᵥ f) x) := by
    intro θ hθ0 hθ1 f
    have h4 := hnash Ab B₀ u γ 𝔟 huN L E m h (gridTime g r) (edgeDk E u γ ρ m g ω r)
    dsimp only at h4
    rw [hsc] at h4
    have hLap' := hLap
    rw [hsc] at hLap'
    have h5 := h4 hmbr hstr.2.2.2.2.1 hstr.2.2.2.1 hstr.2.2.2.2.2 hLap' (hs0 r)
      (by rw [← hℓdef]; exact hℓL) θ hθ0 hθ1 f
    rw [← hℓdef, ← hedef] at h5
    have hD := (cleanSplit_contr (edgeDk E u γ ρ m g ω r)
      (fun a => lt_of_lt_of_le (div_pos (mul_pos hsym (Real.exp_pos _)) two_pos) (hmbr a).1)
      hstr.2.2.2.2.1 hstr.2.2.2.1 hstr.2.2.2.2.2 f).2.2
    refine h5.trans (mul_le_mul_of_nonneg_right hChC ?_)
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hD)
  -- the number of steps of the first phase
  obtain ⟨j₁, hj₁def⟩ : ∃ j₁ : ℕ, j₁ = ⌈4 * A * C₁ * Λ⌉₊ := ⟨_, rfl⟩
  have hAC : 0 ≤ 4 * A * C₁ * Λ := by
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hj₁le : (j₁ : ℝ) ≤ 4 * A * C₁ * Λ + 1 := by
    rw [hj₁def]; exact (Nat.ceil_lt_add_one hAC).le
  have hj₁ge : 4 * A * C₁ * Λ ≤ j₁ := by rw [hj₁def]; exact Nat.le_ceil _
  have hpow : 2 / c₀ * (1 - 1 / (2 * C₁)) ^ j₁ ≤ 4 * C₁ := by
    have hq0 : 0 ≤ 1 - 1 / (2 * C₁) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hq : (1 - 1 / (2 * C₁)) ^ j₁ ≤ Real.exp (-(2 * A * Λ)) := by
      refine (pow_le_pow_left₀ hq0 (Real.one_sub_le_exp_neg _) j₁).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have h4 : 2 * A * Λ ≤ (j₁ : ℝ) * (1 / (2 * C₁)) := by
        rw [mul_one_div, le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hℓu : ℓ ≤ u ^ A := by
      have h4 : ℓ ≤ u ^ (B₀ + 1) * u ^ (-30 : ℝ) :=
        hℓ.trans (mul_le_mul_of_nonneg_right hlB (Real.rpow_nonneg hu0.le _))
      rwa [← Real.rpow_add hu0, show B₀ + 1 + -30 = A by rw [hAdef]; ring] at h4
    have hℓ2u : c₀⁻¹ ≤ Real.exp (2 * A * Λ) := by
      have h4 := pow_le_pow_left₀ hℓ0 hℓu 2
      rw [hℓ2] at h4
      refine h4.trans (le_of_eq ?_)
      rw [← hexpΛ, ← Real.exp_mul, ← Real.exp_natCast_mul]
      ring_nf
    have h4 := mul_le_mul hℓ2u hq (pow_nonneg hq0 _) (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
    rw [div_eq_mul_inv, mul_assoc]
    linarith
  -- the size of the walk error
  have htΛ : t ≤ Λ := by linarith
  have hL0 : 4 * C₁ * e ≤ Real.sqrt (Real.exp (-t)) := by
    have h4 : Real.exp (-Λ) ≤ Real.sqrt (Real.exp (-t)) := by
      rw [Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    refine le_trans ?_ h4
    rw [Real.exp_neg, hexpΛ]
    have h5 : e ≤ u⁻¹ * u⁻¹ := by
      refine he30.trans ?_
      have h6 : u ^ (-30 : ℝ) ≤ u ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      refine h6.trans (le_of_eq ?_)
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hu0, Real.rpow_neg_one]
    calc 4 * C₁ * e ≤ u * (u⁻¹ * u⁻¹) := mul_le_mul hK1 h5 he0 hu0.le
      _ = u⁻¹ := by field_simp
  -- the flow errors and the final count
  have hexpt : Real.exp (-t) ≤ Real.exp (-(dExp / 2000 * x)) :=
    Real.exp_le_exp.2 (by rw [hs₀x] at ht1; linarith)
  have hexpδ : Real.exp (-t) ≤ 𝔟 ^ (-(dExp / 3000)) := by
    rw [h𝔟e]
    refine hexpt.trans (Real.exp_le_exp.2 ?_)
    have := mul_nonneg hdp.le (show 0 ≤ x by linarith)
    linarith
  have hfin : 4 * 𝔟 ^ (-(dExp / 3000)) + Real.exp (-t) * (4 + 2 * ((2 * j₁ : ℕ) : ℝ)) ≤
      𝔟 ^ (-(dExp / 4000)) := by
    have hJ : 4 + 2 * ((2 * j₁ : ℕ) : ℝ) ≤ 8 + 16 * A * C₁ * Ab * x := by
      have h4 := mul_le_mul_of_nonneg_left hΛx (show 0 ≤ 16 * A * C₁ by positivity)
      push_cast
      linarith
    have h5 := mul_le_mul hexpt hJ (by positivity) (Real.exp_pos _).le
    rw [h𝔟e, h𝔟e]
    refine (add_le_add le_rfl h5).trans ?_
    have hx0 : 0 ≤ x := by linarith
    have hK0 : 0 ≤ 16 * A * C₁ * Ab := by
      exact mul_nonneg (by positivity) (by linarith)
    have h13 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
    have h6 : 8 * Real.exp (-(dExp / 12000 * x)) ≤ 1 := by
      refine le_trans ?_ (h2 x hxx2)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h13)
        (Real.exp_pos _).le
    have h7 : 2 * (8 + 16 * A * C₁ * Ab * x) * Real.exp (-(dExp / 4000 * x)) ≤ 1 := by
      refine le_trans ?_ (h3 x hxx3)
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h8 : 8 + 16 * A * C₁ * Ab * x ≤ (8 + 16 * A * C₁ * Ab) * (1 + x) := by
        have e3 : (8 + 16 * A * C₁ * Ab) * (1 + x) =
            8 + 16 * A * C₁ * Ab * x + (8 * x + 16 * A * C₁ * Ab) := by ring
        rw [e3]
        exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) hx0) hK0)
      have h9 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have h10 := mul_le_mul_of_nonneg_left h9 (add_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK0)
      exact (mul_le_mul_of_nonneg_left (h8.trans h10) zero_le_two).trans (le_of_eq (by ring))
    have e1 : Real.exp (-(dExp / 3000 * x)) =
        Real.exp (-(dExp / 4000 * x)) * Real.exp (-(dExp / 12000 * x)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(dExp / 2000 * x)) =
        Real.exp (-(dExp / 4000 * x)) * Real.exp (-(dExp / 4000 * x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    have hz := Real.exp_pos (-(dExp / 4000 * x))
    have h9 := mul_le_mul_of_nonneg_left h6 hz.le
    have h10 := mul_le_mul_of_nonneg_left h7 hz.le
    nlinarith
  -- the mass comparison
  have hθ : ∀ a, (edgeDk E u γ ρ m g ω r).mass a ≤
      4 * Real.exp t * (edgeDk E u γ ρ m g ω k).mass a := by
    intro a
    have h4 : (edgeDk E u γ ρ m g ω r).mass a ≤
        2 * symScale u γ m * Real.exp (-gridTime g r) := (hmbr a).2
    have h5 : symScale u γ m * Real.exp (-gridTime g k) / 2 ≤
        (edgeDk E u γ ρ m g ω k).mass a := (hmbk a).1
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * Real.exp t by positivity)
    have e1 : 4 * Real.exp t * (symScale u γ m * Real.exp (-gridTime g k) / 2) =
        2 * symScale u γ m * Real.exp (-gridTime g r) := by
      have e2 : Real.exp (-gridTime g r) = Real.exp t * Real.exp (-gridTime g k) := by
        rw [← Real.exp_add, ht]; ring_nf
      rw [e2]; ring
    linarith
  exact cleanSplit_core (edgeDk E u γ ρ m g ω k) (edgeDk E u γ ρ m g ω r) j₁ ht0 hc₀ hC₁ he0 hL0
    ⟨hstk.1, hstk.2.1, hstk.2.2.1, hstk.2.2.2.2.1⟩
    ⟨hstr.1, hstr.2.1, hstr.2.2.1, hstr.2.2.2.1, hstr.2.2.2.2.1, hstr.2.2.2.2.2⟩
    (fun a => by rw [hc₀def]; exact (hmbr a).1) hθ hnashr hpow
    (cleanSplit_Qnorm (ν := (rootPath E γ ρ m g ω r).getD 0) (p := (gridX g γ r ω, gridTime g r))
      hc h (hs0 r) hmr (hQr _ hsr))
    (Real.rpow_nonneg h𝔟0.le _) hflow hQ hexpδ hfin

/-! ### The window comparison -/

/-- An operator bound from the bound on unit vectors. -/
private theorem cleanSplit_op_of_unit {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (h : ∀ w : Site l → ℂ, ∑ p, ‖w p‖ ^ 2 = 1 → Real.sqrt (∑ p, ‖(M *ᵥ w) p‖ ^ 2) ≤ t) :
    OpNormLe M t := by
  intro x
  by_cases hx0 : ∑ a, ‖x a‖ ^ 2 = 0
  · have hx : x = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖x a‖)).mp hx0 a
        (Finset.mem_univ a)
      simpa using this
    subst hx
    simp
  have hpos : 0 < ∑ a, ‖x a‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0)
  set n := Real.sqrt (∑ a, ‖x a‖ ^ 2) with hn
  have hn0 : 0 < n := Real.sqrt_pos.mpr hpos
  have hs : ∑ a, ‖x a‖ ^ 2 = n ^ 2 := (Real.sq_sqrt hpos.le).symm
  set w : Site l → ℂ := ((n⁻¹ : ℝ) : ℂ) • x with hw
  have hwn : ∑ p, ‖w p‖ ^ 2 = 1 := by
    simp only [hw, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, mul_pow, ← Finset.mul_sum, hs, abs_of_pos hn0]
    field_simp
  have h1 := h w hwn
  have h2 : ∑ p, ‖(M *ᵥ w) p‖ ^ 2 ≤ t ^ 2 := by
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
  have e : M *ᵥ x = ((n : ℝ) : ℂ) • (M *ᵥ w) := by
    rw [hw, mulVec_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn0.ne',
      Complex.ofReal_one, one_smul]
  rw [e, hs]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hn0, mul_pow, ← Finset.mul_sum]
  nlinarith [sq_nonneg n]

/-- The real part of a complex quadratic chaos term at a real vector. -/
private theorem cleanSplit_re_quad {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ)
    (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).re =
      w ⬝ᵥ (H.map Complex.re *ᵥ w) - (H.map Complex.re).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_re,
    Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum, Complex.re_mul_ofReal]

/-- The imaginary part of a complex quadratic chaos term at a real vector. -/
private theorem cleanSplit_im_quad {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℂ)
    (w : Site l → ℝ) :
    ((fun y => (w y : ℂ)) ⬝ᵥ (H *ᵥ fun y => (w y : ℂ)) - H.trace).im =
      w ⬝ᵥ (H.map Complex.im *ᵥ w) - (H.map Complex.im).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply, Complex.sub_im,
    Complex.im_sum, Complex.im_ofReal_mul, Finset.mul_sum, Complex.im_mul_ofReal]

open scoped Matrix.Norms.L2Operator in
/-- The flow comparison on a window `[r, r + K]` of grid nodes (§17.4): if each step of `X_j` is
`Δs_jG_j`, a first-order term in the increments, a centred quadratic term and a remainder, the
remainders sum to `2V^{−4}`, the drift is within `D` of `−X + X²`, the first-order primitive stays
within `λ` and the quadratic ones within `V^{−4}` entrywise, then `X_{r+K}` is within
`2(λ + W) + (6(λ + W)t + 2W + tD + 6Wt)e^{3t}`, `W = V^{−3}`, of the reference flow from `X_r`. -/
private theorem cleanSplit_window_core {l : ℕ} [NeZero l] {n : ℕ} (g : GridNodes n)
    {γ x₀ lam Dv : ℝ}
    (Xs Gs : ℕ → Matrix (Site l) (Site l) ℂ) (B : ℕ → Site l → Matrix (Site l) (Site l) ℂ)
    (H : ℕ → Site l → Site l → Matrix (Site l) (Site l) ℂ) (w Z : ℕ → Site l → ℝ) (R : ℕ → ℝ)
    {r K : ℕ}
    (hmesh : g.mesh ≤ (Fintype.card (Site l) : ℝ) ^ (-5 : ℝ))
    (hX : ∀ i ≤ K, ‖Xs (r + i)‖ ≤ 1)
    (hZ : ∀ i < K, Z (r + i + 1) - Z (r + i) =
      fun y => Real.sqrt (g.stepVarN γ (r + i)) * w (r + i) y)
    (hbox : ∀ i < K, boxInd x₀ (w (r + i)) * Real.sqrt (g.stepVarN γ (r + i)) =
      Real.sqrt (g.stepVarN γ (r + i)))
    (hexp : ∀ i < K, ∀ a b, ‖Xs (r + i + 1) a b - Xs (r + i) a b -
      ((gridTime g (r + i + 1) - gridTime g (r + i) : ℝ) : ℂ) * Gs (r + i) a b -
      (∑ y, (((Z (r + i + 1) - Z (r + i)) y : ℝ) : ℂ) * B (r + i) y a b) -
      ((g.stepVarN γ (r + i) / 2 : ℝ) : ℂ) *
        ((fun y => (w (r + i) y : ℂ)) ⬝ᵥ (H (r + i) a b *ᵥ fun y => (w (r + i) y : ℂ)) -
          (H (r + i) a b).trace)‖ ≤ R (r + i))
    (hR : ∑ i ∈ Finset.range K, R (r + i) ≤ 2 * (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ))
    (hdr : ∀ i < K, ‖Gs (r + i) - (-Xs (r + i) + Xs (r + i) * Xs (r + i))‖ ≤ Dv)
    (hdil : ∀ j ≤ r + K, ‖∑ i ∈ Finset.range j,
      ((boxInd x₀ (w i) * Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((w i y : ℝ) : ℂ) • B i y‖ ≤ lam)
    (hch : ∀ a b, ∀ j ≤ r + K, ‖∑ i ∈ Finset.range j, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
      ((fun y => (w i y : ℂ)) ⬝ᵥ (H i a b *ᵥ fun y => (w i y : ℂ)) - (H i a b).trace)‖ ≤
      (Fintype.card (Site l) : ℝ) ^ (-4 : ℝ)) :
    ‖Xs (r + K) - refQ (Xs r) (gridTime g (r + K) - gridTime g r)‖ ≤
      2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ)) +
      (3 * (2 * (lam + (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ))) *
          (gridTime g (r + K) - gridTime g r) +
        2 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) + (gridTime g (r + K) - gridTime g r) * Dv +
        6 * (Fintype.card (Site l) : ℝ) ^ (-3 : ℝ) * (gridTime g (r + K) - gridTime g r)) *
      Real.exp (3 * (gridTime g (r + K) - gridTime g r)) := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (Fintype.card (Site l) : ℝ) := ⟨_, rfl⟩
  rw [← hV] at hmesh hR hch ⊢
  have hV1 : 1 ≤ V := by rw [hV]; exact_mod_cast Fintype.card_pos
  have hV0 : 0 < V := by linarith
  have hc : (0 : ℝ) ≤ V ^ (-4 : ℝ) := Real.rpow_nonneg hV0.le _
  have hVc : V * V ^ (-4 : ℝ) = V ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = 1 + (-4) by norm_num, Real.rpow_add hV0, Real.rpow_one]
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → Matrix (Site l) (Site l) ℂ, N = fun i =>
      ((boxInd x₀ (w i) * Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
        ∑ y, ((w i y : ℝ) : ℂ) • B i y := ⟨_, rfl⟩
  obtain ⟨Ch, hChdef⟩ : ∃ Ch : ℕ → Matrix (Site l) (Site l) ℂ, Ch = fun i =>
      Matrix.of fun a b => ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
        ((fun y => (w i y : ℂ)) ⬝ᵥ (H i a b *ᵥ fun y => (w i y : ℂ)) - (H i a b).trace) :=
    ⟨_, rfl⟩
  have hgrid := lateSteps_grid g
  have hΔ0 : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := hgrid.2.2.1
  have hΔm : ∀ j, gridTime g (j + 1) - gridTime g j ≤ g.mesh := hgrid.2.2.2.1
  have hs : ∀ j, gridTime g j ≤ gridTime g (j + 1) := fun j => by linarith [hΔ0 j]
  have hexp' : ∀ i < K, ∀ a b, ‖(Xs (r + i + 1) - Xs (r + i) -
      ((gridTime g (r + i + 1) - gridTime g (r + i) : ℝ) : ℂ) • Gs (r + i) - N (r + i) -
        Ch (r + i)) a b‖ ≤ R (r + i) := by
    intro i hi a b
    have hN : N (r + i) a b = ∑ y, (((Z (r + i + 1) - Z (r + i)) y : ℝ) : ℂ) * B (r + i) y a b := by
      simp only [hNdef, hbox i hi, hZ i hi, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      ring
    have hC : Ch (r + i) a b = ((g.stepVarN γ (r + i) / 2 : ℝ) : ℂ) *
        ((fun y => (w (r + i) y : ℂ)) ⬝ᵥ (H (r + i) a b *ᵥ fun y => (w (r + i) y : ℂ)) -
          (H (r + i) a b).trace) := by
      simp only [hChdef, of_apply]
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hN, hC]
    exact hexp i hi a b
  have hdil' : ∀ j ≤ r + K, ‖∑ i ∈ Finset.range j, N i‖ ≤ lam := by
    intro j hj
    rw [hNdef]
    exact hdil j hj
  have hch' : ∀ j ≤ r + K, ∀ a b, ‖(∑ i ∈ Finset.range j, Ch i) a b‖ ≤ V ^ (-4 : ℝ) := by
    intro j hj a b
    rw [Matrix.sum_apply]
    simp only [hChdef, of_apply]
    exact hch a b j hj
  have hw := lsm_windowX (X := Xs) (N := N) (Ch := Ch) (G := Gs) (s := gridTime g) (R := R)
    (Dr := fun _ => Dv) (r := r) (K := K) (lam := lam) (c := V ^ (-4 : ℝ)) hs hX hexp' hdr hdil'
    hch' hc
  rw [← hV, hVc] at hw
  refine hw.trans ?_
  set t := gridTime g (r + K) - gridTime g r with ht
  have htel : ∑ i ∈ Finset.range K, (gridTime g (r + i + 1) - gridTime g (r + i)) = t := by
    have h := Finset.sum_range_sub (fun i => gridTime g (r + i)) K
    simp only [add_zero] at h
    rw [ht, ← h]
    rfl
  have hsq : ∑ i ∈ Finset.range K, (gridTime g (r + i + 1) - gridTime g (r + i)) ^ 2 ≤
      V ^ (-5 : ℝ) * t := by
    rw [← htel, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((hΔm _).trans hmesh) (hΔ0 _)
  have hsum : ∑ i ∈ Finset.range K,
      (3 * (2 * (lam + V ^ (-3 : ℝ))) * (gridTime g (r + i + 1) - gridTime g (r + i)) +
        (V * R (r + i) + (gridTime g (r + i + 1) - gridTime g (r + i)) * Dv) +
        6 * V ^ 2 * (gridTime g (r + i + 1) - gridTime g (r + i)) ^ 2) =
      3 * (2 * (lam + V ^ (-3 : ℝ))) * t + (V * (∑ i ∈ Finset.range K, R (r + i)) + t * Dv) +
        6 * V ^ 2 * ∑ i ∈ Finset.range K, (gridTime g (r + i + 1) - gridTime g (r + i)) ^ 2 := by
    rw [← htel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsum]
  have he : 0 ≤ Real.exp (3 * t) := (Real.exp_pos _).le
  have hRV : V * ∑ i ∈ Finset.range K, R (r + i) ≤ 2 * V ^ (-3 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hR hV0.le
    rw [← hVc]
    linarith
  have hsqV : 6 * V ^ 2 * ∑ i ∈ Finset.range K,
      (gridTime g (r + i + 1) - gridTime g (r + i)) ^ 2 ≤ 6 * V ^ (-3 : ℝ) * t := by
    have h := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 6 * V ^ 2)
    have e : 6 * V ^ 2 * (V ^ (-5 : ℝ) * t) = 6 * V ^ (-3 : ℝ) * t := by
      rw [← Real.rpow_natCast, ← mul_assoc, mul_assoc 6, ← Real.rpow_add hV0]
      norm_num
    linarith
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ he)
  linarith

/-- The draws of variance `γ ≤ 1/u` are those of variance `1/u` scaled by `√(γu)`. -/
private theorem cleanSplit_gridX {ι : Type} {n : ℕ} {Ωs : Fin (n + 1) → Type}
    (g : GridNodes n) {γ u : ℝ} (hu : 0 < u) (hγ : 0 ≤ γ) (k : ℕ) (ω : GridSpace ι n Ωs) :
    gridX g γ k ω = Real.sqrt (γ * u) • gridX g (1 / u) k ω := by
  funext x
  simp only [gridX, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have e : g.stepVar γ j = (γ * u) * g.stepVar (1 / u) j := by
      simp only [GridNodes.stepVar, remVar]
      field_simp
    rw [e, Real.sqrt_mul (mul_nonneg hγ hu.le), mul_assoc]
  · rw [mul_zero]

set_option maxHeartbeats 1000000 in
-- The proof builds the good events and the window estimate; it exceeds the default limit.
/-- The flow comparison of §17.4 on short windows: outside probability `u^{−D_*}`, before the stop,
`‖X_k − Φ_{s_k−s_r}(X_r)‖ ≤ 𝔟^{−dExp/3000}` for `X = Q` and `X = 𝒫^♮`, where `Φ` is the reference
flow and `s_r ≥ 3s₀/8`, `s_k − s_r ≤ s₀/2000 + 1`. -/
theorem edgeSplit_window (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS aρ : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS → 19 ≤ aρ →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let ρ := ((L : ℝ) ^ 2) ^ (-aρ)
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ¬ ∀ X : RespData L → Matrix (Site L) (Site L) ℂ,
        (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) → ∀ r k : ℕ, r ≤ k → k ≤ n →
        3 * (dExp * Real.log 𝔟) / 8 ≤ gridTime g r →
        gridTime g k - gridTime g r ≤ dExp * Real.log 𝔟 / 2000 + 1 →
        OpNormLe (X (edgeDk E u γ ρ m g ω k) -
          refQ (X (edgeDk E u γ ρ m g ω r)) (gridTime g k - gridTime g r))
          (𝔟 ^ (-(dExp / 3000)))} ≤ u ^ (-DS) := by
  intro Ab B₀ DS aρ hAb hB₀ hDS haρ
  obtain ⟨C₃, uD, hC₃, hdrift⟩ := edgeHeat_drift c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨C₁, A₁, uE, hC₁, hA₁, hstepX⟩ := edgeHeat_expand c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cq, Aq, C₂, uB, hCq, hAq, hC₂, hbr⟩ := edgeHeat_brackets c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨Cs, uS, -, hnodeb⟩ := edgeStep_node c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨uN, hbranch⟩ := edgeNode_branch c C Ab B₀ aρ hc hC hAb hB₀ haρ
  obtain ⟨uM, hmeas⟩ := edgeProc_measurable c C Ab B₀ aρ hc hC hAb hB₀ haρ 0
  obtain ⟨Agb, 𝔪₁, hAgb, hballp⟩ :=
    typicalImproveSteps_ballProb C₁ (A₁ + 3) DS hC₁ (by linarith) hDS
  obtain ⟨uL, hlarge⟩ := edgeStep_large C Ab 1 hC hAb one_pos
  have hcc : 0 < min 1 c := lt_min one_pos hc
  have hdp : (0 : ℝ) < dExp := by unfold dExp; norm_num
  have hd1 : dExp ≤ 1 / 1000 := by unfold dExp; norm_num
  obtain ⟨Nn, hNn⟩ : ∃ Nn : ℝ, Nn = 2 * B₀ + 5 + DS := ⟨_, rfl⟩
  have hNn0 : 0 < Nn := by rw [hNn]; linarith
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = Real.sqrt (4 * C₂ * Nn * Ab * (4 * C) ^ (2 / 3 : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = C₃ * Ab * Real.sqrt (4 * C) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; exact Real.sqrt_nonneg _
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]; exact mul_nonneg (mul_nonneg hC₃.le (by linarith)) (Real.sqrt_nonneg _)
  obtain ⟨x₁, hx₁1, hnum⟩ := cleanSplit_windowNum K₁ K₂ hK₁0 hK₂0
  obtain ⟨x₂, -, hQnum⟩ := cleanSplit_poly (c := 3 * dExp / 8) (by positivity) (8 / (3 * min 1 c))
  refine ⟨Agb + 2 * A₁ + 2 * Aq + DS + 16,
    max (Real.exp (Ab * max x₁ x₂)) (max uD (max uE (max uB (max uS (max uN (max uM
      (max 𝔪₁ (max uL (max (7 * C₁) (max (48 * Cq ^ 2) 5)))))))))),
    fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g hg hmesh => ?_⟩
  intro ρ
  simp only [max_le_iff] at hu
  obtain ⟨hux, huD, huE, huB, huS, huN, huM, hu𝔪, huL, hu7, hu48, hu5⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hγ : 0 < γ := h.base.1
  have hγu : γ * u ≤ 1 := h.base.2.1
  have h𝔟0 : 0 < 𝔟 := h.base.2.2.1
  have h𝔟u : 𝔟 ≤ 2 * u := h.base.2.2.2.1
  have hub : u ≤ 𝔟 ^ Ab := h.base.2.2.2.2.1
  have hu63 : u ^ 63 ≤ γ * (L : ℝ) ^ 2 := h.base.2.2.2.2.2.2.1
  have hlB : (L : ℝ) ≤ u ^ (B₀ + 1) := h.base.2.2.2.2.2.2.2.1
  have hfree : FreeRoot L E γ m := h.base.2.2.2.2.2.2.2.2
  have hY : 0 < m.im := edgeDefs_root_im hγ hfree
  have hYC : m.im ≤ C := h.free.im_le
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu1).trans hγu
  obtain ⟨-, hlog1, h𝔟1, hs00, hslog, hbsmall⟩ := hlarge u 𝔟 huL h𝔟0 h𝔟u hub
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log 𝔟 := ⟨_, rfl⟩
  have h𝔟x : 𝔟 = Real.exp x := by rw [hx, Real.exp_log h𝔟0]
  have hΛx : Real.log u ≤ Ab * x := by
    have := Real.log_le_log hu0 hub
    rwa [Real.log_rpow h𝔟0, ← hx] at this
  have hxx : max x₁ x₂ ≤ x := by
    have h4 : Ab * max x₁ x₂ ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]; exact hux
    exact le_of_mul_le_mul_left (h4.trans hΛx) (by linarith)
  have hxx1 : x₁ ≤ x := (le_max_left _ _).trans hxx
  have hxx2 : x₂ ≤ x := (le_max_right _ _).trans hxx
  have hx1 : 1 ≤ x := hx₁1.trans hxx1
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = dExp * Real.log 𝔟 := ⟨_, rfl⟩
  rw [← hs₀] at hg hs00 hslog
  simp only [← hs₀]
  have hs₀x : s₀ = dExp * x := by rw [hs₀, hx]
  have hs₀0 : 0 < s₀ := by rw [hs₀x]; exact mul_pos hdp (by linarith)
  have hgl : g.time (Fin.last n) ≤ Real.log u := hg.le.trans hslog
  -- the size of the torus
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hcard : (Fintype.card (Site L) : ℝ) = V := by rw [hVdef]; exact typicalImproveSteps_card
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hV64 : u ^ 64 ≤ V := by
    have h4 := mul_le_mul_of_nonneg_left hu63 hu0.le
    have h5 : u * (γ * (L : ℝ) ^ 2) ≤ V := by
      rw [hVdef, show u * (γ * (L : ℝ) ^ 2) = γ * u * (L : ℝ) ^ 2 by ring]
      exact mul_le_of_le_one_left (sq_nonneg _) hγu
    rw [show u ^ 64 = u * u ^ 63 by ring]
    exact h4.trans h5
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hV64
  have hV8 : u ^ 8 ≤ V := (pow_le_pow_right₀ hu1 (by norm_num)).trans hV64
  have hV1 : 1 ≤ V := hu1.trans huV
  have hV0 : 0 < V := by linarith
  have hu4L : u ^ 4 ≤ (L : ℝ) := by
    have h4 : (u ^ 4) ^ 2 ≤ (L : ℝ) ^ 2 := by
      rw [← hVdef, ← pow_mul]
      exact hV8
    exact (pow_le_pow_iff_left₀ (by positivity) hL0.le two_ne_zero).1 h4
  -- the mesh
  have hmesh' : ∀ a : ℝ, a ≤ Agb + 2 * A₁ + 2 * Aq + DS + 16 → g.mesh ≤ V ^ (-a) := by
    intro a ha
    have h4 : g.mesh ≤ V ^ (-(Agb + 2 * A₁ + 2 * Aq + DS + 16)) := by
      rw [hVdef]; exact hmesh
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg ha))
  have hgrid := lateSteps_grid g
  have hsmono : Monotone (gridTime g) := hgrid.2.2.2.2.2.1
  have hs0 : ∀ j, 0 ≤ gridTime g j := fun j => (hgrid.2.2.2.2.2.2 j).1
  have hsT : ∀ j, gridTime g j ≤ s₀ := fun j => (hgrid.2.2.2.2.2.2 j).2.trans hg.le
  have hsL : ∀ j, gridTime g j ≤ Real.log u := fun j => (hsT j).trans hslog
  have hΔ0 : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := hgrid.2.2.1
  have hmesh0 : 0 ≤ g.mesh := hgrid.2.1
  have hsn : gridTime g n = s₀ := by
    have h4 : gridTime g n = g.time (Fin.last n) := by
      unfold gridTime
      exact congrArg g.time (Fin.ext (by simp))
    rw [h4, hg]
  -- the size of `J₀/K`
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = 2 * (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s₀)) * (m.im / u) :=
    ⟨_, rfl⟩
  have hb₀0 : 0 < b₀ := by
    rw [hb₀]
    exact mul_pos (mul_pos two_pos (mul_pos (Real.rpow_pos_of_pos h𝔟0 _) (Real.exp_pos _)))
      (div_pos hY hu0)
  have hb₀1 : b₀ ≤ 1 := by
    have h4 := hbsmall m.im hY hYC
    rw [← hs₀, ← hb₀, one_mul] at h4
    have h5 : 1 ≤ Real.log u ^ 2 := one_le_pow₀ hlog1
    have h6 : b₀ ^ (1 / 3 : ℝ) ≤ 1 :=
      (le_mul_of_one_le_left (Real.rpow_nonneg hb₀0.le _) h5).trans h4
    by_contra h7
    exact absurd h6 (not_le.2 (Real.one_lt_rpow (not_le.1 h7) (by norm_num)))
  have h𝔟2 : u⁻¹ ≤ 2 * Real.exp (-x) := by
    rw [Real.exp_neg, ← h𝔟x, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hu0 h𝔟0]
    linarith
  have hb₀x : b₀ ≤ 4 * C * Real.exp (-(0.996 * x)) := by
    have h4 : 𝔟 ^ (0.0032 : ℝ) = Real.exp (0.0032 * x) := by
      rw [Real.rpow_def_of_pos h𝔟0, ← hx, mul_comm]
    have h5 : m.im / u ≤ C * (2 * Real.exp (-x)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hYC h𝔟2 (inv_nonneg.2 hu0.le) hC.le
    have h6 : Real.exp (0.0032 * x) * Real.exp (7 * s₀) * Real.exp (-x) ≤
        Real.exp (-(0.996 * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h7 : dExp * x ≤ 1e-10 * x := le_of_eq (by unfold dExp; ring)
      rw [hs₀x]
      linarith
    have h8 := mul_le_mul_of_nonneg_left h5
      (show 0 ≤ 2 * (Real.exp (0.0032 * x) * Real.exp (7 * s₀)) by positivity)
    have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * C by positivity)
    rw [hb₀, h4]
    refine h8.trans (le_trans (le_of_eq (by ring)) h9)
  -- the levels of the martingales
  obtain ⟨σ2, hσ2⟩ : ∃ σ2 : ℝ, σ2 = C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀) * s₀ := ⟨_, rfl⟩
  have hbb : 0 < b₀ ^ (2 / 3 : ℝ) + b₀ :=
    add_pos (Real.rpow_pos_of_pos hb₀0 _) hb₀0
  have hσ20 : 0 < σ2 := by rw [hσ2]; exact mul_pos (mul_pos hC₂ hbb) hs₀0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt σ2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact Real.sqrt_pos.2 hσ20
  have hσsq : σ ^ 2 = σ2 := by rw [hσ]; exact Real.sq_sqrt hσ20.le
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.sqrt (2 * σ2 * (Nn * Real.log u)) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact Real.sqrt_nonneg _
  have hNlog : 0 ≤ Nn * Real.log u := mul_nonneg hNn0.le (by linarith)
  have hlamsq : lam ^ 2 = 2 * σ2 * (Nn * Real.log u) := by
    rw [hlam]; exact Real.sq_sqrt (mul_nonneg (by linarith) hNlog)
  have hlamx : lam ≤ K₁ * (1 + x) * Real.exp (-(0.33 * x)) := by
    have h23 : b₀ ^ (2 / 3 : ℝ) ≤ (4 * C) ^ (2 / 3 : ℝ) * Real.exp (-(0.664 * x)) := by
      refine (Real.rpow_le_rpow hb₀0.le hb₀x (by norm_num)).trans ?_
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_of_eq (by ring)))
        (Real.rpow_nonneg (by positivity) _)
    have hble : b₀ ≤ b₀ ^ (2 / 3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge hb₀0 hb₀1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have hs₀x' : s₀ ≤ x := by
      rw [hs₀x]; exact mul_le_of_le_one_left hx0 (hd1.trans (by norm_num))
    have hσ2le : σ2 ≤ C₂ * (2 * ((4 * C) ^ (2 / 3 : ℝ) * Real.exp (-(0.664 * x)))) * x := by
      rw [hσ2]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC₂.le) hs₀x' hs₀0.le ?_
      exact mul_nonneg hC₂.le (mul_nonneg (by norm_num)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le))
    have hsq : lam ^ 2 ≤ (K₁ * x * Real.exp (-(0.332 * x))) ^ 2 := by
      have h4 : Nn * Real.log u ≤ Nn * (Ab * x) := mul_le_mul_of_nonneg_left hΛx hNn0.le
      have h5 := mul_le_mul (mul_le_mul_of_nonneg_left hσ2le (show (0 : ℝ) ≤ 2 by norm_num)) h4
        hNlog (mul_nonneg two_pos.le (mul_nonneg (mul_nonneg hC₂.le (mul_nonneg (by norm_num)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le))) hx0))
      have hK1sq : K₁ ^ 2 = 4 * C₂ * Nn * Ab * (4 * C) ^ (2 / 3 : ℝ) := by
        rw [hK₁]
        refine Real.sq_sqrt (mul_nonneg ?_ (Real.rpow_nonneg (by positivity) _))
        exact mul_nonneg (mul_nonneg (by positivity) hNn0.le) (by linarith)
      have he2 : Real.exp (-(0.332 * x)) ^ 2 = Real.exp (-(0.664 * x)) := by
        rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      rw [hlamsq]
      refine h5.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, hK1sq, he2]
      ring
    have h6 : lam ≤ K₁ * x * Real.exp (-(0.332 * x)) := by
      exact (pow_le_pow_iff_left₀ hlam0 (mul_nonneg (mul_nonneg hK₁0 hx0) (Real.exp_pos _).le)
        two_ne_zero).1 hsq
    refine h6.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK₁0)
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (mul_nonneg hK₁0 (by linarith)))
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ, Dv = C₃ * (1 + Real.log u) * Real.sqrt b₀ := ⟨_, rfl⟩
  have hDv0 : 0 ≤ Dv := by
    rw [hDv]; exact mul_nonneg (mul_nonneg hC₃.le (by linarith)) (Real.sqrt_nonneg _)
  have hDvx : Dv ≤ K₂ * (1 + x) * Real.exp (-(0.33 * x)) := by
    have h4 : Real.sqrt b₀ ≤ Real.sqrt (4 * C) * Real.exp (-(0.498 * x)) := by
      refine (Real.sqrt_le_sqrt hb₀x).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), ← Real.exp_half]
      ring_nf
    have h5 : 1 + Real.log u ≤ Ab * (1 + x) := by linarith
    have h6 := mul_le_mul (mul_le_mul_of_nonneg_left h5 hC₃.le) h4 (Real.sqrt_nonneg _)
      (mul_nonneg hC₃.le (mul_nonneg (by linarith) (by linarith)))
    rw [hDv]
    refine h6.trans ?_
    have h7 : Real.exp (-(0.498 * x)) ≤ Real.exp (-(0.33 * x)) := Real.exp_le_exp.2 (by linarith)
    have e1 : C₃ * (Ab * (1 + x)) * (Real.sqrt (4 * C) * Real.exp (-(0.498 * x))) =
        K₂ * (1 + x) * Real.exp (-(0.498 * x)) := by rw [hK₂]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left h7 (mul_nonneg hK₂0 (by linarith))
  have hW : V ^ (-3 : ℝ) ≤ 2 * Real.exp (-(0.33 * x)) := by
    have h4 : V ^ (-3 : ℝ) ≤ V ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    have h5 : V ^ (-1 : ℝ) ≤ u⁻¹ := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ hu0 huV
    have h6 : Real.exp (-x) ≤ Real.exp (-(0.33 * x)) := Real.exp_le_exp.2 (by linarith)
    linarith
  -- the events
  have hV1c : (1 : ℝ) ≤ (Fintype.card (Site L) : ℝ) := by rw [hcard]; exact hV1
  obtain ⟨X, hXdef⟩ : ∃ X : Bool → RespData L → Matrix (Site L) (Site L) ℂ,
      X = fun b0 => if b0 then (fun d => analyticQ d.G d.β) else fun d => pNat d := ⟨_, rfl⟩
  have hXor : ∀ b0, X b0 = (fun d => analyticQ d.G d.β) ∨ X b0 = fun d => pNat d := by
    intro b0
    cases b0
    · right; simp [hXdef]
    · left; simp [hXdef]
  have hXmem : ∀ b0, X b0 ∈ comparisonNode_obs (l := L) ∨ X b0 ∈ cleanObs (l := L) 0 := by
    intro b0
    right
    cases b0 <;> simp [hXdef, cleanObs]
  have hmeasX := fun b0 j => hmeas u γ 𝔟 huM L E m h n Ωs g hgl (X b0) (hXmem b0) j
  obtain ⟨B, hBdef⟩ : ∃ B : Bool → ℕ → Site L → GridSpace (Site L) n Ωs →
      Matrix (Site L) (Site L) ℂ, ∀ b0 j y ω, (EdgeNode E u γ 𝔟 c ρ m g ω j →
        B b0 j y ω = comparisonStep_linProc E u γ c ρ m g (X b0) j y ω) ∧
      (¬ EdgeNode E u γ 𝔟 c ρ m g ω j → B b0 j y ω = 0) := by
    classical
    refine ⟨fun b0 j y ω => if EdgeNode E u γ 𝔟 c ρ m g ω j then
      comparisonStep_linProc E u γ c ρ m g (X b0) j y ω else 0, fun b0 j y ω => ⟨?_, ?_⟩⟩
    · intro hn
      exact ite_eq_left hn
    · intro hn
      exact ite_eq_right hn
  have hBm : ∀ b0 j y, Measurable[gridPast j] (B b0 j y) := by
    classical
    intro b0 j y
    have e : B b0 j y = fun ω => if EdgeNode E u γ 𝔟 c ρ m g ω j then
        comparisonStep_linProc E u γ c ρ m g (X b0) j y ω else 0 := by
      funext ω
      split_ifs with hn
      · exact (hBdef b0 j y ω).1 hn
      · exact (hBdef b0 j y ω).2 hn
    rw [e]
    exact Measurable.ite (edgeNode_measurable E u γ 𝔟 c ρ m g j) ((hmeasX b0 j).1 y)
      measurable_const
  obtain ⟨Hf, hHf⟩ : ∃ Hf : Bool × Bool × Site L × Site L → ℕ → GridSpace (Site L) n Ωs →
      Matrix (Site L) (Site L) ℝ, ∀ b0 b1 a b j ω, Hf (b0, b1, a, b) j ω =
        (comparisonStep_quadProc E u γ c ρ m g (X b0) j a b ω).map
          (if b1 = true then Complex.re else Complex.im) :=
    ⟨fun q j ω => (comparisonStep_quadProc E u γ c ρ m g (X q.1) j q.2.2.1 q.2.2.2 ω).map
      (if q.2.1 = true then Complex.re else Complex.im), fun _ _ _ _ _ _ => rfl⟩
  have hHfm : ∀ q j, Measurable[gridPast j] (Hf q j) := by
    rintro ⟨b0, b1, a, b⟩ j
    have h4 : Measurable[gridPast j] (comparisonStep_quadProc E u γ c ρ m g (X b0) j a b) :=
      (hmeasX b0 j).2 a b
    have e : Hf (b0, b1, a, b) j = fun ω => Matrix.of fun y y' =>
        (if b1 = true then Complex.re else Complex.im)
          (comparisonStep_quadProc E u γ c ρ m g (X b0) j a b ω y y') := by
      funext ω
      rw [hHf]
      rfl
    have hf : Measurable (if b1 = true then Complex.re else Complex.im) := by
      split_ifs
      · exact Complex.measurable_re
      · exact Complex.measurable_im
    have h5 : ∀ y y', Measurable[gridPast j] fun ω =>
        (if b1 = true then Complex.re else Complex.im)
          (comparisonStep_quadProc E u γ c ρ m g (X b0) j a b ω y y') := fun y y' =>
      hf.comp ((measurable_pi_apply y').comp ((measurable_pi_apply y).comp h4))
    rw [e]
    let : MeasurableSpace (GridSpace (Site L) n Ωs) := gridPast j
    exact Measurable.of_eval fun y => Measurable.of_eval fun y' => h5 y y'
  have hHfcap : ∀ q j ω a b, |Hf q j ω a b| ≤ Cq * V ^ Aq := by
    rintro ⟨b0, b1, a, b⟩ j ω y y'
    have h4 : ‖comparisonStep_quadProc E u γ c ρ m g (X b0) j a b ω y y'‖ ≤ Cq * V ^ Aq := by
      rw [hVdef]
      exact (hbr u γ 𝔟 huB L E m h n Ωs g hgl ω j (X b0) (hXor b0)).1 a b y y'
    rw [hHf, Matrix.map_apply]
    refine le_trans ?_ h4
    cases b1
    · simp only [Bool.false_eq_true, ite_false]
      exact Complex.abs_im_le_norm _
    · simp only [ite_true]
      exact Complex.abs_re_le_norm _
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 1 / C₁ * V ^ (-(A₁ + 3)) := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ xb : ℝ,
      xb = ∑ i ∈ Finset.range n, r₁ * (Real.sqrt (g.stepVarN γ i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨Eb, hEb⟩ : ∃ Eb : Set (GridSpace (Site L) n Ωs), Eb = {ω | ∃ k : Fin n,
      r₁ ≤ ‖gridX g (1 / u) ((k : ℕ) + 1) ω - gridX g (1 / u) k ω‖ +
        (g.time k.succ - g.time k.castSucc)} := ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ Ec : Set (GridSpace (Site L) n Ωs), Ec = {ω |
      V ^ (-(A₁ + 3) - 1) / C₁ ≤
        ∑ j ∈ Finset.range n, ‖gridX g (1 / u) (j + 1) ω - gridX g (1 / u) j ω‖ ^ 3} :=
    ⟨_, rfl⟩
  obtain ⟨Eh, hEh⟩ : ∃ Eh : Set (GridSpace (Site L) n Ωs), Eh = {ω | ∃ q, ∃ k ≤ n,
      V ^ (-4 : ℝ) ≤ |∑ j ∈ Finset.range k, g.stepVarN γ j *
        (drawAt ω j ⬝ᵥ (Hf q j ω *ᵥ drawAt ω j) - Matrix.trace (Hf q j ω))|} := ⟨_, rfl⟩
  obtain ⟨Ed, hEd⟩ : ∃ Ed : Bool → Set (GridSpace (Site L) n Ωs), ∀ b0, Ed b0 =
      {ω | ∃ k ≤ n, ∃ w : Site L → ℂ,
        ∑ p, ‖w p‖ ^ 2 = 1 ∧ lam ≤ Real.sqrt (∑ p, ‖((∑ j ∈ Finset.range k,
          ((boxInd xb (drawAt ω j) * Real.sqrt (g.stepVarN γ j) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω j y : ℝ) : ℂ) • B b0 j y ω) *ᵥ w) p‖ ^ 2)} :=
    ⟨_, fun _ => rfl⟩
  -- the probabilities
  have : IsProbabilityMeasure (stdGauss (Site L)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site L) P) := by
    unfold gridMeasure; infer_instance
  have hballv := hballp u hu𝔪 L hu4L n Ωs P g (by
    rw [← hVdef]; exact hmesh' Agb (by linarith))
  rw [← hVdef] at hballv
  have hPb : (gridMeasure P).real Eb ≤ u ^ (-(DS + 1)) := by
    rw [hEb, hr₁]
    exact hballv.1
  have hPc : (gridMeasure P).real Ec ≤ u ^ (-(DS + 1)) := by
    rw [hEc]
    exact hballv.2
  have huDS : V ^ (-(DS + 1)) ≤ u ^ (-(DS + 1)) :=
    Real.rpow_le_rpow_of_nonpos hu0 huV (by linarith)
  have hPh : (gridMeasure P).real Eh ≤ u ^ (-(DS + 1)) := by
    have h4 := typicalImproveSteps_chaos P g (γ := γ) (h := Cq * V ^ Aq) (r := V ^ (-4 : ℝ))
      (Real.rpow_pos_of_pos hV0 _) Hf hHfm hHfcap
    have hκ : (Fintype.card (Bool × Bool × Site L × Site L) : ℝ) = 4 * V ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hcard]
      simp only [Fintype.card_prod, Fintype.card_bool]
      push_cast
      ring
    have hc4 : (Fintype.card (Site L) : ℝ) ^ 4 = V ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hcard]
    rw [← hEh, hκ, hc4] at h4
    refine h4.trans (le_trans ?_ huDS)
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.range n, g.stepVarN γ j ^ 2 := ⟨_, rfl⟩
    rw [← hS]
    have hSm : S ≤ V ^ (-(2 * Aq + DS + 16)) := by
      have h5 : S ≤ γ ^ 2 * g.mesh := by rw [hS]; exact (stepVar_sum_pow_le g hγ).1
      have h6 : γ ^ 2 * g.mesh ≤ g.mesh :=
        mul_le_of_le_one_left hmesh0 (pow_le_one₀ hγ.le hγ1)
      exact (h5.trans h6).trans (hmesh' _ (by linarith))
    have hr8 : (V ^ (-4 : ℝ)) ^ 2 = (V ^ (8 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hV0.le, ← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
      norm_num
    have hh2 : (Cq * V ^ Aq) ^ 2 = Cq ^ 2 * V ^ (2 * Aq) := by
      rw [mul_pow, ← Real.rpow_natCast (V ^ Aq), ← Real.rpow_mul hV0.le]
      norm_num [mul_comm]
    have e1 : 4 * V ^ (2 : ℝ) * (12 * V ^ (4 : ℝ) * (Cq * V ^ Aq) ^ 2 * S / (V ^ (-4 : ℝ)) ^ 2) =
        48 * Cq ^ 2 * (V ^ (2 : ℝ) * V ^ (4 : ℝ) * V ^ (2 * Aq) * V ^ (8 : ℝ)) * S := by
      rw [hr8, hh2, div_inv_eq_mul]; ring
    have e2 : V ^ (2 : ℝ) * V ^ (4 : ℝ) * V ^ (2 * Aq) * V ^ (8 : ℝ) *
        V ^ (-(2 * Aq + DS + 16)) = V ^ (-1 : ℝ) * V ^ (-(DS + 1)) := by
      rw [← Real.rpow_add hV0, ← Real.rpow_add hV0, ← Real.rpow_add hV0, ← Real.rpow_add hV0,
        ← Real.rpow_add hV0]
      ring_nf
    have h48 : 48 * Cq ^ 2 * V ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hV0]
      exact hu48.trans huV
    rw [e1]
    calc 48 * Cq ^ 2 * (V ^ (2 : ℝ) * V ^ (4 : ℝ) * V ^ (2 * Aq) * V ^ (8 : ℝ)) * S
        ≤ 48 * Cq ^ 2 * (V ^ (2 : ℝ) * V ^ (4 : ℝ) * V ^ (2 * Aq) * V ^ (8 : ℝ)) *
            V ^ (-(2 * Aq + DS + 16)) := mul_le_mul_of_nonneg_left hSm (by positivity)
      _ = 48 * Cq ^ 2 * V ^ (-1 : ℝ) * V ^ (-(DS + 1)) := by
          rw [mul_assoc, e2]; ring
      _ ≤ 1 * V ^ (-(DS + 1)) := mul_le_mul_of_nonneg_right h48 (Real.rpow_nonneg hV0.le _)
      _ = V ^ (-(DS + 1)) := one_mul _
  have hbrB : ∀ (b0 adj : Bool) (ω : GridSpace (Site L) n Ωs) (w : Site L → ℂ),
      ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p,
        ‖((if adj then (B b0 j y ω)ᴴ else B b0 j y ω) *ᵥ w) p‖ ^ 2 ≤
        σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro b0 adj ω w
    have hw0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∀ j ∈ Finset.range n, g.stepVarN γ j * ∑ y, ∑ p,
        ‖((if adj then (B b0 j y ω)ᴴ else B b0 j y ω) *ᵥ w) p‖ ^ 2 ≤
        (C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀) * ∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) := by
      intro j _
      have hrhs : 0 ≤ (C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀) * ∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) :=
        mul_nonneg (mul_nonneg (mul_nonneg hC₂.le hbb.le) hw0) (hΔ0 j)
      by_cases hn : EdgeNode E u γ 𝔟 c ρ m g ω j
      swap
      · have h0 : ∀ y, B b0 j y ω = 0 := fun y => (hBdef b0 j y ω).2 hn
        cases adj <;> simpa [h0] using hrhs
      have hB : ∀ y, B b0 j y ω = comparisonStep_linProc E u γ c ρ m g (X b0) j y ω :=
        fun y => (hBdef b0 j y ω).1 hn
      have hε := (hnodeb u γ 𝔟 huS L E m h n Ωs g hgl ω j (hs₀ ▸ hsT j) hn).1
      rw [← hs₀, ← hb₀] at hε
      have hε0 : 0 ≤ (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m := by
        have hst := cleanSplit_state (u := u) (p := (gridX g γ j ω, gridTime g j)) hu0 hγ hY
          hn.1.2.1
        refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hst.1.le
        have hmass : 0 ≤ (edgeDk E u γ ρ m g ω j).mass b :=
          mul_nonneg (div_pos hst.2.1 hst.1).le (sq_nonneg _)
        refine mul_nonneg (mul_nonneg hmass ?_) (sq_nonneg _)
        norm_num
      have hb2 : ((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^ (2 / 3 : ℝ) +
          (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ≤
          b₀ ^ (2 / 3 : ℝ) + b₀ :=
        add_le_add (Real.rpow_le_rpow hε0 hε (by norm_num)) hε
      have hbr' := (hbr u γ 𝔟 huB L E m h n Ωs g hgl ω j (X b0) (hXor b0)).2
      have hfin : C₂ * (gridTime g (j + 1) - gridTime g j) *
          (((edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) ^ (2 / 3 : ℝ) +
            (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m) * ∑ p, ‖w p‖ ^ 2 ≤
          (C₂ * (b₀ ^ (2 / 3 : ℝ) + b₀) * ∑ p, ‖w p‖ ^ 2) *
            (gridTime g (j + 1) - gridTime g j) := by
        have h4 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb2 (mul_nonneg hC₂.le (hΔ0 j))) hw0
        exact h4.trans (le_of_eq (by ring))
      simp only [hB]
      cases adj
      · exact (hbr'.1 w).trans hfin
      · exact (hbr'.2 w).trans hfin
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, hgrid.2.2.2.2.1 n, hsn, hσsq, hσ2]
    ring
  have hVB : V ≤ u ^ (2 * B₀ + 2) := by
    have h4 := pow_le_pow_left₀ hL0.le hlB 2
    rw [← hVdef, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le] at h4
    refine h4.trans (le_of_eq ?_)
    push_cast
    ring_nf
  have hPd : ∀ b0, (gridMeasure P).real (Ed b0) ≤ u ^ (-(DS + 1)) := by
    intro b0
    have h4 := grid_dilation (Site L) n Ωs P g γ xb σ lam (Site L) (B b0) hγ hσ0 hlam0
      (hBm b0) (fun ω w => hbrB b0 false ω w) (fun ω w => hbrB b0 true ω w)
    rw [← hEd b0, hcard] at h4
    refine h4.trans ?_
    have e1 : Real.exp (-lam ^ 2 / (2 * σ ^ 2)) = u ^ (-Nn) := by
      rw [hσsq, hlamsq, Real.rpow_def_of_pos hu0]
      congr 1
      field_simp
    rw [e1]
    have h5 : V * u ^ (-Nn) ≤ u ^ (-(DS + 1)) * u ^ (-2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hVB (Real.rpow_nonneg hu0.le _)).trans (le_of_eq ?_)
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0, hNn]
      ring_nf
    have h6 : 2 * u ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hu0.le, Real.rpow_two, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    calc 2 * V * u ^ (-Nn) = 2 * (V * u ^ (-Nn)) := by ring
      _ ≤ 2 * (u ^ (-(DS + 1)) * u ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = u ^ (-(DS + 1)) * (2 * u ^ (-2 : ℝ)) := by ring
      _ ≤ u ^ (-(DS + 1)) * 1 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-(DS + 1)) := mul_one _
  -- the pathwise inclusion
  have hsub : {ω : GridSpace (Site L) n Ωs | n < edgeStop E u γ 𝔟 c ρ m g ω ∧
      ¬ ∀ Xo : RespData L → Matrix (Site L) (Site L) ℂ,
        (Xo = (fun d => analyticQ d.G d.β) ∨ Xo = fun d => pNat d) → ∀ r k : ℕ, r ≤ k → k ≤ n →
        3 * s₀ / 8 ≤ gridTime g r → gridTime g k - gridTime g r ≤ s₀ / 2000 + 1 →
        OpNormLe (Xo (edgeDk E u γ ρ m g ω k) -
          refQ (Xo (edgeDk E u γ ρ m g ω r)) (gridTime g k - gridTime g r))
          (𝔟 ^ (-(dExp / 3000)))} ⊆
      Eb ∪ Ec ∪ Eh ∪ Ed true ∪ Ed false := by
    rintro ω ⟨hstop, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hb, hcu⟩, hh⟩, hdQ⟩, hdP⟩ := hnot
    apply hbad
    intro Xo hXo r k hrk hkn hsr htk
    have hnode := (edgeStop_lt_iff E u γ 𝔟 c ρ m g ω n le_rfl).1 hstop
    obtain ⟨b0, rfl⟩ : ∃ b0, Xo = X b0 := by
      rcases hXo with rfl | rfl
      · exact ⟨true, by simp [hXdef]⟩
      · exact ⟨false, by simp [hXdef]⟩
    have hdX : ω ∉ Ed b0 := by
      cases b0
      · exact hdP
      · exact hdQ
    -- the increments
    have hZ : ∀ j < n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ≤
        ‖gridX g (1 / u) (j + 1) ω - gridX g (1 / u) j ω‖ := by
      intro j _
      rw [cleanSplit_gridX g hu0 hγ.le, cleanSplit_gridX g hu0 hγ.le j, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 hγu)
    have hb' : ∀ j < n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ +
        (gridTime g (j + 1) - gridTime g j) < r₁ := by
      intro j hj
      rw [hEb] at hb
      simp only [Set.mem_ofPred_eq, not_exists, not_le] at hb
      have h4 := hb ⟨j, hj⟩
      rw [← gridTime_succ_sub g ⟨j, hj⟩] at h4
      exact lt_of_le_of_lt (add_le_add (hZ j hj) le_rfl) h4
    have hcube : ∑ j ∈ Finset.range n, ‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 <
        V ^ (-(A₁ + 3) - 1) / C₁ := by
      rw [hEc] at hcu
      simp only [Set.mem_ofPred_eq, not_le] at hcu
      refine lt_of_le_of_lt (Finset.sum_le_sum fun j hj => ?_) hcu
      exact pow_le_pow_left₀ (norm_nonneg _) (hZ j (Finset.mem_range.1 hj)) 3
    obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℝ, R = fun j => C₁ * V ^ A₁ *
        (‖gridX g γ (j + 1) ω - gridX g γ j ω‖ ^ 3 +
          (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
    have hR0 : ∀ j, 0 ≤ R j := fun j => by
      rw [hRdef]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hV0.le _))
        (add_nonneg (by positivity) (Real.rpow_nonneg (hΔ0 j) _))
    have hrem : ∑ j ∈ Finset.range k, R j ≤ 2 * V ^ (-4 : ℝ) := by
      have hT7 : g.time (Fin.last n) ≤ 7 * Real.log u := by linarith
      have h4 := typicalImproveSteps_remSum g (C₁ := C₁) (A₁ := A₁ + 3) (𝔪 := u) (V := V) hC₁ hu7
        hV8 hT7 (hmesh' _ (by linarith))
        (fun j => ‖gridX g γ (j + 1) ω - gridX g γ j ω‖) (fun j => norm_nonneg _) hcube hkn
      have e1 : V ^ A₁ = V ^ (-3 : ℝ) * V ^ (A₁ + 3) := by
        rw [← Real.rpow_add hV0]; ring_nf
      have e2 : V ^ (-3 : ℝ) * (2 * V⁻¹) = 2 * V ^ (-4 : ℝ) := by
        rw [show (-4 : ℝ) = -3 + -1 by norm_num, Real.rpow_add hV0, Real.rpow_neg_one]
        ring
      have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hV0.le (-3 : ℝ))
      rw [e2, Finset.mul_sum] at h5
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h5
      rw [hRdef, e1]
      ring
    have hbox : ∀ j < n, boxInd xb (drawAt ω j) * Real.sqrt (g.stepVarN γ j) =
        Real.sqrt (g.stepVarN γ j) := by
      intro j hj
      by_cases hv : Real.sqrt (g.stepVarN γ j) = 0
      · rw [hv, mul_zero]
      have hv0 : 0 < Real.sqrt (g.stepVarN γ j) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
      have hbx : boxInd xb (drawAt ω j) = 1 := by
        suffices hall : ∀ y, |drawAt ω j y| ≤ xb by
          simp only [boxInd, hall, implies_true, ite_true]
        intro y
        have hZj := gridX_succ_sub g γ j hj ω
        have hy : |Real.sqrt (g.stepVarN γ j) * drawAt ω j y| < r₁ := by
          have h4 := norm_le_pi_norm (gridX g γ (j + 1) ω - gridX g γ j ω) y
          have h5 := hb' j hj
          rw [hZj, Real.norm_eq_abs] at h4
          rw [hZj] at h5
          linarith [hΔ0 j]
        rw [abs_mul, abs_of_pos hv0] at hy
        have hy' : |drawAt ω j y| ≤ r₁ * (Real.sqrt (g.stepVarN γ j))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hv0]
          linarith
        refine hy'.trans ?_
        rw [hxb]
        have hr : 0 ≤ r₁ := (mul_nonneg hv0.le (abs_nonneg _)).trans hy.le
        exact Finset.single_le_sum (f := fun i => r₁ * (Real.sqrt (g.stepVarN γ i))⁻¹)
          (fun i _ => mul_nonneg hr (inv_nonneg.2 (Real.sqrt_nonneg _))) (Finset.mem_range.2 hj)
      rw [hbx, one_mul]
    -- the nodes
    have hst := fun j (hj : j ≤ n) =>
      cleanSplit_state (u := u) (p := (gridX g γ j ω, gridTime g j)) hu0 hγ hY (hnode j hj).1.2.1
    have hfix : ∀ j ≤ n, (contStep E γ ρ (gridX g γ j ω, gridTime g j)
        ((rootPath E γ ρ m g ω j).getD 0)).getD 0 = (rootPath E γ ρ m g ω j).getD 0 := by
      intro j hj
      exact (hbranch u γ 𝔟 huN L E m h (gridX g γ j ω, gridTime g j) _ (hs0 j) (hsL j)
        (hnode j hj).1.2).2.1
    have hεj : ∀ j ≤ n,
        (edgeDk E u γ ρ m g ω j).J 0 / (edgeDk E u γ ρ m g ω j).m ≤ b₀ := by
      intro j hj
      have h4 := (hnodeb u γ 𝔟 huS L E m h n Ωs g hgl ω j (hs₀ ▸ hsT j) (hnode j hj)).1
      rwa [← hs₀, ← hb₀] at h4
    have hlinX : ∀ j ≤ n, ∀ y, B b0 j y ω = comparisonStep_lin
        (comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j) y := by
      intro j hj y
      rw [(hBdef b0 j y ω).1 (hnode j hj)]
      unfold comparisonStep_linProc
      exact ite_eq_left (hnode j hj).1
    have hquadX : ∀ j ≤ n, ∀ a b, comparisonStep_quadProc E u γ c ρ m g (X b0) j a b ω =
        comparisonStep_quad
          (comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω j).getD 0))
          (gridX g γ j ω, gridTime g j) a b := by
      intro j hj a b
      unfold comparisonStep_quadProc
      exact ite_eq_left (hnode j hj).1
    have hQexp : ∀ y : ℝ, 3 * s₀ / 8 ≤ y → Real.exp (-y) ≤ 3 / 8 * min 1 c := by
      intro y hy
      have h4 := hQnum x hxx2
      have h5 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
      have h6 : Real.exp (-y) ≤ Real.exp (-(3 * dExp / 8 * x)) :=
        Real.exp_le_exp.2 (by rw [hs₀x] at hy; linarith)
      have h7 : 8 / (3 * min 1 c) * Real.exp (-(3 * dExp / 8 * x)) ≤ 1 := by
        refine le_trans ?_ h4
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact le_mul_of_one_le_right (by positivity) h5
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h7
      linarith
    obtain ⟨K, rfl⟩ : ∃ K, k = r + K := ⟨k - r, by omega⟩
    have hjn : ∀ i < K, r + i < n := fun i hi => by omega
    have hcore := cleanSplit_window_core (l := L) g (γ := γ) (x₀ := xb) (lam := lam) (Dv := Dv)
      (fun j => X b0 (edgeDk E u γ ρ m g ω j))
      (fun j => genM γ (comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω j).getD 0))
        (gridX g γ j ω, gridTime g j))
      (fun j y => B b0 j y ω)
      (fun j a b => comparisonStep_quadProc E u γ c ρ m g (X b0) j a b ω)
      (fun j => drawAt ω j) (fun j => gridX g γ j ω) R (r := r) (K := K)
      (by rw [hcard]; exact hmesh' 5 (by linarith))
      (fun i hi => cleanSplit_Xnorm (ν := (rootPath E γ ρ m g ω (r + i)).getD 0)
        (p := (gridX g γ (r + i) ω, gridTime g (r + i))) hc hu0 h (hs0 _)
        (hnode (r + i) (by omega)).1.2
        (hQexp _ (hsr.trans (hsmono (Nat.le_add_right r i)))) (X b0) (hXor b0))
      (fun i hi => gridX_succ_sub g γ (r + i) (hjn i hi) ω)
      (fun i hi => hbox (r + i) (hjn i hi))
      (fun i hi a b => by
        have hj := hjn i hi
        have hball : ‖gridX g γ (r + i + 1) ω - gridX g γ (r + i) ω‖ +
            (gridTime g (r + i + 1) - gridTime g (r + i)) < 1 / C₁ * V ^ (-A₁) := by
          refine lt_of_lt_of_le (hb' (r + i) hj) ?_
          rw [hr₁]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith))
            (by positivity)
        rw [hVdef] at hball
        have h5 := ((hstepX u γ 𝔟 huE L E m h n Ωs g hgl ω (r + i) hj
          (hnode (r + i) hj.le).1) hball).2 (X b0) (hXor b0) a b
        simp only [hlinX (r + i) hj.le, hquadX (r + i) hj.le, hRdef]
        rw [hVdef]
        exact h5)
      (by
        refine le_trans ?_ (hcard ▸ hrem)
        rw [Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => hR0 j))
      (fun i hi => by
        have hj := hjn i hi
        have h4 := hdrift u γ 𝔟 huD L E m h (gridX g γ (r + i) ω, gridTime g (r + i))
          ((rootPath E γ ρ m g ω (r + i)).getD 0) (hs0 _) (hsL _) (hnode (r + i) hj.le).1.2
        have hε1 := (hεj (r + i) hj.le).trans hb₀1
        have h5 : OpNormLe (genM γ (comparisonNode_fn E u γ m.im ρ (X b0)
              ((rootPath E γ ρ m g ω (r + i)).getD 0)) (gridX g γ (r + i) ω, gridTime g (r + i)) -
            (-(comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω (r + i)).getD 0)
                (gridX g γ (r + i) ω, gridTime g (r + i))) +
              comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω (r + i)).getD 0)
                  (gridX g γ (r + i) ω, gridTime g (r + i)) *
                comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω (r + i)).getD 0)
                  (gridX g γ (r + i) ω, gridTime g (r + i))))
            (C₃ * (1 + Real.log u) * Real.sqrt
              ((edgeDk E u γ ρ m g ω (r + i)).J 0 / (edgeDk E u γ ρ m g ω (r + i)).m)) :=
          h4 hε1 (X b0) (hXor b0)
        have hF : comparisonNode_fn E u γ m.im ρ (X b0) ((rootPath E γ ρ m g ω (r + i)).getD 0)
            (gridX g γ (r + i) ω, gridTime g (r + i)) = X b0 (edgeDk E u γ ρ m g ω (r + i)) := by
          unfold comparisonNode_fn edgeDk
          rw [hfix (r + i) hj.le]
        rw [hF] at h5
        have h6 : 0 ≤ C₃ * (1 + Real.log u) * Real.sqrt
            ((edgeDk E u γ ρ m g ω (r + i)).J 0 / (edgeDk E u γ ρ m g ω (r + i)).m) :=
          mul_nonneg (mul_nonneg hC₃.le (by linarith)) (Real.sqrt_nonneg _)
        refine ((lateSmoothSteps_opNormLe_iff h6).1 h5).trans ?_
        rw [hDv]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hεj (r + i) hj.le))
          (mul_nonneg hC₃.le (by linarith)))
      (fun j hj => by
        rw [← lateSmoothSteps_opNormLe_iff hlam0]
        refine cleanSplit_op_of_unit fun w hw => ?_
        by_contra hlt
        exact hdX (by rw [hEd]; exact ⟨j, hj.trans hkn, w, hw, (not_le.mp hlt).le⟩))
      (fun a b j hj => by
        rw [hcard]
        have hlt : ∀ q, |∑ i ∈ Finset.range j, g.stepVarN γ i *
            (drawAt ω i ⬝ᵥ (Hf q i ω *ᵥ drawAt ω i) - Matrix.trace (Hf q i ω))| <
            V ^ (-4 : ℝ) := by
          intro q
          by_contra hge
          exact hh (by rw [hEh]; exact ⟨q, j, hj.trans hkn, not_lt.mp hge⟩)
        have hre := hlt (b0, true, a, b)
        have him := hlt (b0, false, a, b)
        obtain ⟨Hq, hHq⟩ : ∃ Hq : ℕ → Matrix (Site L) (Site L) ℂ,
            Hq = fun i => comparisonStep_quadProc E u γ c ρ m g (X b0) i a b ω := ⟨_, rfl⟩
        have eH : ∀ (b1 : Bool) i, Hf (b0, b1, a, b) i ω =
            (Hq i).map (if b1 = true then Complex.re else Complex.im) := fun b1 i => by
          rw [hHf, hHq]
        simp only [eH, ite_true, Bool.false_eq_true, ite_false] at hre him
        have hz' : ∀ i, comparisonStep_quadProc E u γ c ρ m g (X b0) i a b ω = Hq i := fun i => by
          rw [hHq]
        simp only [hz']
        obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ∑ i ∈ Finset.range j, ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
            ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ (Hq i *ᵥ fun y => (drawAt ω i y : ℂ)) -
              (Hq i).trace) := ⟨_, rfl⟩
        rw [← hz]
        have ezr : z.re = (1 / 2) * ∑ i ∈ Finset.range j, g.stepVarN γ i *
            (drawAt ω i ⬝ᵥ ((Hq i).map Complex.re *ᵥ drawAt ω i) -
              Matrix.trace ((Hq i).map Complex.re)) := by
          rw [hz, Complex.re_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.re_ofReal_mul, cleanSplit_re_quad]
          ring
        have ezi : z.im = (1 / 2) * ∑ i ∈ Finset.range j, g.stepVarN γ i *
            (drawAt ω i ⬝ᵥ ((Hq i).map Complex.im *ᵥ drawAt ω i) -
              Matrix.trace ((Hq i).map Complex.im)) := by
          rw [hz, Complex.im_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.im_ofReal_mul, cleanSplit_im_quad]
          ring
        refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
        rw [ezr, ezi, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith)
    -- the count
    have ht0 : 0 ≤ gridTime g (r + K) - gridTime g r := by
      linarith [hsmono (Nat.le_add_right r K)]
    have h4 := hnum x (gridTime g (r + K) - gridTime g r) lam Dv (V ^ (-3 : ℝ)) hxx1 ht0
      (by rw [← hs₀x]; exact htk) hlam0 hlamx hDv0 hDvx (Real.rpow_nonneg hV0.le _) hW
    have h5 : 𝔟 ^ (-(dExp / 3000)) = Real.exp (-(dExp / 3000 * x)) := by
      rw [Real.rpow_def_of_pos h𝔟0, ← hx]; ring_nf
    refine (lateSmoothSteps_opNormLe_iff (Real.rpow_nonneg h𝔟0.le _)).2 ?_
    rw [h5]
    refine hcore.trans ?_
    rw [hcard]
    exact h4
  have h5u : 5 * u ^ (-(DS + 1)) ≤ u ^ (-DS) := by
    have h4 : u ^ (-(DS + 1)) = u ^ (-DS) * u⁻¹ := by
      rw [neg_add, Real.rpow_add hu0, Real.rpow_neg_one]
    have h6 : 5 * u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]; exact hu5
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hu0.le (-DS))
    rw [h4]
    linarith
  refine (measureReal_mono hsub).trans (le_trans ?_ h5u)
  have u1 := measureReal_union_le (μ := gridMeasure (ι := Site L) P)
    (Eb ∪ Ec ∪ Eh ∪ Ed true) (Ed false)
  have u2 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) (Eb ∪ Ec ∪ Eh) (Ed true)
  have u3 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) (Eb ∪ Ec) Eh
  have u4 := measureReal_union_le (μ := gridMeasure (ι := Site L) P) Eb Ec
  linarith [hPd true, hPd false]

end AndersonEdge
