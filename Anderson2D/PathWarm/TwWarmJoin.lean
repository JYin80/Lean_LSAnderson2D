module

public import Anderson2D.PathWarm.TwStart
public import Anderson2D.PathWarm.TwWarmStmt
public import Anderson2D.Stage.RowExpStart
public import Anderson2D.Stage.RowNode
public import Anderson2D.Stage.PassDiagPath
public import Anderson2D.Evol.LateSmoothSteps

/-!
# The first join of the transition path

The bounds of Proposition 16 [tw:warm] at the first join `s₀ = d log 𝔟`: the bounds (19.4)
[ts:flow], (19.5) [ts:width], (13.5) [cl:smooth] and (14.3) [wa:spatial] of a successful first
proposal of Proposition 15 [ts:clean], carried through the first correction of Proposition 9
[co:jump].
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Norms -/

/-- `‖x‖_{p,c} ≥ 0`. -/
private theorem twj_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Comparison of two counting-vector norms from a pointwise bound of the terms. -/
private theorem twj_wNorm_cmp {p : ℝ} (hp : 0 < p) {c c' : Site l → ℝ} {k : ℝ} (hk : 0 ≤ k)
    {u v : Site l → ℂ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a)
    (h : ∀ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p ≤ k ^ p * (c a ^ (1 - p / 2) * ‖u a‖ ^ p)) :
    wNorm p c' v ≤ k * wNorm p c u := by
  unfold wNorm
  have hS : 0 ≤ ∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hS' : 0 ≤ ∑ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p := Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc' a).le _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (∑ a, c' a ^ (1 - p / 2) * ‖v a‖ ^ p) ^ (1 / p)
      ≤ (k ^ p * ∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow hS' ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => h a
    _ = k * (∑ a, c a ^ (1 - p / 2) * ‖u a‖ ^ p) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hk _) hS, ← Real.rpow_mul hk,
          mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Minkowski's inequality for `‖·‖_{4,c}`. -/
private theorem twj_wNorm_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    (u v : Site l → ℂ) : wNorm 4 c (u + v) ≤ wNorm 4 c u + wNorm 4 c v := by
  have e : ∀ x : Site l → ℂ, wNorm 4 c x =
      (∑ a, |c a ^ (-(1 / 4) : ℝ) * ‖x a‖| ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := fun x => by
    unfold wNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 := Real.rpow_nonneg (hc a).le (-(1 / 4) : ℝ)
    rw [abs_of_nonneg (mul_nonneg h0 (norm_nonneg _)), Real.mul_rpow h0 (norm_nonneg _),
      ← Real.rpow_mul (hc a).le]
    norm_num
  have h := Real.Lp_add_le Finset.univ (fun a => c a ^ (-(1 / 4) : ℝ) * ‖u a‖)
    (fun a => c a ^ (-(1 / 4) : ℝ) * ‖v a‖) (p := 4) (by norm_num)
  rw [e, e, e]
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    Real.rpow_nonneg (abs_nonneg _) _) ?_ (by norm_num)) h
  refine Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
  have h0 := Real.rpow_nonneg (hc a).le (-(1 / 4) : ℝ)
  rw [abs_of_nonneg (mul_nonneg h0 (norm_nonneg _)), ← mul_add,
    abs_of_nonneg (mul_nonneg h0 (by positivity))]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h0

/-- The mixed bound is monotone. -/
private theorem twj_mix_mono {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : MixLe c M s) (hst : s ≤ t) : MixLe c M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (twj_wNorm_nonneg _ hc _))

/-- The mixed bound of a sum. -/
private theorem twj_mix_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : MixLe c M s) (h' : MixLe c N t) :
    MixLe c (M + N) (s + t) := fun x => by
  rw [add_mulVec, add_mul]
  exact (twj_wNorm_add hc _ _).trans (add_le_add (h x) (h' x))

/-- A mixed bound is nonnegative. -/
private theorem twj_mix_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 < c a)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) : 0 ≤ t := by
  have h1 := (twj_wNorm_nonneg 4 hc _).trans (h fun _ => 1)
  refine nonneg_of_mul_nonneg_left h1 ?_
  refine Real.rpow_pos_of_pos (Finset.sum_pos (fun a _ => ?_) Finset.univ_nonempty) _
  have := Real.rpow_pos_of_pos (hc a) (1 - 4 / 3 / 2 : ℝ)
  simpa using this

/-- The mixed bound in comparable masses `c ≤ 2c⁺`, with a factor `4`. -/
private theorem twj_mix_mass {c c' : Site l → ℝ} (hc : ∀ a, 0 < c a) (hc' : ∀ a, 0 < c' a)
    (h2 : ∀ a, c a ≤ 2 * c' a) {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : MixLe c M t) :
    MixLe c' M (4 * t) := fun x => by
  have ht := twj_mix_nonneg hc h
  have h4 : wNorm 4 c' (M *ᵥ x) ≤ 2 * wNorm 4 c (M *ᵥ x) := by
    refine twj_wNorm_cmp (by norm_num) (by norm_num) hc hc' fun a => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    rw [show (1 - (4 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
      show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num, ← div_eq_mul_inv, le_div_iff₀ (hc a),
      inv_mul_le_iff₀ (hc' a)]
    linarith [h2 a, hc' a]
  have h43 : wNorm (4 / 3) c x ≤ 2 * wNorm (4 / 3) c' x := by
    refine twj_wNorm_cmp (by norm_num) (by norm_num) hc' hc fun a => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have e1 : c a ^ (1 - (4 / 3 : ℝ) / 2) ≤ (2 * c' a) ^ (1 - (4 / 3 : ℝ) / 2) :=
      Real.rpow_le_rpow (hc a).le (h2 a) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (hc' a).le] at e1
    refine e1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hc' a).le _))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc _ ≤ 2 * wNorm 4 c (M *ᵥ x) := h4
    _ ≤ 2 * (t * wNorm (4 / 3) c x) := by linarith [h x]
    _ ≤ 2 * (t * (2 * wNorm (4 / 3) c' x)) := by
        have := mul_le_mul_of_nonneg_left h43 ht
        linarith
    _ = _ := by ring

/-- `‖f‖_{L²(c)} = (Σ c f²)^{1/2}`. -/
private theorem twj_field_two (c : Site l → ℝ) (f : Site l → ℝ) :
    fieldNorm 2 c f = Real.sqrt (∑ x, c x * f x ^ 2) := by
  unfold fieldNorm
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.rpow_two, sq_abs]

/-- `‖f‖_{L¹(c)} = Σ c|f|`. -/
private theorem twj_field_one (c : Site l → ℝ) (f : Site l → ℝ) :
    fieldNorm 1 c f = ∑ x, c x * |f x| := by
  simp [fieldNorm]

/-- Minkowski's inequality in `L²(c)`. -/
private theorem twj_field_add {c : Site l → ℝ} (hc : ∀ a, 0 < c a) (f g : Site l → ℝ) :
    fieldNorm 2 c (f + g) ≤ fieldNorm 2 c f + fieldNorm 2 c g := by
  have e : ∀ f : Site l → ℝ, fieldNorm 2 c f =
      (∑ a, |Real.sqrt (c a) * f a| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun f => by
    unfold fieldNorm
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.rpow_two, mul_pow,
      Real.sq_sqrt (hc a).le]
  have h := Real.Lp_add_le Finset.univ (fun a => Real.sqrt (c a) * f a)
    (fun a => Real.sqrt (c a) * g a) (p := 2) (by norm_num)
  rw [e, e, e]
  simpa only [Pi.add_apply, mul_add] using h

/-- (13.5) [cl:smooth] gives the smoothing line of (14.2) [wa:ordinary]:
`‖𝒫f‖_{L²(c)} ≤ C_t‖f‖_{L¹(c)} + t‖f‖_{L²(c)}`, by duality for the self-adjoint part `𝒯`. -/
theorem twWarmJoin_smooth {d : RespData l} (hc : ∀ a, 0 < d.mass a) {Ct t : ℝ}
    (h : SmoothSplit d Ct t) (f : Site l → ℝ) :
    fieldNorm 2 d.mass (pKer d *ᵥ f) ≤ Ct * fieldNorm 1 d.mass f + t * fieldNorm 2 d.mass f := by
  obtain ⟨T, R, e, hP, -, hTs, -, hT, hR, he, het⟩ := h
  have hq : 0 ≤ opNorm (analyticQ d.G d.β) := tsEvent_opNorm_nonneg _
  have hsplit : pKer d *ᵥ f = T *ᵥ f + R *ᵥ f := by
    rw [← add_mulVec]
    congr 1
    ext a b
    exact hP a b
  have hF : 0 ≤ fieldNorm 2 d.mass f := by rw [twj_field_two]; exact Real.sqrt_nonneg _
  have h1 : fieldNorm 2 d.mass (T *ᵥ f) ≤ Ct * fieldNorm 1 d.mass f := by
    set g := T *ᵥ f with hg
    have hS : 0 ≤ ∑ x, d.mass x * g x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hc x).le (sq_nonneg _)
    have e1 : ∑ x, d.mass x * g x ^ 2 = ∑ b, d.mass b * f b * (T *ᵥ g) b := by
      have : ∀ x, d.mass x * g x ^ 2 = ∑ b, d.mass x * T x b * f b * g x := fun x => by
        have e0 : d.mass x * g x ^ 2 = d.mass x * (T *ᵥ f) x * g x := by rw [← hg]; ring
        rw [e0]
        simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hTs x b]
      ring
    have e2 : ∑ x, d.mass x * g x ^ 2 ≤
        (Ct * ∑ b, d.mass b * |f b|) * Real.sqrt (∑ x, d.mass x * g x ^ 2) := by
      calc _ = ∑ b, d.mass b * f b * (T *ᵥ g) b := e1
        _ ≤ ∑ b, d.mass b * |f b| * (Ct * Real.sqrt (∑ x, d.mass x * g x ^ 2)) := by
            refine Finset.sum_le_sum fun b _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (hc b)]
            exact mul_le_mul_of_nonneg_left (hT g b)
              (mul_nonneg (hc b).le (abs_nonneg _))
        _ = _ := by rw [← Finset.sum_mul]; ring
    rw [twj_field_two, twj_field_one]
    rcases (Real.sqrt_nonneg (∑ x, d.mass x * g x ^ 2)).eq_or_lt with h0 | h0
    · rw [← h0]
      have hz : ∀ b, 0 ≤ Ct * Real.sqrt (∑ x, d.mass x * f x ^ 2) := fun b =>
        (abs_nonneg _).trans (hT f b)
      rcases le_or_gt 0 Ct with hC | hC
      · exact mul_nonneg hC (Finset.sum_nonneg fun b _ => mul_nonneg (hc b).le (abs_nonneg _))
      · have h3 : Real.sqrt (∑ x, d.mass x * f x ^ 2) = 0 :=
          le_antisymm (by nlinarith [hz 0]) (Real.sqrt_nonneg _)
        have h4 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun x _ =>
          mul_nonneg (hc x).le (sq_nonneg _))).1 h3
        have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
          mul_nonneg (hc x).le (sq_nonneg _)).1 h4
        have h6 : ∀ b, f b = 0 := fun b => by
          have := (mul_eq_zero.1 (h5 b (Finset.mem_univ b))).resolve_left (hc b).ne'
          exact pow_eq_zero_iff two_ne_zero |>.1 this
        simp [h6]
    · refine le_of_mul_le_mul_right ?_ h0
      rwa [Real.mul_self_sqrt hS]
  have h2 : fieldNorm 2 d.mass (R *ᵥ f) ≤ e * fieldNorm 2 d.mass f := by
    rw [twj_field_two, twj_field_two]
    refine (Real.sqrt_le_sqrt (hR f)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he]
  rw [hsplit]
  refine (twj_field_add hc _ _).trans ?_
  have h3 : e * fieldNorm 2 d.mass f ≤ t * fieldNorm 2 d.mass f :=
    mul_le_mul_of_nonneg_right (by linarith) hF
  linarith

/-! ### Sizes at the first join -/

/-- `𝔟^{−e} ≤ ε` for large `𝔪` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem twj_small (Ab e ε : ℝ) (hAb : 1 ≤ Ab) (he : 0 < e) (hε : 0 < ε) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → 𝔟 ^ (-e) ≤ ε := by
  refine ⟨(ε⁻¹ ^ (1 / e)) ^ Ab, fun 𝔪 𝔟 h𝔪 h𝔟 hmb => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  have h0 : 0 ≤ ε⁻¹ ^ (1 / e) := Real.rpow_nonneg (inv_nonneg.2 hε.le) _
  have h1 : ε⁻¹ ^ (1 / e) ≤ 𝔟 := (Real.rpow_le_rpow_iff h0 h𝔟.le hAb0).1 (h𝔪.trans hmb)
  have h2 := Real.rpow_le_rpow h0 h1 he.le
  rw [← Real.rpow_mul (inv_nonneg.2 hε.le), one_div_mul_cancel he.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le]
  exact (inv_anti₀ (inv_pos.2 hε) h2).trans_eq (inv_inv ε)

/-- `𝔪^{−p} ≤ 2𝔟^{−p}` for `𝔟 ≤ 2𝔪` and `0 ≤ p ≤ 1`. -/
private theorem twj_neg {𝔪 𝔟 p : ℝ} (h𝔟 : 0 < 𝔟) (h2 : 𝔟 ≤ 2 * 𝔪) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    𝔪 ^ (-p) ≤ 2 * 𝔟 ^ (-p) := by
  have h𝔪 : 0 < 𝔪 := by linarith
  have h1 : 𝔟 ^ p ≤ 2 * 𝔪 ^ p := by
    refine (Real.rpow_le_rpow h𝔟.le h2 hp0).trans ?_
    rw [Real.mul_rpow (by norm_num) h𝔪.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h𝔪.le _)
    calc (2 : ℝ) ^ p ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  rw [Real.rpow_neg h𝔪.le, Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos h𝔪 _) (Real.rpow_pos_of_pos h𝔟 _)]
  linarith

/-- The sizes at `s₀ = d log 𝔟` of (19.4) [ts:flow], (19.5) [ts:width] and of the losses
`ξ = 𝔟^{−b_j}`, `t_*` of Proposition 9 [co:jump] against the caps (20.1) [tw:caps]. -/
private theorem twj_sizes (c C₀ Ab Bs ϑ₁ ϑ : ℝ) (hc : 0 < c) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hBs : 0 < Bs) (hϑ : 0 < ϑ) (hϑ₁ : 2 * ϑ ≤ ϑ₁) (hϑj : 2 * ϑ ≤ bjExp) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 Y : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    c ≤ Y → Y ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ s₀ A Bf : ℝ, s₀ = dExp * Real.log 𝔟 → A = twA 𝔪 𝔟 s₀ s₀ → Bf = twBflat Bs 𝔪 𝔟 s₀ s₀ →
    (1 < 𝔟 ∧ 1 ≤ Real.log 𝔪 ∧ s₀ < 31 * Real.log 𝔪 ∧ capLen 𝔟 s₀ s₀ = 𝔟 ^ dExp) ∧
    (0 ≤ tStar 𝔟 ∧ tStar 𝔟 ≤ 1 / 16 ∧ 0 < 𝔟 ^ (-bjExp) ∧ 𝔟 ^ (-bjExp) ≤ 1 / 16) ∧
    (𝔪 ^ (-(0.45 : ℝ)) + 2 * tStar 𝔟 ≤ 𝔟 ^ (-ϑ) ∧ 𝔟 ^ (-ϑ) ≤ 1 / 2 ∧
      𝔪 ^ (-(0.45 : ℝ)) ≤ 1 / 16 ∧ 𝔪 ^ (-(0.19 : ℝ)) ≤ 1 ∧
      𝔪 ^ (-(0.19 : ℝ)) + 2 * 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-ϑ) ∧
      𝔟 ^ (-ϑ₁) + 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-ϑ)) ∧
    (𝔟 ^ (-(dExp / 4000)) + 𝔟 ^ (-bjExp) ≤ 1 / 4 ∧
      4 * (𝔟 ^ (-(dExp / 4000)) + 𝔟 ^ (-bjExp)) ≤ 𝔟 ^ (-(dExp / 10000))) ∧
    (𝔟 ^ (0.0032 : ℝ) * Real.exp (7 * s₀) ≤ 𝔟 ^ (0.0033 : ℝ) ∧
      16 * 𝔟 ^ (0.0033 : ℝ) + 8 * (𝔟 ^ (-bjExp) * A) ^ 4 ≤ Bf ∧ 0 ≤ A) ∧
    (4 * 𝔪 ^ (0.334 : ℝ) + 𝔟 ^ (-bjExp) * A ^ 2 ≤ A ^ 2 ∧
      (4 * 𝔪 ^ (0.334 : ℝ) + 𝔟 ^ (-bjExp) * A ^ 2) +
        (2 * 𝔪 ^ (0.445 : ℝ) + 𝔟 ^ (-bjExp) * A ^ 2) ≤ 𝔪 ^ (0.461 : ℝ) ∧
      2 * 𝔪 ^ (0.445 : ℝ) + 𝔟 ^ (-bjExp) * A ^ 2 ≤ 𝔟 ^ aExp * A ^ 2) ∧
    Bf ≤ 𝔪 / Y * 𝔟 ^ (-(dExp / 12)) ∧ twB Bs 𝔪 𝔟 s₀ s₀ / (𝔪 / Y) ≤ 𝔪 ^ (-(0.069 : ℝ)) := by
  have hd : dExp = 1 / 10 ^ 10 := by norm_num [dExp]
  have ha : aExp = 1 / 3200000000 := by norm_num [aExp]
  have hj : bjExp = 1 / 320000 := by norm_num [bjExp]
  obtain ⟨M₁, h₁⟩ := tw_capHyp c C₀ Ab Bs hc hC₀ hAb hBs
  obtain ⟨M₂, h₂⟩ := tw_margin c C₀ Ab Bs hc hC₀ hAb hBs
  obtain ⟨M₃, h₃⟩ := twj_small Ab ϑ (1 / 4) hAb hϑ (by norm_num)
  obtain ⟨M₄, h₄⟩ := twj_small Ab (dExp / 4000 - dExp / 10000) (1 / 8) hAb
    (by rw [hd]; norm_num) (by norm_num)
  obtain ⟨M₅, h₅⟩ := twj_small Ab (dExp / 4000) (1 / 64) hAb (by rw [hd]; norm_num) (by norm_num)
  refine ⟨max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ (Real.exp 1)), ?_, ?_⟩
  · have := Real.add_one_le_exp (1 : ℝ)
    exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  intro 𝔪 𝔟 Y h𝔪 h𝔟 h𝔟2 hmb hcY hYC s₀ A Bf hs₀ hA hBf
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, m5, m6⟩ := h𝔪
  obtain ⟨-, hcap, -⟩ := h₁ 𝔪 𝔟 Y m1 h𝔟 h𝔟2 hmb hcY hYC
  obtain ⟨hB2, hA2, hJ⟩ := h₂ 𝔪 𝔟 Y m2 h𝔟 h𝔟2 hmb hcY hYC
  have h3 := h₃ 𝔪 𝔟 m3 h𝔟 hmb
  have h4 := h₄ 𝔪 𝔟 m4 h𝔟 hmb
  have h5 := h₅ 𝔪 𝔟 m5 h𝔟 hmb
  rw [← hs₀] at hcap hB2 hA2 hJ
  rw [← hBf] at hJ
  rw [← hA] at hA2
  obtain ⟨-, hcap1, -, hcap2⟩ := hcap s₀ le_rfl
  rw [← hA, ← hBf] at hcap1
  rw [← hBf] at hcap2
  have hB3 := (hB2 s₀ (hs₀ ▸ le_rfl)).2
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 m6
  have h𝔪2 : 2 ≤ 𝔪 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔟1 : 1 < 𝔟 := by
    by_contra hcon
    have h1 : 1 ≤ 𝔟 ^ (-ϑ) := by
      rw [Real.rpow_neg h𝔟.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos h𝔟 _)).2
        (Real.rpow_le_one h𝔟.le (not_lt.1 hcon) hϑ.le)
    linarith
  have hmono : ∀ {p q : ℝ}, p ≤ q → 𝔟 ^ p ≤ 𝔟 ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le h
  have hlogb : Real.log 𝔟 ≤ Real.log 𝔪 + 1 := by
    have := Real.log_le_log h𝔟 h𝔟2
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at this
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hϑs : ϑ ≤ 1 / 640000 := by rw [hj] at hϑj; linarith
  have hD0 : 0 < 𝔟 ^ (-ϑ) := Real.rpow_pos_of_pos h𝔟 _
  -- a bound `𝔟^{−2ϑ} ≤ Δ/4`
  have hDD : 𝔟 ^ (-(2 * ϑ)) ≤ 1 / 4 * 𝔟 ^ (-ϑ) := by
    rw [show -(2 * ϑ) = -ϑ + -ϑ by ring, Real.rpow_add h𝔟]
    exact mul_le_mul_of_nonneg_right h3 hD0.le
  have hξ0 : 0 < 𝔟 ^ (-bjExp) := Real.rpow_pos_of_pos h𝔟 _
  have hξD : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(2 * ϑ)) := hmono (by linarith)
  have hTξ : tStar 𝔟 ≤ 𝔟 ^ (-bjExp) := hmono (by norm_num [bjExp, bcExp, kwExp])
  have hT0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟.le _
  have hξ5 : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 4000)) := hmono (by rw [hj, hd]; norm_num)
  have hn1 := twj_neg h𝔟 h𝔟2 (p := 0.45) (by norm_num) (by norm_num)
  have hn2 := twj_neg h𝔟 h𝔟2 (p := 0.19) (by norm_num) (by norm_num)
  have hn3 := twj_neg h𝔟 h𝔟2 (p := 0.9) (by norm_num) (by norm_num)
  have hn4 := twj_neg h𝔟 h𝔟2 (p := 0.126) (by norm_num) (by norm_num)
  have hn5 := twj_neg h𝔟 h𝔟2 (p := 0.015) (by norm_num) (by norm_num)
  have g1 : 𝔟 ^ (-(0.45 : ℝ)) ≤ 𝔟 ^ (-(2 * ϑ)) := hmono (by linarith)
  have g2 : 𝔟 ^ (-(0.19 : ℝ)) ≤ 𝔟 ^ (-(2 * ϑ)) := hmono (by linarith)
  have g3 : 𝔟 ^ (-ϑ₁) ≤ 𝔟 ^ (-(2 * ϑ)) := hmono (by linarith)
  have k1 : 𝔟 ^ (-(0.45 : ℝ)) ≤ 𝔟 ^ (-(dExp / 4000)) := hmono (by rw [hd]; norm_num)
  have k2 : 𝔟 ^ (-(0.19 : ℝ)) ≤ 𝔟 ^ (-(dExp / 4000)) := hmono (by rw [hd]; norm_num)
  have k3 : 𝔟 ^ (-(0.9 : ℝ)) ≤ 𝔟 ^ (-(dExp / 4000)) := hmono (by rw [hd]; norm_num)
  have k4 : 𝔟 ^ (-(0.126 : ℝ)) ≤ 𝔟 ^ (-(dExp / 4000)) := hmono (by rw [hd]; norm_num)
  have k5 : 𝔟 ^ (-(0.015 : ℝ)) ≤ 𝔟 ^ (-(dExp / 4000)) := hmono (by rw [hd]; norm_num)
  have hx : ∀ p q : ℝ, 𝔪 ^ (p + q) = 𝔪 ^ p * 𝔪 ^ q := fun p q => Real.rpow_add h𝔪0 p q
  have x1 : 𝔪 ^ (0.334 : ℝ) = 𝔪 ^ (0.46 : ℝ) * 𝔪 ^ (-(0.126 : ℝ)) := by
    rw [← hx]; norm_num
  have x2 : 𝔪 ^ (0.445 : ℝ) = 𝔪 ^ (0.46 : ℝ) * 𝔪 ^ (-(0.015 : ℝ)) := by
    rw [← hx]; norm_num
  have x3 : 𝔪 ^ (0.46 : ℝ) ≤ 𝔪 ^ (0.461 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
  have hP : 0 < 𝔪 ^ (0.46 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hba0 : 0 < 𝔟 ^ aExp := Real.rpow_pos_of_pos h𝔟 _
  have hba1 : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟1.le (by rw [ha]; norm_num)
  have hAv : A = 𝔪 ^ (0.23 : ℝ) + 𝔟 ^ aExp := by
    rw [hA]; unfold twA; simp
  have h23 : 0 < 𝔪 ^ (0.23 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hA0 : 0 ≤ A := by rw [hAv]; positivity
  have hba2 : 𝔟 ^ aExp ≤ 𝔪 ^ (0.23 : ℝ) := by
    have e1 : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [h𝔟2, h𝔪2]
    refine (Real.rpow_le_rpow h𝔟.le e1 (by rw [ha]; norm_num)).trans ?_
    rw [← Real.rpow_mul h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by rw [ha]; norm_num)
  have hA4 : A ^ 2 ≤ 4 * 𝔪 ^ (0.46 : ℝ) := by
    have e1 : 𝔪 ^ (0.46 : ℝ) = 𝔪 ^ (0.23 : ℝ) * 𝔪 ^ (0.23 : ℝ) := by rw [← hx]; norm_num
    have e2 : A ≤ 2 * 𝔪 ^ (0.23 : ℝ) := by linarith only [hAv, hba2]
    have e3 := pow_le_pow_left₀ hA0 e2 2
    rw [e1]
    linarith only [e3]
  have hB0 : 0 ≤ Bf := (mul_nonneg hξ0.le (pow_nonneg hA0 4)).trans hcap1
  set ξ := 𝔟 ^ (-bjExp) with hξ
  have hξ16 : ξ ≤ 1 / 64 := hξ5.trans h5
  have p3 : 𝔪 ^ (-(0.9 : ℝ)) ≤ 1 / 32 := by linarith only [hn3, k3, h5]
  have p4 : 𝔪 ^ (-(0.126 : ℝ)) ≤ 1 / 32 := by linarith only [hn4, k4, h5]
  have p5 : 𝔪 ^ (-(0.015 : ℝ)) ≤ 1 / 32 := by linarith only [hn5, k5, h5]
  refine ⟨⟨h𝔟1, hΛ, ?_, ?_⟩, ⟨hT0, by linarith only [hTξ, hξ16], hξ0, by linarith only [hξ16]⟩,
    ⟨by linarith only [hn1, g1, hTξ, hξD, hDD], by linarith only [h3],
      by linarith only [hn1, k1, h5], by linarith only [hn2, k2, h5],
      by linarith only [hn2, g2, hξD, hDD], by linarith only [g3, hξD, hDD, hD0]⟩,
    ⟨by linarith only [h5, hξ16], ?_⟩, ⟨?_, ?_, hA0⟩, ⟨?_, ?_, ?_⟩, hcap2, hB3⟩
  · rw [hs₀, hd]
    linarith only [Real.log_pos h𝔟1, hlogb, hΛ]
  · unfold capLen
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    exact max_eq_right (Real.one_le_rpow h𝔟1.le (by rw [hd]; norm_num))
  · have e1 : 𝔟 ^ (-(dExp / 4000)) =
        𝔟 ^ (-(dExp / 4000 - dExp / 10000)) * 𝔟 ^ (-(dExp / 10000)) := by
      rw [← Real.rpow_add h𝔟]; congr 1; ring
    have e2 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h𝔟.le (-(dExp / 10000)))
    rw [← e1] at e2
    linarith only [e2, hξ5]
  · have e1 : Real.exp (7 * s₀) = 𝔟 ^ (7 * dExp) := by
      rw [Real.rpow_def_of_pos h𝔟, hs₀]; congr 1; ring
    rw [e1, ← Real.rpow_add h𝔟]
    exact hmono (by rw [hd]; norm_num)
  · have e1 : 𝔪 ^ (-(0.9 : ℝ)) * Bf ≤ 1 / 32 * Bf :=
      mul_le_mul_of_nonneg_right p3 hB0
    have e2 : (ξ * A) ^ 4 = ξ ^ 3 * (ξ * A ^ 4) := by ring
    have e3 : ξ ^ 3 ≤ 1 / 16 := by
      have := pow_le_pow_left₀ hξ0.le hξ16 3
      linarith [show (1 / 64 : ℝ) ^ 3 ≤ 1 / 16 by norm_num]
    have e4 : ξ ^ 3 * (ξ * A ^ 4) ≤ 1 / 16 * Bf :=
      mul_le_mul e3 hcap1 (by positivity) (by norm_num)
    rw [e2]
    linarith only [e1, e4, hJ, hB0]
  · rw [x1]
    have e1 := mul_le_mul_of_nonneg_left p4 hP.le
    have e2 := mul_le_mul_of_nonneg_right hξ16 (sq_nonneg A)
    linarith only [e1, e2, hA2, sq_nonneg A]
  · rw [x1, x2]
    have e1 := mul_le_mul_of_nonneg_left p4 hP.le
    have e2 := mul_le_mul_of_nonneg_left p5 hP.le
    have e3 := mul_le_mul_of_nonneg_right hξ16 (sq_nonneg A)
    linarith only [e1, e2, e3, hA4, x3, hP]
  · rw [x2]
    have e2 := mul_le_mul_of_nonneg_left p5 hP.le
    have e3 := mul_le_mul_of_nonneg_right hξ16 (sq_nonneg A)
    have e4 := mul_le_mul_of_nonneg_right hba1 (sq_nonneg A)
    linarith only [e2, e3, e4, hA2, sq_nonneg A]

/-! ### The bounds after a change of the state -/

/-- `‖M + N‖ ≤ s + t` from `‖M‖ ≤ s` and `‖N‖ ≤ t`. -/
private theorem twj_op_add {M N : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hM : OpNormLe M s) (hN : OpNormLe N t) : OpNormLe (M + N) (s + t) := by
  open scoped Matrix.Norms.L2Operator in
  exact (lateSmoothSteps_opNormLe_iff (add_nonneg hs ht)).2 ((norm_add_le _ _).trans
    (add_le_add (lateSmoothSteps_norm_le hs hM) (lateSmoothSteps_norm_le ht hN)))

/-- The operator bound is monotone. -/
private theorem twj_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The masses of two states with the same `K, β` and `|ν⁺ − ν| ≤ |y|T`, `T ≤ 1/16`, are
comparable. -/
private theorem twj_mass {d d' : RespData l} (hh : d'.h = d.h) (hh0 : 0 < d.h) {T : ℝ}
    (hT : T ≤ 1 / 16) (hν : ∀ x, ‖d'.ν x - d.ν x‖ ≤ |d.y x| * T) (x : Site l) :
    d.mass x ≤ 2 * d'.mass x ∧ d'.mass x ≤ 2 * d.mass x := by
  have h1 : |d'.y x - d.y x| ≤ |d.y x| * T := by
    refine le_trans ?_ (hν x)
    simpa [RespData.y] using Complex.abs_im_le_norm (d'.ν x - d.ν x)
  have h2 : |d.y x| * T ≤ |d.y x| * (1 / 16) := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have h3 : |d'.y x| ≤ 17 / 16 * |d.y x| := by
    have := abs_sub_abs_le_abs_sub (d'.y x) (d.y x)
    linarith
  have h4 : 15 / 16 * |d.y x| ≤ |d'.y x| := by
    have := abs_sub_abs_le_abs_sub (d.y x) (d'.y x)
    rw [abs_sub_comm] at this
    linarith
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h6 := pow_le_pow_left₀ (by positivity) h4 2
  rw [mul_pow, sq_abs, sq_abs] at h5 h6
  simp only [RespData.mass, hh]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h6 hh0.le, mul_nonneg hh0.le (sq_nonneg (d.y x))]
  · nlinarith [mul_le_mul_of_nonneg_left h5 hh0.le, mul_nonneg hh0.le (sq_nonneg (d.y x))]

/-- The smoothing line in comparable masses after a change of `𝒫` of size `ξ` on `L²(c)`. -/
private theorem twj_smoothLine {d d' : RespData l} (hc : ∀ x, 0 < d.mass x)
    (hc' : ∀ x, 0 < d'.mass x) (h1 : ∀ x, d.mass x ≤ 2 * d'.mass x)
    (h2 : ∀ x, d'.mass x ≤ 2 * d.mass x) {Ca t ξ : ℝ} (hCa : 0 ≤ Ca) (ht : 0 ≤ t) (hξ : 0 ≤ ξ)
    (hS : SmoothSplit d Ca t) (hP : FieldOpLe 2 d.mass (pKer d' - pKer d) ξ) (f : Site l → ℝ) :
    fieldNorm 2 d'.mass (pKer d' *ᵥ f) ≤
      4 * Ca * fieldNorm 1 d'.mass f + 4 * (t + ξ) * fieldNorm 2 d'.mass f := by
  have two : ∀ {c c' : Site l → ℝ}, (∀ x, 0 < c x) → (∀ x, 0 < c' x) → (∀ x, c' x ≤ 2 * c x) →
      ∀ g : Site l → ℝ, fieldNorm 2 c' g ≤ 2 * fieldNorm 2 c g := by
    intro c c' h0 h0' h g
    have h3 : 0 ≤ ∑ x, c x * g x ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (h0 x).le (sq_nonneg _)
    rw [twj_field_two, twj_field_two, show (2 : ℝ) = Real.sqrt (2 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_right (h x) (sq_nonneg (g x))
    have := mul_nonneg (h0 x).le (sq_nonneg (g x))
    norm_num
    linarith
  have one : fieldNorm 1 d.mass f ≤ 2 * fieldNorm 1 d'.mass f := by
    rw [twj_field_one, twj_field_one, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_right (h1 x) (abs_nonneg (f x))
    linarith
  have e : pKer d' *ᵥ f = pKer d *ᵥ f + (pKer d' - pKer d) *ᵥ f := by
    rw [← add_mulVec, add_sub_cancel]
  have a1 := two hc hc' h2 (pKer d' *ᵥ f)
  have a2 : fieldNorm 2 d.mass (pKer d' *ᵥ f) ≤
      Ca * fieldNorm 1 d.mass f + t * fieldNorm 2 d.mass f + ξ * fieldNorm 2 d.mass f := by
    rw [e]
    exact (twj_field_add hc _ _).trans (add_le_add (twWarmJoin_smooth hc hS f) (hP f))
  have a3 := two hc' hc h1 f
  have b1 := mul_le_mul_of_nonneg_left one hCa
  have b2 := mul_le_mul_of_nonneg_left a3 (add_nonneg ht hξ)
  linarith

/-- The change of a state by the output lines of Proposition 9 [co:jump]: the field moves by
`|ν⁺ − ν| ≤ |y|t_*`, and (15.3) [co:active], (15.4) [co:passive], (15.5) [co:weighted] hold with
the loss `ξ`, the last in both masses and for the rates `0 ≤ q ≤ q₀`. -/
def TwWarmJoin_Step (d d' : RespData l) (T ξ A bS R q₀ : ℝ) : Prop :=
  RootState d' ∧ d'.m = d.m ∧ d'.β = d.β ∧ (∀ x, ‖d'.ν x - d.ν x‖ ≤ |d.y x| * T) ∧
    JumpActive' d d' ξ ∧ JumpPassive d d' ξ A ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ q₀ →
      JumpWeighted' d.mass d d' ξ A q bS R ∧ JumpWeighted' d'.mass d d' ξ A q bS R

/-- The bounds of a successful first proposal of Proposition 15 [ts:clean] at one state of time
`s₀`: (19.4) [ts:flow], (13.5) [cl:smooth], (19.5) [ts:width] and the first line of (14.3)
[wa:spatial] with `R^len = 𝔟^d`, at a positive solution with `K = 𝔪/Y`. -/
def TwWarmJoin_Start (d d₀ : RespData l) (m : ℂ) (s₀ 𝔪 𝔟 Ca ϑ₁ aS bS Csp : ℝ)
    (Fam : Set (Site l → ℝ)) : Prop :=
  RootState d ∧ d.m = 𝔪 / m.im ∧ (∃ bI : ℝ, 0 ≤ bI ∧ TsFlowAt d d₀ m s₀ 𝔪 𝔟 Ca bI) ∧
    SmoothSplit d Ca (𝔟 ^ (-(dExp / 4000))) ∧ TsWidth d 𝔪 𝔟 Ca ϑ₁ ∧
    SpatialFirst d Fam aS bS (𝔟 ^ dExp) Csp

/-- The bounds of Proposition 16 [tw:warm] at the first join: a state with the bounds of a
successful first proposal satisfies `J ≤ 𝔟^{.0033}`, and every state reached from it by a change
with the output lines of Proposition 9 [co:jump] satisfies `TwGood` with `Δ = 𝔟^{−ϑ}`. The
constant `C_P` depends only on `C_a`, and `C` only on `B₀` and `C_sp`. -/
theorem twWarmJoin_state : ∃ Cv : ℝ, 0 < Cv ∧
    ∀ c C₀ Ab Bs ϑ₁ ϑ B₀ Ca Csp CP C aS bS q₀ : ℝ, 0 < c → 0 < C₀ → 1 ≤ Ab → 0 < Bs → 0 < ϑ →
    2 * ϑ ≤ ϑ₁ → 2 * ϑ ≤ bjExp → 0 ≤ B₀ → 0 < Ca → 0 ≤ Csp → 4 * Ca + 1 ≤ CP →
    (Real.sqrt Csp + 1) ^ 2 ≤ C → Cv * (B₀ + 1) ≤ C → 0 ≤ aS → aS ≤ q₀ →
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → ∀ m : ℂ, c ≤ m.im →
    m.im ≤ C₀ * (2 + Real.log 𝔪) → ∀ (Fam : Set (Site l → ℝ)), (∀ F ∈ Fam, LipOne F) →
    ∀ (s₀ : ℝ) (d d₀ : RespData l), s₀ = dExp * Real.log 𝔟 →
    TwWarmJoin_Start d d₀ m s₀ 𝔪 𝔟 Ca ϑ₁ aS bS Csp Fam →
    d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧ ∀ d' : RespData l,
      TwWarmJoin_Step d d' (tStar 𝔟) (𝔟 ^ (-bjExp)) (twA 𝔪 𝔟 s₀ s₀) bS (𝔟 ^ dExp) q₀ →
      ∀ (Mo : ℕ) (Cm : ℕ → ℝ),
        TwGood d' d₀ m s₀ 𝔪 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm := by
  obtain ⟨Cv, hCv, hV⟩ := ord_basic
  refine ⟨Cv, hCv, ?_⟩
  intro c C₀ Ab Bs ϑ₁ ϑ B₀ Ca Csp CP C aS bS q₀ hc hC₀ hAb hBs hϑ hϑ₁ hϑj hB₀ hCa hCsp hCP hC1 hC2
    haS haq
  obtain ⟨M, -, hM⟩ := twj_sizes c C₀ Ab Bs ϑ₁ ϑ hc hC₀ hAb hBs hϑ hϑ₁ hϑj
  refine ⟨M, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl m hcY hYC Fam hFam s₀ d d₀ hs₀ hS
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨t0, t1, ξ0, ξ1⟩, ⟨f1, f2, f3, f4, f5, f6⟩, ⟨q1, q2⟩, ⟨j1, j2, hA0⟩,
    ⟨c1, c2, c3⟩, b1, b2⟩ := hM 𝔪 𝔟 m.im h𝔪 h𝔟 h𝔟2 hmb hcY hYC s₀ _ _ hs₀ rfl rfl
  obtain ⟨hd, hK, ⟨bI, hbI, hflow⟩, hsm, hwid, hsp⟩ := hS
  obtain ⟨w1, -, w3', -, -, -, w6, w7⟩ := hflow
  have hJ0 : d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) := w1.trans j1
  refine ⟨hJ0, ?_⟩
  intro d' hstep Mo Cm
  obtain ⟨hd', hm', hβ', hν, ⟨⟨⟨r₁, r₂, hr, hr2, hrG, hrQ⟩, ⟨u₁, u₂, hu, huQ, huP⟩,
    ⟨v₁, v₂, hv, hvQ, hvP⟩⟩, hL1, hL2⟩, hpas, hwt⟩ := hstep
  obtain ⟨hP0, hP1, -, -, hc0, hLap, -⟩ := field_markov d hd
  have hc0' := (field_markov d' hd').2.2.2.2.1
  have hh' : d'.h = d.h := by rw [RespData.h, RespData.h, hm', hβ']
  have hh0 : 0 < d.h := div_pos hd.1 hd.2.1
  have h𝔪0 : 0 < 𝔪 := by linarith only [h𝔟, h𝔟2]
  have hY : 0 < m.im := hc.trans_le hcY
  have hba : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow n1.le (by norm_num [aExp])
  set ξ := 𝔟 ^ (-bjExp) with hξ
  set T := tStar 𝔟 with hT
  set A := twA 𝔪 𝔟 s₀ s₀ with hA
  set Bf := twBflat Bs 𝔪 𝔟 s₀ s₀ with hBf
  set Δ := 𝔟 ^ (-ϑ) with hΔ
  have hR : 0 < 𝔟 ^ dExp := Real.rpow_pos_of_pos h𝔟 _
  -- the field
  have hfield : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ 𝔪 ^ (-(0.45 : ℝ)) := fun x => by
    have h1 : ‖d.ν x - m / (m.im : ℂ)‖ ≤ supNorm (fun x => d.ν x - m / (m.im : ℂ)) :=
      le_ciSup (f := fun x => ‖d.ν x - m / (m.im : ℂ)‖) (Set.finite_range _).bddAbove x
    linarith only [h1, w3', hbI, tsEvent_bQty_nonneg d]
  have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hyle : ∀ {ν : Site l → ℂ} {t : ℝ} (x : Site l), ‖ν x - m / (m.im : ℂ)‖ ≤ t →
      |(ν x).im - 1| ≤ t := fun {ν t} x h => by
    have h1 := (Complex.abs_im_le_norm (ν x - m / (m.im : ℂ))).trans h
    rwa [Complex.sub_im, him] at h1
  have hfield' : ∀ x, ‖d'.ν x - m / (m.im : ℂ)‖ ≤ Δ := fun x => by
    have h1 : |d.y x| ≤ 2 := by
      have := abs_le.1 (hyle x (hfield x))
      exact abs_le.2 ⟨by simp only [RespData.y]; linarith only [this.1, f3],
        by simp only [RespData.y]; linarith only [this.2, f3]⟩
    have h2 := norm_add_le (d'.ν x - d.ν x) (d.ν x - m / (m.im : ℂ))
    rw [sub_add_sub_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_right h1 t0
    linarith only [h2, hν x, h3, hfield x, f1]
  have hy' : ∀ x, |d'.y x - 1| ≤ Δ := fun x => hyle x (hfield' x)
  have hmass := twj_mass hh' hh0 t1 hν
  -- the forms
  have href : ∀ f : Site l → ℝ,
      0 ≤ f ⬝ᵥ (refL d₀.Lap (d₀.β / d₀.m) s₀ *ᵥ f) := fun f => by
    have h1 := hLap f
    have h2 := w7 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h1
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
    have h3 : 0 < 1 + 𝔪 ^ (-(0.19 : ℝ)) := by
      linarith only [Real.rpow_nonneg h𝔪0.le (-(0.19 : ℝ))]
    exact nonneg_of_mul_nonneg_right (h1.trans h2) h3
  have hη0 : 0 ≤ 𝔪 ^ (-(0.19 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hform1 : LoewnerLe ((1 - Δ) • refL d₀.Lap (d₀.β / d₀.m) s₀) d'.Lap := fun f => by
    have h1 := w6 f
    have h2 := hL1 f
    have h3 := href f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith only [ξ1] : 0 ≤ 1 - ξ)
    have h5 := mul_nonneg (add_nonneg (mul_nonneg ξ0.le hη0)
      (by linarith only [f5, ξ0] : 0 ≤ Δ - 𝔪 ^ (-(0.19 : ℝ)) - ξ)) h3
    linarith only [h2, h4, h5]
  have hform2 : LoewnerLe d'.Lap ((1 + Δ) • refL d₀.Lap (d₀.β / d₀.m) s₀) := fun f => by
    have h1 := w7 f
    have h2 := hL2 f
    have h3 := href f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith only [ξ0] : 0 ≤ 1 + ξ)
    have h6 := mul_le_mul_of_nonneg_left f4 ξ0.le
    have h5 := mul_nonneg (by linarith only [f5, h6] :
      0 ≤ Δ - 𝔪 ^ (-(0.19 : ℝ)) - ξ - ξ * 𝔪 ^ (-(0.19 : ℝ))) h3
    linarith only [h2, h4, h5]
  -- `‖Q‖`
  have hq0 : 0 ≤ 𝔟 ^ (-(dExp / 4000)) := Real.rpow_nonneg h𝔟.le _
  have hQ' : OpNormLe (analyticQ d'.G d'.β) (𝔟 ^ (-(dExp / 4000)) + ξ) := by
    obtain ⟨-, -, e, -, -, -, -, -, -, he, het⟩ := id hsm
    have h1 := (tsEvent_opNorm_le_iff _ hq0).1
      (by linarith only [he, het] : opNorm (analyticQ d.G d.β) ≤ _)
    have h2 := twj_op_mono hr2
      (by linarith only [hr, (norm_nonneg _).trans (hrG 0 0)] : r₂ ≤ ξ) hrQ
    have h3 := twj_op_add hq0 ξ0.le h1 h2
    rwa [add_sub_cancel] at h3
  -- `𝒬1`
  have hv2 : 0 ≤ v₂ := by
    have := (abs_nonneg _).trans (hvP (fun _ => 1) 0)
    simpa using this
  have hQ1 : ∀ x, ‖(d'.Qd *ᵥ fun _ => 1) x‖ ≤ Δ := fun x => by
    have h1 := hvQ (fun _ => 1) x
    simp only [norm_one, ciSup_const, mul_one] at h1
    have h2 : (d'.Qd *ᵥ fun _ => (1 : ℂ)) x =
        ((d'.Qd - d.Qd) *ᵥ fun _ => (1 : ℂ)) x + (d.Qd *ᵥ fun _ => (1 : ℂ)) x := by
      rw [sub_mulVec, Pi.sub_apply, sub_add_cancel]
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    linarith only [h1, hwid.1 x, hv, hv2, f6]
  -- the fourth moment
  have hJ' : d'.J 0 ≤ Bf := by
    obtain ⟨-, -, hw4, -⟩ := hwt 0 le_rfl (haS.trans haq)
    have hJD : ∀ x, ∑ z, d.mass z * (1 : ℝ) ^ 4 * d.D x z ^ 2 ≤ d.J 0 := fun x => by
      have := le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
        (Set.finite_range _).bddAbove x
      simpa [RespData.J] using this
    refine ciSup_le fun x => ?_
    have h1 := rowExpStart_joinFourth hd hd' hm' hβ' hR (C := 1) (q := 0) (b := bS)
      (W := fun _ => 1) zero_le_one (fun _ _ => zero_le_one) (fun r _ => by simp)
      (fun z => (hmass z).1) x (hw4 x) (hJD x)
    beta_reduce at h1
    have hJn : 0 ≤ 2 * d.J 0 := by
      have : 0 ≤ d.J 0 := le_trans (Finset.sum_nonneg fun z _ => by
        have := (hc0 z).le
        positivity) (hJD 0)
      linarith only [this]
    have h2 : ((2 * d.J 0) ^ (1 / 4 : ℝ)) ^ 4 = 2 * d.J 0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJn]; norm_num
    have h3 : 0 ≤ ξ * A := mul_nonneg ξ0.le hA0
    have h4 : ∀ a b : ℝ, (a + 1 * b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a + b),
        sq_nonneg (a * b), mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a + b)),
        mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (a - b)),
        mul_nonneg (sq_nonneg (a - b)) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    have h5 := h4 ((2 * d.J 0) ^ (1 / 4 : ℝ)) (ξ * A)
    rw [h2] at h5
    have h6 : ∑ z, d'.mass z * d'.rho x z ^ (2 * 0) * d'.D x z ^ 2 =
        ∑ z, d'.mass z * (1 : ℝ) ^ 4 * d'.D x z ^ 2 := by simp
    rw [h6]
    refine h1.trans (h5.trans ?_)
    linarith only [j2, hJ0]
  -- the mixed norms
  have hmixC : MixLe d'.mass d'.C (4 * 𝔪 ^ (0.334 : ℝ) + ξ * A ^ 2) := by
    obtain ⟨-, -, -, x₁, x₂, hx, hx1, hx2⟩ := hwt 0 le_rfl (haS.trans haq)
    have h1 := twj_mix_nonneg hc0' (hx2 {0} (Finset.singleton_nonempty _))
    have h2 := twj_mix_add hc0' (twj_mix_mass hc0 hc0' (fun a => (hmass a).1) hwid.2.1)
      (twj_mix_mono hc0' hx1 (by linarith only [hx, h1] : x₁ ≤ ξ * A ^ 2))
    rwa [add_sub_cancel] at h2
  have hmixN : ∀ w : ℝ, 1 ≤ w →
      MixLe d'.mass (passiveN d'.C w) (2 * 𝔪 ^ (0.445 : ℝ) + ξ * A ^ 2) := fun w hw => by
    refine twj_mix_mono hc0' ((hpas w hw).2.1 _ (hwid.2.2.1 w hw)) ?_
    have h1 : w ^ (-(0.02 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ξ0.le (sq_nonneg A))
    have h3 := mul_le_mul_of_nonneg_right (by linarith only [ξ1] : 1 + ξ ≤ 2)
      (Real.rpow_nonneg h𝔪0.le (0.445 : ℝ))
    linarith only [h2, h3]
  -- the smoothing line
  have hPξ : FieldOpLe 2 d.mass (pKer d' - pKer d) ξ := fun f => by
    have h1 : 0 < cFieldNorm 2 d.mass (fun _ => (1 : ℂ)) := by
      refine Real.rpow_pos_of_pos (Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty) _
      simpa using hc0 x
    have h2 : 0 ≤ cFieldNorm 2 d.mass ((d'.Qd - d.Qd) *ᵥ fun _ => (1 : ℂ)) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x).le
        (Real.rpow_nonneg (norm_nonneg _) _)) _
    have h3 : 0 ≤ u₁ := nonneg_of_mul_nonneg_left (h2.trans (huQ _)) h1
    refine (huP f).trans (mul_le_mul_of_nonneg_right (by linarith only [hu, h3]) ?_)
    rw [twj_field_two]
    exact Real.sqrt_nonneg _
  have hsmooth := twj_smoothLine hc0 hc0' (fun x => (hmass x).1) (fun x => (hmass x).2) hCa.le
    hq0 ξ0.le hsm hPξ
  -- the spatial line
  have hcap : capLen 𝔟 s₀ s₀ = 𝔟 ^ dExp := n4
  have hCsp1 : Csp + 1 ≤ C := by
    have h1 := Real.sq_sqrt hCsp
    have h2 := Real.sqrt_nonneg Csp
    linarith only [h1, h2, hC1]
  have hspace : SpatialFirst d' Fam aS bS (𝔟 ^ dExp) C := by
    refine ⟨fun x => ?_, fun w hw F hF σ hσ => ?_⟩
    · obtain ⟨⟨x₁, x₂, hx, hx1, -, hx2⟩, -, -⟩ := (hwt (aS / 2) (by linarith only [haS])
        (by linarith only [haS, haq])).1
      have e : ∀ r : ℝ, Real.exp (aS / 2 * r ^ bS) ^ 2 = Real.exp (aS * r ^ bS) := fun r => by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have h1 := rowExpStart_joinRow hd hd' hm' hβ' hR (C := 1) (q := aS / 2) (b := bS)
        (W := fun r => Real.exp (aS / 2 * r ^ bS)) (θ := Csp) zero_le_one
        (fun _ _ => (Real.exp_pos _).le) (fun r _ => by rw [one_mul]) x (hx2 x)
        (by simp only [e]; exact hsp.1 x)
      simp only [e] at h1
      refine h1.trans (le_trans ?_ hC1)
      have h2 := twj_wNorm_nonneg 2 hc0
        (setWeight d (aS / 2) bS (𝔟 ^ dExp) {x} *ᵥ (colY d' x - colY d x))
      have h3 := h2.trans (hx2 x)
      refine pow_le_pow_left₀ (by linarith only [h3, Real.sqrt_nonneg Csp]) ?_ 2
      linarith only [hx, hx1, ξ1]
    · obtain ⟨⟨x₁, x₂, hx, hx1, hx2, hx3⟩, -, -⟩ := (hwt aS haS haq).1
      have h2 := (twj_wNorm_nonneg 2 hc0
        (setWeight d aS bS (𝔟 ^ dExp) {0} *ᵥ (colY d' 0 - colY d 0))).trans (hx3 0)
      have e : ∀ τ : ℝ, expWeight d' aS bS (𝔟 ^ dExp) τ F = expWeight d aS bS (𝔟 ^ dExp) τ F :=
        fun τ => by unfold expWeight; rw [hh']
      have h3 := twj_op_add hCsp hx1 (hsp.2 w hw F hF σ hσ) (hx2 w hw F (hFam F hF) σ hσ)
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← smul_add, add_sub_cancel] at h3
      rw [e, e]
      exact twj_op_mono (add_nonneg hCsp hx1) (by linarith only [hx, h2, ξ1, hCsp1]) h3
  -- the drift coefficient
  have hVc : OpNormLe d'.Vc (C * (1 + Real.log 𝔪) * Real.sqrt (d'.J 0 / d'.m)) := by
    have h1 := (hV l d' hd' (twj_op_mono (add_nonneg hq0 ξ0.le) q1 hQ') Δ f2 fun x => by
      have := abs_le.1 (hy' x)
      exact ⟨by linarith only [this.1], by linarith only [this.2]⟩).2
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h2 : Real.log l ≤ (B₀ + 1) * Real.log 𝔪 := by
      have := Real.log_le_log (by linarith only [hl1]) hl
      rwa [Real.log_rpow h𝔪0] at this
    have h3 : 0 ≤ Real.log l := Real.log_nonneg hl1
    refine twj_op_mono (mul_nonneg (mul_nonneg hCv.le (by linarith only [h3]))
      (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h1
    have h4 : 1 + Real.log l ≤ (B₀ + 1) * (1 + Real.log 𝔪) := by linarith only [h2, hB₀]
    calc _ ≤ Cv * ((B₀ + 1) * (1 + Real.log 𝔪)) := mul_le_mul_of_nonneg_left h4 hCv.le
      _ = Cv * (B₀ + 1) * (1 + Real.log 𝔪) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (by linarith only [n2])
  have hmK : d'.m = 𝔪 / m.im := hm'.trans hK
  have hs31 : ¬ 31 * Real.log 𝔪 ≤ s₀ := not_le.2 n3
  unfold TwGood
  simp only [← hs₀, ← hA, ← hBf]
  refine ⟨⟨hfield', hform1, hform2, twj_op_mono (add_nonneg hq0 ξ0.le)
    (by linarith only [q2, hq0, ξ0]) hQ', hQ1, hJ', by rw [hmK]; exact b1, hVc,
    twj_mix_mono hc0' hmixC c1, fun w hw x => ?_, fun w hw => ?_, fun f => ?_⟩,
    ⟨hy', by rw [hmK]; exact b2, _, _, c2, hmixC, hmixN⟩, by rw [hcap]; exact hspace,
    fun h => absurd h hs31⟩
  · have h1 := (le_abs_self _).trans ((hpas w hw).1 x)
    have h2 := hwid.2.2.2.1 w hw x
    have h3 : w ^ (-(0.015 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) ξ0.le
    have h5 := mul_le_mul_of_nonneg_right ξ1 (by linarith only [hCa] : 0 ≤ Ca + 1)
    linarith only [h1, h2, h4, h5, hCP, hCa]
  · refine twj_mix_mono hc0' (hmixN w hw) (c3.trans ?_)
    have h1 : 0 ≤ 𝔟 ^ aExp * A ^ 2 := mul_nonneg (by linarith only [hba]) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right (by linarith only [hCP, hCa] : 1 ≤ CP) h1
    linarith only [h2]
  · refine (hsmooth f).trans (add_le_add (mul_le_mul_of_nonneg_right
      (by linarith only [hCP]) ?_) (mul_le_mul_of_nonneg_right q2 ?_))
    · rw [twj_field_one]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hc0' x).le (abs_nonneg _)
    · rw [twj_field_two]
      exact Real.sqrt_nonneg _

/-- The unchanged state satisfies the output lines of Proposition 9 [co:jump] with every
nonnegative loss. -/
theorem twWarmJoin_refl {d : RespData l} (hd : RootState d) {T ξ A bS R q₀ : ℝ} (hT : 0 ≤ T)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) : TwWarmJoin_Step d d T ξ A bS R q₀ := by
  obtain ⟨hP0, -, -, -, hc, hL, -⟩ := field_markov d hd
  have hL' : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (d.Lap *ᵥ f) := fun f => by
    have := hL f
    rwa [Matrix.zero_mulVec, dotProduct_zero] at this
  have hop : OpNormLe (0 : Matrix (Site l) (Site l) ℂ) 0 := fun x => by simp
  have hw : ∀ {p : ℝ} (t : ℝ), p ≠ 0 → 0 ≤ t → wNorm p d.mass 0 ≤ t := fun {p} t hp ht => by
    simp [wNorm, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp), ht]
  have hmix : MixLe d.mass (0 : Matrix (Site l) (Site l) ℂ) 0 := fun x => by
    simpa using hw 0 (by norm_num) le_rfl
  have hξA : 0 ≤ ξ * A ^ 2 := mul_nonneg hξ (sq_nonneg _)
  have hW : ∀ q : ℝ, JumpWeighted' d.mass d d ξ A q bS R := fun q => by
    refine ⟨⟨0, 0, by simpa using hξ, le_rfl, fun w _ F _ σ _ => ?_, fun x => ?_⟩, fun x => ?_,
      0, 0, by simpa using hξA, ?_, fun I _ => ?_⟩
    · simpa using hop
    · simpa using hw 0 (by norm_num) le_rfl
    · simpa using hw (ξ * A) (by norm_num) (mul_nonneg hξ hA)
    · simpa using hmix
    · simpa using hmix
  refine ⟨hd, rfl, rfl, fun x => ?_, ⟨⟨⟨0, 0, by simpa using hξ, le_rfl, fun x z => by simp,
    by simpa using hop⟩, ⟨0, 0, by simpa using hξ, fun f => ?_, fun f => ?_⟩,
    ⟨0, 0, by simpa using hξ, fun f x => by simp, fun f x => by simp⟩⟩, fun f => ?_, fun f => ?_⟩,
    fun w hw1 => ⟨fun x => ?_, fun t ht => ?_, ?_⟩, fun q _ _ => ⟨hW q, hW q⟩⟩
  · rw [sub_self, norm_zero]
    exact mul_nonneg (abs_nonneg _) hT
  · simp [cFieldNorm, Real.zero_rpow]
  · simp [fieldNorm, Real.zero_rpow]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith only [mul_nonneg hξ (hL' f)]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith only [mul_nonneg hξ (hL' f)]
  · have h1 : 0 ≤ (passiveN d.C w x x).re / (d.m * d.mass x) := by
      have h2 := (passDiagPath_obs_root d hd (v := (w - 1) * d.β)
        (mul_nonneg (by linarith only [hw1]) hd.1.le) x).2
      have h3 : Warm.wideLam d ((w - 1) * d.β) = w := by
        rw [Warm.wideLam, mul_div_cancel_right₀ _ hd.1.ne', add_sub_cancel]
      rwa [h3] at h2
    rw [sub_self, abs_zero]
    exact mul_nonneg hξ (add_nonneg h1 (Real.rpow_nonneg (by linarith) _))
  · refine twj_mix_mono hc ht ?_
    have h1 := twj_mix_nonneg hc ht
    have h2 := mul_nonneg hξA (Real.rpow_nonneg (by linarith : 0 ≤ w) (-(0.02 : ℝ)))
    linarith only [mul_nonneg hξ h1, h2]
  · rw [sub_self]
    exact twj_mix_mono hc hmix hξA

/-! ### The first join of the corrected process -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- On the start event of Proposition 16 [tw:warm] the incoming state of the first join is a
positive solution with the bounds of a successful first proposal (Proposition 15 [ts:clean]) at
the time `s₀ = d log 𝔟`. -/
theorem twWarmJoin_start {κ c C₀ Ab B₀ L₀ Ag E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp : ℝ} {jmax : ℕ} {m : ℂ}
    {g : GridNodes n} {N : ℕ} {k : ℕ → ℕ} {Fam : Set (Site l → ℝ)}
    (hf : TwFrame κ c C₀ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    {ω : GridSpace (Site l) n Ωs}
    (hω : ω ∈ twStart' E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g Fam (k 0))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
    (hℰ : ∀ j ω, (ℰ j ω).IsSymm) :
    (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome ∧
      TwWarmJoin_Start (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (clData E (1 / 𝔪) m.im (0, 0) (fun _ => m))
        m (gridTime g (k 0)) 𝔪 𝔟 Ca ϑ₁ aS bS Csp Fam := by
  obtain ⟨h0, h02, -, -, -, -, -, -, -, -, hk⟩ := hf
  have h𝔪 : 0 < 𝔪 := by linarith
  have hkn : k 0 ≤ n := (hk.1.monotone (Nat.zero_le N)).trans hk.2.1
  have hmin : min (k 0) n = k 0 := min_eq_left hkn
  obtain ⟨hF, hS, -, hW, hSp⟩ := hω.1.2
  obtain ⟨hr0, hF0⟩ := hF (min (k 0) n) le_rfl
  obtain ⟨bI, hbI, hF0⟩ : ∃ bI : ℝ, 0 ≤ bI ∧ TsFlowAt _ _ _ _ _ _ _ bI := ⟨_,
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (tsEvent_time_mono _ (Nat.le_succ i)))
      (tsEvent_bQty_nonneg _), hF0⟩
  have hS0 := hS (min (k 0) n) le_rfl (by
    rw [trunc_time g (k 0) _ le_rfl, hmin, hk.2.2.1]
    have : 0 ≤ dExp * Real.log 𝔟 := mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟.le)
    linarith)
  beta_reduce at hF0
  simp only at hS0 hW hSp
  rw [trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hr0
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hF0 hS0 hW hSp
  have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hr0
  refine ⟨hroot, rowBarrier_preRS hℰ hk.1 h𝔪 hY h𝔟 0 hroot, ?_, ?_⟩
  · rw [stagePreE_zero]
    change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  · rw [stagePreE_zero]
    exact ⟨⟨bI, hbI, hF0⟩, hS0, hW, hSp⟩

/-- The state after a successful first correction is reached from the incoming state by a change
with the output lines of Proposition 9 [co:jump], when they hold at the first join (`JoinOK`). -/
theorem twWarmJoin_step {E 𝔪 𝔟 ρ Ab aEnd bS s₀ s : ℝ} {A : ℝ → ℝ} {m : ℂ} {g : GridNodes n}
    {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    {ω : GridSpace (Site l) n Ωs}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j ω, (ℰ j ω).IsSymm) (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome)
    (hJ : JoinOK 𝔟 Ab aEnd bS A s₀ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0)
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)) (ℰ 0 ω) s) :
    TwWarmJoin_Step (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0))
      (tStar 𝔟) (𝔟 ^ (-bjExp)) (A s) bS (capLen 𝔟 s₀ s) (aEnd * kwExp / (1600 * Ab)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  have hpost := rowNode_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot h1
  have e := stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω 0 (k 0) le_rfl (hk Nat.zero_lt_one)
  have hYc : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  refine ⟨?_, ?_, ?_, fun x => ?_, h2, h3, h4⟩
  · rw [← e]
    exact rowNode_rootState E 𝔪 𝔟 ρ m g ℰ k ω hℰ hk h𝔪 hY h𝔟 0 (k 0) le_rfl
      (hk.monotone (Nat.zero_le _)) (by rw [hpost]; rfl)
  · rw [← e]; rfl
  · rw [← e]; rfl
  · have e1 : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)).ν x =
        (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0) (ℰ 0 ω) (tStar 𝔟)).ν x := by
      rw [← e]
      change ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω 0 (k 0)).getD 0) x / (m.im : ℂ) = _
      rw [hpost, Option.getD_some]
      field_simp
    rw [e1]
    exact rowNode_jump_nu _ _ h1 x

end Run

/-- The bounds of Proposition 16 [tw:warm] at the first join, on the whole start event: at the
incoming state `J(s₀−) ≤ 𝔟^{.0033}` and `TwGood` hold, and `TwGood` holds at the node of the first
join for every correction for which the lines of Proposition 9 [co:jump] hold there (`JoinOK`).
The error is `Δ = 𝔟^{−ϑ}` with `2ϑ ≤ min(ϑ₁, b_j)`, `C_P ≥ 4C_a + 1`, and `C` is above constants
of `B₀` and `C_sp`; the rate satisfies `a_* ≤ a_endκ_w/(1600A_b)`. -/
theorem twWarmJoin_path : ∃ Cv : ℝ, 0 < Cv ∧
    ∀ κ c C₀ Ab Bs ϑ₁ ϑ B₀ Ca Csp CP C aS aEnd bS : ℝ, 0 < c → 0 < C₀ → 1 ≤ Ab → 0 < Bs →
    0 < ϑ → 2 * ϑ ≤ ϑ₁ → 2 * ϑ ≤ bjExp → 0 ≤ B₀ → 0 < Ca → 0 ≤ Csp → 4 * Ca + 1 ≤ CP →
    (Real.sqrt Csp + 1) ^ 2 ≤ C → Cv * (B₀ + 1) ≤ C → 0 ≤ aS →
    aS ≤ aEnd * kwExp / (1600 * Ab) →
    ∃ 𝔪₀ : ℝ, ∀ (L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ)
      (k : ℕ → ℕ), 𝔪₀ ≤ 𝔪 → TwFrame κ c C₀ Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    ∀ (Fam : Set (Site l → ℝ)), (∀ F ∈ Fam, LipOne F) → ∀ (cg ρ : ℝ) (jmax : ℕ),
    ∀ ω ∈ twStart' (Ωs := Ωs) E 𝔪 𝔟 cg ρ Ca ϑ₁ aS bS Csp jmax m g Fam (k 0),
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ, (∀ j ω, (ℰ j ω).IsSymm) →
    ∀ (Mo : ℕ) (Cm : ℕ → ℝ),
    let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let s₀ := dExp * Real.log 𝔟
    let Pre := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
    let D := stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k 0)
    Pre.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧
      TwGood Pre d₀ m (gridTime g (k 0)) 𝔪 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm ∧
      (JoinOK 𝔟 Ab aEnd bS (twA 𝔪 𝔟 s₀) s₀ Pre D (ℰ 0 ω) (gridTime g (k 0)) →
        TwGood D d₀ m (gridTime g (k 0)) 𝔪 𝔟 Bs CP C (𝔟 ^ (-ϑ)) aS bS Fam Mo Cm) := by
  obtain ⟨Cv, hCv, h⟩ := twWarmJoin_state
  refine ⟨Cv, hCv, ?_⟩
  intro κ c C₀ Ab Bs ϑ₁ ϑ B₀ Ca Csp CP C aS aEnd bS hc hC₀ hAb hBs hϑ hϑ₁ hϑj hB₀ hCa hCsp hCP hC1
    hC2 haS haq
  obtain ⟨M₁, h1⟩ := h c C₀ Ab Bs ϑ₁ ϑ B₀ Ca Csp CP C aS bS _ hc hC₀ hAb hBs hϑ hϑ₁ hϑj hB₀ hCa
    hCsp hCP hC1 hC2 haS haq
  obtain ⟨M₂, h2⟩ := twUnitFrame_root κ c C₀ ϑ₁ (fun _ _ _ _ _ _ _ _ => Csp) hc hC₀ Ab
  obtain ⟨M₃, -, h3⟩ := twj_sizes c C₀ Ab Bs ϑ₁ ϑ hc hC₀ hAb hBs hϑ hϑ₁ hϑj
  refine ⟨max M₁ (max M₂ M₃), ?_⟩
  intro L₀ Ag 𝔪 𝔟 l _ E m n Ωs _ g N k h𝔪 hf Fam hFam cg ρ jmax ω hω ℰ hℰ Mo Cm d₀ s₀ Pre D
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3⟩ := h𝔪
  obtain ⟨hcY, hYC, -⟩ := h2 B₀ L₀ Ag 𝔪 𝔟 l E m n g N k m2 hf
  have hY : 0 < m.im := hc.trans_le hcY
  obtain ⟨f1, f2, f3, -, -, f6, -, -, -, -, hk⟩ := id hf
  obtain ⟨⟨h𝔟, -, -, hcap⟩, ⟨t0, -, ξ0, -⟩, -, -, ⟨-, -, hA0⟩, -⟩ :=
    h3 𝔪 𝔟 m.im m3 f1 f2 f3 hcY hYC s₀ _ _ rfl rfl rfl
  have hs : gridTime g (k 0) = s₀ := hk.2.2.1
  obtain ⟨hroot, hst⟩ := twWarmJoin_start hf hY h𝔟 hω ℰ hℰ
  obtain ⟨hJ, hall⟩ := h1 𝔪 𝔟 m1 f1 f2 f3 l f6 m hcY hYC Fam hFam (gridTime g (k 0)) _ _ hs hst
  refine ⟨hJ, hall _ (twWarmJoin_refl hst.1 t0 ξ0.le (by rw [hs]; exact hA0)) Mo Cm, fun hJn => ?_⟩
  have hstep := twWarmJoin_step hk.1 (by linarith) hY h𝔟 hℰ hroot hJn
  rw [hs, hcap, ← hs] at hstep
  refine hall _ ?_ Mo Cm
  simpa only [hs] using hstep

end Anderson2D.PathWarm
