module

public import Anderson2D.Resp.Defs

/-!
# The discarded vectors: the stopped ratio and one grid step

For the propagation of a discarded vector (§30.2): derivative caps and generator bounds of
`f/(r + B₀)²` and `log(r + B₀)`, the increment of a functional with joint caps along one step of
the frozen walk, and the size estimates of the errors and of the failure probabilities.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Probe Anderson2D.Unif
open Filter
open scoped Topology ENNReal

noncomputable section

namespace Anderson2D.Resp

/-! ### The ratio `f/(r + B₀)²` and `log(r + B₀)`: derivative caps -/

/-- The derivatives of order `i ≠ 0` of `aG + b` are `a` times those of `G`. -/
private theorem discard_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    {p : E} {i : ℕ} (hi : i ≠ 0) (hG : ContDiffAt ℝ i G p) (a b : ℝ) :
    iteratedFDeriv ℝ i (fun q => a * G q + b) p = a • iteratedFDeriv ℝ i G p := by
  have h1 : (fun q => a * G q + b) = (a • G) + fun _ => b := rfl
  have h2 : ContDiffAt ℝ i (a • G) p := hG.const_smul a
  rw [h1, iteratedFDeriv_add_apply h2 contDiffAt_const, iteratedFDeriv_const_of_ne hi,
    Pi.zero_apply, add_zero, iteratedFDeriv_const_smul_apply hG]

/-- Derivative bounds of a composition `g ∘ u` with `u > 1/4` and derivatives of `u` of orders
`1, 2, 3` at most `K`. -/
private theorem discard_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → ℝ}
    {u : E → ℝ} {U : Set E} {p : E} {K C : ℝ} (hg : ContDiffOn ℝ 3 g (Set.Ioi (1 / 4)))
    (hu : ContDiffOn ℝ 3 u U) (hU : IsOpen U) (hmaps : Set.MapsTo u U (Set.Ioi (1 / 4)))
    (hp : p ∈ U) (hK : 1 ≤ K) (hC : ∀ i ≤ (3 : ℕ), |deriv^[i] g (u p)| ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i u p‖ ≤ K) {m : ℕ} (hm : m ≤ 3) :
    ‖iteratedFDerivWithin ℝ m (g ∘ u) U p‖ ≤ 6 * C * K ^ 3 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by norm_num))
  have h := norm_iteratedFDerivWithin_comp_le (n := m) (N := 3) (C := C) (D := K) hg hu
    (by exact_mod_cast hm) isOpen_Ioi.uniqueDiffOn hU.uniqueDiffOn hmaps hp
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hmaps hp),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.norm_eq_abs]
      exact hC i (hi.trans hm))
    (fun i h1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hU hp]
      exact (hD i h1 (hi.trans hm)).trans (le_self_pow₀ hK (by omega)))
  refine h.trans ?_
  have h6 : (m.factorial : ℝ) ≤ 6 := by
    have : m.factorial ≤ Nat.factorial 3 := Nat.factorial_le hm
    exact_mod_cast this
  have hK3 : K ^ m ≤ K ^ 3 := pow_le_pow_right₀ hK hm
  exact mul_le_mul (mul_le_mul_of_nonneg_right h6 hC0) hK3 (pow_nonneg (by linarith) _)
    (mul_nonneg (by norm_num) hC0)

/-- The derivatives of orders at most `3` of `t ↦ t⁻²` at `t ≥ 1/2`. -/
private theorem discard_invSq {t : ℝ} (ht : 1 / 2 ≤ t) {i : ℕ} (hi : i ≤ 3) :
    |deriv^[i] (fun y : ℝ => y⁻¹ ^ 2) t| ≤ 768 := by
  have ht0 : 0 < t := by linarith
  have e : (fun y : ℝ => y⁻¹ ^ 2) = fun y => y ^ (-2 : ℤ) := by
    funext y
    rw [inv_pow, _root_.zpow_neg]
    norm_cast
  have h2 : t⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ ht0]
    linarith
  have hb : ∀ m : ℕ, m ≤ 5 → t ^ (-(m : ℤ)) ≤ 32 := fun m hm => by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    calc t⁻¹ ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by positivity) h2 m
      _ ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hm
      _ = 32 := by norm_num
  have hz : ∀ m : ℤ, 0 ≤ t ^ m := fun m => zpow_nonneg ht0.le m
  rw [e, iter_deriv_zpow, abs_mul, abs_of_nonneg (hz _)]
  have hprod : |∏ j ∈ Finset.range i, (((-2 : ℤ) : ℝ) - j)| ≤ 24 := by
    interval_cases i <;> norm_num [Finset.prod_range_succ]
  have hpow : t ^ ((-2 : ℤ) - (i : ℤ)) ≤ 32 := by
    have := hb (2 + i) (by omega)
    rwa [show (-2 : ℤ) - (i : ℤ) = -((2 + i : ℕ) : ℤ) by push_cast; ring]
  calc _ ≤ 24 * 32 := mul_le_mul hprod hpow (hz _) (by norm_num)
    _ = 768 := by norm_num

/-- The derivatives of orders at most `3` of `log` at `t ∈ [1/2, 3/2]`. -/
private theorem discard_logD {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 3 / 2) {i : ℕ} (hi : i ≤ 3) :
    |deriv^[i] Real.log t| ≤ 16 := by
  have ht0 : 0 < t := by linarith
  have h2 : t⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ ht0]
    linarith
  cases i with
  | zero =>
    rw [Function.iterate_zero, id_eq, abs_le]
    have h1 := Real.log_le_sub_one_of_pos ht0
    have h3 := Real.one_sub_inv_le_log_of_pos ht0
    exact ⟨by linarith, by linarith⟩
  | succ j =>
    have hj : j ≤ 2 := by omega
    rw [Function.iterate_succ_apply, Real.deriv_log', iter_deriv_inv, abs_mul, abs_mul,
      abs_neg_one_pow, one_mul, Nat.abs_cast, abs_of_nonneg (zpow_nonneg ht0.le _)]
    have hf : (j.factorial : ℝ) ≤ 2 := by
      have : j.factorial ≤ Nat.factorial 2 := Nat.factorial_le hj
      exact_mod_cast this
    have hp : t ^ (-1 - (j : ℤ)) ≤ 8 := by
      rw [show (-1 : ℤ) - (j : ℤ) = -((1 + j : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
        zpow_natCast,
        ← inv_pow]
      calc t⁻¹ ^ (1 + j) ≤ 2 ^ (1 + j) := pow_le_pow_left₀ (by positivity) h2 _
        _ ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 8 := by norm_num
    calc (j.factorial : ℝ) * t ^ (-1 - (j : ℤ)) ≤ 2 * 8 :=
          mul_le_mul hf hp (zpow_nonneg ht0.le _) (by norm_num)
      _ = 16 := by norm_num

/-- Joint caps of `f/(H(r + B₀)²)` and of `log(r + B₀)` from the caps `|Dⁱr| ≤ K r`,
`|Dⁱf| ≤ K r²` at a state with `f ≤ H(r + B₀)²`: they are uniform in `B₀ > 0`. -/
theorem discard_caps {l : ℕ} [NeZero l] (R F : (Site l → ℝ) × ℝ → ℝ) (Z : Site l → ℝ)
    (s ρ K B₀ H : ℝ) (hρ : 0 < ρ) (hK : 1 ≤ K) (hB : 0 < B₀) (hH : 1 ≤ H)
    (hR : JointCap R Z s ρ (K * R (Z, s))) (hF : JointCap F Z s ρ (K * R (Z, s) ^ 2))
    (hR0 : 0 ≤ R (Z, s)) (hF0 : ∀ p, 0 ≤ F p) (hX : F (Z, s) ≤ H * (R (Z, s) + B₀) ^ 2) :
    JointCap (fun p => F p / (H * (R p + B₀) ^ 2)) Z s (min (ρ / 2) (1 / (4 * K)))
        (110592 * K ^ 4) ∧
      JointCap (fun p => Real.log (R p + B₀)) Z s (min (ρ / 2) (1 / (4 * K))) (110592 * K ^ 4) := by
  obtain ⟨β, hβ⟩ : ∃ β, β = R (Z, s) + B₀ := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hRβ : R (Z, s) ≤ β := by rw [hβ]; linarith
  have hK0 : 0 < K := by linarith
  have hH0 : 0 < H := by linarith
  set ρ₁ := min ρ (1 / (2 * K)) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hρ (by positivity)
  set U : Set ((Site l → ℝ) × ℝ) := Metric.ball (Z, s) ρ₁ with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  have hZU : (Z, s) ∈ U := Metric.mem_ball_self hρ₁
  have hmem : ∀ p ∈ U, ‖p.1 - Z‖ ≤ ρ ∧ |p.2 - s| ≤ ρ := fun p hp => by
    rw [hUdef, Metric.mem_ball, Prod.dist_eq] at hp
    have h := hp.le.trans (min_le_left _ _)
    exact ⟨(dist_eq_norm p.1 Z) ▸ (le_max_left _ _).trans h,
      (Real.dist_eq p.2 s) ▸ (le_max_right _ _).trans h⟩
  have hRat := fun p hp => hR p.1 p.2 (hmem p hp).1 (hmem p hp).2
  have hFat := fun p hp => hF p.1 p.2 (hmem p hp).1 (hmem p hp).2
  set u : (Site l → ℝ) × ℝ → ℝ := fun p => β⁻¹ * R p + β⁻¹ * B₀ with hudef
  set φ : (Site l → ℝ) × ℝ → ℝ := fun p => (H * β ^ 2)⁻¹ * F p + 0 with hφdef
  have huval : ∀ p, u p = (R p + B₀) / β := fun p => by
    simp only [hudef, div_eq_inv_mul, mul_add]
  have hu3 : ContDiffOn ℝ 3 u U := fun p hp =>
    ((contDiffAt_const.mul (hRat p hp).1).add contDiffAt_const).contDiffWithinAt
  have hφ3 : ContDiffOn ℝ 3 φ U := fun p hp =>
    ((contDiffAt_const.mul (hFat p hp).1).add contDiffAt_const).contDiffWithinAt
  have hcast : ∀ i : ℕ, i ≤ 3 → (i : WithTop ℕ∞) ≤ 3 := fun i hi => by exact_mod_cast hi
  have huD : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i u p‖ ≤ K := by
    intro p hp i h1 h3
    have hi0 : i ≠ 0 := by omega
    rw [hudef, discard_affine hi0 ((hRat p hp).1.of_le (hcast i h3)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hβ0.le), inv_mul_le_iff₀ hβ0]
    refine ((hRat p hp).2 i (Finset.mem_Icc.2 ⟨h1, h3⟩)).trans ?_
    rw [mul_comm β]
    exact mul_le_mul_of_nonneg_left hRβ hK0.le
  have hφD : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i φ p‖ ≤ K := by
    intro p hp i h1 h3
    have hi0 : i ≠ 0 := by omega
    have hHβ : 0 < H * β ^ 2 := by positivity
    rw [hφdef, discard_affine hi0 ((hFat p hp).1.of_le (hcast i h3)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hHβ.le), inv_mul_le_iff₀ hHβ]
    refine ((hFat p hp).2 i (Finset.mem_Icc.2 ⟨h1, h3⟩)).trans ?_
    rw [mul_comm (H * β ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    exact (pow_le_pow_left₀ hR0 hRβ 2).trans (le_mul_of_one_le_left (sq_nonneg _) hH)
  have hlip : ∀ G : (Site l → ℝ) × ℝ → ℝ, ContDiffOn ℝ 3 G U →
      (∀ p ∈ U, ‖iteratedFDeriv ℝ 1 G p‖ ≤ K) → ∀ p ∈ U, |G p - G (Z, s)| ≤ 1 / 2 := by
    intro G hG hD p hp
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G) (s := U) (C := K)
      (fun q hq => (hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num))
      (fun q hq => by rw [← norm_iteratedFDeriv_one]; exact hD q hq) (convex_ball _ _) hZU hp
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have h1 : ‖p - (Z, s)‖ ≤ 1 / (2 * K) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hp).le.trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_left h1 hK0.le).trans_eq ?_
    field_simp
  have huZ : u (Z, s) = 1 := by
    rw [huval, ← hβ, div_self hβ0.ne']
  have hurange : ∀ p ∈ U, 1 / 2 ≤ u p ∧ u p ≤ 3 / 2 := fun p hp => by
    have h := abs_le.1 (hlip u hu3 (fun q hq => huD q hq 1 le_rfl (by norm_num)) p hp)
    rw [huZ] at h
    constructor <;> linarith [h.1, h.2]
  have hφrange : ∀ p ∈ U, ‖φ p‖ ≤ 2 := fun p hp => by
    have h := abs_le.1 (hlip φ hφ3 (fun q hq => hφD q hq 1 le_rfl (by norm_num)) p hp)
    have hφZ : φ (Z, s) ≤ 1 := by
      have hHβ : 0 < H * β ^ 2 := by positivity
      rw [hφdef]
      simp only [add_zero]
      rw [inv_mul_le_iff₀ hHβ, mul_one, hβ]
      exact hX
    have hφ0 : 0 ≤ φ p := by
      rw [hφdef]
      simp only [add_zero]
      exact mul_nonneg (by positivity) (hF0 p)
    rw [Real.norm_of_nonneg hφ0]
    linarith [h.2]
  have hmaps : Set.MapsTo u U (Set.Ioi (1 / 4)) := fun p hp => by
    have := (hurange p hp).1
    exact Set.mem_Ioi.2 (by linarith)
  have hrad : ∀ (Z' : Site l → ℝ) (s' : ℝ), ‖Z' - Z‖ ≤ min (ρ / 2) (1 / (4 * K)) →
      |s' - s| ≤ min (ρ / 2) (1 / (4 * K)) → (Z', s') ∈ U := by
    intro Z' s' h1 h2
    have hlt : min (ρ / 2) (1 / (4 * K)) < ρ₁ := by
      refine lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt ?_)
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [hUdef, Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    exact (max_le h1 h2).trans_lt hlt
  have hinv : ContDiffOn ℝ 3 (fun y : ℝ => y⁻¹ ^ 2) (Set.Ioi (1 / 4)) := fun y hy => by
    have hy0 : y ≠ 0 := by
      have := Set.mem_Ioi.1 hy
      exact (by linarith : (0 : ℝ) < y).ne'
    exact ((contDiffAt_inv ℝ hy0).pow 2).contDiffWithinAt
  have hlog : ContDiffOn ℝ 3 Real.log (Set.Ioi (1 / 4)) :=
    Real.contDiffOn_log.mono fun y hy => by
      have := Set.mem_Ioi.1 hy
      exact (by linarith : (0 : ℝ) < y).ne'
  have hRB : ∀ p ∈ U, 0 < R p + B₀ := fun p hp => by
    have h := (hurange p hp).1
    rw [huval, le_div_iff₀ hβ0] at h
    linarith
  have hK4 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have hK30 : 0 ≤ K ^ 3 := by positivity
  constructor
  · intro Z' s' h1 h2
    have hp := hrad Z' s' h1 h2
    set h : (Site l → ℝ) × ℝ → ℝ := (fun y : ℝ => y⁻¹ ^ 2) ∘ u with hhdef
    have hh3 : ContDiffOn ℝ 3 h U := hinv.comp hu3 hmaps
    have hY : ∀ q ∈ U, F q / (H * (R q + B₀) ^ 2) = φ q * h q := fun q hq => by
      have := (hRB q hq).ne'
      have := hβ0.ne'
      have := hH0.ne'
      simp only [hhdef, hφdef, Function.comp_apply, huval, add_zero]
      field_simp
    have heq : (fun p => F p / (H * (R p + B₀) ^ 2)) =ᶠ[𝓝 (Z', s')] fun q => φ q * h q :=
      eventuallyEq_of_mem (hU.mem_nhds hp) hY
    refine ⟨((hφ3.mul hh3).contDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq heq,
      fun i hi => ?_⟩
    obtain ⟨-, hi3⟩ := Finset.mem_Icc.1 hi
    rw [(heq.iteratedFDeriv ℝ i).self_of_nhds, ← iteratedFDerivWithin_of_isOpen i hU hp]
    refine (norm_iteratedFDerivWithin_mul_le hφ3 hh3 hU.uniqueDiffOn hp (hcast i hi3)).trans ?_
    have hterm : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j φ U (Z', s')‖ *
          ‖iteratedFDerivWithin ℝ (i - j) h U (Z', s')‖ ≤
        (i.choose j : ℝ) * (2 * K * (6 * 768 * K ^ 3)) := by
      intro j hj
      have hj3 : j ≤ 3 := by
        have := Finset.mem_range.1 hj
        omega
      have hA : ‖iteratedFDerivWithin ℝ j φ U (Z', s')‖ ≤ 2 * K := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0, norm_iteratedFDerivWithin_zero]
          exact (hφrange _ hp).trans (by linarith)
        · rw [iteratedFDerivWithin_of_isOpen j hU hp]
          exact (hφD _ hp j h0 hj3).trans (by linarith)
      have hBd : ‖iteratedFDerivWithin ℝ (i - j) h U (Z', s')‖ ≤ 6 * 768 * K ^ 3 :=
        discard_comp hinv hu3 hU hmaps hp hK
          (fun a ha => discard_invSq (hurange _ hp).1 ha) (huD _ hp) (by omega)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hBd (norm_nonneg _) (by linarith))
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h8 : ((2 ^ i : ℕ) : ℝ) ≤ 8 := by
      have : 2 ^ i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hi3
      exact_mod_cast this
    calc ((2 ^ i : ℕ) : ℝ) * (2 * K * (6 * 768 * K ^ 3))
        ≤ 8 * (2 * K * (6 * 768 * K ^ 3)) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 73728 * K ^ 4 := by ring
      _ ≤ 110592 * K ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · intro Z' s' h1 h2
    have hp := hrad Z' s' h1 h2
    have hlogu : ContDiffOn ℝ 3 (Real.log ∘ u) U := hlog.comp hu3 hmaps
    have hL : ∀ q ∈ U, Real.log (R q + B₀) = 1 * (Real.log ∘ u) q + Real.log β := fun q hq => by
      rw [one_mul, Function.comp_apply, huval, Real.log_div (hRB q hq).ne' hβ0.ne',
        sub_add_cancel]
    have heq : (fun p => Real.log (R p + B₀)) =ᶠ[𝓝 (Z', s')]
        fun q => 1 * (Real.log ∘ u) q + Real.log β :=
      eventuallyEq_of_mem (hU.mem_nhds hp) hL
    have hat := hlogu.contDiffAt (hU.mem_nhds hp)
    refine ⟨((contDiffAt_const.mul hat).add contDiffAt_const).congr_of_eventuallyEq heq,
      fun i hi => ?_⟩
    obtain ⟨hi1, hi3⟩ := Finset.mem_Icc.1 hi
    have hi0 : i ≠ 0 := by omega
    rw [(heq.iteratedFDeriv ℝ i).self_of_nhds,
      discard_affine hi0 (hat.of_le (hcast i hi3)), one_smul,
      ← iteratedFDerivWithin_of_isOpen i hU hp]
    refine (discard_comp hlog hu3 hU hmaps hp hK
      (fun a ha => discard_logD (hurange _ hp).1 (hurange _ hp).2 ha) (huD _ hp) hi3).trans ?_
    calc 6 * 16 * K ^ 3 ≤ 110592 * K ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) hK30
      _ ≤ 110592 * K ^ 4 := mul_le_mul_of_nonneg_left hK4 (by norm_num)

/-! ### The derivatives along lines -/

/-- First and second derivative of `G` along a line at a `C²` point. -/
private theorem discard_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    {b : E} (hG : ContDiffAt ℝ 2 G b) (e : E) :
    (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun t : ℝ => G (b + t • e)) (fderiv ℝ G (b + t • e) e) t) ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ G (b + t • e) e)
        (iteratedFDeriv ℝ 2 G b (fun _ => e)) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add b
  constructor
  · have h1 : ∀ᶠ z in 𝓝 b, DifferentiableAt ℝ G z :=
      (hG.eventually (by decide)).mono fun z hz => hz.differentiableAt (by decide)
    have h2 : Tendsto (fun t : ℝ => b + t • e) (𝓝 0) (𝓝 b) := by
      have := (hline 0).continuousAt.tendsto
      simpa using this
    filter_upwards [h2.eventually h1] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline t)
  · have h3 : DifferentiableAt ℝ (fderiv ℝ G) b :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h4 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) b) (b + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact h3.hasFDerivAt
    have h5 := (h4.comp_hasDerivAt (0 : ℝ) (hline 0)).clm_apply (hasDerivAt_const (0 : ℝ) e)
    rw [iteratedFDeriv_two_apply]
    simpa using h5

/-- The derivative of `w/(H(u + B)²)`. -/
private theorem discard_quot {u w : ℝ → ℝ} {u' w' B H x : ℝ} (hu : HasDerivAt u u' x)
    (hw : HasDerivAt w w' x) (hH : H ≠ 0) (h0 : u x + B ≠ 0) :
    HasDerivAt (fun t => w t / (H * (u t + B) ^ 2))
      (w' / (H * (u x + B) ^ 2) - 2 * w x * u' / (H * (u x + B) ^ 3)) x := by
  have h := hw.div (((hu.add_const B).pow 2).const_mul H) (mul_ne_zero hH (pow_ne_zero 2 h0))
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  field_simp

/-- First and second derivative of `w/(H(u + B)²)` at `0`. -/
private theorem discard_quot2 {u w u' w' : ℝ → ℝ} {u2 w2 B H : ℝ}
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (u' t) t)
    (hw : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt w (w' t) t)
    (hu2 : HasDerivAt u' u2 0) (hw2 : HasDerivAt w' w2 0) (hH : H ≠ 0) (h0 : u 0 + B ≠ 0) :
    deriv (fun t => w t / (H * (u t + B) ^ 2)) 0 =
        w' 0 / (H * (u 0 + B) ^ 2) - 2 * w 0 * u' 0 / (H * (u 0 + B) ^ 3) ∧
      deriv (deriv fun t => w t / (H * (u t + B) ^ 2)) 0 =
        w2 / (H * (u 0 + B) ^ 2) - 4 * w' 0 * u' 0 / (H * (u 0 + B) ^ 3) -
          2 * w 0 * u2 / (H * (u 0 + B) ^ 3) + 6 * w 0 * u' 0 ^ 2 / (H * (u 0 + B) ^ 4) := by
  have h1 := hu.self_of_nhds
  have h2 := hw.self_of_nhds
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), u t + B ≠ 0 :=
    (h1.continuousAt.add continuousAt_const).eventually_ne h0
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => w t / (H * (u t + B) ^ 2))
      (w' t / (H * (u t + B) ^ 2) - 2 * w t * u' t / (H * (u t + B) ^ 3)) t := by
    filter_upwards [hu, hw, hne] with t a b c
    exact discard_quot a b hH c
  refine ⟨hd.self_of_nhds.deriv, ?_⟩
  have he : deriv (fun t => w t / (H * (u t + B) ^ 2)) =ᶠ[𝓝 0]
      fun t => w' t / (H * (u t + B) ^ 2) - 2 * w t * u' t / (H * (u t + B) ^ 3) :=
    hd.mono fun t ht => ht.deriv
  rw [he.deriv_eq]
  have hA := hw2.div (((h1.add_const B).pow 2).const_mul H) (mul_ne_zero hH (pow_ne_zero 2 h0))
  have hB := ((h2.const_mul 2).mul hu2).div (((h1.add_const B).pow 3).const_mul H)
    (mul_ne_zero hH (pow_ne_zero 3 h0))
  refine (hA.sub hB).deriv.trans ?_
  simp only [Pi.pow_apply, Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- First and second derivative of `log(u + B)` at `0`. -/
private theorem discard_log2 {u u' : ℝ → ℝ} {u2 B : ℝ}
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (u' t) t) (hu2 : HasDerivAt u' u2 0)
    (h0 : u 0 + B ≠ 0) :
    deriv (fun t => Real.log (u t + B)) 0 = u' 0 / (u 0 + B) ∧
      deriv (deriv fun t => Real.log (u t + B)) 0 =
        u2 / (u 0 + B) - u' 0 ^ 2 / (u 0 + B) ^ 2 := by
  have h1 := hu.self_of_nhds
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), u t + B ≠ 0 :=
    (h1.continuousAt.add continuousAt_const).eventually_ne h0
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => Real.log (u t + B)) (u' t / (u t + B)) t := by
    filter_upwards [hu, hne] with t a c
    exact (a.add_const B).log c
  refine ⟨hd.self_of_nhds.deriv, ?_⟩
  have he : deriv (fun t => Real.log (u t + B)) =ᶠ[𝓝 0] fun t => u' t / (u t + B) :=
    hd.mono fun t ht => ht.deriv
  rw [he.deriv_eq]
  refine (hu2.div (h1.add_const B) h0).deriv.trans ?_
  field_simp

/-- The second derivative of `Y` in the direction `e` is that of `t ↦ Y(b + te)`. -/
private theorem discard_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : E → ℝ}
    {b : E} (hY : ContDiffAt ℝ 2 Y b) (e : E) :
    fderiv ℝ Y b e = deriv (fun t : ℝ => Y (b + t • e)) 0 ∧
      iteratedFDeriv ℝ 2 Y b (fun _ => e) = deriv (deriv fun t : ℝ => Y (b + t • e)) 0 := by
  obtain ⟨h1, h2⟩ := discard_line hY e
  refine ⟨?_, ?_⟩
  · rw [h1.self_of_nhds.deriv, zero_smul, add_zero]
  · have he : deriv (fun t : ℝ => Y (b + t • e)) =ᶠ[𝓝 0]
        fun t => fderiv ℝ Y (b + t • e) e := h1.mono fun t ht => ht.deriv
    rw [he.deriv_eq, h2.deriv]

/-- Time derivative, gradient and Laplacian of `f/(H(r + B₀)²)` and of `log(r + B₀)` at a `C³`
point. -/
theorem discard_slices {l : ℕ} [NeZero l] (R F : (Site l → ℝ) × ℝ → ℝ)
    (Z : Site l → ℝ) (s B H : ℝ) (hR : ContDiffAt ℝ 3 R (Z, s)) (hF : ContDiffAt ℝ 3 F (Z, s))
    (hH : H ≠ 0) (h0 : 0 < R (Z, s) + B) :
    let y : Site l → Site l → ℝ := fun a => Pi.single a 1
    let Y : (Site l → ℝ) × ℝ → ℝ := fun p => F p / (H * (R p + B) ^ 2)
    let L : (Site l → ℝ) × ℝ → ℝ := fun p => Real.log (R p + B)
    let dR : Site l → ℝ := fun a => fderiv ℝ (fun z => R (z, s)) Z (y a)
    let dF : Site l → ℝ := fun a => fderiv ℝ (fun z => F (z, s)) Z (y a)
    let Bc := R (Z, s) + B
    (deriv (fun t => Y (Z, t)) s = deriv (fun t => F (Z, t)) s / (H * Bc ^ 2) -
        2 * F (Z, s) * deriv (fun t => R (Z, t)) s / (H * Bc ^ 3)) ∧
    (deriv (fun t => L (Z, t)) s = deriv (fun t => R (Z, t)) s / Bc) ∧
    (∀ a, fderiv ℝ (fun z => Y (z, s)) Z (y a) =
        dF a / (H * Bc ^ 2) - 2 * F (Z, s) * dR a / (H * Bc ^ 3)) ∧
    (∀ a, fderiv ℝ (fun z => L (z, s)) Z (y a) = dR a / Bc) ∧
    (laplacianAt (fun z => Y (z, s)) Z = laplacianAt (fun z => F (z, s)) Z / (H * Bc ^ 2) -
        4 * (∑ a, dF a * dR a) / (H * Bc ^ 3) -
        2 * F (Z, s) * laplacianAt (fun z => R (z, s)) Z / (H * Bc ^ 3) +
        6 * F (Z, s) * (∑ a, dR a ^ 2) / (H * Bc ^ 4)) ∧
    (laplacianAt (fun z => L (z, s)) Z =
        laplacianAt (fun z => R (z, s)) Z / Bc - (∑ a, dR a ^ 2) / Bc ^ 2) := by
  intro y Y L dR dF Bc
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hZ : ContDiffAt ℝ 3 (fun z : Site l → ℝ => (z, s)) Z := contDiffAt_id.prodMk contDiffAt_const
  have ht : ContDiffAt ℝ 3 (fun t : ℝ => (Z, t)) s := contDiffAt_const.prodMk contDiffAt_id
  have hRs : ContDiffAt ℝ 3 (fun z => R (z, s)) Z := hR.comp Z hZ
  have hFs : ContDiffAt ℝ 3 (fun z => F (z, s)) Z := hF.comp Z hZ
  have hRt : HasDerivAt (fun t => R (Z, t)) (deriv (fun t => R (Z, t)) s) s :=
    ((hR.comp s ht).differentiableAt (by norm_num)).hasDerivAt
  have hFt : HasDerivAt (fun t => F (Z, t)) (deriv (fun t => F (Z, t)) s) s :=
    ((hF.comp s ht).differentiableAt (by norm_num)).hasDerivAt
  have hBc : Bc ≠ 0 := h0.ne'
  have hYs : ContDiffAt ℝ 2 (fun z => Y (z, s)) Z :=
    (hFs.of_le h23).div (contDiffAt_const.mul (((hRs.of_le h23).add contDiffAt_const).pow 2))
      (mul_ne_zero hH (pow_ne_zero 2 hBc))
  have hLs : ContDiffAt ℝ 2 (fun z => L (z, s)) Z :=
    ((hRs.of_le h23).add contDiffAt_const).log hBc
  have hline : ∀ a,
      (fderiv ℝ (fun z => Y (z, s)) Z (y a) =
          dF a / (H * Bc ^ 2) - 2 * F (Z, s) * dR a / (H * Bc ^ 3)) ∧
      (iteratedFDeriv ℝ 2 (fun z => Y (z, s)) Z (fun _ => y a) =
        iteratedFDeriv ℝ 2 (fun z => F (z, s)) Z (fun _ => y a) / (H * Bc ^ 2) -
          4 * (dF a * dR a) / (H * Bc ^ 3) -
          2 * F (Z, s) * iteratedFDeriv ℝ 2 (fun z => R (z, s)) Z (fun _ => y a) / (H * Bc ^ 3) +
          6 * F (Z, s) * dR a ^ 2 / (H * Bc ^ 4)) ∧
      (fderiv ℝ (fun z => L (z, s)) Z (y a) = dR a / Bc) ∧
      (iteratedFDeriv ℝ 2 (fun z => L (z, s)) Z (fun _ => y a) =
        iteratedFDeriv ℝ 2 (fun z => R (z, s)) Z (fun _ => y a) / Bc - dR a ^ 2 / Bc ^ 2) := by
    intro a
    obtain ⟨u1, u2⟩ := discard_line (hRs.of_le h23) (y a)
    obtain ⟨w1, w2⟩ := discard_line (hFs.of_le h23) (y a)
    have h00 : (fun t : ℝ => R (Z + t • y a, s)) 0 + B ≠ 0 := by
      simpa only [zero_smul, add_zero] using hBc
    have hq := discard_quot2 (H := H) (B := B) u1 w1 u2 w2 hH h00
    have hg := discard_log2 (B := B) u1 u2 h00
    have hY2 := discard_second hYs (y a)
    have hL2 := discard_second hLs (y a)
    simp only [zero_smul, add_zero] at hq hg
    refine ⟨hY2.1.trans hq.1, ?_, hL2.1.trans hg.1, hL2.2.trans hg.2⟩
    refine hY2.2.trans (hq.2.trans ?_)
    simp only [dF, dR, Bc]
    ring
  refine ⟨?_, ?_, fun a => (hline a).1, fun a => (hline a).2.2.1, ?_, ?_⟩
  · exact (discard_quot hRt hFt hH hBc).deriv
  · exact (hRt.add_const B).log hBc |>.deriv
  · have e : ∀ G : (Site l → ℝ) → ℝ, laplacianAt G Z =
        ∑ a, iteratedFDeriv ℝ 2 G Z (fun _ => y a) := fun G => by
      unfold laplacianAt
      refine Finset.sum_congr rfl fun a _ => ?_
      congr!
    rw [e, e, e, Finset.sum_congr rfl fun a _ => (hline a).2.1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  · have e : ∀ G : (Site l → ℝ) → ℝ, laplacianAt G Z =
        ∑ a, iteratedFDeriv ℝ 2 G Z (fun _ => y a) := fun G => by
      unfold laplacianAt
      refine Finset.sum_congr rfl fun a _ => ?_
      congr!
    rw [e, e, Finset.sum_congr rfl fun a _ => (hline a).2.2.2]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div]

/-! ### Drift and bracket of the ratio -/

/-- With `X = f/(r + B₀)² ≤ H`: the drift of `Y = X/H` is at most `(1/2)(1/4 − Y)`, from the four
stopped estimates of §30.2. -/
theorem discard_drift {R F B₀ H C γ gR gF Gfr Gr Gf : ℝ} (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hB : 0 < B₀) (hC : 1 ≤ C) (hH : 32 * C ^ 2 ≤ H) (hγ : 0 < γ)
    (hγs : Real.sqrt γ ≤ 1 / (64 * C)) (hγH : γ ≤ 1 / (320 * C * H))
    (hX : F ≤ H * (R + B₀) ^ 2) (hgR : |gR| ≤ C * Real.sqrt γ * R)
    (hgF : gF ≤ -F + C * Real.sqrt F * R + C * Real.sqrt γ * F ^ (3 / 4 : ℝ) * Real.sqrt R)
    (hGr : Gr ≤ C * γ * F) (hGf : Gf ≤ C * γ * F ^ 2) (hGfr : Gfr ^ 2 ≤ Gf * Gr)
    (hGr0 : 0 ≤ Gr) :
    gF / (H * (R + B₀) ^ 2) - 2 * F * gR / (H * (R + B₀) ^ 3) - 2 * Gfr / (H * (R + B₀) ^ 3) +
        3 * F * Gr / (H * (R + B₀) ^ 4) ≤
      1 / 2 * (1 / 4 - F / (H * (R + B₀) ^ 2)) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = R + B₀ := ⟨_, rfl⟩
  rw [← hBdef] at hX ⊢
  have hB0 : 0 < B := by rw [hBdef]; linarith
  have hRB : R ≤ B := by rw [hBdef]; linarith
  have hC0 : 0 < C := by linarith
  have hH1 : 1 ≤ H := le_trans (by nlinarith) hH
  have hH0 : 0 < H := by linarith
  have hsγ : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  obtain ⟨X, hXdef⟩ : ∃ X, X = F / B ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hXH : X ≤ H := by
    rw [hXdef, div_le_iff₀ (pow_pos hB0 2)]
    exact hX
  obtain ⟨q, hqdef⟩ : ∃ q, q = Real.sqrt F / B := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hqX : q ^ 2 = X := by rw [hqdef, hXdef, div_pow, Real.sq_sqrt hF]
  have hFX : F = X * B ^ 2 := by
    rw [hXdef]
    field_simp
  have hsF : Real.sqrt F = q * B := by
    rw [hqdef]
    field_simp
  have t1 : gF / B ^ 2 ≤ -X + C * q + C * Real.sqrt γ * H := by
    have h34 : F ^ (3 / 4 : ℝ) * Real.sqrt R ≤ H * B ^ 2 := by
      have h1 : F ^ (3 / 4 : ℝ) ≤ (H * B ^ 2) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hF hX (by norm_num)
      have h2 : (H * B ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt B = H ^ (3 / 4 : ℝ) * B ^ 2 := by
        rw [Real.mul_rpow hH0.le (sq_nonneg B), mul_assoc, ← Real.rpow_natCast B 2,
          ← Real.rpow_mul hB0.le, Real.sqrt_eq_rpow, ← Real.rpow_add hB0]
        norm_num
      have h3 : H ^ (3 / 4 : ℝ) ≤ H := by
        have := Real.rpow_le_rpow_of_exponent_le hH1 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      calc F ^ (3 / 4 : ℝ) * Real.sqrt R ≤ (H * B ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt B :=
            mul_le_mul h1 (Real.sqrt_le_sqrt hRB) (Real.sqrt_nonneg _)
              (Real.rpow_nonneg (by positivity) _)
        _ = H ^ (3 / 4 : ℝ) * B ^ 2 := h2
        _ ≤ H * B ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have h2 : C * Real.sqrt F * R ≤ C * q * B ^ 2 := by
      rw [hsF, show C * q * B ^ 2 = C * (q * B) * B by ring]
      exact mul_le_mul_of_nonneg_left hRB (by positivity)
    have h3 : C * Real.sqrt γ * F ^ (3 / 4 : ℝ) * Real.sqrt R ≤ C * Real.sqrt γ * H * B ^ 2 := by
      rw [mul_assoc, mul_assoc (C * Real.sqrt γ) H]
      exact mul_le_mul_of_nonneg_left h34 (by positivity)
    have h4 : F = X * B ^ 2 := hFX
    rw [div_le_iff₀ (pow_pos hB0 2)]
    nlinarith
  have t2 : -(2 * F * gR) / B ^ 3 ≤ 2 * C * Real.sqrt γ * H := by
    rw [div_le_iff₀ (pow_pos hB0 3)]
    have h1 : -gR ≤ C * Real.sqrt γ * B :=
      (neg_le_abs gR).trans (hgR.trans (mul_le_mul_of_nonneg_left hRB (by positivity)))
    have h2 : F ≤ H * B ^ 2 := hX
    calc -(2 * F * gR) = 2 * F * -gR := by ring
      _ ≤ 2 * F * (C * Real.sqrt γ * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * (H * B ^ 2) * (C * Real.sqrt γ * B) := by gcongr
      _ = 2 * C * Real.sqrt γ * H * B ^ 3 := by ring
  have t3 : -(2 * Gfr) / B ^ 3 ≤ 2 * C * γ * H ^ 2 := by
    have h1 : |Gfr| ≤ C * γ * F * Real.sqrt F := by
      refine abs_le_of_sq_le_sq (hGfr.trans ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt hF]
      calc Gf * Gr ≤ (C * γ * F ^ 2) * (C * γ * F) :=
            mul_le_mul hGf hGr hGr0 (by positivity)
        _ = (C * γ * F) ^ 2 * F := by ring
    have hqH : q ≤ H := by nlinarith
    have h2 : F * Real.sqrt F ≤ H * H * B ^ 3 := by
      rw [hsF, hFX, show X * B ^ 2 * (q * B) = X * q * B ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hXH hqH hq0 hH0.le) (by positivity)
    rw [div_le_iff₀ (pow_pos hB0 3)]
    have h3 : -Gfr ≤ C * γ * F * Real.sqrt F := (neg_le_abs _).trans h1
    have h4 : C * γ * (F * Real.sqrt F) ≤ C * γ * (H * H * B ^ 3) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have t4 : 3 * F * Gr / B ^ 4 ≤ 3 * C * γ * H ^ 2 := by
    rw [div_le_iff₀ (pow_pos hB0 4)]
    have h2 : F ≤ H * B ^ 2 := hX
    calc 3 * F * Gr ≤ 3 * F * (C * γ * F) := mul_le_mul_of_nonneg_left hGr (by positivity)
      _ = 3 * C * γ * (F * F) := by ring
      _ ≤ 3 * C * γ * ((H * B ^ 2) * (H * B ^ 2)) := by gcongr
      _ = 3 * C * γ * H ^ 2 * B ^ 4 := by ring
  have hsum : gF / (H * B ^ 2) - 2 * F * gR / (H * B ^ 3) - 2 * Gfr / (H * B ^ 3) +
      3 * F * Gr / (H * B ^ 4) =
      (gF / B ^ 2 + -(2 * F * gR) / B ^ 3 + -(2 * Gfr) / B ^ 3 + 3 * F * Gr / B ^ 4) / H := by
    field_simp
    ring
  have hY : F / (H * B ^ 2) = X / H := by
    rw [hXdef]
    field_simp
  rw [hsum, hY]
  have hCq : C * q ≤ X / 4 + C ^ 2 := by
    rw [← hqX]
    nlinarith [sq_nonneg (q / 2 - C)]
  have h5 : 3 * C * Real.sqrt γ ≤ 3 / 64 := by
    have := mul_le_mul_of_nonneg_left hγs (show 0 ≤ 3 * C by positivity)
    refine this.trans_eq ?_
    field_simp
  have h6 : 5 * C * γ * H ≤ 1 / 64 := by
    have := mul_le_mul_of_nonneg_left hγH (show 0 ≤ 5 * C * H by positivity)
    have e : 5 * C * H * (1 / (320 * C * H)) = 1 / 64 := by
      field_simp
      norm_num
    rw [e] at this
    linarith
  have h7 : C ^ 2 / H ≤ 1 / 32 := by
    rw [div_le_iff₀ hH0]
    linarith
  have hnum : (gF / B ^ 2 + -(2 * F * gR) / B ^ 3 + -(2 * Gfr) / B ^ 3 + 3 * F * Gr / B ^ 4) / H ≤
      (-X + (X / 4 + C ^ 2) + 3 * C * Real.sqrt γ * H + 5 * C * γ * H ^ 2) / H :=
    div_le_div_of_nonneg_right (by linarith) hH0.le
  refine hnum.trans ?_
  have e : (-X + (X / 4 + C ^ 2) + 3 * C * Real.sqrt γ * H + 5 * C * γ * H ^ 2) / H =
      -(3 / 4) * (X / H) + C ^ 2 / H + 3 * C * Real.sqrt γ + 5 * C * γ * H := by
    field_simp
    ring
  rw [e]
  have h8 : 0 ≤ X / H := by positivity
  linarith

/-- The bracket of `Y = X/H`, `X ≤ H`: at most `10 C γ H`. -/
theorem discard_bracket {l : ℕ} [NeZero l] {R F B₀ H C γ β : ℝ} (dR dF : Site l → ℝ)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 < B₀) (hC : 1 ≤ C) (hH : 1 ≤ H) (hγ : 0 < γ) (hβ : 0 ≤ β)
    (hX : F ≤ H * (R + B₀) ^ 2) (hGr : β * ∑ a, dR a ^ 2 ≤ C * γ * F)
    (hGf : β * ∑ a, dF a ^ 2 ≤ C * γ * F ^ 2) :
    β * ∑ a, (dF a / (H * (R + B₀) ^ 2) - 2 * F * dR a / (H * (R + B₀) ^ 3)) ^ 2 ≤
      10 * C * γ * H := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = R + B₀ := ⟨_, rfl⟩
  rw [← hBdef] at hX ⊢
  have hB0 : 0 < B := by rw [hBdef]; linarith
  have hH0 : 0 < H := by linarith
  have hC0 : 0 < C := by linarith
  have h1 : ∑ a, (dF a / (H * B ^ 2) - 2 * F * dR a / (H * B ^ 3)) ^ 2 ≤
      2 / (H * B ^ 2) ^ 2 * (∑ a, dF a ^ 2) + 8 * F ^ 2 / (H * B ^ 3) ^ 2 * ∑ a, dR a ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have e : 2 / (H * B ^ 2) ^ 2 * dF a ^ 2 + 8 * F ^ 2 / (H * B ^ 3) ^ 2 * dR a ^ 2 =
        2 * (dF a / (H * B ^ 2)) ^ 2 + 2 * (2 * F * dR a / (H * B ^ 3)) ^ 2 := by
      ring
    rw [e]
    nlinarith [sq_nonneg (dF a / (H * B ^ 2) + 2 * F * dR a / (H * B ^ 3))]
  have h2 := mul_le_mul_of_nonneg_left h1 hβ
  refine h2.trans ?_
  have h3 : β * (2 / (H * B ^ 2) ^ 2 * (∑ a, dF a ^ 2) +
      8 * F ^ 2 / (H * B ^ 3) ^ 2 * ∑ a, dR a ^ 2) =
      2 / (H * B ^ 2) ^ 2 * (β * ∑ a, dF a ^ 2) +
        8 * F ^ 2 / (H * B ^ 3) ^ 2 * (β * ∑ a, dR a ^ 2) := by ring
  rw [h3]
  have h4 : F ≤ H * B ^ 2 := hX
  have h5 : 2 / (H * B ^ 2) ^ 2 * (β * ∑ a, dF a ^ 2) ≤ 2 * C * γ := by
    refine (mul_le_mul_of_nonneg_left hGf (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 2 * (C * γ * F ^ 2) ≤ 2 * (C * γ * (H * B ^ 2) ^ 2) := by gcongr
      _ = 2 * C * γ * (H * B ^ 2) ^ 2 := by ring
  have h6 : 8 * F ^ 2 / (H * B ^ 3) ^ 2 * (β * ∑ a, dR a ^ 2) ≤ 8 * C * γ * H := by
    refine (mul_le_mul_of_nonneg_left hGr (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 8 * F ^ 2 * (C * γ * F) = 8 * C * γ * F ^ 3 := by ring
      _ ≤ 8 * C * γ * (H * B ^ 2) ^ 3 := by gcongr
      _ = 8 * C * γ * H * (H * B ^ 3) ^ 2 := by ring
  have h7 : 2 * C * γ ≤ 2 * C * γ * H := le_mul_of_one_le_right (by positivity) hH
  linarith

/-! ### One grid step of a functional with joint caps -/

open scoped Classical in
/-- The truncated coordinates of a standard Gaussian vector have mean zero. -/
private theorem discard_odd {l : ℕ} [NeZero l] (x : ℝ) (y : Site l) :
    ∫ w, (if w ∈ gaussFreezeSet x then w y else 0) ∂stdGauss (Site l) = 0 := by
  set f : (Site l → ℝ) → ℝ := fun w => if w ∈ gaussFreezeSet x then w y else 0 with hf
  have hneg : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hpi : MeasurePreserving (fun (w : Site l → ℝ) i => -w i) (stdGauss (Site l))
      (stdGauss (Site l)) := by
    unfold stdGauss
    exact measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
      fun _ => hneg
  have hodd : ∀ w : Site l → ℝ, f (fun i => -w i) = -f w := by
    intro w
    have h : (fun i => -w i) ∈ gaussFreezeSet x ↔ w ∈ gaussFreezeSet x := by
      simp [gaussFreezeSet]
    simp only [hf, h]
    split_ifs <;> simp
  have hfm : Measurable f := by
    have hB : MeasurableSet (gaussFreezeSet (ι := Site l) x) := by
      have e : gaussFreezeSet (ι := Site l) x = ⋂ y, {w : Site l → ℝ | |w y| ≤ x} := by
        ext w
        simp [gaussFreezeSet]
      rw [e]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
    exact Measurable.ite (p := fun w : Site l → ℝ => w ∈ gaussFreezeSet x) hB
      (measurable_pi_apply y) measurable_const
  have h1 : ∫ w, f w ∂stdGauss (Site l) = ∫ w, f (fun i => -w i) ∂stdGauss (Site l) := by
    conv_lhs => rw [← hpi.map_eq]
    exact integral_map hpi.measurable.aemeasurable hfm.aestronglyMeasurable
  have h2 : ∫ w, f (fun i => -w i) ∂stdGauss (Site l) = -∫ w, f w ∂stdGauss (Site l) := by
    rw [integral_congr_ae (ae_of_all _ hodd), integral_neg]
  linarith

/-- `|Δ_ZF(b)| ≤ d‖D²F(b)‖`. -/
private theorem discard_lap {l : ℕ} [NeZero l] {F : (Site l → ℝ) → ℝ} {b : Site l → ℝ} {K : ℝ}
    (h : ‖iteratedFDeriv ℝ 2 F b‖ ≤ K) : |laplacianAt F b| ≤ (Fintype.card (Site l) : ℝ) * K := by
  unfold laplacianAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 F b).le_opNorm _).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_) (norm_nonneg _)) (by rwa [mul_one])
  have h1 : ‖(Pi.single y 1 : Site l → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  convert h1

/-- Second-order Taylor bound on a ball with derivative caps. -/
private theorem discard_taylor {l : ℕ} [NeZero l] {G : (Site l → ℝ) → ℝ} {b h : Site l → ℝ}
    {r K : ℝ} (hG : Anderson2D.Grid.DerivCap G b r K) (hh : ‖h‖ ≤ r) :
    |G (b + h) - G b - fderiv ℝ G b h| ≤ K * ‖h‖ ^ 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hh
  have hsub : Metric.closedBall b ‖h‖ ⊆ Metric.closedBall b r :=
    Metric.closedBall_subset_closedBall hh
  have hb : b ∈ Metric.closedBall b ‖h‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hbh : b + h ∈ Metric.closedBall b ‖h‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans ((hG b (hsub hb)).2 1 (by simp))
  have h1 : ∀ z ∈ Metric.closedBall b ‖h‖, ‖fderiv ℝ G z - fderiv ℝ G b‖ ≤ K * ‖h‖ := by
    intro z hz
    have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ G)
      (s := Metric.closedBall b ‖h‖) (C := K)
      (fun q hq => ((hG q (hsub hq)).1.fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num))
      (fun q hq => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hG q (hsub hq)).2 2 (by simp))
      (convex_closedBall _ _) hb hz
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rwa [← dist_eq_norm, ← Metric.mem_closedBall]
  have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := G)
    (s := Metric.closedBall b ‖h‖) (φ := fderiv ℝ G b) (C := K * ‖h‖)
    (fun q hq => (hG q (hsub hq)).1.differentiableAt (by norm_num)) h1
    (convex_closedBall _ _) hb hbh
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h3
  refine h3.trans_eq ?_
  ring

/-- A linear form in the unit vectors. -/
private theorem discard_linear {l : ℕ} [NeZero l] (L : (Site l → ℝ) →L[ℝ] ℝ) (w : Site l → ℝ) :
    L w = ∑ y, L (Pi.single y 1) * w y := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- The gradient of a functional along a measurable family of states is measurable. -/
private theorem discard_meas_grad {l : ℕ} [NeZero l] {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] (θ : Ω → Θ) (Z : Ω → Site l → ℝ) (hθ : Measurable θ) (hZ : Measurable Z)
    (Φ : Θ → (Site l → ℝ) × ℝ → ℝ)
    (hΦ : Measurable fun p : Θ × ((Site l → ℝ) × ℝ) => Φ p.1 p.2) (t : ℝ) (G : Set Ω)
    (hG : MeasurableSet G)
    (hd : ∀ ω ∈ G, DifferentiableAt ℝ (fun Z' => Φ (θ ω) (Z', t)) (Z ω)) (y : Site l) :
    Measurable (G.indicator fun ω =>
      fderiv ℝ (fun Z' => Φ (θ ω) (Z', t)) (Z ω) (Pi.single y 1)) := by
  have hτ : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact inv_ne_zero (by positivity)
  refine measurable_of_tendsto_metrizable (f := fun (m : ℕ) => G.indicator fun ω =>
    ((m : ℝ) + 1) * (Φ (θ ω) (Z ω + ((m : ℝ) + 1)⁻¹ • Pi.single y 1, t) - Φ (θ ω) (Z ω, t)))
    (fun m => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · have h1 : Measurable fun ω => Φ (θ ω) (Z ω + ((m : ℝ) + 1)⁻¹ • Pi.single y 1, t) :=
      hΦ.comp (hθ.prodMk ((hZ.add_const _).prodMk measurable_const))
    have h2 : Measurable fun ω => Φ (θ ω) (Z ω, t) :=
      hΦ.comp (hθ.prodMk (hZ.prodMk measurable_const))
    exact (measurable_const.mul (h1.sub h2)).indicator hG
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      have hline : HasDerivAt (fun τ : ℝ => Z ω + τ • (Pi.single y 1 : Site l → ℝ))
          (Pi.single y 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (Pi.single y 1 : Site l → ℝ)).const_add (Z ω)
      have h0 : HasFDerivAt (fun Z' => Φ (θ ω) (Z', t))
          (fderiv ℝ (fun Z' => Φ (θ ω) (Z', t)) (Z ω))
          (Z ω + (0 : ℝ) • (Pi.single y 1 : Site l → ℝ)) := by
        rw [zero_smul, add_zero]
        exact (hd ω hω).hasFDerivAt
      have h := (h0.comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero
      refine (h.comp hτ).congr fun m => ?_
      simp
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

open scoped Classical in
/-- One grid step of a functional `Φ_θ(Z, s)` along a past family of states: on the set `G i`,
where `Φ` has a joint cap `K`, the increment is the generator times the step, the linear noise,
a centred bounded remainder and a deterministic error. -/
theorem discard_step {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {Θ : Type*} [MeasurableSpace Θ]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
    {γ x ρ K : ℝ} (k₀ : ℕ) (θ : GridSpace (Site l) n Ωs → Θ)
    (hθ : Measurable[gridPast k₀] θ) (Φ : Θ → (Site l → ℝ) × ℝ → ℝ)
    (hΦ : Measurable fun p : Θ × ((Site l → ℝ) × ℝ) => Φ p.1 p.2)
    (Z : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ)
    (hZ : ∀ i, Measurable[gridPast (k₀ + i)] (Z i)) (s : ℕ → ℝ)
    (G : ℕ → Set (GridSpace (Site l) n Ωs)) (hG : ∀ i, MeasurableSet[gridPast (k₀ + i)] (G i))
    (hx : 1 ≤ x) (hK : 0 ≤ K) (hv : ∀ j, 0 ≤ g.stepVarN γ j)
    (hgood : ∀ i, ∀ ω ∈ G i, k₀ + i < n ∧ JointCap (Φ (θ ω)) (Z i ω) (s i) ρ K ∧
      0 ≤ s (i + 1) - s i ∧ s (i + 1) - s i ≤ ρ ∧ Real.sqrt (g.stepVarN γ (k₀ + i)) * x ≤ ρ)
    (hβv : ∀ i, k₀ + i < n → |g.stepVarN γ (k₀ + i) - remVar γ (s i) * (s (i + 1) - s i)| ≤
      γ * (s (i + 1) - s i) ^ 2)
    (hβ : ∀ i, 0 ≤ remVar γ (s i)) :
    ∃ (a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ) (dd : ℕ → GridSpace (Site l) n Ωs → ℝ),
      (∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y) ∧
      (∀ i, Measurable[gridPast (k₀ + i + 1)] (dd i)) ∧
      (∀ i, (gridMeasure P)[dd i | gridPast (k₀ + i)] =ᵐ[gridMeasure P] 0) ∧
      (∀ i ω, |dd i ω| ≤ 2 * K * g.stepVarN γ (k₀ + i) * x ^ 2) ∧
      (∀ i, ∀ ω, ω ∉ G i → ∀ y, a i ω y = 0) ∧
      (∀ i, ∀ ω ∈ G i, ∀ y,
        a i ω y = fderiv ℝ (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω) (Pi.single y 1)) ∧
      (∀ i, ∀ ω ∈ G i,
        |Φ (θ ω) (Z i ω + (if drawAt ω (k₀ + i) ∈ gaussFreezeSet x then
              Real.sqrt (g.stepVarN γ (k₀ + i)) • drawAt ω (k₀ + i) else 0), s (i + 1)) -
            Φ (θ ω) (Z i ω, s i) -
            (s (i + 1) - s i) * (deriv (fun t => Φ (θ ω) (Z i ω, t)) (s i) +
              remVar γ (s i) / 2 * laplacianAt (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω)) -
            boxInd x (drawAt ω (k₀ + i)) * Real.sqrt (g.stepVarN γ (k₀ + i)) *
              (∑ y, a i ω y * drawAt ω (k₀ + i) y) - dd i ω| ≤
          K * (s (i + 1) - s i) ^ 2 +
            Real.sqrt (g.stepVarN γ (k₀ + i)) * (Fintype.card (Site l) : ℝ) *
              (K * (s (i + 1) - s i)) * x +
            K * ((Fintype.card (Site l) : ℝ) ^ (3 / 2 : ℝ) *
                g.stepVarN γ (k₀ + i) ^ (3 / 2 : ℝ) / 2 +
              g.stepVarN γ (k₀ + i) * gaussTail (Fintype.card (Site l)) x) +
            g.stepVarN γ (k₀ + i) / 2 *
              ((Fintype.card (Site l) : ℝ) * K * (s (i + 1) - s i)) +
            γ * (s (i + 1) - s i) ^ 2 / 2 * ((Fintype.card (Site l) : ℝ) * K)) := by
  classical
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hx0 : 0 ≤ x := by linarith
  have hBm : MeasurableSet (gaussFreezeSet (ι := Site l) x) := by
    have e : gaussFreezeSet (ι := Site l) x = ⋂ y, {w : Site l → ℝ | |w y| ≤ x} := by
      ext w
      simp [gaussFreezeSet]
    rw [e]
    exact MeasurableSet.iInter fun y =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply y)) measurable_const
  -- differentiability at the two times of a step
  have hcap : ∀ i, ∀ ω ∈ G i,
      Anderson2D.Grid.DerivCap (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω)
        (Real.sqrt (g.stepVarN γ (k₀ + i)) * x) K ∧
      |Φ (θ ω) (Z i ω, s (i + 1)) - Φ (θ ω) (Z i ω, s i) -
        (s (i + 1) - s i) * deriv (fun t => Φ (θ ω) (Z i ω, t)) (s i)| ≤
          K * (s (i + 1) - s i) ^ 2 ∧
      |laplacianAt (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω) -
        laplacianAt (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω)| ≤
          (Fintype.card (Site l) : ℝ) * K * (s (i + 1) - s i) ∧
      (∀ y, |fderiv ℝ (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω) (Pi.single y 1) -
        fderiv ℝ (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω) (Pi.single y 1)| ≤
          K * (s (i + 1) - s i)) ∧
      Anderson2D.Grid.DerivCap (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω) 0 K := by
    intro i ω hω
    obtain ⟨-, hJ, h0, h1, h2⟩ := hgood i ω hω
    have h := jointCap_step (Φ (θ ω)) (Z i ω) (s i) ρ K (s (i + 1) - s i)
      (Real.sqrt (g.stepVarN γ (k₀ + i)) * x) hJ h0 h1 h2
    rwa [add_sub_cancel] at h
  have hd1 : ∀ i, ∀ ω ∈ G i, DifferentiableAt ℝ (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω) :=
    fun i ω hω => ((hcap i ω hω).1 _ (Metric.mem_closedBall_self
      (mul_nonneg (Real.sqrt_nonneg _) hx0))).1.differentiableAt (by norm_num)
  have hd0 : ∀ i, ∀ ω ∈ G i, DifferentiableAt ℝ (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω) :=
    fun i ω hω => ((hcap i ω hω).2.2.2.2 _ (Metric.mem_closedBall_self le_rfl)).1.differentiableAt
      (by norm_num)
  set a : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun i ω y => (G i).indicator
    (fun ω => fderiv ℝ (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω) (Pi.single y 1)) ω with hadef
  set a' : ℕ → GridSpace (Site l) n Ωs → Site l → ℝ := fun i ω y => (G i).indicator
    (fun ω => fderiv ℝ (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω) (Pi.single y 1)) ω
    with ha'def
  have hθi : ∀ i, Measurable[gridPast (k₀ + i)] θ := fun i =>
    hθ.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl
  have ham : ∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a i ω y := fun i y => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i)
    exact discard_meas_grad θ (Z i) (hθi i) (hZ i) Φ hΦ (s i) (G i) (hG i) (hd0 i) y
  have ha'm : ∀ i y, Measurable[gridPast (k₀ + i)] fun ω => a' i ω y := fun i y => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i)
    exact discard_meas_grad θ (Z i) (hθi i) (hZ i) Φ hΦ (s (i + 1)) (G i) (hG i) (hd1 i) y
  set W : ℕ → ℝ × Θ × (Site l → ℝ) × (Site l → ℝ) → (Site l → ℝ) → ℝ := fun i q w => q.1 *
    (if w ∈ gaussFreezeSet x then
      Φ q.2.1 (q.2.2.1 + Real.sqrt (g.stepVarN γ (k₀ + i)) • w, s (i + 1)) -
        Φ q.2.1 (q.2.2.1, s (i + 1)) -
        Real.sqrt (g.stepVarN γ (k₀ + i)) * ∑ y, q.2.2.2 y * w y
    else 0) with hWdef
  set Yd : ℕ → GridSpace (Site l) n Ωs → ℝ × Θ × (Site l → ℝ) × (Site l → ℝ) := fun i ω =>
    ((G i).indicator (fun _ => (1 : ℝ)) ω, θ ω, Z i ω, a' i ω) with hYddef
  have hWm : ∀ i, Measurable (Function.uncurry (W i)) := by
    intro i
    have h1 : Measurable fun q : (ℝ × Θ × (Site l → ℝ) × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2.1 + Real.sqrt (g.stepVarN γ (k₀ + i)) • q.2, s (i + 1)) :=
      hΦ.comp (f := fun q : (ℝ × Θ × (Site l → ℝ) × (Site l → ℝ)) × (Site l → ℝ) =>
        (q.1.2.1, (q.1.2.2.1 + Real.sqrt (g.stepVarN γ (k₀ + i)) • q.2, s (i + 1))))
        (by fun_prop)
    have h2 : Measurable fun q : (ℝ × Θ × (Site l → ℝ) × (Site l → ℝ)) × (Site l → ℝ) =>
        Φ q.1.2.1 (q.1.2.2.1, s (i + 1)) :=
      hΦ.comp (f := fun q : (ℝ × Θ × (Site l → ℝ) × (Site l → ℝ)) × (Site l → ℝ) =>
        (q.1.2.1, (q.1.2.2.1, s (i + 1)))) (by fun_prop)
    have h3 : Measurable fun q : (ℝ × Θ × (Site l → ℝ) × (Site l → ℝ)) × (Site l → ℝ) =>
        ∑ y, q.1.2.2.2 y * q.2 y :=
      Finset.measurable_sum _ fun y _ => by fun_prop
    exact (measurable_fst.comp measurable_fst).mul
      (Measurable.ite (hBm.preimage measurable_snd) ((h1.sub h2).sub (measurable_const.mul h3))
        measurable_const)
  have hYm : ∀ i, Measurable[gridPast (k₀ + i)] (Yd i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i)
    exact (measurable_const.indicator (hG i)).prodMk ((hθi i).prodMk ((hZ i).prodMk
      (Measurable.of_eval fun y => ha'm i y)))
  -- the bound of the second-order remainder
  have hWb : ∀ i ω w, |W i (Yd i ω) w| ≤ K * g.stepVarN γ (k₀ + i) * x ^ 2 := by
    intro i ω w
    have hv0 := hv (k₀ + i)
    have hb0 : 0 ≤ K * g.stepVarN γ (k₀ + i) * x ^ 2 := by positivity
    by_cases hω : ω ∈ G i
    swap
    · simp only [hWdef, hYddef, Set.indicator_of_notMem hω, zero_mul, abs_zero]
      exact hb0
    simp only [hWdef, hYddef, Set.indicator_of_mem hω, one_mul]
    split_ifs with hw
    swap
    · rw [abs_zero]; exact hb0
    have hnw : ‖Real.sqrt (g.stepVarN γ (k₀ + i)) • w‖ ≤
        Real.sqrt (g.stepVarN γ (k₀ + i)) * x := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hx0).2 fun y => ?_)
        (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs]
      exact hw y
    have htay := discard_taylor (hcap i ω hω).1 hnw
    have hlin : fderiv ℝ (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω)
        (Real.sqrt (g.stepVarN γ (k₀ + i)) • w) =
        Real.sqrt (g.stepVarN γ (k₀ + i)) * ∑ y, a' i ω y * w y := by
      rw [map_smul, smul_eq_mul, discard_linear]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [ha'def, Set.indicator_of_mem hω]
    rw [hlin] at htay
    refine htay.trans ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hnw 2
    rw [mul_pow, Real.sq_sqrt hv0] at h2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hK
  set I : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω => ∫ w, W i (Yd i ω) w ∂stdGauss (Site l)
    with hIdef
  have hIb : ∀ i ω, |I i ω| ≤ K * g.stepVarN γ (k₀ + i) * x ^ 2 := fun i ω => by
    have h := norm_integral_le_of_norm_le_const (μ := stdGauss (Site l))
      (C := K * g.stepVarN γ (k₀ + i) * x ^ 2) (f := W i (Yd i ω))
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hWb i ω w)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have hdraw : ∀ k, Measurable[gridPast (k + 1)]
      (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := fun k => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
    by_cases h : k < n
    · simp only [drawAt, dite_eq_left h]
      exact Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
    · simp only [drawAt, dite_eq_right h]
      exact measurable_const
  have hIm : ∀ i, Measurable[gridPast (k₀ + i)] (I i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i)
    exact (((hWm i).stronglyMeasurable.integral_prod_right'
      (ν := stdGauss (Site l))).measurable).comp (hYm i)
  set dd : ℕ → GridSpace (Site l) n Ωs → ℝ := fun i ω =>
    W i (Yd i ω) (drawAt ω (k₀ + i)) - I i ω with hdddef
  have hddm : ∀ i, Measurable[gridPast (k₀ + i + 1)] (dd i) := fun i => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + i + 1)
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k₀ + i) ≤ gridPast (k₀ + i + 1) :=
      gridPast_mono (Nat.le_succ _)
    exact ((hWm i).comp (((hYm i).mono hle le_rfl).prodMk (hdraw (k₀ + i)))).sub
      ((hIm i).mono hle le_rfl)
  refine ⟨a, dd, ham, hddm, fun i => ?_, fun i ω => ?_, fun i ω hω y => ?_,
    fun i ω hω y => ?_, fun i ω hω => ?_⟩
  · -- the remainder is centred
    by_cases hk : k₀ + i < n
    swap
    · have h0 : dd i = 0 := by
        funext ω
        have hω : ω ∉ G i := fun h => hk (hgood i ω h).1
        have hW0 : ∀ w, W i (Yd i ω) w = 0 := fun w => by
          simp only [hWdef, hYddef, Set.indicator_of_notMem hω, zero_mul]
        simp only [hdddef, hIdef, hW0, integral_zero, sub_self, Pi.zero_apply]
      rw [h0, condExp_zero]
    have hm := gridPast_le (ι := Site l) (n := n) (Ωs := Ωs) (k₀ + i)
    set k : Fin n := ⟨k₀ + i, hk⟩ with hkdef
    have hdk : ∀ ω : GridSpace (Site l) n Ωs, drawAt ω (k₀ + i) = ω.2.1 k := fun ω =>
      dite_eq_left hk
    have hG' : Measurable fun ω : GridSpace (Site l) n Ωs => ω.2.1 k :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have hVm : Measurable fun ω => W i (Yd i ω) (ω.2.1 k) :=
      (hWm i).comp (((hYm i).mono hm le_rfl).prodMk hG')
    have hVi : Integrable (fun ω => W i (Yd i ω) (ω.2.1 k)) (gridMeasure P) :=
      Integrable.of_bound hVm.aestronglyMeasurable (K * g.stepVarN γ (k₀ + i) * x ^ 2)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb i ω _)
    have hIi : Integrable (I i) (gridMeasure P) :=
      Integrable.of_bound ((hIm i).mono hm le_rfl).aestronglyMeasurable
        (K * g.stepVarN γ (k₀ + i) * x ^ 2)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hIb i ω)
    have hfz : (gridMeasure P)[fun ω => W i (Yd i ω) (ω.2.1 k) | gridPast (k₀ + i)]
        =ᵐ[gridMeasure P] I i :=
      grid_freeze P k (Yd i) (hYm i) (W i) (hWm i) hVi
    have hII : (gridMeasure P)[I i | gridPast (k₀ + i)] = I i :=
      condExp_of_stronglyMeasurable hm (hIm i).stronglyMeasurable hIi
    have e : dd i = (fun ω => W i (Yd i ω) (ω.2.1 k)) - I i := by
      funext ω
      simp only [hdddef, hdk, Pi.sub_apply]
    rw [e]
    refine (condExp_sub hVi hIi _).trans ?_
    filter_upwards [hfz] with ω hω
    rw [Pi.sub_apply, hω, hII, sub_self, Pi.zero_apply]
  · refine (abs_sub _ _).trans ?_
    have h1 := hWb i ω (drawAt ω (k₀ + i))
    have h2 := hIb i ω
    linarith
  · simp only [hadef, Set.indicator_of_notMem hω]
  · simp only [hadef, Set.indicator_of_mem hω]
  · -- the increment on `G i`
    obtain ⟨hk, hJ, hΔ0, hΔρ, hvρ⟩ := hgood i ω hω
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcap i ω hω
    have hv0 := hv (k₀ + i)
    have hbβ := hβv i hk
    have hβ0 := hβ i
    have hIeq : I i ω = (∫ w, (if w ∈ gaussFreezeSet x then
          Φ (θ ω) (Z i ω + Real.sqrt (g.stepVarN γ (k₀ + i)) • w, s (i + 1))
        else Φ (θ ω) (Z i ω, s (i + 1))) ∂stdGauss (Site l)) - Φ (θ ω) (Z i ω, s (i + 1)) := by
      set F1 : (Site l → ℝ) → ℝ := fun w => if w ∈ gaussFreezeSet x then
          Φ (θ ω) (Z i ω + Real.sqrt (g.stepVarN γ (k₀ + i)) • w, s (i + 1))
        else Φ (θ ω) (Z i ω, s (i + 1)) with hF1
      set F2 : (Site l → ℝ) → ℝ := fun w => Real.sqrt (g.stepVarN γ (k₀ + i)) *
        ∑ y, a' i ω y * (if w ∈ gaussFreezeSet x then w y else 0) with hF2
      have hWF : ∀ w, W i (Yd i ω) w = F1 w - Φ (θ ω) (Z i ω, s (i + 1)) - F2 w := by
        intro w
        simp only [hWdef, hYddef, hF1, hF2, Set.indicator_of_mem hω, one_mul]
        split_ifs
        · rfl
        · simp
      have hbx : ∀ (w : Site l → ℝ) y, |if w ∈ gaussFreezeSet x then w y else 0| ≤ x := by
        intro w y
        split_ifs with h
        · exact h y
        · rw [abs_zero]; exact hx0
      have hxm : ∀ y : Site l, Integrable
          (fun w => if w ∈ gaussFreezeSet x then w y else 0) (stdGauss (Site l)) := fun y =>
        Integrable.of_bound (Measurable.ite hBm (measurable_pi_apply y)
          measurable_const).aestronglyMeasurable x
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hbx w y)
      have hF2i : Integrable F2 (stdGauss (Site l)) :=
        (integrable_finsetSum _ fun y _ => (hxm y).const_mul _).const_mul _
      have hF20 : ∫ w, F2 w ∂stdGauss (Site l) = 0 := by
        rw [hF2, integral_const_mul, integral_finsetSum _ fun y _ => (hxm y).const_mul _,
          Finset.sum_eq_zero fun y _ => by rw [integral_const_mul, discard_odd, mul_zero],
          mul_zero]
      have hF1m : Measurable F1 :=
        Measurable.ite hBm (hΦ.comp (f := fun w : Site l → ℝ =>
          (θ ω, (Z i ω + Real.sqrt (g.stepVarN γ (k₀ + i)) • w, s (i + 1)))) (by fun_prop))
          measurable_const
      have hF1i : Integrable F1 (stdGauss (Site l)) := by
        have e : F1 = fun w => W i (Yd i ω) w + Φ (θ ω) (Z i ω, s (i + 1)) + F2 w := by
          funext w
          rw [hWF]
          ring
        rw [e]
        refine (Integrable.add ?_ (integrable_const _)).add hF2i
        exact Integrable.of_bound ((hWm i).comp (measurable_const.prodMk
          measurable_id)).aestronglyMeasurable (K * g.stepVarN γ (k₀ + i) * x ^ 2)
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hWb i ω w)
      have hF3i : Integrable (fun w => F1 w - Φ (θ ω) (Z i ω, s (i + 1)))
          (stdGauss (Site l)) := hF1i.sub (integrable_const _)
      rw [hIdef]
      simp only [hWF]
      rw [integral_sub hF3i hF2i, hF20, sub_zero,
        integral_sub hF1i (integrable_const _), integral_const, probReal_univ, one_smul]
    set U : Set (Site l → ℝ) := {z | ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s (i + 1))) z}
      with hUdef
    have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz =>
      (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s (i + 1))) z from hz).eventually (by decide)
    have hF3 : ContDiffOn ℝ 3 (fun Z' => Φ (θ ω) (Z', s (i + 1))) U := fun z hz =>
      (show ContDiffAt ℝ 3 (fun Z' => Φ (θ ω) (Z', s (i + 1))) z from hz).contDiffWithinAt
    have htay := gaussStep_taylor_sharp hU hF3 (Z i ω) hv0 hx (fun z hz => (c1 z hz).1)
      (fun z hz => (c1 z hz).2)
    rw [← hIeq] at htay
    have hL0 := discard_lap ((c5 _ (Metric.mem_closedBall_self le_rfl)).2 2 (by simp))
    -- the split of the increment
    have hbox : drawAt ω (k₀ + i) ∈ gaussFreezeSet x →
        boxInd x (drawAt ω (k₀ + i)) = 1 := fun h => ite_eq_left h
    have hbox0 : drawAt ω (k₀ + i) ∉ gaussFreezeSet x →
        boxInd x (drawAt ω (k₀ + i)) = 0 := fun h => ite_eq_right h
    set Δ := s (i + 1) - s i with hΔ
    set v := g.stepVarN γ (k₀ + i) with hvdef
    set L0 := laplacianAt (fun Z' => Φ (θ ω) (Z', s i)) (Z i ω) with hL0def
    set L1 := laplacianAt (fun Z' => Φ (θ ω) (Z', s (i + 1))) (Z i ω) with hL1def
    set D := deriv (fun t => Φ (θ ω) (Z i ω, t)) (s i) with hDdef
    set d : ℝ := (Fintype.card (Site l) : ℝ) with hd
    have hd0' : 0 ≤ d := Nat.cast_nonneg _
    set N := Real.sqrt v * ∑ y, (a' i ω y - a i ω y) * drawAt ω (k₀ + i) y with hNdef
    have hmain : ∀ N' : ℝ, |N'| ≤ Real.sqrt v * d * (K * Δ) * x →
        |(Φ (θ ω) (Z i ω, s (i + 1)) - Φ (θ ω) (Z i ω, s i) - Δ * D) + N' +
          (I i ω - v / 2 * L1) + v / 2 * (L1 - L0) + (v - remVar γ (s i) * Δ) / 2 * L0| ≤
        K * Δ ^ 2 + Real.sqrt v * d * (K * Δ) * x +
          K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gaussTail d x) +
          v / 2 * (d * K * Δ) + γ * Δ ^ 2 / 2 * (d * K) := by
      intro N' hN'
      have h4 : |v / 2 * (L1 - L0)| ≤ v / 2 * (d * K * Δ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v / 2)]
        exact mul_le_mul_of_nonneg_left c3 (by positivity)
      have h5 : |(v - remVar γ (s i) * Δ) / 2 * L0| ≤ γ * Δ ^ 2 / 2 * (d * K) := by
        rw [abs_mul, abs_div, abs_two]
        exact mul_le_mul (div_le_div_of_nonneg_right hbβ zero_le_two) hL0 (abs_nonneg _)
          (div_nonneg ((abs_nonneg _).trans hbβ) zero_le_two)
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add c2 hN')) htay)) h4)) h5)
    have hNb : |N| ≤ Real.sqrt v * d * (K * Δ) * x → True := fun _ => trivial
    by_cases hw : drawAt ω (k₀ + i) ∈ gaussFreezeSet x
    · have hN : |N| ≤ Real.sqrt v * d * (K * Δ) * x := by
        rw [hNdef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          show Real.sqrt v * d * (K * Δ) * x = Real.sqrt v * (d * (K * Δ * x)) by ring]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (Real.sqrt_nonneg _)
        rw [hd, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (hw y) (abs_nonneg _) (mul_nonneg hK hΔ0)
        simp only [ha'def, hadef, Set.indicator_of_mem hω]
        exact c4 y
      rw [ite_eq_left hw, hbox hw, one_mul]
      have hWd : W i (Yd i ω) (drawAt ω (k₀ + i)) =
          Φ (θ ω) (Z i ω + Real.sqrt v • drawAt ω (k₀ + i), s (i + 1)) -
            Φ (θ ω) (Z i ω, s (i + 1)) -
            Real.sqrt v * ∑ y, a' i ω y * drawAt ω (k₀ + i) y := by
        simp only [hWdef, hYddef, Set.indicator_of_mem hω, one_mul, ite_eq_left hw, ← hvdef]
      have hNs : N = Real.sqrt v * (∑ y, a' i ω y * drawAt ω (k₀ + i) y) -
          Real.sqrt v * ∑ y, a i ω y * drawAt ω (k₀ + i) y := by
        rw [hNdef, ← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)
      refine le_of_eq_of_le (congrArg _ ?_) (hmain N hN)
      simp only [hdddef]
      rw [hWd, hNs]
      ring
    · rw [ite_eq_right hw, hbox0 hw, add_zero, zero_mul, zero_mul, sub_zero]
      have hWd : W i (Yd i ω) (drawAt ω (k₀ + i)) = 0 := by
        simp only [hWdef, hYddef, ite_eq_right hw, mul_zero]
      have h0 : |(0 : ℝ)| ≤ Real.sqrt v * d * (K * Δ) * x := by
        rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hd0') (mul_nonneg hK hΔ0))
          hx0
      refine le_of_eq_of_le (congrArg _ ?_) (hmain 0 h0)
      simp only [hdddef]
      rw [hWd]
      ring

/-! ### Sizes -/

/-- The Gaussian tail at a truncation level above `truncCap`: at most `2N_g^{-(A_F+5)}`. -/
theorem discard_gT {d n : ℕ} {Ng x AF D : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdN : (d : ℝ) ≤ Ng) (hx : 1 ≤ x) (hxN : x ^ 2 ≤ Ng)
    (htr : truncCap d n Ng (max (D + 2) (AF + 4)) ≤ x) :
    gaussTail d x ≤ 2 * Ng ^ (-(AF + 5)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNg : 1 ≤ Ng := hd1.trans hdN
  have hN0 : 0 < Ng := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2nd : (1 : ℝ) ≤ 2 * n * d := by nlinarith
  have hl1 : 0 ≤ Real.log (2 * n * d) := Real.log_nonneg h2nd
  have hlN : 0 ≤ Real.log Ng := Real.log_nonneg hNg
  have hmax : AF + 4 ≤ max (D + 2) (AF + 4) := le_max_right _ _
  unfold truncCap at htr
  have hLx := (Real.sqrt_le_left (by linarith)).1 htr
  have hL' : Real.log (2 * n * d) + (AF + 6) * Real.log Ng ≤ x ^ 2 / 2 := by nlinarith
  have hexp : Real.exp (-x ^ 2 / 2) ≤ (2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6)) := by
    rw [Real.rpow_def_of_pos hN0,
      ← Real.exp_log (show 0 < (2 * (n : ℝ) * (d : ℝ))⁻¹ by positivity), ← Real.exp_add,
      Real.log_inv]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hT : Ng * Ng ^ (-(AF + 6)) = Ng ^ (-(AF + 5)) := by
    rw [show -(AF + 5) = 1 + -(AF + 6) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hTp : 0 ≤ Ng ^ (-(AF + 6)) := Real.rpow_nonneg hN0.le _
  have hxle : x ≤ Ng := by nlinarith
  unfold gaussTail
  calc (d : ℝ) * (x + 1 + d) * Real.exp (-x ^ 2 / 2)
      ≤ d * (x + 1 + d) * ((2 * (n : ℝ) * (d : ℝ))⁻¹ * Ng ^ (-(AF + 6))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (x + 1 + d) / (2 * n) * Ng ^ (-(AF + 6)) := by
        field_simp
    _ ≤ (3 * Ng / 2) * Ng ^ (-(AF + 6)) := by
        refine mul_le_mul_of_nonneg_right ?_ hTp
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
    _ = 3 / 2 * (Ng * Ng ^ (-(AF + 6))) := by ring
    _ ≤ 2 * Ng ^ (-(AF + 5)) := by
        rw [hT]
        nlinarith [Real.rpow_nonneg hN0.le (-(AF + 5))]

/-- The error of one step against `6Δ N_g^{-5}`. -/
theorem discard_err {N AF Δ v γ d x gT K : ℝ} (hN : 1 ≤ N) (hAF : 0 ≤ AF) (hΔ0 : 0 ≤ Δ)
    (hΔM : Δ ≤ N ^ (-(2 * AF + 36))) (hv0 : 0 ≤ v) (hvΔ : v ≤ Δ) (hγ1 : γ ≤ 1)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) (hx0 : 0 ≤ x) (hxN : x ^ 2 ≤ N) (hgT0 : 0 ≤ gT)
    (hgT : gT ≤ 2 * N ^ (-(AF + 5))) (hK0 : 0 ≤ K) (hKN : K ≤ N ^ AF) :
    K * Δ ^ 2 + Real.sqrt v * d * (K * Δ) * x +
        K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) + v / 2 * (d * K * Δ) +
        γ * Δ ^ 2 / 2 * (d * K) ≤ 6 * Δ * N ^ (-5 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hΔ1 : Δ ≤ 1 := hΔM.trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith))
  set q := Real.sqrt Δ with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hq1 : q ≤ 1 := by
    rw [hq, Real.sqrt_le_one]
    exact hΔ1
  have hΔq : Δ ≤ q := by
    rw [← hq2]
    nlinarith
  have hqN : q ≤ N ^ (-(AF + 18)) := by
    rw [hq, Real.sqrt_le_left (Real.rpow_nonneg hN0.le _), ← Real.rpow_natCast (N ^ _) 2,
      ← Real.rpow_mul hN0.le]
    refine hΔM.trans_eq ?_
    congr 1
    push_cast
    ring
  have hvq : Real.sqrt v ≤ q := Real.sqrt_le_sqrt hvΔ
  have hxle : x ≤ N := by nlinarith
  have hN2 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
  have hN21 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have h1 : Real.sqrt v * d * (K * Δ) * x ≤ K * Δ * (N ^ 2 * q) := by
    have h : Real.sqrt v * d * x ≤ q * N * N :=
      mul_le_mul (mul_le_mul hvq hdN hd0 hq0) hxle hx0 (by positivity)
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 hΔ0)
    nlinarith
  have h2 : d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ Δ * (N ^ 2 * q) := by
    have h3 : d ^ (3 / 2 : ℝ) ≤ N ^ 2 := by
      refine (Real.rpow_le_rpow hd0 hdN (by norm_num)).trans ?_
      rw [← Real.rpow_natCast N 2]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have h4 : v ^ (3 / 2 : ℝ) ≤ Δ * q := by
      refine (Real.rpow_le_rpow hv0 hvΔ (by norm_num)).trans_eq ?_
      rw [hq, Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg hΔ0 zero_le_one (by norm_num), Real.rpow_one]
    calc d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) ≤ N ^ 2 * (Δ * q) :=
          mul_le_mul h3 h4 (Real.rpow_nonneg hv0 _) (by positivity)
      _ = Δ * (N ^ 2 * q) := by ring
  have h5 : v * gT ≤ Δ * gT := mul_le_mul_of_nonneg_right hvΔ hgT0
  have h6 : Δ ≤ N ^ 2 * q := hΔq.trans (le_mul_of_one_le_left hq0 hN21)
  have h7 : d * Δ ≤ N ^ 2 * q := mul_le_mul (hdN.trans hN2) hΔq hΔ0 (by positivity)
  have h8 : v / 2 * (d * K * Δ) ≤ K * Δ * (N ^ 2 * q) / 2 := by
    have := mul_le_mul_of_nonneg_right hvΔ (show 0 ≤ d * K * Δ by positivity)
    have := mul_le_mul_of_nonneg_left h7 (mul_nonneg hK0 hΔ0)
    nlinarith
  have h9 : γ * Δ ^ 2 / 2 * (d * K) ≤ K * Δ * (N ^ 2 * q) / 2 := by
    have := mul_le_mul_of_nonneg_right hγ1 (show 0 ≤ Δ ^ 2 * (d * K) by positivity)
    have := mul_le_mul_of_nonneg_left h7 (mul_nonneg hK0 hΔ0)
    nlinarith
  have h10 : K * Δ ^ 2 ≤ K * Δ * (N ^ 2 * q) := by
    have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hK0 hΔ0)
    nlinarith
  have hsum : K * Δ ^ 2 + Real.sqrt v * d * (K * Δ) * x +
      K * (d ^ (3 / 2 : ℝ) * v ^ (3 / 2 : ℝ) / 2 + v * gT) + v / 2 * (d * K * Δ) +
      γ * Δ ^ 2 / 2 * (d * K) ≤ K * Δ * (4 * (N ^ 2 * q) + gT) := by
    have h11 := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h2 zero_le_two)
      h5) hK0
    have h12 : 0 ≤ K * Δ * (N ^ 2 * q) := by positivity
    nlinarith
  refine hsum.trans ?_
  have hNq : N ^ 2 * q ≤ N ^ (-(AF + 5)) := by
    refine (mul_le_mul_of_nonneg_left hqN (by positivity)).trans ?_
    rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  have hb : 4 * (N ^ 2 * q) + gT ≤ 6 * N ^ (-(AF + 5)) := by linarith
  have hKb : K * N ^ (-(AF + 5)) ≤ N ^ (-5 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hN0.le _)).trans_eq ?_
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  calc K * Δ * (4 * (N ^ 2 * q) + gT) ≤ K * Δ * (6 * N ^ (-(AF + 5))) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hK0 hΔ0)
    _ = 6 * Δ * (K * N ^ (-(AF + 5))) := by ring
    _ ≤ 6 * Δ * N ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left hKb (by positivity)

/-- The squares of the bounds of the centred remainders, summed: at most `N_g^{-7}`. -/
theorem discard_ddc {n : ℕ} {N AF K x p : ℝ} {v : ℕ → ℝ} (hN : 16 ≤ N) (hK0 : 0 ≤ K)
    (hKN : K ≤ N ^ AF) (hxN : x ^ 2 ≤ N) (hv0 : ∀ i, 0 ≤ v i)
    (hvM : ∀ i, v i ≤ N ^ (-(2 * AF + 36))) (hsum : ∑ i ∈ Finset.range n, v i ≤ p)
    (hpN : p ≤ N) : ∑ i ∈ Finset.range n, (2 * K * v i * x ^ 2) ^ 2 ≤ N ^ (-7 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set M := N ^ (-(2 * AF + 36)) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg hN0.le _
  have hterm : ∀ i ∈ Finset.range n, (2 * K * v i * x ^ 2) ^ 2 ≤
      (4 * (N ^ AF) ^ 2 * N ^ 2 * M) * v i := by
    intro i _
    have h1 : K ^ 2 ≤ (N ^ AF) ^ 2 := pow_le_pow_left₀ hK0 hKN 2
    have h2 : (x ^ 2) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hxN 2
    have h3 : v i ^ 2 ≤ M * v i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hvM i) (hv0 i)
    calc (2 * K * v i * x ^ 2) ^ 2 = 4 * K ^ 2 * (x ^ 2) ^ 2 * v i ^ 2 := by ring
      _ ≤ 4 * (N ^ AF) ^ 2 * N ^ 2 * (M * v i) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
            (sq_nonneg _) (by positivity)) h3 (sq_nonneg _) (by positivity)
      _ = (4 * (N ^ AF) ^ 2 * N ^ 2 * M) * v i := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum.trans hpN) (by positivity)).trans ?_
  have e : 4 * (N ^ AF) ^ 2 * N ^ 2 * M * N = 4 * N ^ (-33 : ℝ) := by
    have h : (N ^ AF) ^ 2 * N ^ 2 * M * N = N ^ (-33 : ℝ) := by
      have e1 : (N ^ AF) ^ 2 = N ^ (AF * 2) := by rw [Real.rpow_mul hN0.le, Real.rpow_two]
      have e2 : N ^ 2 = N ^ (2 : ℝ) := (Real.rpow_two N).symm
      rw [e1, e2, hM, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add_one hN0.ne']
      congr 1
      ring
    rw [← h]
    ring
  rw [e]
  have h4 : (4 : ℝ) ≤ N ^ (26 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (1 : ℝ) ≤ 26 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  calc 4 * N ^ (-33 : ℝ) ≤ N ^ (26 : ℝ) * N ^ (-33 : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-7 : ℝ) := by
        rw [← Real.rpow_add hN0]
        norm_num

/-- `2(1 + 2p)e^{-(D+6)p} ≤ V^{-D}/4` for `p = 1 + log V`. -/
theorem discard_contact {V D p : ℝ} (hV : 1 ≤ V) (hD : 0 < D) (hp : p = 1 + Real.log V) :
    2 * (1 + 2 * p) * Real.exp (-((D + 6) * p)) ≤ V ^ (-D) / 4 := by
  have hV0 : 0 < V := by linarith
  have hlV : 0 ≤ Real.log V := Real.log_nonneg hV
  have hp1 : 1 ≤ p := by linarith
  have hpV : p ≤ V := by
    have := Real.log_le_sub_one_of_pos hV0
    linarith
  have h1 : Real.exp (-((D + 6) * p)) ≤ V ^ (-D) * Real.exp (-6) * (V ^ 6)⁻¹ := by
    have e : (V ^ 6)⁻¹ = Real.exp (-(6 * Real.log V)) := by
      rw [Real.exp_neg, show (6 : ℝ) * Real.log V = ((6 : ℕ) : ℝ) * Real.log V by norm_num,
        Real.exp_natCast_mul, Real.exp_log hV0]
    rw [e, Real.rpow_def_of_pos hV0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hp]
    nlinarith
  have h6 : 24 ≤ Real.exp 6 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)
    linarith
  have h2 : 2 * (1 + 2 * p) ≤ 6 * V ^ 6 := by
    have : V ≤ V ^ 6 := le_self_pow₀ hV (by norm_num)
    linarith
  have hVD : 0 ≤ V ^ (-D) := Real.rpow_nonneg hV0.le _
  have h3 : 6 * Real.exp (-6) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  calc 2 * (1 + 2 * p) * Real.exp (-((D + 6) * p))
      ≤ 6 * V ^ 6 * (V ^ (-D) * Real.exp (-6) * (V ^ 6)⁻¹) :=
        mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _ = V ^ (-D) * (6 * Real.exp (-6)) := by
        field_simp
    _ ≤ V ^ (-D) * (1 / 4) := mul_le_mul_of_nonneg_left h3 hVD
    _ = V ^ (-D) / 4 := by ring

/-- `2e^{-N/2} ≤ V^{-D}/4` for `V ≤ N` and `N ≥ max(64D², 16)`. -/
theorem discard_tail {V D N : ℝ} (hV : 1 ≤ V) (hD : 0 < D) (hVN : V ≤ N)
    (hND : 64 * D ^ 2 ≤ N) (hN : 16 ≤ N) : 2 * Real.exp (-N / 2) ≤ V ^ (-D) / 4 := by
  have hV0 : 0 < V := by linarith
  have hN0 : 0 < N := by linarith
  have hlog : Real.log V ≤ 2 * Real.sqrt N := by
    refine (Real.log_le_log hV0 hVN).trans ?_
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hN0)
    rw [Real.log_sqrt hN0.le] at h
    linarith
  have h8 : 8 * D ≤ Real.sqrt N := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [show (8 * D) ^ 2 = 64 * D ^ 2 by ring]
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have h1 : D * Real.log V ≤ N / 4 := by
    have h2 := mul_le_mul_of_nonneg_left hlog hD.le
    have h3 := mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg N)
    nlinarith
  have h4 : 8 ≤ Real.exp (N / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ N / 4 by linarith)
    nlinarith
  rw [Real.rpow_def_of_pos hV0, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have h5 : Real.exp (Real.log V * -D) = Real.exp (-(D * Real.log V)) := by
    congr 1
    ring
  rw [h5]
  have h6 : 8 * Real.exp (-N / 2) ≤ Real.exp (-(N / 4)) := by
    have e : Real.exp (-(N / 4)) = Real.exp (N / 4) * Real.exp (-N / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have h7 : Real.exp (-(N / 4)) ≤ Real.exp (-(D * Real.log V)) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- `r` and `f` of the state data are jointly measurable in the base matrix, the input and the
state `(Z, s)`. -/
theorem discard_meas {l : ℕ} [NeZero l] (E γ : ℝ) (hγ : 0 < γ) :
    (Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => Rq (stateData' p.1.1.val E γ p.2) p.1.2) ∧
      Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => Fq (stateData' p.1.1.val E γ p.2) p.1.2 := by
  obtain ⟨-, hν, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hq : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h1 := hG.comp hq
  have h2 := hν.comp hq
  have hβ : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
      ((Site l → ℝ) × ℝ) => remVar γ p.2.2 := by
    unfold remVar
    exact measurable_const.mul (Real.measurable_exp.comp measurable_snd.snd.neg)
  have hy : ∀ a, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℂ)) × ((Site l → ℝ) × ℝ) => (stateData' p.1.1.val E γ p.2).y a := fun a =>
    Complex.measurable_im.comp (h2.eval (a := a))
  have hz : ∀ a, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℂ)) × ((Site l → ℝ) × ℝ) =>
      ((Rmat (stateData' p.1.1.val E γ p.2) * (stateData' p.1.1.val E γ p.2).G) *ᵥ p.1.2) a := by
    intro a
    have e : (fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) =>
        ((Rmat (stateData' p.1.1.val E γ p.2) * (stateData' p.1.1.val E γ p.2).G) *ᵥ p.1.2) a) =
        fun p => ∑ b, (((Real.sqrt (remVar γ p.2.2 * (stateData' p.1.1.val E γ p.2).y a) : ℝ) : ℂ) *
          stateG' p.1.1.val E γ p.2 a b * p.1.2 b) := by
      funext p
      simp [Rmat, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc, stateData']
    rw [e]
    refine Finset.measurable_sum _ fun b _ => ?_
    have m1 := Complex.measurable_ofReal.comp ((hβ.mul (hy a)).sqrt)
    have m2 : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => stateG' p.1.1.val E γ p.2 a b := h1.eval_matrix
    have m3 : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℂ)) ×
        ((Site l → ℝ) × ℝ) => p.1.2 b := (measurable_pi_apply b).comp measurable_fst.snd
    exact (m1.mul m2).mul m3
  refine ⟨?_, ?_⟩
  · unfold Rq l2sq
    exact Finset.measurable_sum _ fun a _ => ((hz a).norm).pow_const 2
  · unfold Fq fourthC
    refine Finset.measurable_sum _ fun a _ => ?_
    have hmass : Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
        (Site l → ℂ)) × ((Site l → ℝ) × ℝ) => (stateData' p.1.1.val E γ p.2).mass a := by
      simp only [RespData.mass, RespData.h]
      exact (hβ.div_const _).mul ((hy a).pow_const 2)
    exact ((hz a).norm.pow_const 4).div hmass

end Anderson2D.Resp
