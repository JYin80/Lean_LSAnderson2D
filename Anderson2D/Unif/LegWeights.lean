module

public import Anderson2D.Flow.Entrance

/-!
# The weights and the terminal part of a leg

The weights `d_n` of (9.18) and `A` of (9.19), the schedule of a leg started at a return, its
validity, the entrance bound (9.20), the terminal values (9.21), the terminal moment and cell
bounds (9.22) from the node tests, and the terminal regularizer.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

/-- `d_n(s) = min{δ_n, exp[−C_init i + (s − i)/100]}` of (9.18) [eq-B19-19-704]. -/
def dWeight (δn Cinit i s : ℝ) : ℝ := min δn (Real.exp (-(Cinit * i) + (s - i) / 100))

/-- `A(s) = A∘ + A₊e^{−λ_A(s − i)}` of (9.19) [eq-B19-19-707]. -/
def AWeight (A0 Ap lamA i s : ℝ) : ℝ := A0 + Ap * Real.exp (-(lamA * (s - i)))

/-- The schedule of §9.2.2 [sc-B19-4] on a leg started at `i`: orders `{k, 4k}`, `d_k ≡ δ_k`,
`d_{4k}` of (9.18) [eq-B19-19-704], `A` of (9.19) [eq-B19-19-707] (constant before `i`). -/
def legSched (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp : ℝ) : Schedule where
  k := k
  orders := {k, 4 * k}
  dw := fun m s => if m = k then δk else dWeight δn Cinit i s
  A := fun s => AWeight A0 Ap lamA i (max s i)
  lamOp := lamOp

/-- (9.18) [eq-B19-19-704]: `d_n` is nondecreasing with logarithmic derivative `≤ 1/100`. -/
theorem dWeight_logDeriv (δn Cinit i s s' : ℝ) (hδ : 0 < δn) (hs : s ≤ s') :
    dWeight δn Cinit i s ≤ dWeight δn Cinit i s' ∧
      dWeight δn Cinit i s' ≤ Real.exp ((s' - s) / 100) * dWeight δn Cinit i s := by
  refine ⟨min_le_min le_rfl (Real.exp_le_exp.2 (by linarith)), ?_⟩
  unfold dWeight
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine min_le_min (le_mul_of_one_le_left hδ.le (Real.one_le_exp (by linarith))) ?_
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

/-- (9.19) [eq-B19-19-707]: the deterministic part of (7.18) [eq-A9-9-311],
`A(a) ≤ 2A(s)` for `s − a ≤ D₁` when `λ_AD₁ ≤ log 2`. -/
theorem AWeight_doubling (A0 Ap lamA D1 i a s : ℝ) (hA0 : 0 ≤ A0) (hAp : 0 ≤ Ap)
    (hlam : 0 ≤ lamA) (hD : lamA * D1 ≤ Real.log 2) (hsD : s - a ≤ D1) :
    AWeight A0 Ap lamA i a ≤ 2 * AWeight A0 Ap lamA i s := by
  unfold AWeight
  have he : Real.exp (lamA * (s - a)) ≤ 2 := by
    calc Real.exp (lamA * (s - a)) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hsD hlam).trans hD)
      _ = 2 := Real.exp_log (by norm_num)
  have hsplit : Real.exp (-(lamA * (a - i))) =
      Real.exp (lamA * (s - a)) * Real.exp (-(lamA * (s - i))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 ≤ Ap * Real.exp (-(lamA * (s - i))) := mul_nonneg hAp (Real.exp_pos _).le
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right he hpos]

/-- The schedule of §9.2.2 satisfies the hypotheses of §7.1.1 (`Schedule.Valid`) when
`k ≥ 600`, `0 < δ_k`, `0 < δ_n ≤ 1`, `1 ≤ A∘`, `0 ≤ A₊`, `0 ≤ λ_A`, `0 < λ_op ≤ 1`. -/
theorem legSched_valid (k : ℕ) (δk δn Cinit i A0 Ap lamA lamOp : ℝ) (hk : 600 ≤ k)
    (hδk : 0 < δk) (hδn : 0 < δn ∧ δn ≤ 1) (hA0 : 1 ≤ A0) (hAp : 0 ≤ Ap) (hlam : 0 ≤ lamA)
    (hop : 0 < lamOp ∧ lamOp ≤ 1) :
    (legSched k δk δn Cinit i A0 Ap lamA lamOp).Valid δk A0 := by
  have hk4 : 4 * k ≠ k := by omega
  have hdw : ∀ m ∈ ({k, 4 * k} : Finset ℕ), m ≠ k → ∀ s,
      (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw m s = dWeight δn Cinit i s := by
    intro m _ hm s
    simp [legSched, hm]
  have hanti : Antitone fun s => AWeight A0 Ap lamA i (max s i) := by
    intro s t hst
    unfold AWeight
    have : max s i ≤ max t i := max_le_max hst le_rfl
    have h1 : Real.exp (-(lamA * (max t i - i))) ≤ Real.exp (-(lamA * (max s i - i))) :=
      Real.exp_le_exp.2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hAp]
  have hle : ∀ s, AWeight A0 Ap lamA i (max s i) ≤ A0 + Ap := by
    intro s
    unfold AWeight
    have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [le_max_right s i])
    nlinarith [mul_le_mul_of_nonneg_left h1 hAp]
  refine ⟨hk, Or.inr rfl, hδk, fun s => by simp [legSched], fun m hm hmk s => ?_,
    fun m hm hmk s t hst => ?_, ?_, hanti, ⟨A0 + Ap, ?_⟩, hA0, fun s => ?_, hop.1, hop.2⟩
  · rw [hdw m hm hmk]
    exact ⟨lt_min hδn.1 (Real.exp_pos _), (min_le_left _ _).trans hδn.2⟩
  · rw [hdw m hm hmk, hdw m hm hmk, mul_comm]
    exact dWeight_logDeriv δn Cinit i s t hδn.1 hst
  · change Continuous fun s => A0 + Ap * Real.exp (-(lamA * (max s i - i)))
    fun_prop
  · rintro _ ⟨s, rfl⟩
    exact hle s
  · change A0 ≤ A0 + Ap * Real.exp (-(lamA * (max s i - i)))
    nlinarith [Real.exp_pos (-(lamA * (max s i - i)))]

/-- (9.20) [eq-B19-19-705] at order `n` after a return, from (10.12):
`C_init ≥ 2` and `e^{−8n i}J_{2n}(i) ≤ ε` give `d_n(i)^{4n}J_{2n}(i) ≤ ε`. -/
theorem weights_entrance (δn Cinit i J ε : ℝ) (n : ℕ) (hδ : 0 < δn) (hC : 2 ≤ Cinit)
    (hi : 0 ≤ i) (hJ : 0 ≤ J) (h : Real.exp (-(2 * i)) ^ (4 * n) * J ≤ ε) :
    dWeight δn Cinit i i ^ (4 * n) * J ≤ ε := by
  have h1 : dWeight δn Cinit i i ≤ Real.exp (-(2 * i)) := by
    refine (min_le_right _ _).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have h0 : 0 ≤ dWeight δn Cinit i i := le_min hδ.le (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) hJ).trans h

/-- (9.21): on `[s_r, T]`, `d_n = δ_n` once `s_r ≥ (2 + 100C_init)i`,
`A ≤ 2A∘` and `H_m ≤ 2H_m°` once `s − i` exceeds the decay times. -/
theorem terminal_weights (δn Cinit i sr s A0 Ap lamA : ℝ) (Hc Hp : ℕ → ℝ) (low : Finset ℕ)
    (hδ : δn ≤ 1) (hi : 0 ≤ i) (hA0 : 0 < A0) (hAp : 0 ≤ Ap) (hlam : 0 < lamA)
    (hHc : ∀ j ∈ low, 0 < Hc j) (hHp : ∀ j ∈ low, 0 ≤ Hp j)
    (hsr : (2 + 100 * Cinit) * i ≤ sr) (hs : sr ≤ s)
    (hA : Real.log (Ap / A0) / lamA ≤ sr - i)
    (hH : ∀ j ∈ low, 100 * Real.log (Hp j / Hc j) ≤ sr - i) :
    dWeight δn Cinit i s = δn ∧ AWeight A0 Ap lamA i s ≤ 2 * A0 ∧
      ∀ j ∈ low, ceilH (Hc j) (Hp j) i s ≤ 2 * Hc j := by
  refine ⟨min_eq_left (hδ.trans (Real.one_le_exp (by nlinarith))), ?_, fun j hj => ?_⟩
  · unfold AWeight
    rcases hAp.eq_or_lt with h0 | hpos
    · rw [← h0]
      linarith
    · have hlog : Real.log (Ap / A0) ≤ lamA * (s - i) := by
        rw [div_le_iff₀ hlam] at hA
        nlinarith
      have hle : Ap / A0 ≤ Real.exp (lamA * (s - i)) :=
        (Real.log_le_iff_le_exp (div_pos hpos hA0)).1 hlog
      have hle' : Ap ≤ A0 * Real.exp (lamA * (s - i)) := by
        rw [div_le_iff₀ hA0] at hle
        linarith
      have : Ap * Real.exp (-(lamA * (s - i))) ≤ A0 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact hle'
      linarith
  · unfold ceilH
    have hc := hHc j hj
    rcases (hHp j hj).eq_or_lt with h0 | hpos
    · rw [← h0]
      linarith
    · have hlog : Real.log (Hp j / Hc j) ≤ (s - i) / 100 := by
        have := hH j hj
        linarith
      have hle : Hp j / Hc j ≤ Real.exp ((s - i) / 100) :=
        (Real.log_le_iff_le_exp (div_pos hpos hc)).1 hlog
      have hle' : Hp j ≤ Hc j * Real.exp ((s - i) / 100) := by
        rw [div_le_iff₀ hc] at hle
        linarith
      have : Hp j * Real.exp (-(s - i) / 100) ≤ Hc j := by
        rw [show -(s - i) / 100 = -((s - i) / 100) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        exact hle'
      linarith

section Helpers

variable {l : ℕ} [NeZero l]

/-- `c ^ (1/3) ≥ 0` for every real `c` (`cos (π/3) = 1/2`). -/
private theorem lw_rpow_third_nonneg (c : ℝ) : 0 ≤ c ^ (1 / 3 : ℝ) := by
  rcases le_or_gt 0 c with h | h
  · exact Real.rpow_nonneg h _
  · rw [Real.rpow_def_of_neg h]
    have : 0 ≤ Real.cos (1 / 3 * Real.pi) := by
      rw [show (1 / 3 : ℝ) * Real.pi = Real.pi / 3 by ring, Real.cos_pi_div_three]
      norm_num
    positivity

private theorem lw_wNorm43_nonneg (c : Site l → ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm (4 / 3) c x := by
  unfold wNorm
  refine Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg ?_
    (Real.rpow_nonneg (norm_nonneg _) _)) _
  rw [show (1 - (4 / 3 : ℝ) / 2) = 1 / 3 by norm_num]
  exact lw_rpow_third_nonneg _

private theorem lw_wNorm_nonneg {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (p : ℝ) (x : Site l → ℂ) :
    0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem lw_wNorm4_eq {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (x : Site l → ℂ) :
    wNorm 4 c x = (∑ a, (c a ^ (-(1 / 4 : ℝ)) * ‖x a‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  unfold wNorm
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.mul_rpow (Real.rpow_nonneg (hc a) _) (norm_nonneg _), ← Real.rpow_mul (hc a)]
  norm_num

private theorem lw_scale {ι : Type*} (s : Finset ι) {α : ℝ} (hα : 0 ≤ α) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, (α * f i) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = α * (∑ i ∈ s, f i ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  simp_rw [Real.mul_rpow hα (hf _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hα _)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _), ← Real.rpow_mul hα]
  norm_num

/-- Triangle inequality and monotonicity of `‖·‖_{4,c}` for nonnegative `c`. -/
private theorem lw_wNorm4_comb {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) {u v z : Site l → ℂ}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ∀ a, ‖u a‖ ≤ α * ‖v a‖ + β * ‖z a‖) :
    wNorm 4 c u ≤ α * wNorm 4 c v + β * wNorm 4 c z := by
  rw [lw_wNorm4_eq hc, lw_wNorm4_eq hc, lw_wNorm4_eq hc]
  have hw : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) := fun a => Real.rpow_nonneg (hc a) _
  have hv : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) * ‖v a‖ := fun a => mul_nonneg (hw a) (norm_nonneg _)
  have hz : ∀ a, 0 ≤ c a ^ (-(1 / 4 : ℝ)) * ‖z a‖ := fun a => mul_nonneg (hw a) (norm_nonneg _)
  calc (∑ a, (c a ^ (-(1 / 4 : ℝ)) * ‖u a‖) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
      ≤ (∑ a, (α * (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖) +
          β * (c a ^ (-(1 / 4 : ℝ)) * ‖z a‖)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => Real.rpow_nonneg
          (mul_nonneg (hw a) (norm_nonneg _)) _) (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
        refine Real.rpow_le_rpow (mul_nonneg (hw a) (norm_nonneg _)) ?_ (by norm_num)
        calc c a ^ (-(1 / 4 : ℝ)) * ‖u a‖
            ≤ c a ^ (-(1 / 4 : ℝ)) * (α * ‖v a‖ + β * ‖z a‖) :=
              mul_le_mul_of_nonneg_left (h a) (hw a)
          _ = _ := by ring
    _ ≤ (∑ a, (α * (c a ^ (-(1 / 4 : ℝ)) * ‖v a‖)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) +
        (∑ a, (β * (c a ^ (-(1 / 4 : ℝ)) * ‖z a‖)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.Lp_add_le_of_nonneg Finset.univ (by norm_num) (fun a _ => mul_nonneg hα (hv a))
          (fun a _ => mul_nonneg hβ (hz a))
    _ = _ := by
        rw [lw_scale _ hα _ hv, lw_scale _ hβ _ hz]

/-- `c^{1-p/2} r^p = c (c^{-1/2} r)^p` for `c, r ≥ 0` and `p ≠ 2`. -/
private theorem lw_term {c r p : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hp : p ≠ 2) :
    c ^ (1 - p / 2) * r ^ p = c * (c ^ (-(1 / 2 : ℝ)) * r) ^ p := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by intro h; apply hp; linarith)]
    simp
  · rw [Real.mul_rpow (Real.rpow_nonneg hc _) hr, ← Real.rpow_mul hc,
      show 1 - p / 2 = 1 + (-(1 / 2) * p) by ring, Real.rpow_add hpos, Real.rpow_one]
    ring

/-- Hölder on the support `B` of `x`: `‖x‖_{b,c} ≤ c(B)^{1/b − 1/q}‖x‖_{q,c}` for `0 < b ≤ q`. -/
private theorem lw_holder {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (B : Finset (Site l))
    {b q : ℝ} (hb : 0 < b) (hbq : b ≤ q) (hb2 : b ≠ 2) (hq2 : q ≠ 2)
    (x : Site l → ℂ) (hx : ∀ a ∉ B, x a = 0) :
    wNorm b c x ≤ (∑ a ∈ B, c a) ^ (1 / b - 1 / q) * wNorm q c x := by
  have hq : 0 < q := hb.trans_le hbq
  have ht : 1 ≤ q / b := by rw [le_div_iff₀ hb]; linarith
  have hbt : b * (q / b) = q := by field_simp
  set w : Site l → ℝ := fun a => if a ∈ B then c a else 0 with hwdef
  set f : Site l → ℝ := fun a => (c a ^ (-(1 / 2 : ℝ)) * ‖x a‖) ^ b with hfdef
  have hw : ∀ a, 0 ≤ w a := fun a => by
    simp only [hwdef]
    split_ifs
    · exact hc a
    · exact le_rfl
  have hf : ∀ a, 0 ≤ f a := fun a =>
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hc a) _) (norm_nonneg _)) _
  have h1 : ∀ a, w a * f a = c a ^ (1 - b / 2) * ‖x a‖ ^ b := fun a => by
    by_cases ha : a ∈ B
    · simp only [hwdef, hfdef, ha, ↓reduceIte]
      exact (lw_term (hc a) (norm_nonneg _) hb2).symm
    · simp [hwdef, ha, hx a ha, Real.zero_rpow hb.ne']
  have h2 : ∀ a, w a * f a ^ (q / b) = c a ^ (1 - q / 2) * ‖x a‖ ^ q := fun a => by
    by_cases ha : a ∈ B
    · simp only [hwdef, hfdef, ha, ↓reduceIte]
      rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (hc a) _) (norm_nonneg _)), hbt]
      exact (lw_term (hc a) (norm_nonneg _) hq2).symm
    · simp [hwdef, ha, hx a ha, Real.zero_rpow hq.ne']
  have key := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ ht w f hw hf
  simp_rw [h1, h2] at key
  have hsw : ∑ a, w a = ∑ a ∈ B, c a := by
    simp only [hwdef]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsw] at key
  have hcm : 0 ≤ ∑ a ∈ B, c a := Finset.sum_nonneg fun a _ => hc a
  have hS : 0 ≤ ∑ a, c a ^ (1 - q / 2) * ‖x a‖ ^ q :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  calc wNorm b c x = (∑ a, c a ^ (1 - b / 2) * ‖x a‖ ^ b) ^ (1 / b) := rfl
    _ ≤ ((∑ a ∈ B, c a) ^ (1 - (q / b)⁻¹) *
          (∑ a, c a ^ (1 - q / 2) * ‖x a‖ ^ q) ^ (q / b)⁻¹) ^ (1 / b) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (hc a) _)
          (Real.rpow_nonneg (norm_nonneg _) _)) key (by positivity)
    _ = (∑ a ∈ B, c a) ^ ((1 - (q / b)⁻¹) * (1 / b)) *
          (∑ a, c a ^ (1 - q / 2) * ‖x a‖ ^ q) ^ ((q / b)⁻¹ * (1 / b)) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hcm _) (Real.rpow_nonneg hS _),
          ← Real.rpow_mul hcm, ← Real.rpow_mul hS]
    _ = (∑ a ∈ B, c a) ^ (1 / b - 1 / q) * wNorm q c x := by
        have e1 : (1 - (q / b)⁻¹) * (1 / b) = 1 / b - 1 / q := by field_simp
        have e2 : (q / b)⁻¹ * (1 / b) = 1 / q := by field_simp
        rw [e1, e2]
        rfl

/-- `ρ_{yB} ≥ 0`. -/
private theorem lw_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (y : Site l) :
    0 ≤ rhoSet d B y := by
  unfold rhoSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun b _ =>
      (show 0 ≤ d.rho y b from mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  · exact le_rfl

/-- `ρ_{yB} = 0` when `h ≤ 0`. -/
private theorem lw_rhoSet_zero (d : RespData l) (hh : d.h ≤ 0) (B : Finset (Site l))
    (y : Site l) : rhoSet d B y = 0 := by
  have h0 : d.rho y = fun _ => 0 := funext fun b => by
    simp [RespData.rho, Real.sqrt_eq_zero_of_nonpos hh]
  unfold rhoSet
  split_ifs with h
  · rw [h0]
    exact Finset.inf'_const h 0
  · rfl

/-- `(1 + ρ)^n ≤ 2^n(1 + ρ^n)`, written as a pointwise bound for the moment weights. -/
private theorem lw_pt {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (n : ℕ) (z : ℂ) :
    ‖(((1 + ρ) ^ n : ℝ) : ℂ) * z‖ ≤
      2 ^ n * ‖z‖ + 2 ^ n * (δ ^ n)⁻¹ * ‖(((δ * ρ) ^ n : ℝ) : ℂ) * z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) n),
    abs_of_nonneg (pow_nonneg (mul_nonneg hδ.le hρ) n)]
  have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (1 + ρ) ^ n ≤ 2 ^ n * (1 + ρ ^ n) := by
    rcases le_or_gt ρ 1 with h | h
    · calc (1 + ρ) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ ≤ 2 ^ n * (1 + ρ ^ n) := le_mul_of_one_le_right h2n.le (by linarith)
    · calc (1 + ρ) ^ n ≤ (2 * ρ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = 2 ^ n * ρ ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * (1 + ρ ^ n) := mul_le_mul_of_nonneg_left (by linarith) h2n.le
  have h2 : 2 ^ n * (δ ^ n)⁻¹ * (δ * ρ) ^ n = 2 ^ n * ρ ^ n := by
    rw [mul_pow]
    field_simp
  calc (1 + ρ) ^ n * ‖z‖ ≤ 2 ^ n * (1 + ρ ^ n) * ‖z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = 2 ^ n * ‖z‖ + (2 ^ n * (δ ^ n)⁻¹ * (δ * ρ) ^ n) * ‖z‖ := by rw [h2]; ring
    _ = _ := by ring

end Helpers

/-- (9.22): from (9.5)–(9.6) [eq-B19-19-706], [eq-B19-19-708] (the node
tests) on the terminal part, `J_{2n} ≤ 4δ_n^{−4n}` and the cell bound
`C_n(1 + δ_n^{−n})(2A∘)^{2+d}` on unit cells of mass `≤ c_hi`, `C_n` depending on `n`, `c_hi`. -/
theorem terminal_rows (k : ℕ) (chi : ℝ) :
    ∃ Cn : ℝ, 0 < Cn ∧ ∀ {l : ℕ} [NeZero l] (d : RespData l) (G : Spatial.CellGrid l)
      (δk δn Cinit i A0 Ap lamA lamOp s C₀ env : ℝ) (low : Finset ℕ) (Hc Hp : ℕ → ℝ),
      0 < δn → δn ≤ 1 → 1 ≤ A0 → 0 ≤ Ap → 0 < lamOp → lamOp ≤ 1 →
      dWeight δn Cinit i s = δn → AWeight A0 Ap lamA i (max s i) ≤ 2 * A0 →
      (∀ I, IsRect (cellSet G I) ∧ (∀ a ∈ cellSet G I, ∀ b ∈ cellSet G I, d.rho a b ≤ C₀) ∧
        G.cellMass d.mass I ≤ chi) →
      NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) d s i G C₀ low Hc Hp env →
      d.J (2 * (4 * k)) ≤ 4 * δn ^ (-(4 * (4 * k) : ℤ)) ∧
        CellWeighted d (4 * k)
          (Cn * (1 + δn ^ (-((4 * k : ℕ) : ℤ))) * (2 * A0) ^ (2 + dExp)) G := by
  have hM : 0 ≤ max chi 0 ^ (dExp / 4) := Real.rpow_nonneg (le_max_right _ _) _
  refine ⟨2 ^ (4 * k) * (max chi 0 ^ (dExp / 4) + 1), by positivity, ?_⟩
  intro l _ d G δk δn Cinit i A0 Ap lamA lamOp s C₀ env low Hc Hp hδ hδ1 hA0 hAp hop hop1 hd hA
    hcells hNode
  obtain ⟨-, ⟨hJ, hMB⟩, -, -⟩ := hNode
  have hpow : ∀ (t : ℝ) (e : ℕ), 4 * k ∣ e →
      ((legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) s * t) ^ e = (δn * t) ^ e := by
    intro t e he
    by_cases hk : k = 0
    · subst hk
      obtain rfl : e = 0 := by simpa using he
      simp
    · have : (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) s = δn := by
        simp [legSched, show 4 * k ≠ k by omega, hd]
      rw [this]
  have hmem : 4 * k ∈ (legSched k δk δn Cinit i A0 Ap lamA lamOp).orders := by
    simp [legSched]
  obtain ⟨A, hAdef⟩ : ∃ A, A = AWeight A0 Ap lamA i (max s i) := ⟨_, rfl⟩
  have hAs : (legSched k δk δn Cinit i A0 Ap lamA lamOp).A s = A := hAdef.symm
  have hA0le : A0 ≤ A := by
    rw [hAdef]
    unfold AWeight
    nlinarith [mul_nonneg hAp (Real.exp_pos (-(lamA * (max s i - i)))).le]
  have hA2 : A ≤ 2 * A0 := hAdef ▸ hA
  have hApos : 0 < A := by linarith
  have h2A0 : 1 ≤ 2 * A0 := by linarith
  have hdE : (0 : ℝ) ≤ dExp := by unfold dExp; norm_num
  have hAsq : A ^ 2 ≤ (2 * A0) ^ (2 + dExp) :=
    calc A ^ 2 ≤ (2 * A0) ^ 2 := pow_le_pow_left₀ hApos.le hA2 2
      _ = (2 * A0) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (2 * A0) ^ (2 + dExp) := Real.rpow_le_rpow_of_exponent_le h2A0 (by push_cast; linarith)
  have hAd : A ^ (2 + dExp) ≤ (2 * A0) ^ (2 + dExp) :=
    Real.rpow_le_rpow hApos.le hA2 (by linarith)
  have hAmul : A ^ (2 + dExp) * A ^ (-dExp) = A ^ 2 := by
    rw [← Real.rpow_add hApos]
    norm_num
  have hK : 0 < (2 * A0) ^ (2 + dExp) := Real.rpow_pos_of_pos (by linarith) _
  have hd' : 0 < δn := hδ
  refine ⟨?_, ?_⟩
  · have h1 := hJ (4 * k) hmem
    have h2 := hpow 1 (4 * (4 * k)) ⟨4, by ring⟩
    rw [mul_one, mul_one] at h2
    rw [h2] at h1
    have hδp : 0 < δn ^ (4 * (4 * k)) := pow_pos hd' _
    have hz : δn ^ (-(4 * (4 * k) : ℤ)) = (δn ^ (4 * (4 * k)))⁻¹ := by
      rw [_root_.zpow_neg, ← zpow_natCast]
      push_cast
      ring_nf
    rw [hz, ← div_eq_mul_inv, le_div_iff₀ hδp]
    linarith
  · intro S hS I x
    obtain ⟨hglob, hcell⟩ := hMB S hS
    have hxB : ∀ a ∉ cellSet G I, restrictTo (cellSet G I) x a = 0 := fun a ha => by
      simp [restrictTo, ha]
    have hglob' := hglob (restrictTo (cellSet G I) x)
    have hcell' := hcell I x (4 * k) hmem
    rw [hAs] at hglob'
    have hT0 := lw_wNorm43_nonneg d.mass (restrictTo (cellSet G I) x)
    have hzq : δn ^ (-((4 * k : ℕ) : ℤ)) = (δn ^ (4 * k))⁻¹ := by
      rw [_root_.zpow_neg, zpow_natCast]
    rw [hzq]
    have hQ0 : 0 ≤ (δn ^ (4 * k))⁻¹ := by positivity
    have hP2 : (1 : ℝ) ≤ 2 ^ (4 * k) := one_le_pow₀ (by norm_num)
    generalize hxd : restrictTo (cellSet G I) x = x' at *
    generalize hTd : wNorm (4 / 3) d.mass x' = T at *
    generalize hKd : (2 * A0) ^ (2 + dExp) = K at *
    generalize hMd : max chi 0 ^ (dExp / 4) = M at *
    generalize hQd : (δn ^ (4 * k))⁻¹ = Q at *
    generalize hPd : (2 : ℝ) ^ (4 * k) = P2 at *
    have hVK : wNorm 4 d.mass (S *ᵥ x') ≤ K * T :=
      hglob'.trans (mul_le_mul_of_nonneg_right hAsq hT0)
    by_cases hh : 0 ≤ d.h
    · have hc : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg hh (sq_nonneg _)
      have hcm : G.cellMass d.mass I = ∑ a ∈ cellSet G I, d.mass a := by
        rw [Spatial.CellGrid.cellMass, cellSet, Finset.sum_filter]
      have hcm0 : 0 ≤ ∑ a ∈ cellSet G I, d.mass a := Finset.sum_nonneg fun a _ => hc a
      have hcmle : ∑ a ∈ cellSet G I, d.mass a ≤ max chi 0 :=
        hcm ▸ (hcells I).2.2.trans (le_max_left _ _)
      have hbs : bStar = 80 / 61 := by unfold bStar dExp; norm_num
      have hho := lw_holder hc (cellSet G I) (b := bStar) (q := 4 / 3) (by rw [hbs]; norm_num)
        (by rw [hbs]; norm_num) (by rw [hbs]; norm_num) (by norm_num) x' hxB
      have hexp : 1 / bStar - 1 / (4 / 3 : ℝ) = dExp / 4 := by unfold bStar dExp; norm_num
      rw [hexp, hTd] at hho
      have hMle : (∑ a ∈ cellSet G I, d.mass a) ^ (dExp / 4) ≤ max chi 0 ^ (dExp / 4) :=
        Real.rpow_le_rpow hcm0 hcmle (by linarith)
      rw [hMd] at hMle
      have hTb : wNorm bStar d.mass x' ≤ M * T := hho.trans (mul_le_mul_of_nonneg_right hMle hT0)
      have hZ : wNorm 4 d.mass (fun y => (((δn * rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) *
          (S *ᵥ x') y) ≤ K * (M + 1) * T := by
        have e : (fun y => (((δn * rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) *
            (S *ᵥ x') y) = fun y => ((((legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) s *
              rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) * (S *ᵥ x') y := by
          funext y
          rw [hpow _ (4 * k) dvd_rfl]
        rw [e]
        refine hcell'.trans ?_
        have hL : (legSched k δk δn Cinit i A0 Ap lamA lamOp).Lfun s *
            (legSched k δk δn Cinit i A0 Ap lamA lamOp).Lam d.mass s x' =
            lamOp * A ^ (2 + dExp) * (wNorm bStar d.mass x' + A ^ (-dExp) * T) := by
          unfold Schedule.Lfun Schedule.Lam
          rw [hAs, hTd]
          rfl
        rw [hL]
        have hP : 0 ≤ A ^ (2 + dExp) := Real.rpow_nonneg hApos.le _
        have hR : 0 ≤ A ^ (-dExp) := Real.rpow_nonneg hApos.le _
        have h2 : 0 ≤ wNorm bStar d.mass x' + A ^ (-dExp) * T :=
          add_nonneg (lw_wNorm_nonneg hc _ _) (mul_nonneg hR hT0)
        have e1 : lamOp * A ^ (2 + dExp) * (wNorm bStar d.mass x' + A ^ (-dExp) * T) ≤
            A ^ (2 + dExp) * (M * T + A ^ (-dExp) * T) :=
          calc lamOp * A ^ (2 + dExp) * (wNorm bStar d.mass x' + A ^ (-dExp) * T)
              ≤ 1 * A ^ (2 + dExp) * (wNorm bStar d.mass x' + A ^ (-dExp) * T) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hop1 hP) h2
            _ ≤ A ^ (2 + dExp) * (M * T + A ^ (-dExp) * T) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left (by linarith) hP
        have e2 : A ^ (2 + dExp) * (M * T + A ^ (-dExp) * T) =
            A ^ (2 + dExp) * M * T + A ^ 2 * T := by
          rw [← hAmul]
          ring
        have e3 : A ^ (2 + dExp) * M * T ≤ K * M * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd hM) hT0
        have e4 : A ^ 2 * T ≤ K * T := mul_le_mul_of_nonneg_right hAsq hT0
        calc _ ≤ _ := e1
          _ = _ := e2
          _ ≤ K * M * T + K * T := add_le_add e3 e4
          _ = K * (M + 1) * T := by ring
      have hcomb := lw_wNorm4_comb hc
        (u := fun y => (((1 + rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) * (S *ᵥ x') y)
        (v := S *ᵥ x') (z := fun y => (((δn * rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) *
          (S *ᵥ x') y) (α := P2) (β := P2 * Q) (by linarith) (mul_nonneg (by linarith) hQ0)
        (fun y => by
          rw [← hPd, ← hQd]
          exact lw_pt (lw_rhoSet_nonneg d _ y) hd' (4 * k) _)
      refine hcomb.trans ?_
      have hP0 : 0 ≤ P2 := by linarith
      have hKT : 0 ≤ K * T := mul_nonneg hK.le hT0
      calc P2 * wNorm 4 d.mass (S *ᵥ x') + P2 * Q * wNorm 4 d.mass (fun y =>
            (((δn * rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) * (S *ᵥ x') y)
          ≤ P2 * (K * T) + P2 * Q * (K * (M + 1) * T) :=
            add_le_add (mul_le_mul_of_nonneg_left hVK hP0)
              (mul_le_mul_of_nonneg_left hZ (mul_nonneg hP0 hQ0))
        _ ≤ P2 * (K * (M + 1) * T) + P2 * Q * (K * (M + 1) * T) := by
            have : K * T ≤ K * (M + 1) * T := by nlinarith [mul_nonneg hKT hM]
            nlinarith [mul_le_mul_of_nonneg_left this hP0]
        _ = P2 * (M + 1) * (1 + Q) * K * T := by ring
    · have hh' : d.h ≤ 0 := by linarith [not_le.mp hh]
      have e : (fun y => (((1 + rhoSet d (cellSet G I) y) ^ (4 * k) : ℝ) : ℂ) * (S *ᵥ x') y) =
          S *ᵥ x' := by
        funext y
        rw [lw_rhoSet_zero d hh' _ y]
        simp
      rw [e]
      refine hVK.trans ?_
      have hC1 : 1 ≤ P2 * (M + 1) * (1 + Q) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hP2 (by linarith))
          (by linarith)
      have hKT : 0 ≤ K * T := mul_nonneg hK.le hT0
      calc K * T ≤ (P2 * (M + 1) * (1 + Q)) * (K * T) := le_mul_of_one_le_left hKT hC1
        _ = P2 * (M + 1) * (1 + Q) * K * T := by ring

end Anderson2D.Unif
