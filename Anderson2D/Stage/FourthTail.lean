module

public import Anderson2D.Stage.FourthWeight

/-!
# The tail estimate of the fourth moments

At one state the weighted column moment `∫(δρ_xz)^{4l}D_xz² dc_z` of §14.8 of Proposition 8
[wa:prop] is split at a radius `R`. Below `R` it is at most `R^{4l}J₀`; above `R` it is controlled
by `D ≤ 4/h` and the first line of (14.3) [wa:spatial]. With `R = 𝔪^{.001/l}` the fourth test then
holds with the ratio `(J + 1)𝔪^{−.006}`, `J ≥ J₀`, at every time `s ≤ j₀`.
-/

@[expose] public section

open Filter Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The split at a radius -/

/-- With `1/2 ≤ y` the mass `c = hy²` and the kernels `D, P` are nonnegative. -/
private theorem fourth_tail_nonneg (d : RespData l) (hm : 0 ≤ d.m) (hh : 0 ≤ d.h) (x z : Site l) :
    0 ≤ d.D x z ∧ 0 ≤ d.P x z := by
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => mul_nonneg hh (sq_nonneg _)
  have hD : 0 ≤ d.D x z :=
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm (hmass x)) (hmass z))
  exact ⟨hD, mul_nonneg (hmass z) hD⟩

/-- The split of §14.8 of Proposition 8 [wa:prop] at one state. Let `y ≥ 1/2`, let the rows of `P`
sum to one, let `J₀ ≤ J` and let `∑_z e^{aρ_xz^b}P_xz ≤ C`. If `r^{4n} ≤ Me^{ar^b/2}` for `r > R`,
then `∫(δρ_xz)^{4n}D_xz² dc_z ≤ R^{4n}J + (4/h)Me^{−aR^b/2}C` for `0 ≤ δ ≤ 1`. -/
theorem fourth_tail_split (d : RespData l) {n : ℕ} {δ a b C J R M : ℝ} (hm : 0 ≤ d.m)
    (hh : 0 < d.h) (hy : ∀ x, 1 / 2 ≤ d.y x) (hrow : ∀ x, ∑ z, d.P x z = 1) (hJ : d.J 0 ≤ J)
    (hexp : ∀ x, ∑ z, Real.exp (a * d.rho x z ^ b) * d.P x z ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R) (hM0 : 0 ≤ M)
    (hM : ∀ r, R < r → r ^ (4 * n) ≤ M * Real.exp (a * r ^ b / 2)) (x : Site l) :
    ∑ z, d.mass z * (δ * d.rho x z) ^ (4 * n) * d.D x z ^ 2 ≤
      R ^ (4 * n) * J + 4 / d.h * M * Real.exp (-(a * R ^ b / 2)) * C := by
  have hmass : ∀ z, d.h / 4 ≤ d.mass z := fun z => by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ d.y z ^ 2 := pow_le_pow_left₀ (by norm_num) (hy z) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hh.le
    unfold RespData.mass
    linarith
  have hmass0 : ∀ z, 0 ≤ d.mass z := fun z => le_trans (by positivity) (hmass z)
  have hD0 : ∀ z, 0 ≤ d.D x z := fun z => (fourth_tail_nonneg d hm hh.le x z).1
  have hP0 : ∀ z, 0 ≤ d.P x z := fun z => (fourth_tail_nonneg d hm hh.le x z).2
  have hDle : ∀ z, d.D x z ≤ 4 / d.h := fun z => by
    have h1 : d.P x z ≤ 1 := by
      rw [← hrow x]
      exact Finset.single_le_sum (fun w _ => hP0 w) (Finset.mem_univ z)
    have h2 : d.h / 4 * d.D x z ≤ 1 := (mul_le_mul_of_nonneg_right (hmass z) (hD0 z)).trans h1
    rw [le_div_iff₀ hh]
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 / d.h * M * Real.exp (-(a * R ^ b / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hh.le) hM0) (Real.exp_pos _).le
  have hpt : ∀ z, d.mass z * (δ * d.rho x z) ^ (4 * n) * d.D x z ^ 2 ≤
      R ^ (4 * n) * (d.mass z * d.D x z ^ 2) +
        K * (Real.exp (a * d.rho x z ^ b) * d.P x z) := by
    intro z
    have hρ := fourth_rho_nonneg d x z
    have h1 : (δ * d.rho x z) ^ (4 * n) ≤ d.rho x z ^ (4 * n) :=
      pow_le_pow_left₀ (mul_nonneg hδ hρ) (mul_le_of_le_one_left hρ hδ1) _
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hmass0 z))
      (sq_nonneg _)).trans ?_
    have hA : 0 ≤ R ^ (4 * n) * (d.mass z * d.D x z ^ 2) :=
      mul_nonneg (pow_nonneg hR _) (mul_nonneg (hmass0 z) (sq_nonneg _))
    have hB : 0 ≤ K * (Real.exp (a * d.rho x z ^ b) * d.P x z) :=
      mul_nonneg hK0 (mul_nonneg (Real.exp_pos _).le (hP0 z))
    rcases le_or_gt (d.rho x z) R with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right hB)
      calc d.mass z * d.rho x z ^ (4 * n) * d.D x z ^ 2
          = d.rho x z ^ (4 * n) * (d.mass z * d.D x z ^ 2) := by ring
        _ ≤ R ^ (4 * n) * (d.mass z * d.D x z ^ 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ h _)
              (mul_nonneg (hmass0 z) (sq_nonneg _))
    · refine le_trans ?_ (le_add_of_nonneg_left hA)
      have h2 : R ^ b ≤ d.rho x z ^ b := Real.rpow_le_rpow hR h.le hb
      have h3 : Real.exp (a * d.rho x z ^ b / 2) ≤
          Real.exp (-(a * R ^ b / 2)) * Real.exp (a * d.rho x z ^ b) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have := mul_le_mul_of_nonneg_left h2 ha
        linarith
      have h4 : d.rho x z ^ (4 * n) ≤
          M * (Real.exp (-(a * R ^ b / 2)) * Real.exp (a * d.rho x z ^ b)) :=
        (hM _ h).trans (mul_le_mul_of_nonneg_left h3 hM0)
      calc d.mass z * d.rho x z ^ (4 * n) * d.D x z ^ 2
          = d.rho x z ^ (4 * n) * (d.D x z * d.P x z) := by
            rw [RespData.P]
            ring
        _ ≤ M * (Real.exp (-(a * R ^ b / 2)) * Real.exp (a * d.rho x z ^ b)) *
              (4 / d.h * d.P x z) :=
            mul_le_mul h4 (mul_le_mul_of_nonneg_right (hDle z) (hP0 z))
              (mul_nonneg (hD0 z) (hP0 z))
              (mul_nonneg hM0 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        _ = K * (Real.exp (a * d.rho x z ^ b) * d.P x z) := by
            rw [hK]
            ring
  have hJx : ∑ z, d.mass z * d.D x z ^ 2 ≤ J := by
    refine le_trans (le_of_eq ?_) (le_trans
      (le_ciSup (f := fun y => ∑ z, d.mass z * d.rho y z ^ (2 * 0) * d.D y z ^ 2)
        (Set.finite_range _).bddAbove x) hJ)
    simp
  refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hK]
  exact add_le_add (mul_le_mul_of_nonneg_left hJx (pow_nonneg hR _))
    (mul_le_mul_of_nonneg_left (hexp x) hK0)

/-! ### The smallness of the part above the radius -/

/-- A power is below the square root of a stretched exponential: `r^{4n} ≤ Me^{ar^b/2}` for
`r ≥ 1`, with `M` depending on `a, b, n` only. -/
private theorem fourth_tail_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r → r ^ (4 * n) ≤ M * Real.exp (a * r ^ b / 2) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈(4 * n : ℝ) / b⌉₊ := ⟨_, rfl⟩
  have hbk : (4 * n : ℝ) ≤ b * k := by
    have h := Nat.le_ceil ((4 * n : ℝ) / b)
    rw [← hk, div_le_iff₀ hb] at h
    linarith
  refine ⟨(2 / a) ^ k * k.factorial, by positivity, fun r hr => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hx : 0 ≤ a * r ^ b / 2 := by
    have := Real.rpow_nonneg hr0 b
    positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx k
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : r ^ (4 * n) ≤ (r ^ b) ^ k := by
    rw [← Real.rpow_natCast r (4 * n), ← Real.rpow_natCast (r ^ b) k, ← Real.rpow_mul hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr (by push_cast; exact hbk)
  have e : (r ^ b) ^ k = (2 / a) ^ k * (a * r ^ b / 2) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine h2.trans (e.trans_le ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans_eq (mul_comm _ _)) (by positivity)

/-- At the radius `R = 𝔪^{.001/n}` the factor `4𝔪^PMe^{−aR^b/2}C` is at most one for large `𝔪`,
uniformly in `1 ≤ n ≤ l_max`, where `r^{4n} ≤ Me^{ar^b/2}` for `r ≥ 1`. -/
theorem fourth_tail_small {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C P : ℝ) (lmax : ℕ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ lmax → ∃ M : ℝ, 0 ≤ M ∧
      (∀ r : ℝ, 1 ≤ r → r ^ (4 * n) ≤ M * Real.exp (a * r ^ b / 2)) ∧
      4 * 𝔪 ^ P * M * Real.exp (-(a * (𝔪 ^ (0.001 / n : ℝ)) ^ b / 2)) * C ≤ 1 := by
  choose M hM0 hM using fun n => fourth_tail_pow ha hb n
  have h : ∀ᶠ 𝔪 : ℝ in atTop, ∀ n ∈ Finset.Icc 1 lmax,
      4 * 𝔪 ^ P * M n * Real.exp (-(a * (𝔪 ^ (0.001 / n : ℝ)) ^ b / 2)) * C ≤ 1 := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 0.001 / n * b := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      exact mul_pos (div_pos (by norm_num) hn0) hb
    have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P / ε) (a / 2)
      (by positivity)).comp (tendsto_rpow_atTop hε0)).const_mul (4 * M n * C)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually_le_const one_pos, eventually_ge_atTop (0 : ℝ)] with 𝔪 h2 h3
    refine le_trans (le_of_eq ?_) h2
    have e1 : (𝔪 ^ (0.001 / n : ℝ)) ^ b = 𝔪 ^ ε := by rw [hε, Real.rpow_mul h3]
    have e2 : (𝔪 ^ ε) ^ (P / ε) = 𝔪 ^ P := by
      rw [← Real.rpow_mul h3, mul_div_cancel₀ _ hε0.ne']
    simp only [Function.comp_apply, e1, e2]
    rw [show -(a * 𝔪 ^ ε / 2) = -(a / 2) * 𝔪 ^ ε by ring]
    ring
  filter_upwards [h] with 𝔪 h𝔪 n h1 h2
  exact ⟨M n, hM0 n, hM n, h𝔪 n (Finset.mem_Icc.2 ⟨h1, h2⟩)⟩

/-! ### The fourth test up to the start -/

/-- The fourth test at one state, §14.8 of Proposition 8 [wa:prop]: for large `𝔪`, a state with
`h^{−1} ≤ 𝔪^P`, `y ≥ 1/2`, unit rows of `P`, `∑_z e^{aρ_xz^b}P_xz ≤ C` and `J₀ ≤ J` satisfies
`∫(δ_lρ_xz)^{4l}D_xz² dc_z ≤ (J + 1)𝔪^{−.006}B₄(s)` for `100 ≤ l ≤ l_max` and `s ≤ j₀`. -/
theorem fourth_tail_line {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C P : ℝ) (lmax : ℕ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (d : RespData l), 0 ≤ d.m → 0 < d.h →
      d.h⁻¹ ≤ 𝔪 ^ P → (∀ x, 1 / 2 ≤ d.y x) → (∀ x, ∑ z, d.P x z = 1) →
      (∀ x, ∑ z, Real.exp (a * d.rho x z ^ b) * d.P x z ≤ C) → ∀ J : ℝ, d.J 0 ≤ J →
      ∀ δl : ℕ → ℝ, (∀ n, 0 < δl n ∧ δl n ≤ 1) → ∀ j₀ s : ℝ, s ≤ j₀ →
      FourthLine d δl lmax (rowB4 𝔪 j₀ s) ((J + 1) * 𝔪 ^ (-(0.006 : ℝ))) := by
  filter_upwards [fourth_tail_small ha hb C P lmax, eventually_ge_atTop (1 : ℝ)] with 𝔪 hS h1
  intro l _ d hm hh hinv hy hrow hexp J hJ δl hδ j₀ s hs n hn hnl x
  have h0 : 0 < 𝔪 := one_pos.trans_le h1
  obtain ⟨M, hM0, hM, hsmall⟩ := hS n (le_trans (by norm_num) hn) hnl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 100) hn
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 𝔪 ^ (0.001 / n : ℝ) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ Real.one_le_rpow h1 (div_nonneg (by norm_num) hn0.le)
  rw [← hR] at hsmall
  have hsplit := fourth_tail_split d (n := n) (δ := δl n) hm hh hy hrow hJ hexp ha.le hb.le
    (hδ n).1.le (hδ n).2 (zero_le_one.trans hR1) hM0 (fun r hr => hM r (hR1.trans hr.le)) x
  have hR4 : R ^ (4 * n) = 𝔪 ^ (0.004 : ℝ) := by
    rw [hR, ← Real.rpow_mul_natCast h0.le]
    congr 1
    push_cast
    field_simp
    norm_num
  have hC0 : 0 ≤ C := le_trans (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.exp_pos _).le (fourth_tail_nonneg d hm hh.le x z).2) (hexp x)
  have hJ0 : 0 ≤ J := le_trans (Real.iSup_nonneg fun y => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (mul_nonneg hh.le (sq_nonneg _))
      (pow_nonneg (fourth_rho_nonneg d y z) _)) (sq_nonneg _)) hJ
  have htail : 4 / d.h * M * Real.exp (-(a * R ^ b / 2)) * C ≤ 1 := by
    refine le_trans ?_ hsmall
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by norm_num)) hM0) (Real.exp_pos _).le) hC0
  have hB4 : 𝔪 ^ (0.01 : ℝ) ≤ rowB4 𝔪 j₀ s := by
    have h2 : 1 ≤ Real.exp (-(s - j₀)) := Real.one_le_exp (by linarith)
    have h3 := le_mul_of_one_le_right (Real.rpow_nonneg h0.le (0.01 : ℝ)) h2
    unfold rowB4
    linarith
  have h4 : 1 ≤ 𝔪 ^ (0.004 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have e : 𝔪 ^ (-(0.006 : ℝ)) * 𝔪 ^ (0.01 : ℝ) = 𝔪 ^ (0.004 : ℝ) := by
    rw [← Real.rpow_add h0]
    norm_num
  calc ∑ z, d.mass z * (δl n * d.rho x z) ^ (4 * n) * d.D x z ^ 2
      ≤ R ^ (4 * n) * J + 4 / d.h * M * Real.exp (-(a * R ^ b / 2)) * C := hsplit
    _ ≤ 𝔪 ^ (0.004 : ℝ) * J + 𝔪 ^ (0.004 : ℝ) := by
        rw [hR4]
        exact add_le_add_right (htail.trans h4) _
    _ = (J + 1) * 𝔪 ^ (-(0.006 : ℝ)) * 𝔪 ^ (0.01 : ℝ) := by
        rw [mul_assoc, e]
        ring
    _ ≤ (J + 1) * 𝔪 ^ (-(0.006 : ℝ)) * rowB4 𝔪 j₀ s :=
        mul_le_mul_of_nonneg_left hB4
          (mul_nonneg (by linarith) (Real.rpow_nonneg h0.le _))

/-- The fourth test at a node of the flow up to the start, §14.8 of Proposition 8 [wa:prop]. Here
`Y = Im m`, `h = Y³𝔪^{−2}e^{−s}`, `5s₀ ≤ s ≤ 60 log 𝔪`, `|ν − m/Y| ≤ Δ ≤ 1/2`, the rows of `P`
sum to one, the first bound of the first line of (14.3) [wa:spatial] holds and `J₀ ≤ J`. For large
`𝔪` the ratio of the fourth test is then at most `(J + 1)𝔪^{−.006}` whenever `s ≤ j₀`. -/
theorem fourth_tail_node {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (lmax : ℕ) :
    ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ) [NeZero l] (d : RespData l) (𝔟 s Δ : ℝ) (m : ℂ), 0 < 𝔟 →
      c₀ ≤ m.im → 0 ≤ d.m → d.h = m.im ^ 3 * Real.exp (-s) / 𝔪 ^ 2 →
      5 * (dExp * Real.log 𝔟) ≤ s → s ≤ 60 * Real.log 𝔪 → Δ ≤ 1 / 2 →
      (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) → (∀ x, ∑ z, d.P x z = 1) →
      (∀ x, ∑ z, Real.exp (a * rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z ^ b) * d.P x z ≤ C) →
      ∀ J : ℝ, d.J 0 ≤ J → ∀ δl : ℕ → ℝ, (∀ n, 0 < δl n ∧ δl n ≤ 1) → ∀ j₀ : ℝ, s ≤ j₀ →
      FourthLine d δl lmax (rowB4 𝔪 j₀ s) ((J + 1) * 𝔪 ^ (-(0.006 : ℝ))) := by
  filter_upwards [fourth_tail_line ha hb C 63 lmax, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (c₀⁻¹ ^ 3)] with 𝔪 hL h1 h2
  intro l _ d 𝔟 s Δ m h𝔟 hY hm hdh hs5 hs60 hΔ hν hrow hexp J hJ δl hδ j₀ hs
  have h0 : 0 < 𝔪 := one_pos.trans_le h1
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have hh : 0 < d.h := by
    rw [hdh]
    positivity
  have hinv : d.h⁻¹ ≤ 𝔪 ^ (63 : ℝ) := by
    have hexp60 : Real.exp s ≤ 𝔪 ^ 60 := by
      refine (Real.exp_le_exp.2 hs60).trans (le_of_eq ?_)
      rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log h0]
    have hY3 : (m.im ^ 3)⁻¹ ≤ 𝔪 := by
      have h3 : (m.im ^ 3)⁻¹ ≤ (c₀ ^ 3)⁻¹ :=
        inv_anti₀ (pow_pos hc₀ 3) (pow_le_pow_left₀ hc₀.le hY 3)
      rw [inv_pow] at h2
      exact h3.trans h2
    have e : d.h⁻¹ = (m.im ^ 3)⁻¹ * Real.exp s * 𝔪 ^ 2 := by
      rw [hdh, Real.exp_neg]
      field_simp
    rw [e, show (63 : ℝ) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (m.im ^ 3)⁻¹ * Real.exp s * 𝔪 ^ 2 ≤ 𝔪 * 𝔪 ^ 60 * 𝔪 ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hY3 hexp60 (Real.exp_pos _).le h0.le) (sq_nonneg _)
      _ = 𝔪 ^ 63 := by ring
  have hy : ∀ x, 1 / 2 ≤ d.y x := fun x => by
    have him : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY0.ne']
    have h3 := (Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))).trans ((hν x).trans hΔ)
    rw [Complex.sub_im, him, abs_le] at h3
    unfold RespData.y
    linarith [h3.1]
  simp only [fourth_capLen_one h𝔟 hs5, rDist, div_one] at hexp
  exact hL l d hm hh hinv hy hrow hexp J hJ δl hδ j₀ s hs

end Anderson2D.Stage
