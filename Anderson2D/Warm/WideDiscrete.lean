module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fintype.Order

/-!
# The discrete form of (8.10)

A bound on a maximum `F_t` of positive sequences driven by the sums of (8.10) on a grid of
times, and the lower bound on `D_t^{−1/2}` with the mesh error.
-/

@[expose] public section

open Finset

noncomputable section

namespace Anderson2D.Warm

/-- The weight `(λ − 1)λ^{−3/2}` of (8.10) is `λ^{−1/2} − λ^{−3/2}`. -/
private theorem wideDiscrete_weight {l : ℝ} (hl : 0 < l) :
    (l - 1) * l ^ (-(3 / 2 : ℝ)) = (Real.sqrt l)⁻¹ - (Real.sqrt l)⁻¹ ^ 3 := by
  obtain ⟨μ, hμ, rfl⟩ : ∃ μ : ℝ, 0 < μ ∧ l = μ ^ 2 :=
    ⟨Real.sqrt l, Real.sqrt_pos.2 hl, (Real.sq_sqrt hl.le).symm⟩
  have h3 : (μ ^ 2) ^ (-(3 / 2 : ℝ)) = (μ ^ 3)⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le,
      ← Real.rpow_natCast μ 3]
    norm_num
  rw [h3, Real.sqrt_sq hμ.le]
  have hne := hμ.ne'
  field_simp

/-- With `λ(x) = 1 + ce^{x−s₀}`, the increment of `−2λ^{−1/2}` from `u` to `v` is at least
`(λ(v)^{−1/2} − λ(u)^{−3/2})(v − u)`. -/
private theorem wideDiscrete_step {c s₀ u v : ℝ} (hc : 0 ≤ c) (huv : u ≤ v) :
    ((Real.sqrt (1 + c * Real.exp (v - s₀)))⁻¹ -
        (Real.sqrt (1 + c * Real.exp (u - s₀)))⁻¹ ^ 3) * (v - u) ≤
      2 * ((Real.sqrt (1 + c * Real.exp (u - s₀)))⁻¹ -
        (Real.sqrt (1 + c * Real.exp (v - s₀)))⁻¹) := by
  set μ : ℝ → ℝ := fun x => Real.sqrt (1 + c * Real.exp (x - s₀)) with hμdef
  have hbase : ∀ x, 1 ≤ 1 + c * Real.exp (x - s₀) := fun x =>
    le_add_of_nonneg_right (mul_nonneg hc (Real.exp_pos _).le)
  have hμpos : ∀ x, 0 < μ x := fun x =>
    Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (hbase x))
  have hμmono : Monotone μ := fun x y hxy => by
    apply Real.sqrt_le_sqrt
    gcongr
  have hderiv : ∀ x, HasDerivAt (fun x => -2 * (μ x)⁻¹) ((μ x)⁻¹ - (μ x)⁻¹ ^ 3) x := by
    intro x
    have h1 : HasDerivAt (fun x => 1 + c * Real.exp (x - s₀)) (c * Real.exp (x - s₀)) x := by
      have := ((((hasDerivAt_id x).sub_const s₀).exp).const_mul c).const_add 1
      simpa using this
    have h2 := h1.sqrt (lt_of_lt_of_le one_pos (hbase x)).ne'
    have h3 := (h2.inv (hμpos x).ne').const_mul (-2)
    refine h3.congr_deriv ?_
    have he : c * Real.exp (x - s₀) = μ x ^ 2 - 1 := by
      have hsq : μ x ^ 2 = 1 + c * Real.exp (x - s₀) :=
        Real.sq_sqrt (zero_le_one.trans (hbase x))
      rw [hsq]; ring
    have hne := (hμpos x).ne'
    change -2 * (-(c * Real.exp (x - s₀) / (2 * μ x)) / μ x ^ 2) = _
    rw [he]
    field_simp
  have h := (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv
    (f := fun x => -2 * (μ x)⁻¹) (C := (μ v)⁻¹ - (μ u)⁻¹ ^ 3)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hderiv x).deriv]
      have hx' := interior_subset hx
      have h1 : (μ v)⁻¹ ≤ (μ x)⁻¹ := inv_anti₀ (hμpos x) (hμmono hx'.2)
      have h2 : (μ x)⁻¹ ≤ (μ u)⁻¹ := inv_anti₀ (hμpos u) (hμmono hx'.1)
      have h3 : (μ x)⁻¹ ^ 3 ≤ (μ u)⁻¹ ^ 3 :=
        pow_le_pow_left₀ (inv_nonneg.2 (hμpos x).le) h2 3
      linarith)
    u (Set.left_mem_Icc.2 huv) v (Set.right_mem_Icc.2 huv) huv
  change ((μ v)⁻¹ - (μ u)⁻¹ ^ 3) * (v - u) ≤ 2 * ((μ u)⁻¹ - (μ v)⁻¹)
  linarith

/-- (8.10) on the nodes: with `λ_k = 1 + (λ₀ − 1)e^{s_k − s₀}`,
`λ₀ ≥ 2`, `F_k = max_x(p_{k,x} + .01)`, `F₀/λ₀ ≤ .86`, and per site and prefix
`log(p_{t,x} + .01) − log(p_{0,x} + .01) ≤ ∑_{k<t}(λ_k − 1)λ_k^{−3/2}√F_kΔ_k + δ`:
`F_t ≤ F₀e^δD_t`, `D_t = exp∑_{k<t}(λ_k − 1)λ_k^{−3/2}√F_kΔ_k`, and
`D_t^{−1/2} ≥ 1 − e^{δ/2}√(F₀/λ₀) − e^{δ/2}√F₀δ_g` with mesh `δ_g`. -/
theorem warm_wideDiscrete {ι : Type*} [Fintype ι] [Nonempty ι] (K : ℕ) (s lam F : ℕ → ℝ)
    (pv : ℕ → ι → ℝ) (δ mesh : ℝ) (hs : Monotone s) (hmesh : ∀ k, s (k + 1) - s k ≤ mesh)
    (hlam0 : 2 ≤ lam 0) (hlam : ∀ k, lam k = 1 + (lam 0 - 1) * Real.exp (s k - s 0))
    (hp : ∀ k x, 0 < pv k x) (hF : ∀ k, F k = ⨆ x, (pv k x + 0.01)) (hδ : 0 ≤ δ)
    (hF0 : F 0 / lam 0 ≤ 0.86)
    (hlog : ∀ t ≤ K, ∀ x, Real.log (pv t x + 0.01) - Real.log (pv 0 x + 0.01) ≤
      (∑ k ∈ Finset.range t, (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * Real.sqrt (F k) *
        (s (k + 1) - s k)) + δ) :
    ∀ t ≤ K,
      F t ≤ F 0 * Real.exp δ * Real.exp (∑ k ∈ Finset.range t,
        (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * Real.sqrt (F k) * (s (k + 1) - s k)) ∧
      1 - Real.exp (δ / 2) * Real.sqrt (F 0 / lam 0) - Real.exp (δ / 2) * Real.sqrt (F 0) * mesh ≤
        Real.exp (∑ k ∈ Finset.range t,
          (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * Real.sqrt (F k) * (s (k + 1) - s k)) ^
            (-(1 / 2 : ℝ)) := by
  intro t ht
  set S : ℕ → ℝ := fun t => ∑ k ∈ Finset.range t,
    (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * Real.sqrt (F k) * (s (k + 1) - s k) with hS
  change F t ≤ F 0 * Real.exp δ * Real.exp (S t) ∧
    1 - Real.exp (δ / 2) * Real.sqrt (F 0 / lam 0) - Real.exp (δ / 2) * Real.sqrt (F 0) * mesh ≤
      Real.exp (S t) ^ (-(1 / 2 : ℝ))
  have hlam2 : ∀ k, 2 ≤ lam k := by
    intro k
    have h1 : 1 ≤ Real.exp (s k - s 0) :=
      Real.one_le_exp (sub_nonneg.2 (hs (Nat.zero_le k)))
    have h2 : (lam 0 - 1) * 1 ≤ (lam 0 - 1) * Real.exp (s k - s 0) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 := hlam k
    linarith
  have hle : ∀ k x, pv k x + 0.01 ≤ F k := fun k x => by
    rw [hF k]
    exact le_ciSup (f := fun x => pv k x + 0.01) (Finite.bddAbove_range _) x
  have hFpos : ∀ k, 0 < F k := fun k => by
    obtain ⟨x⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (by have := hp k x; positivity) (hle k x)
  have first : ∀ t ≤ K, F t ≤ F 0 * Real.exp δ * Real.exp (S t) := by
    intro t ht
    rw [hF t]
    refine ciSup_le fun x => ?_
    have hpos : ∀ k, 0 < pv k x + 0.01 := fun k => by have := hp k x; positivity
    have h : Real.log (pv t x + 0.01) - Real.log (pv 0 x + 0.01) ≤ S t + δ := hlog t ht x
    calc pv t x + 0.01 = Real.exp (Real.log (pv t x + 0.01)) := (Real.exp_log (hpos t)).symm
      _ ≤ Real.exp (Real.log (pv 0 x + 0.01) + δ + S t) := Real.exp_le_exp.2 (by linarith)
      _ = (pv 0 x + 0.01) * Real.exp δ * Real.exp (S t) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (hpos 0)]
      _ ≤ F 0 * Real.exp δ * Real.exp (S t) := by
        gcongr
        exact hle 0 x
  -- one step of the recursion for `D^{−1/2}`
  have rec_bound : ∀ t ≤ K, 1 - Real.exp (δ / 2) * Real.sqrt (F 0) / 2 *
      (∑ k ∈ Finset.range t, (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * (s (k + 1) - s k)) ≤
      Real.exp (-(S t) / 2) := by
    intro t
    induction t with
    | zero => simp [hS]
    | succ n ih =>
      intro hn
      have hn' : n ≤ K := by omega
      set w : ℝ := (lam n - 1) * lam n ^ (-(3 / 2 : ℝ)) with hw
      set Δ : ℝ := s (n + 1) - s n with hΔ
      have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (hs (Nat.le_succ n))
      have hw0 : 0 ≤ w :=
        mul_nonneg (by linarith [hlam2 n]) (Real.rpow_nonneg (by linarith [hlam2 n]) _)
      have hSn : S (n + 1) = S n + w * Real.sqrt (F n) * Δ := Finset.sum_range_succ _ _
      have hsq : Real.sqrt (F n) ≤
          Real.sqrt (F 0) * Real.exp (δ / 2) * Real.exp (S n / 2) := by
        rw [Real.exp_half, Real.exp_half, ← Real.sqrt_mul (hFpos 0).le,
          ← Real.sqrt_mul (mul_nonneg (hFpos 0).le (Real.exp_pos _).le)]
        exact Real.sqrt_le_sqrt (first n hn')
      have hkey : Real.exp (-(S n) / 2) * Real.sqrt (F n) ≤
          Real.exp (δ / 2) * Real.sqrt (F 0) := by
        calc Real.exp (-(S n) / 2) * Real.sqrt (F n)
            ≤ Real.exp (-(S n) / 2) *
                (Real.sqrt (F 0) * Real.exp (δ / 2) * Real.exp (S n / 2)) := by gcongr
          _ = Real.exp (δ / 2) * Real.sqrt (F 0) *
                (Real.exp (-(S n) / 2) * Real.exp (S n / 2)) := by ring
          _ = Real.exp (δ / 2) * Real.sqrt (F 0) := by
            rw [← Real.exp_add, show -(S n) / 2 + S n / 2 = 0 by ring, Real.exp_zero, mul_one]
      have hexp : 1 - w * Real.sqrt (F n) * Δ / 2 ≤
          Real.exp (-(w * Real.sqrt (F n) * Δ) / 2) := by
        have := Real.add_one_le_exp (-(w * Real.sqrt (F n) * Δ) / 2)
        linarith
      have hsplit : Real.exp (-(S (n + 1)) / 2) =
          Real.exp (-(S n) / 2) * Real.exp (-(w * Real.sqrt (F n) * Δ) / 2) := by
        rw [← Real.exp_add, hSn]
        ring_nf
      have h1 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-(S n) / 2)).le
      have h2 := mul_le_mul_of_nonneg_right hkey (mul_nonneg hw0 hΔ0)
      rw [Finset.sum_range_succ, hsplit, ← hw, ← hΔ]
      have h3 := ih hn'
      linarith
  -- the sum of the weights times the steps
  have riemann : ∀ n, (∑ k ∈ Finset.range n,
      (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * (s (k + 1) - s k)) ≤
      (2 + mesh) * ((Real.sqrt (lam 0))⁻¹ - (Real.sqrt (lam n))⁻¹) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : 0 < lam n := by linarith [hlam2 n]
      have hstep := wideDiscrete_step (c := lam 0 - 1) (s₀ := s 0) (by linarith)
        (hs (Nat.le_succ n))
      rw [← hlam (n + 1), ← hlam n] at hstep
      have hmono : lam n ≤ lam (n + 1) := by
        have h1 : (lam 0 - 1) * Real.exp (s n - s 0) ≤
            (lam 0 - 1) * Real.exp (s (n + 1) - s 0) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (sub_le_sub_right (hs (Nat.le_succ n)) _)) (by linarith)
        have h2 := hlam n
        have h3 := hlam (n + 1)
        linarith
      have hD : (Real.sqrt (lam (n + 1)))⁻¹ ≤ (Real.sqrt (lam n))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 hpos) (Real.sqrt_le_sqrt hmono)
      have hprod := mul_le_mul_of_nonneg_right (hmesh n) (sub_nonneg.2 hD)
      rw [Finset.sum_range_succ, wideDiscrete_weight hpos]
      simp only [Nat.succ_eq_add_one] at hstep
      linarith
  refine ⟨first t ht, ?_⟩
  rw [← Real.exp_mul, show S t * -(1 / 2 : ℝ) = -(S t) / 2 by ring]
  refine le_trans ?_ (rec_bound t ht)
  have hmesh0 : 0 ≤ mesh := le_trans (sub_nonneg.2 (hs (Nat.le_succ 0))) (hmesh 0)
  have hinv : (Real.sqrt (lam 0))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  have hsum : (∑ k ∈ Finset.range t,
      (lam k - 1) * lam k ^ (-(3 / 2 : ℝ)) * (s (k + 1) - s k)) ≤
      2 * (Real.sqrt (lam 0))⁻¹ + mesh := by
    refine (riemann t).trans ?_
    have h1 : (2 + mesh) * ((Real.sqrt (lam 0))⁻¹ - (Real.sqrt (lam t))⁻¹) ≤
        (2 + mesh) * (Real.sqrt (lam 0))⁻¹ :=
      mul_le_mul_of_nonneg_left
        (sub_le_self _ (inv_nonneg.2 (Real.sqrt_nonneg _))) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hinv hmesh0
    linarith
  have hC : 0 ≤ Real.exp (δ / 2) * Real.sqrt (F 0) :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hsum (div_nonneg hC zero_le_two)
  have h2 := mul_nonneg hC hmesh0
  rw [Real.sqrt_div (hFpos 0).le, div_eq_mul_inv (Real.sqrt (F 0))]
  linarith

end Anderson2D.Warm
