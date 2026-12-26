module

public import Anderson2D.TwoGauss.Multiaffine
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Extrapolation of an entire function on a line (§40.1)

The function `z ↦ F̃((1 − z)v) = e^{−g(1−z)∑v_i}F((1 − z)v)` is an exponential times a polynomial.
Its Taylor coefficients are bounded without a factor `e^{|g|∑|v_i|}`.
-/

@[expose] public section

open Anderson2D.TwoGauss

noncomputable section

namespace AndersonEdge.Lower

/-- The `k`-th derivative of a polynomial at zero is `k!` times its `k`-th coefficient (Taylor
coefficients in §40.1). -/
private theorem entireLine_iteratedDeriv_eval (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) 0 = k.factorial * p.coeff k := by
  have h : ∀ k, iteratedDeriv k (fun z => p.eval z) =
      fun z => (Polynomial.derivative^[k] p).eval z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact Polynomial.deriv _
  rw [h]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

/-- The `l`-th Taylor coefficient at zero of `z ↦ e^{cz}p(z)`, as a product of series (§40.1). -/
private theorem entireLine_iteratedDeriv_mul (p : Polynomial ℂ) (c : ℂ) (l : ℕ) :
    iteratedDeriv l (fun z => Complex.exp (c * z) * p.eval z) 0 =
      l.factorial * ∑ j ∈ Finset.range (l + 1), c ^ j / j.factorial * p.coeff (l - j) := by
  have hf : ContDiffAt ℂ l (fun z : ℂ => Complex.exp (c * z)) 0 :=
    (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hg : ContDiffAt ℂ l (fun z : ℂ => p.eval z) 0 := p.differentiable.contDiff.contDiffAt
  rw [iteratedDeriv_fun_mul hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjl : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfac : (l.choose j : ℂ) * j.factorial * (l - j).factorial = l.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjl
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  rw [iteratedDeriv_cexp_const_mul, entireLine_iteratedDeriv_eval]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  rw [← hfac]
  field_simp

/-- The extrapolation step of §40.1 for `f(z) = e^{cz}p(z)`: a bound `e^{M₀}` on `|z| ≤ 2`, a lower
bound `2e^{M₀}2^{−N} ≤ a ≤ |f(1)|` and coefficients `|p_l| ≤ Kb^l` give `a ≤ 2K(N + 1)(b + |c|)^N`.
-/
theorem entire_extrapolation (p : Polynomial ℂ) (c : ℂ) (M₀ a K b : ℝ) (N : ℕ) (hb : 1 ≤ b)
    (hK : 0 ≤ K) (hdisk : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖Complex.exp (c * z) * p.eval z‖ ≤ Real.exp M₀)
    (ha : 2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N ≤ a) (h1 : a ≤ ‖Complex.exp c * p.eval 1‖)
    (hcoef : ∀ l, ‖p.coeff l‖ ≤ K * b ^ l) :
    a ≤ 2 * K * (N + 1) * (b + ‖c‖) ^ N := by
  set f : ℂ → ℂ := fun z => Complex.exp (c * z) * p.eval z with hf_def
  set F : ℕ → ℂ := fun l => ∑ j ∈ Finset.range (l + 1), c ^ j / j.factorial * p.coeff (l - j)
    with hF_def
  have hf : Differentiable ℂ f :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul c)).mul p.differentiable
  have hder : ∀ l, iteratedDeriv l f 0 = l.factorial * F l := fun l =>
    entireLine_iteratedDeriv_mul p c l
  have hfac : ∀ l : ℕ, (l.factorial : ℂ) ≠ 0 := fun l =>
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)
  -- Cauchy bounds on `|z| = 2`
  have hcauchy : ∀ l, ‖F l‖ ≤ Real.exp M₀ * (2 : ℝ)⁻¹ ^ l := by
    intro l
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 2)
      (C := Real.exp M₀) l two_pos hf.diffContOnCl
      (fun z hz => hdisk z (mem_sphere_zero_iff_norm.1 hz).le)
    rw [hder, norm_mul, Complex.norm_natCast, mul_div_assoc] at h
    rw [inv_pow, ← div_eq_mul_inv]
    exact le_of_mul_le_mul_left h (Nat.cast_pos.2 (Nat.factorial_pos l))
  -- product of the two series
  have hbc : 1 ≤ b + ‖c‖ := le_add_of_le_of_nonneg hb (norm_nonneg c)
  have hcoefF : ∀ l, ‖F l‖ ≤ K * (b + ‖c‖) ^ l := by
    intro l
    rw [add_comm b, add_pow, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjl : j ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hb0 : 0 ≤ b := zero_le_one.trans hb
    have h2 : ‖c ^ j / (j.factorial : ℂ)‖ ≤ ‖c‖ ^ j := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos j))
    have h3 : (1 : ℝ) ≤ l.choose j := Nat.one_le_cast.2 (Nat.choose_pos hjl)
    rw [norm_mul]
    calc ‖c ^ j / (j.factorial : ℂ)‖ * ‖p.coeff (l - j)‖ ≤ ‖c‖ ^ j * (K * b ^ (l - j)) :=
          mul_le_mul h2 (hcoef _) (norm_nonneg _) (by positivity)
      _ = K * (‖c‖ ^ j * b ^ (l - j) * 1) := by ring
      _ ≤ K * (‖c‖ ^ j * b ^ (l - j) * l.choose j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hK
  -- the Taylor series at `1`
  have hsum : HasSum F (f 1) := by
    have h := Complex.hasSum_taylorSeries_of_entire hf 0 1
    have e : (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (1 - 0 : ℂ) ^ n • iteratedDeriv n f 0) = F := by
      funext n
      rw [sub_zero, one_pow, one_smul, smul_eq_mul, hder, inv_mul_cancel_left₀ (hfac n)]
    rwa [e] at h
  have htail : ‖∑' l, F (l + (N + 1))‖ ≤ Real.exp M₀ * (2 : ℝ)⁻¹ ^ N := by
    have hg : HasSum (fun l : ℕ => Real.exp M₀ * (2 : ℝ)⁻¹ ^ (N + 1) * (1 / 2) ^ l)
        (Real.exp M₀ * (2 : ℝ)⁻¹ ^ (N + 1) * 2) := hasSum_geometric_two.mul_left _
    have e : Real.exp M₀ * (2 : ℝ)⁻¹ ^ (N + 1) * 2 = Real.exp M₀ * (2 : ℝ)⁻¹ ^ N := by
      rw [pow_succ]; ring
    rw [e] at hg
    refine tsum_of_norm_bounded hg fun l => (hcauchy _).trans_eq ?_
    rw [one_div, pow_add]; ring
  have hhead : ‖∑ l ∈ Finset.range (N + 1), F l‖ ≤ (N + 1) * (K * (b + ‖c‖) ^ N) := by
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (fun l => ‖F l‖)
      (K * (b + ‖c‖) ^ N) fun l hl => (hcoefF l).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hbc (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))) hK)
    rwa [Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at h
  have hf1 : f 1 = Complex.exp c * p.eval 1 := by simp only [hf_def, mul_one]
  have hsplit : ‖f 1‖ ≤ (N + 1) * (K * (b + ‖c‖) ^ N) + Real.exp M₀ * (2 : ℝ)⁻¹ ^ N := by
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add (N + 1)]
    exact (norm_add_le _ _).trans (add_le_add hhead htail)
  rw [hf1] at hsplit
  linarith

/-- The sum of the products over the subsets of size `l` is at most the `l`-th power of the sum
(the coefficient bound in §40.1). -/
private theorem entireLine_sum_powersetCard_le {ι : Type*} (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (l : ℕ) :
    ∑ S ∈ s.powersetCard l, ∏ i ∈ S, x i ≤ (∑ i ∈ s, x i) ^ l := by
  classical
  induction s using Finset.induction_on generalizing l with
  | empty =>
    cases l with
    | zero => simp
    | succ l =>
      rw [Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]
      simp
  | insert j s hj ih =>
    cases l with
    | zero => simp
    | succ l =>
      have hmem : ∀ S ∈ s.powersetCard l, j ∉ S := fun S hS h =>
        hj ((Finset.mem_powersetCard.1 hS).1 h)
      have hdis : Disjoint (s.powersetCard (l + 1)) ((s.powersetCard l).image (insert j)) := by
        refine Finset.disjoint_left.2 fun S hS hS' => ?_
        obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
        exact hj ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self _ _))
      have hinj : Set.InjOn (insert j) (s.powersetCard l : Set (Finset ι)) := by
        intro S hS T hT h
        rw [← Finset.erase_insert (hmem S hS), ← Finset.erase_insert (hmem T hT), h]
      have hT : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx i
      rw [Finset.powersetCard_succ_insert hj, Finset.sum_union hdis, Finset.sum_image hinj,
        Finset.sum_insert hj,
        Finset.sum_congr rfl fun S hS => Finset.prod_insert (f := x) (hmem S hS),
        ← Finset.mul_sum]
      have h1 : (∑ i ∈ s, x i) ^ l ≤ (x j + ∑ i ∈ s, x i) ^ l :=
        pow_le_pow_left₀ hT (le_add_of_nonneg_left (hx j)) l
      calc _ ≤ (∑ i ∈ s, x i) ^ (l + 1) + x j * (∑ i ∈ s, x i) ^ l :=
            add_le_add (ih (l + 1)) (mul_le_mul_of_nonneg_left (ih l) (hx j))
        _ = (x j + ∑ i ∈ s, x i) * (∑ i ∈ s, x i) ^ l := by ring
        _ ≤ (x j + ∑ i ∈ s, x i) * (x j + ∑ i ∈ s, x i) ^ l :=
            mul_le_mul_of_nonneg_left h1 (add_nonneg (hx j) hT)
        _ = _ := by ring

/-- The polynomial `z ↦ F((1 − z)v)` for a multiaffine `F`, with its coefficients bounded by the
derivatives at `v`, §40.1. -/
theorem multiaffine_line {n : ℕ} (a : Finset (Fin n) → ℂ) (v : Fin n → ℂ) (K q : ℝ) (hK : 0 ≤ K)
    (hq : 0 ≤ q) (hder : ∀ S : Finset (Fin n), ‖partialS a S v‖ ≤ K * q ^ S.card) :
    ∃ p : Polynomial ℂ, (∀ z : ℂ, p.eval z = multiaffine a ((1 - z) • v)) ∧
      ∀ l, ‖p.coeff l‖ ≤ K * (q * ∑ i, ‖v i‖) ^ l := by
  refine ⟨∑ S : Finset (Fin n),
    Polynomial.C (partialS a S v * ∏ i ∈ S, -v i) * Polynomial.X ^ S.card, fun z => ?_,
    fun l => ?_⟩
  · have e : (1 - z) • v = v + (-z) • v := by
      rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
    rw [e, multiaffine_add_smul, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h : ∏ i ∈ S, -z * v i = (∏ i ∈ S, -v i) * z ^ S.card := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, h,
      mul_assoc]
  · have e : (∑ S : Finset (Fin n),
          Polynomial.C (partialS a S v * ∏ i ∈ S, -v i) * Polynomial.X ^ S.card).coeff l =
        ∑ S ∈ Finset.univ.powersetCard l, partialS a S v * ∏ i ∈ S, -v i := by
      rw [Polynomial.finsetSum_coeff, Finset.powersetCard_eq_filter, Finset.powerset_univ,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      simp only [eq_comm]
    have hterm : ∀ S ∈ Finset.univ.powersetCard l,
        ‖partialS a S v * ∏ i ∈ S, -v i‖ ≤ K * q ^ l * ∏ i ∈ S, ‖v i‖ := by
      intro S hS
      rw [norm_mul, norm_prod]
      simp only [norm_neg]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _)
      rw [← (Finset.mem_powersetCard.1 hS).2]
      exact hder S
    rw [e, mul_pow, ← mul_assoc]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (entireLine_sum_powersetCard_le _ (fun i => norm_nonneg _) _ _)
      (mul_nonneg hK (pow_nonneg hq l))

/-- The lower bound of §40.1 for one real shift `v`: from the bound on the disk, the value at zero
and (40.3) [eq:D14] with `τ = e^{kR/500}`, `a₀ ≤ 2τ(N + 1)(1 + q∑|v_i| + |g|∑|v_i|)^N |F̃(v)|`. -/
theorem centered_line_lower {n : ℕ} (a : Finset (Fin n) → ℂ) (v : Fin n → ℝ) (g M₀ a₀ τ q : ℝ)
    (N : ℕ)
    (hτ : 0 ≤ τ) (hq : 0 ≤ q)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ 2 → Real.exp (-(g * ((1 - z).re * ∑ i, v i))) *
      ‖multiaffine a ((1 - z) • fun i => (v i : ℂ))‖ ≤ Real.exp M₀)
    (h₀ : 2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N ≤ a₀) (h₁ : a₀ ≤ ‖multiaffine a 0‖)
    (hder : ∀ S : Finset (Fin n), ‖partialS a S (fun i => (v i : ℂ))‖ ≤
      ‖multiaffine a (fun i => (v i : ℂ))‖ * τ * q ^ S.card) :
    a₀ ≤ 2 * τ * (N + 1) * (1 + q * (∑ i, |v i|) + |g| * ∑ i, |v i|) ^ N *
      (Real.exp (-(g * ∑ i, v i)) * ‖multiaffine a (fun i => (v i : ℂ))‖) := by
  set V := ∑ i, v i with hV
  set W := ∑ i, |v i| with hW
  set F := ‖multiaffine a (fun i => (v i : ℂ))‖ with hF
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hK : 0 ≤ F * τ := mul_nonneg (norm_nonneg _) hτ
  obtain ⟨p, hp, hcoef⟩ := multiaffine_line a (fun i => (v i : ℂ)) (F * τ) q hK hq hder
  simp only [Complex.norm_real, Real.norm_eq_abs, ← hW] at hcoef
  have hb : 1 ≤ 1 + q * W := le_add_of_nonneg_right (mul_nonneg hq hW0)
  have hexp : ∀ z : ℂ, ‖Complex.exp (((g * V : ℝ) : ℂ) * z)‖ = Real.exp (g * V * z.re) := by
    intro z
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
  have hdisk' : ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖Complex.exp (((g * V : ℝ) : ℂ) * z) * p.eval z‖ ≤ Real.exp (M₀ + g * V) := by
    intro z hz
    have e : Real.exp (g * V * z.re) =
        Real.exp (g * V) * Real.exp (-(g * ((1 - z).re * V))) := by
      rw [← Real.exp_add, Complex.sub_re, Complex.one_re]
      exact congrArg Real.exp (by ring)
    rw [norm_mul, hexp, hp, e, mul_assoc, add_comm M₀, Real.exp_add (g * V)]
    exact mul_le_mul_of_nonneg_left (hdisk z hz) (Real.exp_pos _).le
  have ha' : 2 * Real.exp (M₀ + g * V) * (2 : ℝ)⁻¹ ^ N ≤ Real.exp (g * V) * a₀ := by
    have e : 2 * Real.exp (M₀ + g * V) * (2 : ℝ)⁻¹ ^ N =
        Real.exp (g * V) * (2 * Real.exp M₀ * (2 : ℝ)⁻¹ ^ N) := by
      rw [Real.exp_add]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le
  have h1' : Real.exp (g * V) * a₀ ≤ ‖Complex.exp ((g * V : ℝ) : ℂ) * p.eval 1‖ := by
    have e0 : ((1 : ℂ) - 1) • (fun i => (v i : ℂ)) = 0 := by rw [sub_self, zero_smul]
    have e1 := hexp 1
    rw [mul_one, Complex.one_re, mul_one] at e1
    rw [norm_mul, e1, hp, e0]
    exact mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
  have key := entire_extrapolation p ((g * V : ℝ) : ℂ) (M₀ + g * V) (Real.exp (g * V) * a₀)
    (F * τ) (1 + q * W) N hb hK hdisk' ha' h1' (fun l => (hcoef l).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hq hW0)
        (le_add_of_nonneg_left zero_le_one) l) hK))
  have hc : ‖((g * V : ℝ) : ℂ)‖ ≤ |g| * W := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg g)
  have hpow : (1 + q * W + ‖((g * V : ℝ) : ℂ)‖) ^ N ≤ (1 + q * W + |g| * W) ^ N :=
    pow_le_pow_left₀ (add_nonneg (zero_le_one.trans hb) (norm_nonneg _))
      (by linarith) N
  have hfin : Real.exp (g * V) * a₀ ≤ 2 * (F * τ) * (N + 1) * (1 + q * W + |g| * W) ^ N :=
    key.trans (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (mul_nonneg zero_le_two hK) (by positivity)))
  have e : a₀ = Real.exp (-(g * V)) * (Real.exp (g * V) * a₀) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  calc a₀ = Real.exp (-(g * V)) * (Real.exp (g * V) * a₀) := e
    _ ≤ Real.exp (-(g * V)) * (2 * (F * τ) * (N + 1) * (1 + q * W + |g| * W) ^ N) :=
        mul_le_mul_of_nonneg_left hfin (Real.exp_pos _).le
    _ = _ := by ring

end AndersonEdge.Lower
