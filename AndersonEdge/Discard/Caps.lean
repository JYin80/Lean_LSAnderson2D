module

public import AndersonEdge.Discard.Objects
public import AndersonEdge.Sources.Stop

/-!
# Caps of the tested sums

The derivative caps of the tested variables of §§37.2 and 37.3 at a capped point, by powers of the
volume that depend on the power of `∑_i‖x_i‖₁²` and not on the number of columns, and their
measurability.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe Anderson2D.Resp

noncomputable section

namespace AndersonEdge

/-! ### Jets through order three on an open set -/

section Jets

open Anderson2D.Return

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {K : ℝ}
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

private theorem dcaps_up {g : X → F} {K' : ℝ} {m n : ℕ} (h : derivCaps_bnd U K g m) (h0 : 0 ≤ K)
    (hK : K ≤ K') (h1 : 1 ≤ K') (hmn : m ≤ n) : derivCaps_bnd U K' g n :=
  ⟨h.1, fun p hp i hi => (h.2 p hp i hi).trans
    ((pow_le_pow_left₀ h0 hK m).trans (pow_le_pow_right₀ h1 hmn))⟩

private theorem dcaps_const (c : F) {m : ℕ} (hc : ‖c‖ ≤ K ^ m) (hK : 0 ≤ K) :
    derivCaps_bnd U K (fun _ : X => c) m := by
  refine ⟨contDiffOn_const, fun p _ i _ => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDerivWithin_zero]
    exact hc
  · rw [iteratedFDerivWithin_const_of_ne hi.ne' c U]
    simpa using pow_nonneg hK m

private theorem dcaps_congr {f g : X → F} {m : ℕ} (h : derivCaps_bnd U K f m)
    (he : Set.EqOn g f U) : derivCaps_bnd U K g m := by
  refine ⟨h.1.congr he, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_congr he hp]
  exact h.2 p hp i hi

private theorem dcaps_clm (hU : IsOpen U) (L : F →L[ℝ] G) {a : X → F} {m n : ℕ}
    (hL : ‖L‖ ≤ K ^ n) (ha : derivCaps_bnd U K a m) :
    derivCaps_bnd U K (fun p => L (a p)) (n + m) := by
  refine ⟨L.contDiff.comp_contDiffOn ha.1, fun p hp i hi => ?_⟩
  have h := L.norm_iteratedFDerivWithin_comp_left (ha.1 p hp) hU.uniqueDiffOn hp (n := i)
    (by exact_mod_cast hi)
  refine h.trans ?_
  rw [pow_add]
  exact mul_le_mul hL (ha.2 p hp i hi) (norm_nonneg _) ((norm_nonneg _).trans hL)

/-- Sums of linear images, with the bound of the total norm and no count of the terms. -/
private theorem dcaps_lsum (hU : IsOpen U) {ι : Type*} (t : Finset ι) (L : ι → F →L[ℝ] G)
    {f : ι → X → F} {k m : ℕ} (hL : ∑ i ∈ t, ‖L i‖ ≤ K ^ k) (hK : 0 ≤ K)
    (h : ∀ i ∈ t, derivCaps_bnd U K (f i) m) :
    derivCaps_bnd U K (fun p => ∑ i ∈ t, L i (f i p)) (k + m) := by
  have h1 : ∀ i ∈ t, ContDiffOn ℝ 3 (fun p => L i (f i p)) U := fun i hi =>
    (L i).contDiff.comp_contDiffOn (h i hi).1
  refine ⟨ContDiffOn.sum h1, fun p hp j hj => ?_⟩
  have e : (fun p => ∑ i ∈ t, L i (f i p)) = ∑ i ∈ t, fun p => L i (f i p) := by
    funext x
    rw [Finset.sum_apply]
  rw [e, iteratedFDerivWithin_sum_apply hU.uniqueDiffOn hp fun i hi =>
    ((h1 i hi) p hp).of_le (by exact_mod_cast hj)]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ i ∈ t,
      ‖iteratedFDerivWithin ℝ j (fun p => L i (f i p)) U p‖ ≤ ‖L i‖ * K ^ m := by
    intro i hi
    have h3 := (L i).norm_iteratedFDerivWithin_comp_left ((h i hi).1 p hp) hU.uniqueDiffOn hp
      (n := j) (by exact_mod_cast hj)
    exact h3.trans (mul_le_mul_of_nonneg_left ((h i hi).2 p hp j hj) (norm_nonneg _))
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul, pow_add]
  exact mul_le_mul_of_nonneg_right hL (pow_nonneg hK m)

/-- Sums with nonnegative real weights of total size at most `K`. -/
private theorem dcaps_wsum (hU : IsOpen U) {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hK : 0 ≤ K) (hwK : ∑ i, w i ≤ K) {f : ι → X → ℝ} {m : ℕ}
    (h : ∀ i, derivCaps_bnd U K (f i) m) :
    derivCaps_bnd U K (fun p => ∑ i, w i * f i p) (1 + m) := by
  have hL : ∑ i, ‖w i • ContinuousLinearMap.id ℝ ℝ‖ ≤ K ^ 1 := by
    rw [pow_one]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hwK
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (hw i)]
    exact mul_le_of_le_one_right (hw i) ContinuousLinearMap.norm_id_le
  exact dcaps_lsum hU Finset.univ (fun i => w i • ContinuousLinearMap.id ℝ ℝ) hL hK
    fun i _ => h i

private theorem dcaps_add (hU : IsOpen U) (hK : 2 ≤ K) {a b : X → F} {m : ℕ}
    (ha : derivCaps_bnd U K a m) (hb : derivCaps_bnd U K b m) :
    derivCaps_bnd U K (fun p => a p + b p) (m + 1) := by
  refine ⟨ha.1.add hb.1, fun p hp i hi => ?_⟩
  have e : (fun p => a p + b p) = a + b := rfl
  rw [e, iteratedFDerivWithin_add_apply ((ha.1 p hp).of_le (by exact_mod_cast hi))
    ((hb.1 p hp).of_le (by exact_mod_cast hi)) hU.uniqueDiffOn hp]
  refine (norm_add_le _ _).trans ((add_le_add (ha.2 p hp i hi) (hb.2 p hp i hi)).trans ?_)
  rw [pow_succ, ← two_mul, mul_comm (K ^ m)]
  exact mul_le_mul_of_nonneg_right hK (pow_nonneg (by linarith) m)

private theorem dcaps_mul (hU : IsOpen U) (hK : 8 ≤ K) {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {a b : X → A} {m n : ℕ} (ha : derivCaps_bnd U K a m)
    (hb : derivCaps_bnd U K b n) : derivCaps_bnd U K (fun p => a p * b p) (m + n + 1) := by
  refine ⟨ha.1.mul hb.1, fun p hp i hi => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := 3) (n := i) ha.1 hb.1
    hU.uniqueDiffOn hp (by exact_mod_cast hi)
  refine h.trans ?_
  have hterm : ∀ k ∈ Finset.range (i + 1), (i.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k a U p‖ * ‖iteratedFDerivWithin ℝ (i - k) b U p‖ ≤
        (i.choose k : ℝ) * (K ^ m * K ^ n) := by
    intro k hk
    have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha.2 p hp k (hki.trans hi))
      (hb.2 p hp (i - k) ((Nat.sub_le i k).trans hi)) (norm_nonneg _) (pow_nonneg hK0 m))
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  have h2 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) = 2 ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  rw [← Finset.sum_mul, h2, pow_succ, pow_add, mul_comm (K ^ m * K ^ n)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hK0 m) (pow_nonneg hK0 n))
  calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
    _ = 8 := by norm_num
    _ ≤ K := hK

/-! ### Composition with a scalar function and the norm of a vector -/

private theorem dcaps_subc {h : X → ℝ} {x : X} (hh : ContDiffAt ℝ 3 h x) (c : ℝ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ 3) :
    iteratedFDeriv ℝ i (fun y => h y - c) x = iteratedFDeriv ℝ i h x := by
  have h1 : ContDiffAt ℝ i h x := hh.of_le (by exact_mod_cast hi)
  have e : (fun y => h y - c) = h - fun _ => c := rfl
  rw [e, iteratedFDeriv_sub_apply h1 contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : i ≠ 0) c, Pi.zero_apply, sub_zero]

/-- Composition at one point; only the derivatives of orders `1` to `3` enter. -/
private theorem dcaps_comp (hU : IsOpen U) {f : X → ℝ} {g : ℝ → ℝ} {t : Set ℝ} (ht : IsOpen t)
    (hg : ContDiffOn ℝ 3 g t) (hf : ContDiffOn ℝ 3 f U) (hmaps : Set.MapsTo f U t) {p : X}
    (hp : p ∈ U) {C D : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i g (f p)‖ ≤ C) (hD : 1 ≤ D)
    (hfD : ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDerivWithin ℝ i f U p‖ ≤ D ^ i) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ 3) :
    ‖iteratedFDerivWithin ℝ n (fun x => g (f x)) U p‖ ≤ 6 * C * D ^ 3 := by
  have hg' : ContDiffOn ℝ 3 (fun y => g y - g (f p)) t := hg.sub contDiffOn_const
  have hC' : ∀ i, i ≤ n →
      ‖iteratedFDerivWithin ℝ i (fun y => g y - g (f p)) t (f p)‖ ≤ C := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDerivWithin_zero, sub_self, norm_zero]
      exact hC0
    · rw [iteratedFDerivWithin_of_isOpen i ht (hmaps hp),
        dcaps_subc (hg.contDiffAt (ht.mem_nhds (hmaps hp))) _ hi0 (hi.trans hn)]
      exact hC i hi0 (hi.trans hn)
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := 3) (n := n) (s := U) (t := t)
    (g := fun y => g y - g (f p)) (f := f) (x := p) hg' hf (by exact_mod_cast hn)
    ht.uniqueDiffOn hU.uniqueDiffOn hmaps hp (C := C) (D := D) hC'
    (fun i hi1 hi => hfD i hi1 (hi.trans hn))
  have hgf : ContDiffAt ℝ 3 (fun x => g (f x)) p :=
    (hg.contDiffAt (ht.mem_nhds (hmaps hp))).comp p (hf.contDiffAt (hU.mem_nhds hp))
  have e : ((fun y => g y - g (f p)) ∘ f) = fun x => g (f x) - g (f p) := rfl
  rw [e, iteratedFDerivWithin_of_isOpen n hU hp, dcaps_subc hgf _ hn1 hn] at h
  rw [iteratedFDerivWithin_of_isOpen n hU hp]
  refine h.trans ?_
  have h1 : (n.factorial : ℝ) ≤ 6 := by exact_mod_cast Nat.factorial_le hn
  have h2 : D ^ n ≤ D ^ 3 := pow_le_pow_right₀ hD hn
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hC0) h2 (pow_nonneg (zero_le_one.trans hD) _)
    (mul_nonneg (by norm_num) hC0)

/-- Composition with a scalar function, with the values. -/
private theorem dcaps_compB (hU : IsOpen U) (hK : 1 ≤ K) {f : X → ℝ} {n N : ℕ}
    (hf : derivCaps_bnd U K f n) {g : ℝ → ℝ} {t : Set ℝ} (ht : IsOpen t) (hg : ContDiffOn ℝ 3 g t)
    (hmaps : Set.MapsTo f U t) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i g (f p)‖ ≤ C)
    (hv : ∀ p ∈ U, ‖g (f p)‖ ≤ K ^ N) (hN : 6 * C * (K ^ n) ^ 3 ≤ K ^ N) :
    derivCaps_bnd U K (fun p => g (f p)) N := by
  refine ⟨hg.comp hf.1 hmaps, fun p hp i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [norm_iteratedFDerivWithin_zero]
    exact hv p hp
  · have h1 : (1 : ℝ) ≤ K ^ n := one_le_pow₀ hK
    exact (dcaps_comp hU ht hg hf.1 hmaps hp hC0 (hC p hp) h1
      (fun j hj1 hj => (hf.2 p hp j hj).trans (le_self_pow₀ h1 (by omega))) hi0 hi).trans hN

private theorem dcaps_zpow {t μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ht : μ ≤ t) {k : ℕ} (hk : k ≤ 5) :
    (t ^ k)⁻¹ ≤ (μ ^ 5)⁻¹ :=
  inv_anti₀ (pow_pos hμ 5)
    ((pow_le_pow_of_le_one hμ.le hμ1 hk).trans (pow_le_pow_left₀ hμ.le ht k))

private theorem dcaps_dinv {t μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ht : μ ≤ t) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) t‖ ≤ 6 / μ ^ 5 := by
  have ht0 : 0 < t := hμ.trans_le ht
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  have e : t ^ (-1 - (i : ℤ)) = (t ^ (i + 1))⁻¹ := by
    rw [show -1 - (i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
      zpow_natCast]
  rw [e, abs_of_pos (inv_pos.2 (pow_pos ht0 _)), div_eq_mul_inv]
  refine mul_le_mul ?_ (dcaps_zpow hμ hμ1 ht (by omega)) (inv_nonneg.2 (pow_nonneg ht0.le _))
    (by norm_num)
  exact_mod_cast Nat.factorial_le hi

private theorem dcaps_dlog {t μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ht : μ ≤ t) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i Real.log t‖ ≤ 6 / μ ^ 5 := by
  have ht0 : 0 < t := hμ.trans_le ht
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Function.iterate_succ_apply, Real.deriv_log', iter_deriv_inv, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  have e : t ^ (-1 - (k : ℤ)) = (t ^ (k + 1))⁻¹ := by
    rw [show -1 - (k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
      zpow_natCast]
  rw [e, abs_of_pos (inv_pos.2 (pow_pos ht0 _)), div_eq_mul_inv]
  refine mul_le_mul ?_ (dcaps_zpow hμ hμ1 ht (by omega)) (inv_nonneg.2 (pow_nonneg ht0.le _))
    (by norm_num)
  have h1 : k.factorial ≤ Nat.factorial 3 := Nat.factorial_le (by omega)
  exact_mod_cast h1

private theorem dcaps_dsqrt {t μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ht : μ ≤ t) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i Real.sqrt t‖ ≤ 6 / μ ^ 5 := by
  have ht0 : 0 < t := hμ.trans_le ht
  have e : Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext fun x => Real.sqrt_eq_rpow x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, e,
    Real.iter_deriv_rpow_const, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have h1 : |(descPochhammer ℝ i).eval (1 / 2 : ℝ)| ≤ 1 := by
    interval_cases i <;>
      norm_num [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, abs_le]
  have hi1' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  have h2 : t ^ ((1 / 2 : ℝ) - i) ≤ (μ ^ 5)⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos hμ ht (by linarith)).trans ?_
    have h3 : μ ^ ((1 / 2 : ℝ) - i) ≤ μ ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hμ hμ1 (by linarith)
    refine h3.trans_eq ?_
    rw [Real.rpow_neg hμ.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |(descPochhammer ℝ i).eval (1 / 2 : ℝ)| * t ^ ((1 / 2 : ℝ) - i)
      ≤ 1 * (μ ^ 5)⁻¹ :=
        mul_le_mul h1 h2 (Real.rpow_nonneg ht0.le _) zero_le_one
    _ ≤ 6 / μ ^ 5 := by
        rw [one_mul, div_eq_mul_inv]
        exact le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg hμ.le 5)) (by norm_num)

/-- The derivatives of `‖v‖` when the derivatives of `v` are bounded and `‖v‖` is bounded below;
the size of `v` itself does not enter. -/
private theorem dcaps_norm (hU : IsOpen U) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : X → E} (hv : ContDiffOn ℝ 3 v U) {D μ : ℝ} (hD : 1 ≤ D)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hlow : ∀ x ∈ U, μ ≤ ‖v x‖)
    (hder : ∀ x ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDerivWithin ℝ i v U x‖ ≤ D) :
    ContDiffOn ℝ 3 (fun x => ‖v x‖) U ∧ ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDerivWithin ℝ i (fun x => ‖v x‖) U p‖ ≤ 12288 * D ^ 6 / μ ^ 5 := by
  have hne : ∀ x ∈ U, v x ≠ 0 := fun x hx => norm_pos_iff.1 (hμ.trans_le (hlow x hx))
  refine ⟨hv.norm ℝ hne, fun p hp i hi1 hi => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖v p‖ := ⟨_, rfl⟩
  have hrμ : μ ≤ r := hr ▸ hlow p hp
  have hr0 : 0 < r := hμ.trans_le hrμ
  obtain ⟨q, hq⟩ : ∃ q : X → ℝ, q = fun x => ‖v x‖ ^ 2 := ⟨_, rfl⟩
  have hqB : q = fun x => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (v x) (v x) := by
    funext x
    rw [hq]
    exact (real_inner_self_eq_norm_sq (v x)).symm
  have hqcd : ContDiffOn ℝ 3 q U := by
    rw [hq]
    exact hv.norm_sq ℝ
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hqd : ∀ j, 1 ≤ j → j ≤ 3 →
      ‖iteratedFDerivWithin ℝ j q U p‖ ≤ 2 * r * D + 6 * D ^ 2 := by
    intro j hj1 hj
    have hB : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
    have h := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hv hv hU.uniqueDiffOn hp (n := j) (by exact_mod_cast hj) hB
    rw [← hqB] at h
    refine h.trans ?_
    have h0 : ‖iteratedFDerivWithin ℝ 0 v U p‖ = r := by
      rw [norm_iteratedFDerivWithin_zero, hr]
    have hd : ∀ k, 1 ≤ k → k ≤ 3 → ‖iteratedFDerivWithin ℝ k v U p‖ ≤ D :=
      fun k hk1 hk => hder p hp k hk1 hk
    have h1 := hd 1 le_rfl (by norm_num)
    have h2 := hd 2 (by norm_num) (by norm_num)
    have h3 := hd 3 (by norm_num) le_rfl
    have n1 := norm_nonneg (iteratedFDerivWithin ℝ 1 v U p)
    have n2 := norm_nonneg (iteratedFDerivWithin ℝ 2 v U p)
    have n3 := norm_nonneg (iteratedFDerivWithin ℝ 3 v U p)
    interval_cases j
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.sub_zero, h0]
      nlinarith [mul_le_mul_of_nonneg_left h1 hr0.le]
    · have c1 : Nat.choose 2 1 = 2 := rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.sub_zero, h0, c1, Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left h2 hr0.le, mul_le_mul h1 h1 n1 hD0]
    · have c1 : Nat.choose 3 1 = 3 := rfl
      have c2 : Nat.choose 3 2 = 3 := rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.sub_zero, h0, c1, c2,
        Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left h3 hr0.le, mul_le_mul h1 h2 n2 hD0,
        mul_le_mul h2 h1 n1 hD0]
  -- the rescaled square
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 8 * D ^ 2 / μ := ⟨_, rfl⟩
  have hΓ8 : 8 ≤ Γ := by
    rw [hΓ, le_div_iff₀ hμ]
    nlinarith [one_le_pow₀ hD (n := 2)]
  have hΓ0 : 0 < Γ := by linarith
  obtain ⟨lm, hlm⟩ : ∃ lm, lm = r / Γ := ⟨_, rfl⟩
  have hlm0 : 0 < lm := hlm ▸ div_pos hr0 hΓ0
  obtain ⟨g, hg⟩ : ∃ g : X → ℝ, g = (lm / r ^ 2) • q := ⟨_, rfl⟩
  have hgcd : ContDiffOn ℝ 3 g U := by
    rw [hg]
    exact hqcd.const_smul (lm / r ^ 2)
  have hgx : ∀ x, g x = lm / r ^ 2 * ‖v x‖ ^ 2 := fun x => by
    rw [hg, hq]
    rfl
  have hgp : g p = lm := by
    rw [hgx p, ← hr]
    field_simp
  have hgd : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDerivWithin ℝ j g U p‖ ≤ 1 ^ j := by
    intro j hj1 hj
    rw [hg, iteratedFDerivWithin_const_smul_apply
      ((hqcd p hp).of_le (by exact_mod_cast hj)) hU.uniqueDiffOn hp, norm_smul,
      Real.norm_of_nonneg (div_nonneg hlm0.le (sq_nonneg r)), one_pow]
    refine (mul_le_mul_of_nonneg_left (hqd j hj1 hj) (div_nonneg hlm0.le (sq_nonneg r))).trans ?_
    have h1 : 6 * D ^ 2 / r ≤ 6 * D ^ 2 / μ :=
      div_le_div_of_nonneg_left (by positivity) hμ hrμ
    have h2 : 2 * D ≤ 2 * D ^ 2 / μ := by
      rw [le_div_iff₀ hμ]
      nlinarith [mul_le_mul_of_nonneg_left hμ1 (by positivity : (0 : ℝ) ≤ 2 * D),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * D)]
    have h3 : 2 * D + 6 * D ^ 2 / r ≤ Γ := by
      have e : Γ = 2 * D ^ 2 / μ + 6 * D ^ 2 / μ := by
        rw [hΓ]
        ring
      rw [e]
      exact add_le_add h2 h1
    have e : lm / r ^ 2 * (2 * r * D + 6 * D ^ 2) = (2 * D + 6 * D ^ 2 / r) / Γ := by
      rw [hlm]
      field_simp
    rw [e, div_le_one hΓ0]
    exact h3
  have hpos : Set.MapsTo g U (Set.Ioi 0) := by
    intro x hx
    change 0 < g x
    rw [hgx x]
    exact mul_pos (div_pos hlm0 (pow_pos hr0 2)) (pow_pos (hμ.trans_le (hlow x hx)) 2)
  have hsq : ContDiffOn ℝ 3 Real.sqrt (Set.Ioi 0) :=
    contDiffOn_id.sqrt fun x (hx : (0 : ℝ) < x) => hx.ne'
  have hC : ∀ j, 1 ≤ j → j ≤ 3 →
      ‖iteratedFDeriv ℝ j Real.sqrt (g p)‖ ≤ Real.sqrt lm * (lm⁻¹ * (1 + lm⁻¹) ^ 2) := by
    intro j hj1 hj
    have e : Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext fun x => Real.sqrt_eq_rpow x
    rw [hgp, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
    conv_lhs => rw [e]
    rw [Real.iter_deriv_rpow_const, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hlm0 _), Real.rpow_sub hlm0, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv (Real.sqrt lm), ← inv_pow]
    have h1 : |(descPochhammer ℝ j).eval (1 / 2 : ℝ)| ≤ 1 := by
      interval_cases j <;>
        norm_num [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, abs_le]
    have hy : 0 ≤ lm⁻¹ := (inv_pos.2 hlm0).le
    have h2 : lm⁻¹ ^ j ≤ lm⁻¹ * (1 + lm⁻¹) ^ 2 := by
      have hy2 := pow_nonneg hy 2
      have hy3 := pow_nonneg hy 3
      interval_cases j <;> nlinarith
    refine (mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hy _)) h1).trans ?_
    exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have hC0 : 0 ≤ Real.sqrt lm * (lm⁻¹ * (1 + lm⁻¹) ^ 2) := by
    have hy : 0 ≤ lm⁻¹ := (inv_pos.2 hlm0).le
    positivity
  have h := dcaps_comp hU isOpen_Ioi hsq hgcd hpos hp hC0 hC le_rfl hgd hi1 hi
  have hsl : 0 < Real.sqrt lm := Real.sqrt_pos.2 hlm0
  have hev : (fun x => ‖v x‖) = (r / Real.sqrt lm) • fun x => Real.sqrt (g x) := by
    funext x
    change ‖v x‖ = r / Real.sqrt lm * Real.sqrt (g x)
    rw [hgx x, Real.sqrt_mul (div_nonneg hlm0.le (sq_nonneg r)), Real.sqrt_div hlm0.le,
      Real.sqrt_sq hr0.le, Real.sqrt_sq (norm_nonneg _)]
    field_simp
  have hsg : ContDiffOn ℝ 3 (fun x => Real.sqrt (g x)) U := hsq.comp hgcd hpos
  rw [hev, iteratedFDerivWithin_const_smul_apply ((hsg p hp).of_le (by exact_mod_cast hi))
    hU.uniqueDiffOn hp, norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hsl.le)]
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hr0.le hsl.le)).trans ?_
  have e1 : r / Real.sqrt lm * (6 * (Real.sqrt lm * (lm⁻¹ * (1 + lm⁻¹) ^ 2)) * 1 ^ 3) =
      6 * (r * lm⁻¹) * (1 + lm⁻¹) ^ 2 := by
    field_simp
  have e2 : r * lm⁻¹ = Γ := by
    rw [hlm]
    field_simp
  have e3 : lm⁻¹ = Γ / r := by
    rw [hlm, inv_div]
  rw [e1, e2, e3]
  have h4 : 1 + Γ / r ≤ 2 * Γ / μ := by
    have h5 : Γ / r ≤ Γ / μ := div_le_div_of_nonneg_left hΓ0.le hμ hrμ
    have h6 : 1 ≤ Γ / μ := by
      rw [le_div_iff₀ hμ]
      linarith
    have e : 2 * Γ / μ = Γ / μ + Γ / μ := by ring
    rw [e]
    exact add_le_add h6 h5
  have h7 : (1 + Γ / r) ^ 2 ≤ (2 * Γ / μ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
  rw [hΓ]
  field_simp
  ring

/-- A vector with components indexed by a finite type: the derivative is bounded by the `ℓ²` sum of
the bounds of the components. -/
private theorem dcaps_vec (hU : IsOpen U) {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → X → E} (hf : ∀ c, ContDiffOn ℝ 3 (f c) U)
    {p : X} (hp : p ∈ U) {n : ℕ} (hn : n ≤ 3) {M : ι → ℝ}
    (h : ∀ c, ‖iteratedFDerivWithin ℝ n (f c) U p‖ ≤ M c) :
    ContDiffOn ℝ 3 (fun x => WithLp.toLp 2 fun c => f c x) U ∧
      ‖iteratedFDerivWithin ℝ n (fun x => WithLp.toLp 2 fun c => f c x) U p‖ ≤
        Real.sqrt (∑ c, M c ^ 2) := by
  obtain ⟨v, hv⟩ : ∃ v : X → PiLp 2 (fun _ : ι => E), v = fun x => WithLp.toLp 2 fun c => f c x :=
    ⟨_, rfl⟩
  have hvc : ContDiffOn ℝ 3 v U := by
    have e : v = (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => E).symm ∘ fun x c => f c x := by
      rw [hv]
      rfl
    rw [e]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => E).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 hf)
  rw [← hv]
  refine ⟨hvc, ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun m => ?_
  have hc : ∀ c, (iteratedFDerivWithin ℝ n v U p m) c =
      iteratedFDerivWithin ℝ n (f c) U p m := by
    intro c
    have h1 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => E) c).iteratedFDerivWithin_comp_left (hvc p hp)
      hU.uniqueDiffOn hp (i := n) (by exact_mod_cast hn)
    have e : (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => E) c) ∘ v = f c := by
      funext x
      rw [hv]
      rfl
    rw [e] at h1
    rw [h1]
    rfl
  have hM : ∀ c, 0 ≤ M c := fun c => (norm_nonneg _).trans (h c)
  have hP : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq hP, ← Real.sqrt_mul (Finset.sum_nonneg fun c _ =>
    sq_nonneg _), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => ?_)
  rw [hc c, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((iteratedFDerivWithin ℝ n (f c) U p).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (h c) hP)

/-- A finite sum, with a bound for each term. -/
private theorem dcaps_sumD (hU : IsOpen U) {ι : Type*} [Fintype ι] {t : ι → X → ℝ} {B : ι → ℝ}
    (h1 : ∀ i, ContDiffOn ℝ 3 (t i) U) {n : ℕ} (hn : n ≤ 3) {p : X} (hp : p ∈ U)
    (h : ∀ i, ‖iteratedFDerivWithin ℝ n (t i) U p‖ ≤ B i) :
    ‖iteratedFDerivWithin ℝ n (fun x => ∑ i, t i x) U p‖ ≤ ∑ i, B i := by
  have e : (fun x => ∑ i, t i x) = ∑ i, t i := by
    funext x
    rw [Finset.sum_apply]
  rw [e, iteratedFDerivWithin_sum_apply hU.uniqueDiffOn hp fun i _ =>
    ((h1 i) p hp).of_le (by exact_mod_cast hn)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)

end Jets

/-! ### Caps over balls of states -/

section Balls

variable {l : ℕ} [NeZero l]

/-- Derivative caps on an open ball give a joint cap on a smaller closed ball. -/
private theorem dcaps_joint {Z : Site l → ℝ} {s r ρ M M' : ℝ} {F : (Site l → ℝ) × ℝ → ℝ}
    (h : ContDiffOn ℝ 3 F (Metric.ball (Z, s) ρ))
    (hd : ∀ p ∈ Metric.ball (Z, s) ρ, ∀ i, 1 ≤ i → i ≤ 3 →
      ‖iteratedFDerivWithin ℝ i F (Metric.ball (Z, s) ρ) p‖ ≤ M)
    (hr : r < ρ) (hM : M ≤ M') : JointCap F Z s r M' := by
  intro Z' s' hZ hs
  have hp : (Z', s') ∈ Metric.ball (Z, s) ρ := by
    rw [mem_ball_iff_norm, Prod.norm_def]
    refine lt_of_le_of_lt (max_le hZ ?_) hr
    rw [Real.norm_eq_abs]
    exact hs
  refine ⟨h.contDiffAt (Metric.isOpen_ball.mem_nhds hp), fun i hi => ?_⟩
  have hi' := Finset.mem_Icc.1 hi
  have h1 := hd _ hp i hi'.1 hi'.2
  rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hp] at h1
  exact h1.trans hM

/-- A bound of values and derivatives gives a joint cap on a smaller closed ball. -/
private theorem dcaps_jointB {Z : Site l → ℝ} {s r ρ K M' : ℝ} {F : (Site l → ℝ) × ℝ → ℝ} {m : ℕ}
    (h : derivCaps_bnd (Metric.ball (Z, s) ρ) K F m) (hr : r < ρ) (hM : K ^ m ≤ M') :
    JointCap F Z s r M' :=
  dcaps_joint h.1 (fun p hp i _ hi => h.2 p hp i hi) hr hM

/-- A joint cap, on the open ball of the same radius: smoothness, derivatives, and the variation. -/
private theorem dcaps_ball {F : (Site l → ℝ) × ℝ → ℝ} {Z : Site l → ℝ} {s R K ρ : ℝ}
    (h : JointCap F Z s R K) (hρ : ρ ≤ R) (hρ0 : 0 < ρ) (hK : 0 ≤ K) {p : (Site l → ℝ) × ℝ}
    (hp : p ∈ Metric.ball (Z, s) ρ) :
    ContDiffAt ℝ 3 F p ∧ (∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i F p‖ ≤ K) ∧
      |F p - F (Z, s)| ≤ K * ρ := by
  have hb : ∀ x ∈ Metric.ball (Z, s) ρ, ContDiffAt ℝ 3 F x ∧
      ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i F x‖ ≤ K := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have h1 : ‖x.1 - Z‖ ≤ R := ((norm_fst_le (x - (Z, s))).trans hx.le).trans hρ
    have h2 : |x.2 - s| ≤ R := ((norm_snd_le (x - (Z, s))).trans hx.le).trans hρ
    have h3 := h x.1 x.2 h1 h2
    exact ⟨h3.1, fun i hi1 hi => h3.2 i (Finset.mem_Icc.2 ⟨hi1, hi⟩)⟩
  refine ⟨(hb p hp).1, (hb p hp).2, ?_⟩
  have h2 := (convex_ball (Z, s) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F)
    (C := K) (fun x hx => (hb x hx).1.differentiableAt (by norm_num))
    (fun x hx => by
      rw [← norm_iteratedFDeriv_one]
      exact (hb x hx).2 1 le_rfl (by norm_num))
    (Metric.mem_ball_self hρ0) hp
  rw [Real.norm_eq_abs] at h2
  rw [mem_ball_iff_norm] at hp
  exact h2.trans (mul_le_mul_of_nonneg_left hp.le hK)

/-- The derivatives of the exponential of the time coordinate. -/
private theorem dcaps_expD (c : ℝ) (p : (Site l → ℝ) × ℝ) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun p : (Site l → ℝ) × ℝ => Real.exp (c * p.2)) p‖ ≤
      |c| ^ i * Real.exp (c * p.2) := by
  have hg : ContDiff ℝ 3 fun t : ℝ => Real.exp (c * t) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have e : (fun p : (Site l → ℝ) × ℝ => Real.exp (c * p.2)) =
      (fun t : ℝ => Real.exp (c * t)) ∘ (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ) := by
    funext x
    simp
  rw [e, (ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ).iteratedFDeriv_comp_right hg p
    (by exact_mod_cast hi)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ∏ _j : Fin i, ‖ContinuousLinearMap.snd ℝ (Site l → ℝ) ℝ‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_snd_le _ _ _
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_
  rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
  simp only [ContinuousLinearMap.coe_snd', Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp,
    le_refl]

/-- The exponential of the time coordinate on a set of times at least `−1`. -/
private theorem dcaps_exp {U : Set ((Site l → ℝ) × ℝ)} (hU : IsOpen U) {K c M : ℝ} (hc : c ≤ 0)
    (hcM : -c ≤ M) (hK : (M + 1) ^ 3 * Real.exp M ≤ K) (h2 : ∀ p ∈ U, -1 ≤ p.2) :
    derivCaps_bnd U K (fun p => Real.exp (c * p.2)) 1 := by
  have hcd : ContDiff ℝ 3 fun p : (Site l → ℝ) × ℝ => Real.exp (c * p.2) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  refine ⟨hcd.contDiffOn, fun p hp i hi => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen i hU hp, pow_one]
  refine (dcaps_expD c p hi).trans ?_
  have hM : 0 ≤ M := le_trans (by linarith) hcM
  have h3 : |c| ^ i ≤ (M + 1) ^ 3 := by
    have h4 : |c| ≤ M + 1 := by
      rw [abs_of_nonpos hc]
      linarith
    exact (pow_le_pow_left₀ (abs_nonneg _) h4 i).trans (pow_le_pow_right₀ (by linarith) hi)
  have h5 : Real.exp (c * p.2) ≤ Real.exp M := by
    refine Real.exp_le_exp.2 (le_trans ?_ hcM)
    have := mul_le_mul_of_nonpos_left (h2 p hp) hc
    linarith
  exact (mul_le_mul h3 h5 (Real.exp_pos _).le (by positivity)).trans hK

end Balls

/-! ### The data of the states -/

section States

variable {l : ℕ} [NeZero l]

/-- Dissipation: the resolvent of a positive root has entries at most `V/β`. -/
private theorem dcaps_dissip {H : Matrix (Site l) (Site l) ℂ} (hH : H.IsHermitian) {E β V : ℝ}
    {ν : Site l → ℂ} (hβ : 0 < β) (hV : 0 < V) (hr : IsPositiveRoot H E β ν)
    (hy : ∀ x, 1 / V ≤ (ν x).im) (a b : Site l) :
    ‖(fieldPencil H E β ν)⁻¹ a b‖ ≤ V / β := by
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil H E β ν := ⟨_, rfl⟩
  have hdet : IsUnit P.det := hP ▸ hr.1
  rw [← hP]
  obtain ⟨v, hv⟩ : ∃ v : Site l → ℂ, v = fun x => P⁻¹ x b := ⟨_, rfl⟩
  have hPv : P *ᵥ v = Pi.single b 1 := by
    funext x
    have h1 := congrFun (congrFun (mul_nonsing_inv P hdet) x) b
    rw [Matrix.mul_apply] at h1
    rw [hv]
    simp only [mulVec, dotProduct]
    rw [h1, Matrix.one_apply, Pi.single_apply]
  have hE : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : (star v ⬝ᵥ (P *ᵥ v)).im = -(β * ∑ x, (ν x).im * ‖v x‖ ^ 2) := by
    have e : P *ᵥ v = (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ v -
        (β : ℂ) • (diagonal ν *ᵥ v) := by
      rw [hP]
      unfold fieldPencil
      rw [sub_mulVec, smul_mulVec]
    have e2 : (star v ⬝ᵥ (diagonal ν *ᵥ v)).im = ∑ x, (ν x).im * ‖v x‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e3 : star (v x) * (ν x * v x) = ν x * ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
        ring
      rw [e3, Complex.im_mul_ofReal]
    have e1 : (star v ⬝ᵥ ((H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ v)).im = 0 :=
      hE.im_star_dotProduct_mulVec_self v
    rw [e, dotProduct_sub, dotProduct_smul, Complex.sub_im, e1, smul_eq_mul,
      Complex.im_ofReal_mul, e2, zero_sub]
  have h3 : star v ⬝ᵥ (P *ᵥ v) = star (v b) := by
    rw [hPv, dotProduct_single, mul_one, Pi.star_apply]
  rw [h3, Complex.star_def, Complex.conj_im] at h2
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = ∑ x, ‖v x‖ ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 ≤ n2 := hn2 ▸ Finset.sum_nonneg fun x _ => sq_nonneg _
  have hle : ∀ x, ‖v x‖ ^ 2 ≤ n2 := fun x => hn2 ▸
    Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  have hw : ∀ x, ‖v x‖ ≤ Real.sqrt n2 := fun x => Real.le_sqrt_of_sq_le (hle x)
  have h4 : β * (1 / V) * n2 ≤ Real.sqrt n2 := by
    have h5 : β * (1 / V) * n2 ≤ β * ∑ x, (ν x).im * ‖v x‖ ^ 2 := by
      rw [mul_assoc, hn2, Finset.mul_sum (a := 1 / V)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hβ.le
      exact mul_le_mul_of_nonneg_right (hy x) (sq_nonneg _)
    have h6 : β * ∑ x, (ν x).im * ‖v x‖ ^ 2 = (v b).im := by linarith
    exact (h5.trans_eq h6).trans ((Complex.im_le_norm _).trans (hw b))
  have h7 : Real.sqrt n2 ≤ V / β := by
    rcases (Real.sqrt_nonneg n2).eq_or_lt with h0 | h0
    · rw [← h0]
      exact div_nonneg hV.le hβ.le
    · have h8 : β * (1 / V) * Real.sqrt n2 ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ h0
        rw [one_mul, mul_assoc, Real.mul_self_sqrt hn0]
        exact h4
      rw [le_div_iff₀ hβ]
      have h9 := mul_le_mul_of_nonneg_left h8 hV.le
      have e : V * (β * (1 / V) * Real.sqrt n2) = Real.sqrt n2 * β := by
        field_simp
      linarith
  have h10 := (hw a).trans h7
  rw [hv] at h10
  exact h10

/-- `𝔪 = 1/γ` and `β = γe^{−s}` at every state. -/
private theorem dcaps_state (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    (stateData' H0 E γ p).m = 1 / γ ∧ (stateData' H0 E γ p).β = remVar γ p.2 := by
  refine ⟨?_, ?_⟩ <;> simp only [stateData']

/-- `G = γG'` at every state. -/
private theorem dcaps_G (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    (stateData' H0 E γ p).G a b = (γ : ℂ) * gPr (stateData' H0 E γ p) a b := by
  have hγ' : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  unfold gPr
  rw [(dcaps_state H0 E γ p).1, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hγ', one_mul]

/-- `y` and the entries of `G` are `C³` with bounds by a power of `V` on a ball around a capped
point, and `y > 0` there. -/
private theorem dcaps_node (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ A bb : ℝ, 1 ≤ A ∧ 0 ≤ bb ∧ ∀ (l : ℕ) [NeZero l]
      (H0 : Matrix (Site l) (Site l) ℂ) (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V →
      |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V → 1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s →
      s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      (∀ p ∈ Metric.ball (Z, s) (c * V ^ (-a₀)), -1 ≤ p.2 ∧ ∀ a, 0 < (stateData' H0 E γ p).y a) ∧
      (∀ a, derivCaps_bnd (Metric.ball (Z, s) (c * V ^ (-a₀))) (A * V ^ (bb + 4))
        (fun p => (stateData' H0 E γ p).y a) 1) ∧
      ∀ a b, derivCaps_bnd (Metric.ball (Z, s) (c * V ^ (-a₀))) (A * V ^ (bb + 4))
        (fun p => (stateData' H0 E γ p).G a b) 1 := by
  obtain ⟨c₁, hc₁, a₀, a₂, C, G⟩ := derivCaps_state' q hq aH
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C₁ := hC₁ ▸ le_max_right _ _
  obtain ⟨bb, hbb⟩ : ∃ bb, bb = max a₂ 0 := ⟨_, rfl⟩
  have hbb0 : 0 ≤ bb := hbb ▸ le_max_right _ _
  obtain ⟨c, hc⟩ : ∃ c, c = min (min c₁ 1) (1 / (4 * C₁)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min (lt_min hc₁ one_pos) (by positivity)
  have hcc₁ : c ≤ c₁ := hc ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hc1 : c ≤ 1 := hc ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hcC : C₁ * c ≤ 1 / 4 := by
    have h1 : c ≤ 1 / (4 * C₁) := hc ▸ min_le_right _ _
    refine (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hC1)).trans_eq ?_
    field_simp
  refine ⟨c, hc0, max a₀ 0 + bb + 1, 16 * C₁, bb, by linarith, hbb0, ?_⟩
  intro l _ H0 E γ V s Z hH hE hγ hγ1 hV hγV hlV h0 hsT hcp
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  obtain ⟨a, ha⟩ : ∃ a, a = max a₀ 0 + bb + 1 := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c * V ^ (-a) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * V ^ bb := ⟨_, rfl⟩
  have hVbb : 1 ≤ V ^ bb := Real.one_le_rpow hV hbb0
  have hK0 : 0 ≤ K := hK ▸ mul_nonneg (zero_le_one.trans hC1) (zero_le_one.trans hVbb)
  have ha0 : 0 ≤ a := by
    rw [ha]
    linarith [le_max_right a₀ 0]
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hc0 (Real.rpow_pos_of_pos hV0 _)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact (mul_le_mul hc1 (Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith))
      (Real.rpow_nonneg hV0.le _) zero_le_one).trans_eq (one_mul 1)
  have hρR : ρ ≤ c₁ * V ^ (-a₀) := by
    rw [hρ]
    refine mul_le_mul hcc₁ (Real.rpow_le_rpow_of_exponent_le hV ?_) (Real.rpow_nonneg hV0.le _)
      hc₁.le
    rw [ha]
    linarith [le_max_left a₀ 0]
  have hKρ : K * ρ ≤ 1 / (4 * V) := by
    have h1 : V ^ bb * V ^ (-a) ≤ V⁻¹ := by
      rw [← Real.rpow_add hV0, ← Real.rpow_neg_one V]
      refine Real.rpow_le_rpow_of_exponent_le hV ?_
      rw [ha]
      linarith [le_max_right a₀ 0]
    have e : K * ρ = C₁ * c * (V ^ bb * V ^ (-a)) := by
      rw [hK, hρ]
      ring
    have e2 : (1 : ℝ) / (4 * V) = 1 / 4 * V⁻¹ := by
      field_simp
    rw [e, e2]
    exact mul_le_mul hcC h1 (mul_nonneg (Real.rpow_nonneg hV0.le _) (Real.rpow_nonneg hV0.le _))
      (by norm_num)
  have hKρ4 : K * ρ ≤ 1 / 4 := by
    refine hKρ.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith
  have hCK : C * V ^ a₂ ≤ K := by
    rw [hK]
    exact mul_le_mul (hC₁ ▸ le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hV (hbb ▸ le_max_left _ _))
      (Real.rpow_nonneg hV0.le _) (zero_le_one.trans hC1)
  have hmono : ∀ F : (Site l → ℝ) × ℝ → ℝ,
      JointCap F Z s (c₁ * V ^ (-a₀)) (C * V ^ a₂) → JointCap F Z s (c₁ * V ^ (-a₀)) K :=
    fun F hF Z' s' h1 h2 => ⟨(hF Z' s' h1 h2).1, fun i hi => ((hF Z' s' h1 h2).2 i hi).trans hCK⟩
  rw [← hρ]
  -- the sizes
  obtain ⟨W, hW⟩ : ∃ W, W = V ^ (bb + 4) := ⟨_, rfl⟩
  have hWe : W = V ^ bb * V ^ 4 := by
    rw [hW, Real.rpow_add hV0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hV4 : 1 ≤ V ^ 4 := one_le_pow₀ hV
  have hVV4 : V ≤ V ^ 4 := le_self_pow₀ hV (by norm_num)
  have hVbb0 : 0 ≤ V ^ bb := zero_le_one.trans hVbb
  have hV4W : V ^ 4 ≤ C₁ * V ^ bb * V ^ 4 :=
    le_mul_of_one_le_left (zero_le_one.trans hV4) (one_le_mul_of_one_le_of_one_le hC1 hVbb)
  have hKW : K ≤ C₁ * V ^ bb * V ^ 4 := by
    rw [hK]
    exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hC1) hVbb0) hV4
  have hMe : 16 * C₁ * V ^ (bb + 4) = 16 * (C₁ * V ^ bb * V ^ 4) := by
    rw [← hW, hWe]
    ring
  rw [hMe]
  have hcen : (Z, s) ∈ Metric.ball (Z, s) ρ := Metric.mem_ball_self hρ0
  have hroot := commOps_root hH.1 hγ hcp.1
  have hy0 : ∀ a, 1 / V ≤ (stateData' H0 E γ (Z, s)).y a ∧
      (stateData' H0 E γ (Z, s)).y a ≤ V := by
    intro a
    have h1 : 0 < (stateData' H0 E γ (Z, s)).y a := hroot.2.2.2.2.1.2.2 a
    have h2 := hcp.2.2 a
    have h3 : 0 < 1 / (stateData' H0 E γ (Z, s)).y a := one_div_pos.2 h1
    have h4 := norm_nonneg ((stateData' H0 E γ (Z, s)).ν a)
    refine ⟨?_, ?_⟩
    · have h5 : 1 / (stateData' H0 E γ (Z, s)).y a ≤ V := by linarith
      exact (one_div_le hV0 h1).2 h5
    · have h6 : (stateData' H0 E γ (Z, s)).y a ≤ ‖(stateData' H0 E γ (Z, s)).ν a‖ :=
        Complex.im_le_norm _
      linarith
  have hcaps := fun a b => G l H0 E γ V s Z hH hE hγ hγ1 hV hγV hlV h0 hsT hcp a b
  have hye : ∀ a, (fun p => (stateData' H0 E γ p).y a) =
      fun p => (rootField' H0 E γ p a).im := by
    intro a
    funext p
    simp only [RespData.y, stateData']
  have hyb : ∀ a, ∀ p ∈ Metric.ball (Z, s) ρ,
      ContDiffAt ℝ 3 (fun p => (stateData' H0 E γ p).y a) p ∧
      (∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun p => (stateData' H0 E γ p).y a) p‖ ≤ K) ∧
      |(stateData' H0 E γ p).y a - (stateData' H0 E γ (Z, s)).y a| ≤ K * ρ := by
    intro a p hp
    have h1 := dcaps_ball (hmono _ (hcaps a a).2.2.1) hρR hρ0 hK0 hp
    rw [← hye a] at h1
    exact h1
  have hypos : ∀ p ∈ Metric.ball (Z, s) ρ, ∀ a, 0 < (stateData' H0 E γ p).y a := by
    intro p hp a
    have h1 := abs_le.1 ((hyb a p hp).2.2.trans hKρ)
    have h2 := (hy0 a).1
    have h3 : 1 / (4 * V) < 1 / V := one_div_lt_one_div_of_lt hV0 (by linarith)
    linarith [h1.1]
  refine ⟨fun p hp => ⟨?_, hypos p hp⟩, fun a => ?_, fun a b => ?_⟩
  · rw [mem_ball_iff_norm] at hp
    have h1 : |p.2 - s| ≤ 1 := ((norm_snd_le (p - (Z, s))).trans hp.le).trans hρ1
    have h2 := (abs_le.1 h1).1
    linarith
  · refine ⟨fun p hp => (hyb a p hp).1.contDiffWithinAt, fun p hp i hi => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hp, pow_one]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hypos p hp a).le]
      have h1 := (abs_le.1 ((hyb a p hp).2.2.trans hKρ4)).2
      have h2 := (hy0 a).2
      linarith
    · exact ((hyb a p hp).2.1 i hi0 hi).trans (by linarith)
  · -- the entry `(a, b)`
    have hg0 : ‖gPr (stateData' H0 E γ (Z, s)) a b‖ ≤ 3 * V ^ 4 := by
      have hβ : 0 < (stateData' H0 E γ (Z, s)).β := hroot.2.2.2.1
      have h1 := dcaps_dissip hroot.1 hβ hV0 hroot.2.2.2.2.1 (fun x => (hy0 x).1) a b
      rw [← hroot.2.2.2.2.2] at h1
      have h2 : V / (stateData' H0 E γ (Z, s)).β ≤ 3 * V ^ 3 := by
        rw [(dcaps_state H0 E γ (Z, s)).2, remVar]
        change V / (γ * Real.exp (-s)) ≤ 3 * V ^ 3
        have h3 : Real.exp s ≤ 3 * V := by
          refine (Real.exp_le_exp.2 hsT).trans ?_
          rw [Real.exp_add, Real.exp_log hV0]
          exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hV0.le
        have e : V / (γ * Real.exp (-s)) = V * (1 / γ) * Real.exp s := by
          rw [Real.exp_neg]
          field_simp
        rw [e]
        have h4 : V * (1 / γ) * Real.exp s ≤ V * V * (3 * V) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hγV hV0.le) h3 (Real.exp_pos _).le
            (mul_nonneg hV0.le hV0.le)
        exact h4.trans_eq (by ring)
      unfold gPr
      rw [(dcaps_state H0 E γ (Z, s)).1, Matrix.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (one_div_nonneg.2 hγ.le)]
      have h5 := mul_le_mul hγV (h1.trans h2) (norm_nonneg _) hV0.le
      exact h5.trans_eq (by ring)
    have hre := fun p (hp : p ∈ Metric.ball (Z, s) ρ) =>
      dcaps_ball (hmono _ (hcaps a b).2.2.2.2.2.1) hρR hρ0 hK0 hp
    have him := fun p (hp : p ∈ Metric.ball (Z, s) ρ) =>
      dcaps_ball (hmono _ (hcaps a b).2.2.2.2.2.2) hρR hρ0 hK0 hp
    obtain ⟨fr, hfr⟩ : ∃ f : (Site l → ℝ) × ℝ → ℝ,
        f = fun p => (gPr (stateData' H0 E γ p) a b).re := ⟨_, rfl⟩
    obtain ⟨fi, hfi⟩ : ∃ f : (Site l → ℝ) × ℝ → ℝ,
        f = fun p => (gPr (stateData' H0 E γ p) a b).im := ⟨_, rfl⟩
    rw [← hfr] at hre
    rw [← hfi] at him
    obtain ⟨L1, hL1⟩ : ∃ L : ℝ →L[ℝ] ℂ, L = (γ : ℂ) • Complex.ofRealCLM := ⟨_, rfl⟩
    obtain ⟨L2, hL2⟩ : ∃ L : ℝ →L[ℝ] ℂ, L = ((γ : ℂ) * Complex.I) • Complex.ofRealCLM :=
      ⟨_, rfl⟩
    have hL1n : ‖L1‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [hL1, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_right hγ1 (norm_nonneg _)
    have hL2n : ‖L2‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [hL2, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, norm_mul,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hγ.le]
      exact mul_le_mul_of_nonneg_right hγ1 (norm_nonneg _)
    have hGe : (fun p => (stateData' H0 E γ p).G a b) =
        (fun p => L1 (fr p)) + fun p => L2 (fi p) := by
      funext p
      rw [Pi.add_apply, dcaps_G H0 E hγ, hL1, hL2, hfr, hfi]
      simp only [smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      conv_lhs => rw [← Complex.re_add_im (gPr (stateData' H0 E γ p) a b)]
      ring
    have hc1' : ∀ p ∈ Metric.ball (Z, s) ρ, ContDiffAt ℝ 3 (fun p => L1 (fr p)) p :=
      fun p hp => L1.contDiff.contDiffAt.comp p (hre p hp).1
    have hc2' : ∀ p ∈ Metric.ball (Z, s) ρ, ContDiffAt ℝ 3 (fun p => L2 (fi p)) p :=
      fun p hp => L2.contDiff.contDiffAt.comp p (him p hp).1
    rw [hGe]
    refine ⟨fun p hp => ((hc1' p hp).add (hc2' p hp)).contDiffWithinAt, fun p hp i hi => ?_⟩
    rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hp, pow_one]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, ← congrFun hGe p, dcaps_G H0 E hγ, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hγ.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hbound : ∀ f : (Site l → ℝ) × ℝ → ℝ, |f p - f (Z, s)| ≤ K * ρ →
          |f (Z, s)| ≤ 3 * V ^ 4 → |f p| ≤ 3 * V ^ 4 + 1 / 4 := by
        intro f h1 h2
        have h3 := abs_sub_abs_le_abs_sub (f p) (f (Z, s))
        linarith
      have h1 := hbound (fun p => (gPr (stateData' H0 E γ p) a b).re) (hre p hp).2.2
        ((Complex.abs_re_le_norm _).trans hg0)
      have h2 := hbound (fun p => (gPr (stateData' H0 E γ p) a b).im) (him p hp).2.2
        ((Complex.abs_im_le_norm _).trans hg0)
      linarith
    · have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
      rw [iteratedFDeriv_add_apply ((hc1' p hp).of_le hi') ((hc2' p hp).of_le hi')]
      have h1 : ‖iteratedFDeriv ℝ i (fun p => L1 (fr p)) p‖ ≤ 1 * K :=
        (L1.norm_iteratedFDeriv_comp_left (n := i) (hre p hp).1 hi').trans
          (mul_le_mul hL1n ((hre p hp).2.1 i hi0 hi) (norm_nonneg _) zero_le_one)
      have h2 : ‖iteratedFDeriv ℝ i (fun p => L2 (fi p)) p‖ ≤ 1 * K :=
        (L2.norm_iteratedFDeriv_comp_left (n := i) (him p hp).1 hi').trans
          (mul_le_mul hL2n ((him p hp).2.1 i hi0 hi) (norm_nonneg _) zero_le_one)
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      linarith

end States

/-! ### One column -/

section Column

open Anderson2D.Return

variable {l : ℕ} [NeZero l]

/-- The entries of `∂^jG`. -/
private theorem dcaps_srcDer (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (a b : Site l) :
    srcDer d φ j false a b = (((lipW d φ a - lipW d φ b) ^ j : ℝ) : ℂ) * d.G a b := by
  have h : ∀ (w : Site l → ℝ) (M : Matrix (Site l) (Site l) ℂ) (j : ℕ) (a b : Site l),
      derIter w j M a b = (((w a - w b) ^ j : ℝ) : ℂ) * M a b := by
    intro w M j
    induction j with
    | zero => simp [derIter]
    | succ j ih =>
      intro a b
      have e : derIter w (j + 1) M = der w (derIter w j M) := by
        unfold derIter
        rw [Function.iterate_succ_apply']
      rw [e]
      unfold der diagR
      rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, ih]
      push_cast
      ring
  unfold srcDer
  rw [h]
  simp

/-- The entries of `∂^jG` at a state. -/
private theorem dcaps_entry (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (φ : Site l → ℝ) (j : ℕ) (p : (Site l → ℝ) × ℝ) (a b : Site l) :
    srcDer (stateData' H0 E γ p) φ j false a b =
      ((γ ^ j * (φ a - φ b) ^ j : ℝ) : ℂ) *
        (((Real.exp (-(j : ℝ) / 2 * p.2) : ℝ) : ℂ) * (stateData' H0 E γ p).G a b) := by
  have hh : (stateData' H0 E γ p).h = (γ * Real.exp (-p.2 / 2)) ^ 2 := by
    unfold RespData.h
    rw [(dcaps_state H0 E γ p).1, (dcaps_state H0 E γ p).2, remVar, mul_pow,
      ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-p.2 / 2) = -p.2 by ring]
    field_simp
  have hw : lipW (stateData' H0 E γ p) φ a - lipW (stateData' H0 E γ p) φ b =
      γ * Real.exp (-p.2 / 2) * (φ a - φ b) := by
    unfold lipW
    rw [hh, Real.sqrt_sq (mul_nonneg hγ.le (Real.exp_pos _).le)]
    ring
  have he : Real.exp (-p.2 / 2) ^ j = Real.exp (-(j : ℝ) / 2 * p.2) := by
    rw [← Real.exp_natCast_mul, show (j : ℝ) * (-p.2 / 2) = -(j : ℝ) / 2 * p.2 by ring]
  rw [dcaps_srcDer, hw, mul_pow, mul_pow, he]
  push_cast
  ring

/-- The square of the weighted output norm as a sum over the sites. -/
private theorem dcaps_outN (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 ≤ d.y a)
    (φ : Site l → ℝ) (j : ℕ) (ξ : Site l → ℂ) :
    outN d φ j false ξ = ∑ a, d.β * d.y a * ‖(srcDer d φ j false *ᵥ ξ) a‖ ^ 2 := by
  have e : srcOut d φ j false ξ = Rmat d *ᵥ (srcDer d φ j false *ᵥ ξ) := by
    unfold srcOut
    rw [mulVec_mulVec _ (Rmat d)]
  unfold outN Anderson2D.Return.l2sq
  rw [e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Rmat, mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hβ (hy a))]

/-- The fourth power of the output in the masses as a sum over the sites. -/
private theorem dcaps_outF (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (φ : Site l → ℝ) (j : ℕ) (ξ : Site l → ℂ) :
    outF d φ j false ξ = ∑ a, d.m * d.β * ‖(srcDer d φ j false *ᵥ ξ) a‖ ^ 4 := by
  have e : srcOut d φ j false ξ = Rmat d *ᵥ (srcDer d φ j false *ᵥ ξ) := by
    unfold srcOut
    rw [mulVec_mulVec _ (Rmat d)]
  have hterm : ∀ a, d.mass a ^ (1 - (4 : ℝ) / 2) * ‖(srcOut d φ j false ξ) a‖ ^ (4 : ℝ) =
      d.m * d.β * ‖(srcDer d φ j false *ᵥ ξ) a‖ ^ 4 := by
    intro a
    have hy0 := hy a
    rw [e, Rmat, mulVec_diagonal, show (1 - (4 : ℝ) / 2) = -1 by norm_num,
      Real.rpow_neg_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h4 : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg hβ.le hy0.le)]
    rw [h4]
    unfold RespData.mass RespData.h
    field_simp
  have hS : 0 ≤ ∑ a, d.m * d.β * ‖(srcDer d φ j false *ᵥ ξ) a‖ ^ 4 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg hm.le hβ.le) (pow_nonneg (norm_nonneg _) 4)
  unfold outF wNorm
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Real.rpow_natCast, ← Real.rpow_mul hS,
    show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- A column is its `ℓ¹` norm times a vector of `ℓ¹` norm at most `1`. -/
private theorem dcaps_col {ι : Type} (X : Matrix (Site l) ι ℝ) (i : ι) :
    ∑ y, abs (X y i / ∑ z, |X z i|) ≤ 1 ∧
      colC X i = ((∑ z, |X z i| : ℝ) : ℂ) • fun y => ((X y i / ∑ z, |X z i| : ℝ) : ℂ) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ z, |X z i| := ⟨_, rfl⟩
  rw [← hσ]
  have hσ0 : 0 ≤ σ := hσ ▸ Finset.sum_nonneg fun z _ => abs_nonneg _
  rcases hσ0.eq_or_lt with h0 | h0
  · have hz : ∀ y, X y i = 0 := by
      intro y
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => abs_nonneg (X z i)).1
        (by rw [← hσ, ← h0]) y (Finset.mem_univ y)
      exact abs_eq_zero.1 h1
    refine ⟨?_, ?_⟩
    · rw [← h0]
      simp
    · funext y
      simp [colC, hz y, ← h0]
  · refine ⟨?_, ?_⟩
    · have e : ∑ y, |X y i / σ| = (∑ y, |X y i|) / σ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun y _ => by rw [abs_div, abs_of_pos h0]
      rw [e, ← hσ, div_self h0.ne']
    · funext y
      have hσ' : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
      simp only [colC, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp

/-- Homogeneity of the pairing in two real multiples. -/
private theorem dcaps_pair_smul (d : RespData l) (φ : Site l → ℝ) (j : ℕ) (σ τ : ℝ)
    (η ξ : Site l → ℂ) :
    srcPair d φ j false ((σ : ℂ) • η) ((τ : ℂ) • ξ) = ((σ * τ : ℝ) : ℂ) *
      srcPair d φ j false η ξ := by
  unfold srcPair
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, mulVec_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

end Column

/-! ### The caps of one column -/

section Caps

variable {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ} {E γ K : ℝ}
  {U : Set ((Site l → ℝ) × ℝ)}

/-- The output of a unit column has bounds by `K^{m+3}`. -/
private theorem dcaps_u (hU : IsOpen U) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ}
    (hK : 36 ≤ K) (hKm : ((m : ℝ) + 1) ^ 3 * Real.exp m ≤ K) (hl : (l : ℝ) ≤ K)
    (h2 : ∀ p ∈ U, -1 ≤ p.2)
    (hG : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1)
    {φ : Site l → ℝ} (hφ : IsLip φ) {j : ℕ} (hj : j ≤ m) {ξ : Site l → ℝ} (hξ : ∑ y, |ξ y| ≤ 1)
    (a : Site l) :
    derivCaps_bnd U K (fun p =>
      (srcDer (stateData' H0 E γ p) φ j false *ᵥ fun y => (ξ y : ℂ)) a) (m + 3) := by
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨c, hc⟩ : ∃ c : Site l → ℂ, c = fun b => ((ξ b * (γ ^ j * (φ a - φ b) ^ j) : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have e : (fun p => (srcDer (stateData' H0 E γ p) φ j false *ᵥ fun y => (ξ y : ℂ)) a) =
      fun p => ∑ b, (ContinuousLinearMap.mul ℝ ℂ (c b))
        (((Real.exp (-(j : ℝ) / 2 * p.2) : ℝ) : ℂ) * (stateData' H0 E γ p).G a b) := by
    funext p
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dcaps_entry H0 E hγ, ContinuousLinearMap.mul_apply', hc]
    push_cast
    ring
  rw [e]
  have hfun : ∀ b, derivCaps_bnd U K (fun p =>
      ((Real.exp (-(j : ℝ) / 2 * p.2) : ℝ) : ℂ) * (stateData' H0 E γ p).G a b) 3 := by
    intro b
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h1 := dcaps_exp hU (K := K) (c := -(j : ℝ) / 2) (M := m) (by linarith) (by linarith) hKm h2
    have hn : ‖Complex.ofRealCLM‖ ≤ K ^ 0 := by
      rw [pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
    exact dcaps_mul hU (by linarith) (dcaps_clm hU Complex.ofRealCLM hn h1) (hG a b)
  have hsum : ∑ b, ‖ContinuousLinearMap.mul ℝ ℂ (c b)‖ ≤ K ^ m := by
    have h1 : ∀ b, ‖ContinuousLinearMap.mul ℝ ℂ (c b)‖ ≤ |ξ b| * K ^ m := by
      intro b
      refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (c b)).trans ?_
      rw [hc]
      change ‖((ξ b * (γ ^ j * (φ a - φ b) ^ j) : ℝ) : ℂ)‖ ≤ |ξ b| * K ^ m
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_pos hγ]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h3 : |φ a - φ b| ≤ K := by
        refine le_trans ((hφ a b).trans ?_) hl
        have h : ∀ x y : ZMod l, cyclicDist x y ≤ l := fun x y =>
          (min_le_left _ _).trans (ZMod.val_lt _).le
        exact_mod_cast max_le (h a.1 b.1) (h a.2 b.2)
      have h4 : |φ a - φ b| ^ j ≤ K ^ m :=
        (pow_le_pow_left₀ (abs_nonneg _) h3 j).trans (pow_le_pow_right₀ hK1 hj)
      exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
        (pow_le_one₀ hγ.le hγ1)).trans h4
    refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (pow_nonneg hK0 _) hξ
  exact dcaps_lsum hU Finset.univ (fun b => ContinuousLinearMap.mul ℝ ℂ (c b)) hsum hK0
    fun b _ => hfun b

/-- `u_a \bar u_a` as a real number has bounds by `K^{2m+7}`. -/
private theorem dcaps_sq (hU : IsOpen U) (hK : 36 ≤ K) {u : (Site l → ℝ) × ℝ → ℂ} {n : ℕ}
    (hu : derivCaps_bnd U K u n) : derivCaps_bnd U K (fun p => ‖u p‖ ^ 2) (2 * n + 1) := by
  have h1 : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ K ^ 0 := by
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
  have h2 : ‖Complex.reCLM‖ ≤ K ^ 0 := by
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa using Complex.abs_re_le_norm z
  have h3 := dcaps_clm hU Complex.reCLM h2
    (dcaps_mul hU (by linarith) hu (dcaps_clm hU (Complex.conjCLE : ℂ →L[ℝ] ℂ) h1 hu))
  have e : (fun p => ‖u p‖ ^ 2) =
      fun p => Complex.reCLM (u p * (Complex.conjCLE : ℂ →L[ℝ] ℂ) (u p)) := by
    funext p
    rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.reCLM_apply,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [e]
  exact dcaps_up h3 (by linarith) le_rfl (by linarith) (by omega)

/-- The squared output norm of a unit column has bounds by `K^{2m+12}`. -/
private theorem dcaps_N (hU : IsOpen U) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ}
    (hK : 36 ≤ K) (hKm : ((m : ℝ) + 1) ^ 3 * Real.exp m ≤ K) (hKe : 8 * Real.exp 1 ≤ K)
    (hl : (l : ℝ) ≤ K) (hl2 : (l : ℝ) ^ 2 ≤ K)
    (h2 : ∀ p ∈ U, -1 ≤ p.2) (hy0 : ∀ p ∈ U, ∀ a, 0 < (stateData' H0 E γ p).y a)
    (hy : ∀ a, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).y a) 1)
    (hG : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1)
    {φ : Site l → ℝ} (hφ : IsLip φ) {j : ℕ} (hj : j ≤ m) {ξ : Site l → ℝ}
    (hξ : ∑ y, |ξ y| ≤ 1) :
    derivCaps_bnd U K
      (fun p => outN (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ))) (2 * m + 12) := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨u, hu⟩ : ∃ u : Site l → (Site l → ℝ) × ℝ → ℂ, u = fun a p =>
      (srcDer (stateData' H0 E γ p) φ j false *ᵥ fun y => (ξ y : ℂ)) a := ⟨_, rfl⟩
  have hub : ∀ a, derivCaps_bnd U K (u a) (m + 3) := fun a => by
    rw [hu]
    exact dcaps_u hU hγ hγ1 hK hKm hl h2 hG hφ hj hξ a
  have hex : derivCaps_bnd U K (fun p => Real.exp (-1 * p.2)) 1 :=
    dcaps_exp hU (M := 1) (by norm_num) (by norm_num) (by
      rw [show ((1 : ℝ) + 1) ^ 3 = 8 by norm_num]
      exact hKe) h2
  have hterm : ∀ a, derivCaps_bnd U K (fun p =>
      Real.exp (-1 * p.2) * (stateData' H0 E γ p).y a * ‖u a p‖ ^ 2) (2 * m + 11) := by
    intro a
    have h3 := dcaps_mul hU (by linarith) (dcaps_mul hU (by linarith) hex (hy a))
      (dcaps_sq hU hK (hub a))
    exact dcaps_up h3 hK0 le_rfl (by linarith) (by omega)
  have hsum : ∑ _a : Site l, ‖γ • ContinuousLinearMap.id ℝ ℝ‖ ≤ K ^ 1 := by
    have h1 : ‖γ • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg hγ.le]
      exact (mul_le_mul hγ1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    refine (Finset.sum_le_sum fun _ _ => h1).trans ?_
    have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc, pow_one]
    exact hl2
  have h4 := dcaps_lsum hU Finset.univ (fun _ : Site l => γ • ContinuousLinearMap.id ℝ ℝ) hsum hK0
    fun a _ => hterm a
  refine dcaps_up (dcaps_congr h4 fun p hp => ?_) hK0 le_rfl (by linarith) (by omega)
  have hβ : (stateData' H0 E γ p).β = γ * Real.exp (-1 * p.2) := by
    rw [(dcaps_state H0 E γ p).2, remVar, neg_one_mul]
  rw [dcaps_outN _ (by rw [hβ]; positivity) (fun a => (hy0 p hp a).le)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hβ, hu, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- The fourth power of the output of a unit column has bounds by `K^{4m+18}`. -/
private theorem dcaps_F (hU : IsOpen U) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ}
    (hK : 36 ≤ K) (hKm : ((m : ℝ) + 1) ^ 3 * Real.exp m ≤ K) (hKe : 8 * Real.exp 1 ≤ K)
    (hl : (l : ℝ) ≤ K) (hl2 : (l : ℝ) ^ 2 ≤ K)
    (h2 : ∀ p ∈ U, -1 ≤ p.2) (hy0 : ∀ p ∈ U, ∀ a, 0 < (stateData' H0 E γ p).y a)
    (hG : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1)
    {φ : Site l → ℝ} (hφ : IsLip φ) {j : ℕ} (hj : j ≤ m) {ξ : Site l → ℝ}
    (hξ : ∑ y, |ξ y| ≤ 1) :
    derivCaps_bnd U K
        (fun p => outF (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ))) (4 * m + 18) ∧
      ∀ p ∈ U, 0 ≤ outF (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ)) := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨u, hu⟩ : ∃ u : Site l → (Site l → ℝ) × ℝ → ℂ, u = fun a p =>
      (srcDer (stateData' H0 E γ p) φ j false *ᵥ fun y => (ξ y : ℂ)) a := ⟨_, rfl⟩
  have hub : ∀ a, derivCaps_bnd U K (u a) (m + 3) := fun a => by
    rw [hu]
    exact dcaps_u hU hγ hγ1 hK hKm hl h2 hG hφ hj hξ a
  have hex : derivCaps_bnd U K (fun p => Real.exp (-1 * p.2)) 1 :=
    dcaps_exp hU (M := 1) (by norm_num) (by norm_num) (by
      rw [show ((1 : ℝ) + 1) ^ 3 = 8 by norm_num]
      exact hKe) h2
  have hterm : ∀ a, derivCaps_bnd U K (fun p =>
      Real.exp (-1 * p.2) * (‖u a p‖ ^ 2 * ‖u a p‖ ^ 2)) (4 * m + 17) := by
    intro a
    have h3 := dcaps_mul hU (by linarith) hex (dcaps_mul hU (by linarith)
      (dcaps_sq hU hK (hub a)) (dcaps_sq hU hK (hub a)))
    exact dcaps_up h3 hK0 le_rfl (by linarith) (by omega)
  have hsum : ∑ _a : Site l, ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ K ^ 1 := by
    refine (Finset.sum_le_sum fun _ _ => ContinuousLinearMap.norm_id_le).trans ?_
    have hc : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hc, pow_one]
    exact hl2
  have h4 := dcaps_lsum hU Finset.univ (fun _ : Site l => ContinuousLinearMap.id ℝ ℝ) hsum hK0
    fun a _ => hterm a
  have he : ∀ p ∈ U, outF (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ)) =
      ∑ a, Real.exp (-1 * p.2) * (‖u a p‖ ^ 2 * ‖u a p‖ ^ 2) := by
    intro p hp
    have hβ : (stateData' H0 E γ p).β = γ * Real.exp (-1 * p.2) := by
      rw [(dcaps_state H0 E γ p).2, remVar, neg_one_mul]
    have hm : (stateData' H0 E γ p).m = 1 / γ := (dcaps_state H0 E γ p).1
    rw [dcaps_outF _ (by rw [hm]; positivity) (by rw [hβ]; positivity) (hy0 p hp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : 1 / γ * (γ * Real.exp (-1 * p.2)) = Real.exp (-1 * p.2) := by
      field_simp
    rw [hm, hβ, hu, e]
    ring
  refine ⟨dcaps_up (dcaps_congr h4 fun p hp => ?_) hK0 le_rfl (by linarith) (by omega),
    fun p hp => ?_⟩
  · rw [he p hp]
    exact Finset.sum_congr rfl fun a _ => by rw [ContinuousLinearMap.id_apply]
  · rw [he p hp]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The root with floor of a unit column has bounds by `K^{12m+10e+80}`, and it is at least the
floor. -/
private theorem dcaps_S (hU : IsOpen U) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m e : ℕ} {V fl : ℝ}
    (hV : 1 ≤ V) (hfl : (1 / (3 * V)) ^ (e + 2) ≤ fl) (hfl1 : fl ≤ 1) (h3V : 3 * V ≤ K)
    (hK : 36 ≤ K) (hKm : ((m : ℝ) + 1) ^ 3 * Real.exp m ≤ K) (hKe : 8 * Real.exp 1 ≤ K)
    (hl : (l : ℝ) ≤ K) (hl2 : (l : ℝ) ^ 2 ≤ K)
    (h2 : ∀ p ∈ U, -1 ≤ p.2) (hy0 : ∀ p ∈ U, ∀ a, 0 < (stateData' H0 E γ p).y a)
    (hG : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1)
    {φ : Site l → ℝ} (hφ : IsLip φ) {j : ℕ} (hj : j ≤ m) {ξ : Site l → ℝ}
    (hξ : ∑ y, |ξ y| ≤ 1) :
    derivCaps_bnd U K
        (fun p => Real.sqrt (outF (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ)) + fl ^ 2))
        (12 * m + 10 * e + 80) ∧
      ∀ p ∈ U,
        fl ≤ Real.sqrt (outF (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ)) + fl ^ 2) := by
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have hfl0 : 0 < fl := lt_of_lt_of_le (pow_pos (by positivity) _) hfl
  obtain ⟨hF, hF0⟩ := dcaps_F hU hγ hγ1 hK hKm hKe hl hl2 h2 hy0 hG hφ hj hξ
  have hc : derivCaps_bnd U K (fun _ : (Site l → ℝ) × ℝ => fl ^ 2) (4 * m + 18) := by
    refine dcaps_const _ ?_ hK0
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_one₀ hfl0.le hfl1).trans (one_le_pow₀ hK1)
  have hf := dcaps_add hU (by linarith) hF hc
  have hμ : 0 < fl ^ 2 := pow_pos hfl0 2
  have hμ1 : fl ^ 2 ≤ 1 := pow_le_one₀ hfl0.le hfl1
  have hlow : ∀ p ∈ U,
      fl ^ 2 ≤ outF (stateData' H0 E γ p) φ j false (fun y => (ξ y : ℂ)) + fl ^ 2 :=
    fun p hp => le_add_of_nonneg_left (hF0 p hp)
  have hμK : (fl ^ 2)⁻¹ ≤ K ^ (2 * e + 4) := by
    have h1 : (1 / K) ^ (e + 2) ≤ fl :=
      (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) h3V) _).trans hfl
    have h2' : ((1 / K) ^ (e + 2)) ^ 2 ≤ fl ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (one_div_nonneg.2 hK0) _) h1 2
    have h3 : (1 / K) ^ (2 * e + 4) ≤ fl ^ 2 := by
      rw [show 2 * e + 4 = (e + 2) * 2 by ring, pow_mul]
      exact h2'
    have h4 := inv_anti₀ (pow_pos (one_div_pos.2 (lt_of_lt_of_le one_pos hK1)) _) h3
    rw [one_div, inv_pow, inv_inv] at h4
    exact h4
  have hC : 6 / (fl ^ 2) ^ 5 ≤ K ^ (10 * e + 21) := by
    have h1 : ((fl ^ 2) ^ 5)⁻¹ ≤ K ^ (10 * e + 20) := by
      rw [← inv_pow, show 10 * e + 20 = (2 * e + 4) * 5 by ring, pow_mul]
      exact pow_le_pow_left₀ (inv_nonneg.2 hμ.le) hμK 5
    rw [div_eq_mul_inv, pow_succ' K]
    exact mul_le_mul (by linarith) h1 (inv_nonneg.2 (pow_nonneg hμ.le 5)) hK0
  have hsq : ContDiffOn ℝ 3 Real.sqrt (Set.Ioi 0) :=
    contDiffOn_id.sqrt fun x (hx : (0 : ℝ) < x) => hx.ne'
  refine ⟨dcaps_compB hU hK1 hf isOpen_Ioi hsq
      (fun p hp => lt_of_lt_of_le hμ (hlow p hp)) (C := 6 / (fl ^ 2) ^ 5)
      (div_nonneg (by norm_num) (pow_nonneg hμ.le 5))
      (fun p hp i hi1 hi => dcaps_dsqrt hμ hμ1 (hlow p hp) hi1 hi) (fun p hp => ?_) ?_,
    fun p hp => Real.le_sqrt_of_sq_le (hlow p hp)⟩
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := hf.2 p hp 0 (Nat.zero_le _)
    rw [norm_iteratedFDerivWithin_zero] at h1
    have h3 := (le_abs_self _).trans h1
    have h4 : 1 ≤ K ^ (4 * m + 18 + 1) := one_le_pow₀ hK1
    have h5 : K ^ (4 * m + 18 + 1) ≤ K ^ (12 * m + 10 * e + 80) :=
      pow_le_pow_right₀ hK1 (by omega)
    refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩) h5
    exact le_self_pow₀ h4 two_ne_zero
  · have h1 : 6 * (6 / (fl ^ 2) ^ 5) * (K ^ (4 * m + 18 + 1)) ^ 3 ≤
        K * K ^ (10 * e + 21) * (K ^ (4 * m + 18 + 1)) ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg hK0 _) _)
      exact mul_le_mul (by linarith) hC (div_nonneg (by norm_num) (pow_nonneg hμ.le 5)) hK0
    refine h1.trans ?_
    rw [← pow_mul, ← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ hK1 (by omega)

/-- The pairing of two unit columns has bounds by `K^{m+3}`. -/
private theorem dcaps_P (hU : IsOpen U) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {m : ℕ}
    (hK : 36 ≤ K) (hKm : ((m : ℝ) + 1) ^ 3 * Real.exp m ≤ K) (hl : (l : ℝ) ≤ K)
    (h2 : ∀ p ∈ U, -1 ≤ p.2)
    (hG : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1)
    {φ : Site l → ℝ} (hφ : IsLip φ) {j : ℕ} (hj : j ≤ m) {η ξ : Site l → ℝ}
    (hη : ∑ y, |η y| ≤ 1) (hξ : ∑ y, |ξ y| ≤ 1) :
    derivCaps_bnd U K (fun p => srcPair (stateData' H0 E γ p) φ j false (fun y => (η y : ℂ))
      (fun y => (ξ y : ℂ))) (m + 3) := by
  have hK0 : 0 ≤ K := by linarith
  have hsum : ∑ a, ‖ContinuousLinearMap.mul ℝ ℂ ((η a : ℝ) : ℂ)‖ ≤ K ^ 0 := by
    rw [pow_zero]
    refine (Finset.sum_le_sum fun a _ => ?_).trans hη
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := dcaps_lsum hU Finset.univ (fun a => ContinuousLinearMap.mul ℝ ℂ ((η a : ℝ) : ℂ))
    hsum hK0 fun a _ => dcaps_u hU hγ hγ1 hK hKm hl h2 hG hφ hj hξ a
  refine dcaps_up (dcaps_congr h1 fun p _ => ?_) hK0 le_rfl (by linarith) (by omega)
  unfold srcPair
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.mul_apply', Pi.star_apply, Complex.star_def, Complex.conj_ofReal]

end Caps

/-! ### The tested sums at a capped point -/

section Main

/-- The sizes used below, from `Q₀V^t` with `Q₀ ≥ 10⁶(m+1)³e^{m+1}A` and `t ≥ bb + e + 4`. -/
private theorem dcaps_K {m e : ℕ} {A bb V K : ℝ} (hA : 1 ≤ A) (hbb : 0 ≤ bb) (hV : 1 ≤ V)
    (hK : K = 10 ^ 6 * ((m : ℝ) + 1) ^ 3 * Real.exp (m + 1) * A * V ^ (bb + e + 4)) :
    36 ≤ K ∧ 12288 ≤ K ∧ 3 * V ≤ K ∧ V ≤ K ∧ V ^ e ≤ K ∧ A * V ^ (bb + 4) ≤ K ∧
      ((m : ℝ) + 1) ^ 3 * Real.exp m ≤ K ∧ 8 * Real.exp 1 ≤ K := by
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    have h : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have hex : Real.exp 1 ≤ Real.exp (m + 1) :=
    Real.exp_le_exp.2 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hexm : Real.exp m ≤ Real.exp (m + 1) :=
    Real.exp_le_exp.2 (le_add_of_nonneg_right zero_le_one)
  have hex1 : 1 ≤ Real.exp (m + 1) := Real.one_le_exp (by positivity)
  obtain ⟨W, hW⟩ : ∃ W, W = V ^ (bb + e + 4) := ⟨_, rfl⟩
  have hVW : V ≤ W := by
    rw [hW]
    conv_lhs => rw [← Real.rpow_one V]
    exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have hW1 : 1 ≤ W := hV.trans hVW
  have hVe : V ^ e ≤ W := by
    rw [hW, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  have hVb : V ^ (bb + 4) ≤ W := hW ▸ Real.rpow_le_rpow_of_exponent_le hV (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 10 ^ 6 * ((m : ℝ) + 1) ^ 3 * Real.exp (m + 1) * A := ⟨_, rfl⟩
  have h6 : (10 : ℝ) ^ 6 ≤ Q := by
    rw [hQ]
    have h1 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * ((m : ℝ) + 1) ^ 3 := le_mul_of_one_le_right (by norm_num) hm1
    have h2 := le_mul_of_one_le_right (le_trans (by norm_num) h1) hex1
    exact (h1.trans h2).trans (le_mul_of_one_le_right (le_trans (by norm_num) (h1.trans h2)) hA)
  have hQ0 : 0 ≤ Q := le_trans (by norm_num) h6
  have hKe : K = Q * W := by rw [hK, hQ, hW]
  have hQK : Q ≤ K := hKe ▸ le_mul_of_one_le_right hQ0 hW1
  have h36 : (36 : ℝ) ≤ Q := le_trans (by norm_num) h6
  have hmQ : ((m : ℝ) + 1) ^ 3 * Real.exp (m + 1) ≤ Q := by
    rw [hQ]
    have h0 : 0 ≤ ((m : ℝ) + 1) ^ 3 * Real.exp (m + 1) := by positivity
    have h1 : ((m : ℝ) + 1) ^ 3 * Real.exp (m + 1) ≤
        10 ^ 6 * (((m : ℝ) + 1) ^ 3 * Real.exp (m + 1)) := le_mul_of_one_le_left h0 (by norm_num)
    rw [← mul_assoc] at h1
    exact h1.trans (le_mul_of_one_le_right (h0.trans h1) hA)
  have hAQ : A ≤ Q := by
    rw [hQ]
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * ((m : ℝ) + 1) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) hm1
    exact le_mul_of_one_le_left (zero_le_one.trans hA) (one_le_mul_of_one_le_of_one_le h1 hex1)
  have hVK : W ≤ K :=
    hKe ▸ le_mul_of_one_le_left (zero_le_one.trans hW1) (le_trans (by norm_num) h36)
  refine ⟨h36.trans hQK, le_trans (by norm_num) (h6.trans hQK), ?_, hVW.trans hVK, hVe.trans hVK,
    ?_, ?_, ?_⟩
  · rw [hKe]
    exact mul_le_mul (le_trans (by norm_num) h36) hVW hV0.le hQ0
  · rw [hKe]
    exact mul_le_mul hAQ hVb (Real.rpow_nonneg hV0.le _) hQ0
  · exact ((mul_le_mul_of_nonneg_left hexm (by positivity)).trans hmQ).trans hQK
  · have h8 : (8 : ℝ) ≤ Q := le_trans (by norm_num) h6
    have h9 : 8 * Real.exp 1 ≤ Q := by
      rw [hQ]
      have h1 : (8 : ℝ) ≤ 10 ^ 6 * ((m : ℝ) + 1) ^ 3 :=
        le_trans (by norm_num) (le_mul_of_one_le_right (by norm_num) hm1)
      have h2 := mul_le_mul h1 hex (Real.exp_pos _).le (le_trans (by norm_num) h1)
      exact h2.trans (le_mul_of_one_le_right (le_trans (by positivity) h2) hA)
    exact h9.trans hQK

/-- `K^n` as a power of `V`. -/
private theorem dcaps_pow {Q V t : ℝ} (hV : 0 ≤ V) (n : ℕ) :
    (Q * V ^ t) ^ n = Q ^ n * V ^ (t * n) := by
  rw [mul_pow, Real.rpow_mul_natCast hV]

end Main

/-- The caps of `S₀/B`, `log B`, `Ψ` and the Hilbert–Schmidt root of §37.2 [sub:discard-2] at a
capped point, for `∑_i‖x_i‖₁² ≤ V^e`, a floor `fl` with `(3V)^{−(e+2)} ≤ fl ≤ 1` and
`h, τ ≥ (3V)⁻¹`. The radius and the bound are powers of `V`; the number of columns and the
subtracted matrix do not enter. -/
theorem first_caps (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH : ℝ) (e : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (ι : Type) [Fintype ι] (X : Matrix (Site l) ι ℝ) (A : Matrix ι ι ℂ) (fl h τ : ℝ),
        firstSq X ≤ V ^ e → (1 / (3 * V)) ^ (e + 2) ≤ fl → fl ≤ 1 → 1 / (3 * V) ≤ h →
        1 / (3 * V) ≤ τ →
        JointCap (fun p => ratioS fl h X (stateData' H0 E γ p)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => logN h X (stateData' H0 E γ p)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => diagRoot fl X A (stateData' H0 E γ p)) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => hsRoot τ X A (stateData' H0 E γ p)) Z s
          (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, A₀, bb, hA₀, hbb, G⟩ := dcaps_node q hq aH
  obtain ⟨N, hN⟩ : ∃ N, N = 65 * e + 600 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 10 ^ 6 * (((0 : ℕ) : ℝ) + 1) ^ 3 *
      Real.exp (((0 : ℕ) : ℝ) + 1) * A₀ := ⟨_, rfl⟩
  refine ⟨c / 2, half_pos hc, a₀, (bb + e + 4) * N, Q ^ N, ?_⟩
  intro l _ H0 E γ V s Z hH hE hγ hγ1 hV hγV hlV h0 hsT hcp ι _ X A fl h τ hX hfl hfl1 hh hτ
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  obtain ⟨hU2, hyb, hGb⟩ := G l H0 E γ V s Z hH hE hγ hγ1 hV hγV hlV h0 hsT hcp
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c * V ^ (-a₀) := ⟨_, rfl⟩
  rw [← hρ] at hU2 hyb hGb
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hc (Real.rpow_pos_of_pos hV0 _)
  have hr : c / 2 * V ^ (-a₀) < ρ := by
    have e2 : c / 2 * V ^ (-a₀) = ρ / 2 := by
      rw [hρ]
      ring
    rw [e2]
    exact half_lt_self hρ0
  obtain ⟨U, hUdef⟩ : ∃ U, U = Metric.ball (Z, s) ρ := ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸ Metric.isOpen_ball
  rw [← hUdef] at hU2 hyb hGb
  obtain ⟨K, hKdef⟩ : ∃ K, K = Q * V ^ (bb + e + 4) := ⟨_, rfl⟩
  have hKM : K ^ N = Q ^ N * V ^ ((bb + e + 4) * N) := by
    rw [hKdef, dcaps_pow hV0.le]
  rw [← hKM]
  obtain ⟨h36, h12288, h3V, hVK, hVe, hAK, hKm, hKe⟩ :=
    dcaps_K (m := 0) (e := e) hA₀ hbb hV (K := K) (by rw [hKdef, hQ])
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hl2 : (l : ℝ) ^ 2 ≤ K := hlV.trans hVK
  have hl : (l : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact (le_self_pow₀ h1 two_ne_zero).trans hl2
  have hyK : ∀ a, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).y a) 1 := fun a =>
    dcaps_up (hyb a) (mul_nonneg (zero_le_one.trans hA₀) (Real.rpow_nonneg hV0.le _)) hAK hK1
      le_rfl
  have hGK : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1 := fun a b =>
    dcaps_up (hGb a b) (mul_nonneg (zero_le_one.trans hA₀) (Real.rpow_nonneg hV0.le _)) hAK hK1
      le_rfl
  have hy0 : ∀ p ∈ U, ∀ a, 0 < (stateData' H0 E γ p).y a := fun p hp => (hU2 p hp).2
  have h2 : ∀ p ∈ U, -1 ≤ p.2 := fun p hp => (hU2 p hp).1
  have hfl0 : 0 < fl := lt_of_lt_of_le (pow_pos (by positivity) _) hfl
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hflat : IsLip (l := l) (fun _ => 0) := by
    intro x y
    rw [sub_self, abs_zero]
    exact Nat.cast_nonneg _
  -- the columns
  obtain ⟨σ, hσ⟩ : ∃ σ : ι → ℝ, σ = fun i => ∑ y, |X y i| := ⟨_, rfl⟩
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ι → Site l → ℝ, ξ = fun i y => X y i / σ i := ⟨_, rfl⟩
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => by
    rw [hσ]
    exact Finset.sum_nonneg fun y _ => abs_nonneg _
  have hξ : ∀ i, ∑ y, |ξ i y| ≤ 1 := fun i => by
    rw [hξdef, hσ]
    exact (dcaps_col X i).1
  have hcol : ∀ i, colC X i = ((σ i : ℝ) : ℂ) • fun y => ((ξ i y : ℝ) : ℂ) := fun i => by
    rw [hξdef, hσ]
    exact (dcaps_col X i).2
  have hw : ∑ i, σ i ^ 2 ≤ K := by
    have e2 : firstSq X = ∑ i, σ i ^ 2 := by
      rw [hσ]
      rfl
    exact e2 ▸ hX.trans hVe
  obtain ⟨S, hSdef⟩ : ∃ S : ι → (Site l → ℝ) × ℝ → ℝ, S = fun i p =>
      Real.sqrt (outF (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ)) + fl ^ 2) :=
    ⟨_, rfl⟩
  have hS : ∀ i, derivCaps_bnd U K (S i) (10 * e + 80) ∧ ∀ p ∈ U, fl ≤ S i p := by
    intro i
    have h1 := dcaps_S hU hγ hγ1 (m := 0) (e := e) hV hfl hfl1 h3V h36 hKm hKe hl hl2 h2 hy0 hGK
      hflat le_rfl (hξ i)
    rw [show 12 * 0 + 10 * e + 80 = 10 * e + 80 by ring] at h1
    rw [hSdef]
    exact h1
  have hNc : ∀ i, derivCaps_bnd U K (fun p => outN (stateData' H0 E γ p) (fun _ => 0) 0 false
      (fun y => (ξ i y : ℂ))) 12 := fun i =>
    dcaps_N hU hγ hγ1 (m := 0) h36 hKm hKe hl hl2 h2 hy0 hyK hGK hflat le_rfl (hξ i)
  have hFc := fun i => dcaps_F hU hγ hγ1 (m := 0) h36 hKm hKe hl hl2 h2 hy0 hGK hflat le_rfl (hξ i)
  have hPc : ∀ i k, derivCaps_bnd U K (fun p => srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false
      (fun y => (ξ i y : ℂ)) (fun y => (ξ k y : ℂ))) 3 := fun i k =>
    dcaps_P hU hγ hγ1 (m := 0) h36 hKm hl h2 hGK hflat le_rfl (hξ i) (hξ k)
  -- the two sums
  have hsumN : derivCaps_bnd U K
      (fun p => sumN (stateData' H0 E γ p) (fun _ => 0) 0 X) 13 := by
    refine dcaps_congr (dcaps_wsum hU (fun i => sq_nonneg (σ i)) hK0 hw hNc) fun p hp => ?_
    have hβ : 0 ≤ (stateData' H0 E γ p).β := by
      rw [(dcaps_state H0 E γ p).2, remVar]
      positivity
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcol i, dcaps_outN _ hβ (fun a => (hy0 p hp a).le),
      dcaps_outN _ hβ (fun a => (hy0 p hp a).le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ0 i)]
    ring
  have houtF : ∀ p ∈ U, ∀ i, outF (stateData' H0 E γ p) (fun _ => 0) 0 false (colC X i) =
      σ i ^ 4 * outF (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ)) := by
    intro p hp i
    have hm : 0 < (stateData' H0 E γ p).m := by
      rw [(dcaps_state H0 E γ p).1]
      positivity
    have hβ : 0 < (stateData' H0 E γ p).β := by
      rw [(dcaps_state H0 E γ p).2, remVar]
      positivity
    rw [hcol i, dcaps_outF _ hm hβ (hy0 p hp), dcaps_outF _ hm hβ (hy0 p hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ0 i)]
    ring
  have hsumSe : derivCaps_bnd U K
      (fun p => sumSe fl (stateData' H0 E γ p) (fun _ => 0) 0 X) (1 + (10 * e + 80)) := by
    refine dcaps_congr (dcaps_wsum hU (fun i => sq_nonneg (σ i)) hK0 hw fun i => (hS i).1)
      fun p hp => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hF0 := (hFc i).2 p hp
    have e2 : (∑ y, |X y i|) = σ i := by rw [hσ]
    have e3 : σ i ^ 4 * outF (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ)) +
        (fl * σ i ^ 2) ^ 2 = σ i ^ 4 *
          (outF (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ)) + fl ^ 2) := by
      ring
    rw [houtF p hp i, e2, e3, Real.sqrt_mul (pow_nonneg (hσ0 i) 4), hSdef,
      show σ i ^ 4 = (σ i ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  -- the denominator
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = 1 / (3 * V) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμdef]
    positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμdef, div_le_one (by positivity)]
    linarith
  have hμh : μ ≤ h := hμdef ▸ hh
  have hμK : 6 / μ ^ 5 ≤ K ^ 6 := by
    have e2 : 6 / μ ^ 5 = 6 * (3 * V) ^ 5 := by
      rw [hμdef, one_div, inv_pow, div_inv_eq_mul]
    rw [e2, pow_succ' K 5]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h3V 5)
      (pow_nonneg (by positivity) _) hK0
  have hNpos : ∀ p ∈ U, 0 ≤ sumN (stateData' H0 E γ p) (fun _ => 0) 0 X := by
    intro p _
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hBlow : ∀ p ∈ U, μ ≤ sumN (stateData' H0 E γ p) (fun _ => 0) 0 X + h := fun p hp =>
    hμh.trans (le_add_of_nonneg_left (hNpos p hp))
  have hmaps : Set.MapsTo (fun p => sumN (stateData' H0 E γ p) (fun _ => 0) 0 X) U
      {t : ℝ | 0 < t + h} := fun p hp => lt_of_lt_of_le hμ (hBlow p hp)
  have hopen : IsOpen {t : ℝ | 0 < t + h} :=
    isOpen_lt continuous_const (continuous_id.add continuous_const)
  have hshift : ContDiffOn ℝ 3 (fun t : ℝ => t + h) {t : ℝ | 0 < t + h} :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hinv : ContDiffOn ℝ 3 (fun t : ℝ => (t + h)⁻¹) {t : ℝ | 0 < t + h} :=
    hshift.inv fun t (ht : 0 < t + h) => ht.ne'
  have hlog : ContDiffOn ℝ 3 (fun t : ℝ => Real.log (t + h)) {t : ℝ | 0 < t + h} :=
    hshift.log fun t (ht : 0 < t + h) => ht.ne'
  have hC6 : 0 ≤ 6 / μ ^ 5 := div_nonneg (by norm_num) (pow_nonneg hμ.le 5)
  have h6C : ∀ n : ℕ, 6 * (6 / μ ^ 5) * (K ^ n) ^ 3 ≤ K ^ (7 + 3 * n) := by
    intro n
    have h1 : 6 * (6 / μ ^ 5) * (K ^ n) ^ 3 ≤ K * K ^ 6 * (K ^ n) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hμK hC6 hK0)
        (pow_nonneg (pow_nonneg hK0 _) _)
    refine h1.trans_eq ?_
    rw [← pow_mul, ← pow_succ', ← pow_add, mul_comm n 3]
  have hdinv : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun t : ℝ => (t + h)⁻¹)
      (sumN (stateData' H0 E γ p) (fun _ => 0) 0 X)‖ ≤ 6 / μ ^ 5 := by
    intro p hp i _ hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_add_const i (Inv.inv : ℝ → ℝ) h]
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact dcaps_dinv hμ hμ1 (hBlow p hp) hi
  have hdlog : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.log (t + h))
      (sumN (stateData' H0 E γ p) (fun _ => 0) 0 X)‖ ≤ 6 / μ ^ 5 := by
    intro p hp i hi1 hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const i Real.log h]
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact dcaps_dlog hμ hμ1 (hBlow p hp) hi1 hi
  have hrinv : derivCaps_bnd U K
      (fun p => (sumN (stateData' H0 E γ p) (fun _ => 0) 0 X + h)⁻¹) (7 + 3 * 13) := by
    refine dcaps_compB hU hK1 hsumN hopen hinv hmaps hC6 hdinv (fun p hp => ?_) (h6C 13)
    have h1 : 0 < sumN (stateData' H0 E γ p) (fun _ => 0) 0 X + h := lt_of_lt_of_le hμ (hBlow p hp)
    rw [Real.norm_of_nonneg (inv_nonneg.2 h1.le)]
    have h3 := inv_anti₀ hμ (hBlow p hp)
    rw [hμdef, one_div, inv_inv] at h3
    exact (h3.trans h3V).trans (le_self_pow₀ hK1 (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the ratio
    have h1 := dcaps_mul hU (by linarith) hsumSe hrinv
    have h3 : derivCaps_bnd (Metric.ball (Z, s) ρ) K
        (fun p => ratioS fl h X (stateData' H0 E γ p)) (1 + (10 * e + 80) + (7 + 3 * 13) + 1) := by
      rw [← hUdef]
      refine dcaps_congr h1 fun p _ => ?_
      simp only [ratioS, div_eq_mul_inv]
    exact dcaps_jointB h3 hr (pow_le_pow_right₀ hK1 (by omega))
  · -- the logarithm
    have h1 : ContDiffOn ℝ 3 (fun p => logN h X (stateData' H0 E γ p)) U :=
      hlog.comp hsumN.1 hmaps
    have h3 : ∀ p ∈ U, ∀ i, 1 ≤ i → i ≤ 3 →
        ‖iteratedFDerivWithin ℝ i (fun p => logN h X (stateData' H0 E γ p)) U p‖ ≤
          K ^ (7 + 3 * 13) := by
      intro p hp i hi1 hi
      have h4 : (1 : ℝ) ≤ K ^ 13 := one_le_pow₀ hK1
      exact (dcaps_comp hU hopen hlog hsumN.1 hmaps hp hC6 (hdlog p hp) h4
        (fun j hj1 hj => (hsumN.2 p hp j hj).trans (le_self_pow₀ h4 (by omega))) hi1 hi).trans
        (h6C 13)
    rw [hUdef] at h1 h3
    exact dcaps_joint h1 h3 hr (pow_le_pow_right₀ hK1 (by omega))
  · -- the diagonal root
    obtain ⟨t, ht⟩ : ∃ t : ι → (Site l → ℝ) × ℝ → ℝ, t = fun i p =>
        Real.sqrt (‖gramMat (stateData' H0 E γ p) X i i - A i i‖ ^ 2 +
          outF (stateData' H0 E γ p) (fun _ => 0) 0 false (colC X i) +
          (fl * (∑ y, |X y i|) ^ 2) ^ 2) := ⟨_, rfl⟩
    have hsum : (fun p => diagRoot fl X A (stateData' H0 E γ p)) = fun p => ∑ i, t i p := by
      funext p
      rw [ht]
      rfl
    have hgram : ∀ p i, gramMat (stateData' H0 E γ p) X i i = ((σ i * σ i : ℝ) : ℂ) *
        srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ))
          (fun y => (ξ i y : ℂ)) := by
      intro p i
      change srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false (colC X i) (colC X i) = _
      rw [hcol i, dcaps_pair_smul]
    have htb : ∀ i, ContDiffOn ℝ 3 (t i) U ∧ ∀ p ∈ U, ∀ n, 1 ≤ n → n ≤ 3 →
        ‖iteratedFDerivWithin ℝ n (t i) U p‖ ≤ σ i ^ 2 * K ^ (65 * e + 500) := by
      intro i
      have e2 : (∑ y, |X y i|) = σ i := by rw [hσ]
      rcases (hσ0 i).eq_or_lt with h00 | h00
      · have hc : Set.EqOn (t i) (fun _ => ‖A i i‖) U := by
          intro p hp
          have h1 : outF (stateData' H0 E γ p) (fun _ => 0) 0 false (colC X i) = 0 := by
            rw [houtF p hp i, ← h00]
            ring
          rw [ht]
          change Real.sqrt _ = _
          rw [hgram p i, h1, e2, ← h00]
          simp
        refine ⟨contDiffOn_const.congr hc, fun p hp n hn1 _ => ?_⟩
        rw [iteratedFDerivWithin_congr hc hp,
          iteratedFDerivWithin_const_of_ne (by omega : n ≠ 0) ‖A i i‖ U]
        rw [Pi.zero_apply, norm_zero]
        exact mul_nonneg (sq_nonneg _) (pow_nonneg hK0 _)
      · obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = A i i / ((σ i * σ i : ℝ) : ℂ) := ⟨_, rfl⟩
        obtain ⟨P, hP⟩ : ∃ P : (Site l → ℝ) × ℝ → ℂ, P = fun p =>
            srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ))
              (fun y => (ξ i y : ℂ)) := ⟨_, rfl⟩
        have hPb : derivCaps_bnd U K P 3 := hP ▸ hPc i i
        obtain ⟨L1, hL1⟩ : ∃ L : ℂ →L[ℝ] WithLp 2 (ℂ × ℝ), L =
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm :
              (ℂ × ℝ) →L[ℝ] WithLp 2 (ℂ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) := ⟨_, rfl⟩
        obtain ⟨L2, hL2⟩ : ∃ L : ℝ →L[ℝ] WithLp 2 (ℂ × ℝ), L =
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm :
              (ℂ × ℝ) →L[ℝ] WithLp 2 (ℂ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℂ ℝ) := ⟨_, rfl⟩
        have hv : ∀ (z : ℂ) (x : ℝ), L1 z + L2 x = WithLp.toLp 2 (z, x) := by
          intro z x
          have h1 : (z, (0 : ℝ)) + ((0 : ℂ), x) = (z, x) := by simp
          rw [hL1, hL2, ← h1, WithLp.toLp_add]
          rfl
        have hL1n : ‖L1‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
          have e4 : L1 z = WithLp.toLp 2 (z, (0 : ℝ)) := by
            rw [← hv z 0, map_zero, add_zero]
          rw [e4, WithLp.prod_norm_eq_of_L2, one_mul]
          simp [Real.sqrt_sq (norm_nonneg z)]
        have hL2n : ‖L2‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
          have e4 : L2 x = WithLp.toLp 2 ((0 : ℂ), x) := by
            rw [← hv 0 x, map_zero, zero_add]
          rw [e4, WithLp.prod_norm_eq_of_L2, one_mul]
          simp [Real.sqrt_sq_eq_abs]
        obtain ⟨v, hvdef⟩ : ∃ v : (Site l → ℝ) × ℝ → WithLp 2 (ℂ × ℝ),
            v = fun p => L1 (P p - cc) + L2 (S i p) := ⟨_, rfl⟩
        have hPcd : ContDiffOn ℝ 3 (fun p => P p - cc) U := hPb.1.sub contDiffOn_const
        have hv1 : ContDiffOn ℝ 3 (fun p => L1 (P p - cc)) U := L1.contDiff.comp_contDiffOn hPcd
        have hv2 : ContDiffOn ℝ 3 (fun p => L2 (S i p)) U := L2.contDiff.comp_contDiffOn (hS i).1.1
        have hvcd : ContDiffOn ℝ 3 v U := hvdef ▸ hv1.add hv2
        have hvlow : ∀ p ∈ U, fl ≤ ‖v p‖ := by
          intro p hp
          have e4 : v p = WithLp.toLp 2 (P p - cc, S i p) := by
            rw [hvdef]
            exact hv _ _
          rw [e4, WithLp.prod_norm_eq_of_L2]
          refine ((hS i).2 p hp).trans (Real.le_sqrt_of_sq_le ?_)
          change S i p ^ 2 ≤ ‖P p - cc‖ ^ 2 + ‖S i p‖ ^ 2
          rw [Real.norm_eq_abs, sq_abs]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have hvd : ∀ p ∈ U, ∀ n, 1 ≤ n → n ≤ 3 →
            ‖iteratedFDerivWithin ℝ n v U p‖ ≤ K ^ (10 * e + 81) := by
          intro p hp n hn1 hn
          have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
          have e4 : v = (fun p => L1 (P p - cc)) + fun p => L2 (S i p) := by
            rw [hvdef]
            rfl
          rw [e4, iteratedFDerivWithin_add_apply ((hv1 p hp).of_le hn') ((hv2 p hp).of_le hn')
            hU.uniqueDiffOn hp]
          have hPd : ‖iteratedFDerivWithin ℝ n (fun p => P p - cc) U p‖ ≤ K ^ 3 := by
            have e5 : (fun p => P p - cc) = P - fun _ => cc := rfl
            rw [e5, iteratedFDerivWithin_sub_apply ((hPb.1 p hp).of_le hn') contDiffWithinAt_const
              hU.uniqueDiffOn hp, iteratedFDerivWithin_const_of_ne (by omega : n ≠ 0) cc U,
              Pi.zero_apply, sub_zero]
            exact hPb.2 p hp n hn
          have h1 : ‖iteratedFDerivWithin ℝ n (fun p => L1 (P p - cc)) U p‖ ≤ K ^ 3 := by
            refine (L1.norm_iteratedFDerivWithin_comp_left (hPcd p hp) hU.uniqueDiffOn hp
              hn').trans ?_
            exact (mul_le_mul hL1n hPd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have h3 : ‖iteratedFDerivWithin ℝ n (fun p => L2 (S i p)) U p‖ ≤ K ^ (10 * e + 80) := by
            refine (L2.norm_iteratedFDerivWithin_comp_left ((hS i).1.1 p hp) hU.uniqueDiffOn hp
              hn').trans ?_
            exact (mul_le_mul hL2n ((hS i).1.2 p hp n hn) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)
          refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans ?_)
          have h4 : K ^ 3 ≤ K ^ (10 * e + 80) := pow_le_pow_right₀ hK1 (by omega)
          rw [show 10 * e + 81 = (10 * e + 80) + 1 by ring, pow_succ' K (10 * e + 80)]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ K by linarith)
            (pow_nonneg hK0 _))
          linarith
        obtain ⟨hncd, hnd⟩ := dcaps_norm hU hvcd (D := K ^ (10 * e + 81)) (μ := fl)
          (one_le_pow₀ hK1) hfl0 hfl1 hvlow hvd
        have hc : Set.EqOn (t i) (σ i ^ 2 • fun p => ‖v p‖) U := by
          intro p hp
          have hF0 := (hFc i).2 p hp
          have hSsq : S i p ^ 2 = outF (stateData' H0 E γ p) (fun _ => 0) 0 false
              (fun y => (ξ i y : ℂ)) + fl ^ 2 := by
            rw [hSdef]
            exact Real.sq_sqrt (add_nonneg hF0 (sq_nonneg _))
          have e4 : v p = WithLp.toLp 2 (P p - cc, S i p) := by
            rw [hvdef]
            exact hv _ _
          have hσσ : ((σ i * σ i : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (mul_ne_zero h00.ne' h00.ne')
          have e5 : ((σ i * σ i : ℝ) : ℂ) * P p - A i i =
              ((σ i * σ i : ℝ) : ℂ) * (P p - cc) := by
            rw [hcc, mul_sub, mul_div_cancel₀ _ hσσ]
          have e6 : ‖((σ i * σ i : ℝ) : ℂ) * (P p - cc)‖ = σ i ^ 2 * ‖P p - cc‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hσ0 i) (hσ0 i)), sq]
          have e7 : (σ i ^ 2 * ‖P p - cc‖) ^ 2 + σ i ^ 4 * outF (stateData' H0 E γ p)
              (fun _ => 0) 0 false (fun y => (ξ i y : ℂ)) + (fl * σ i ^ 2) ^ 2 =
              (σ i ^ 2) ^ 2 * (‖P p - cc‖ ^ 2 + S i p ^ 2) := by
            rw [hSsq]
            ring
          have eP : srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ))
              (fun y => (ξ i y : ℂ)) = P p := by rw [hP]
          rw [ht]
          change Real.sqrt _ = σ i ^ 2 * ‖v p‖
          rw [hgram p i, eP, houtF p hp i, e2, e5, e6, e7, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (sq_nonneg _), e4, WithLp.prod_norm_eq_of_L2]
          change _ = σ i ^ 2 * Real.sqrt (‖P p - cc‖ ^ 2 + ‖S i p‖ ^ 2)
          rw [Real.norm_eq_abs (S i p), sq_abs]
        refine ⟨(hncd.const_smul (σ i ^ 2)).congr hc, fun p hp n hn1 hn => ?_⟩
        have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
        rw [iteratedFDerivWithin_congr hc hp, iteratedFDerivWithin_const_smul_apply
          ((hncd p hp).of_le hn') hU.uniqueDiffOn hp, norm_smul,
          Real.norm_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((hnd p hp n hn1 hn).trans ?_) (sq_nonneg _)
        have hflK : (fl ^ 5)⁻¹ ≤ K ^ (5 * e + 10) := by
          have h1 : (1 / K) ^ (e + 2) ≤ fl := (pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (by positivity) h3V) _).trans hfl
          have h3 := inv_anti₀ (pow_pos (one_div_pos.2 (lt_of_lt_of_le one_pos hK1)) _) h1
          rw [one_div, inv_pow, inv_inv] at h3
          rw [← inv_pow, show 5 * e + 10 = (e + 2) * 5 by ring, pow_mul]
          exact pow_le_pow_left₀ (inv_nonneg.2 hfl0.le) h3 5
        rw [div_eq_mul_inv]
        have h4 : 12288 * (K ^ (10 * e + 81)) ^ 6 * (fl ^ 5)⁻¹ ≤
            K * (K ^ (10 * e + 81)) ^ 6 * K ^ (5 * e + 10) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h12288 (pow_nonneg (pow_nonneg hK0 _) _)) hflK
            (inv_nonneg.2 (pow_nonneg hfl0.le 5))
            (mul_nonneg hK0 (pow_nonneg (pow_nonneg hK0 _) _))
        refine h4.trans ?_
        rw [← pow_mul, ← pow_succ', ← pow_add]
        exact pow_le_pow_right₀ hK1 (by omega)
    have h1 : ContDiffOn ℝ 3 (fun p => diagRoot fl X A (stateData' H0 E γ p)) U := by
      rw [hsum]
      exact ContDiffOn.sum fun i _ => (htb i).1
    have h3 : ∀ p ∈ U, ∀ n, 1 ≤ n → n ≤ 3 →
        ‖iteratedFDerivWithin ℝ n (fun p => diagRoot fl X A (stateData' H0 E γ p)) U p‖ ≤
          K ^ (65 * e + 501) := by
      intro p hp n hn1 hn
      rw [hsum]
      refine (dcaps_sumD hU (fun i => (htb i).1) hn hp fun i => (htb i).2 p hp n hn1 hn).trans ?_
      rw [← Finset.sum_mul, show 65 * e + 501 = (65 * e + 500) + 1 by ring,
        pow_succ' K (65 * e + 500)]
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg hK0 _)
    rw [hUdef] at h1 h3
    exact dcaps_joint h1 h3 hr (pow_le_pow_right₀ hK1 (by omega))
  · -- the Hilbert–Schmidt root
    obtain ⟨P, hP⟩ : ∃ P : ι → ι → (Site l → ℝ) × ℝ → ℂ, P = fun i k p =>
        srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false (fun y => (ξ i y : ℂ))
          (fun y => (ξ k y : ℂ)) := ⟨_, rfl⟩
    have hPb : ∀ i k, derivCaps_bnd U K (P i k) 3 := fun i k => by
      rw [hP]
      exact hPc i k
    obtain ⟨f, hf⟩ : ∃ f : Option (ι × ι) → (Site l → ℝ) × ℝ → ℂ, f = fun o p =>
        o.elim (τ : ℂ) (fun ik => ((σ ik.1 * σ ik.2 : ℝ) : ℂ) * P ik.1 ik.2 p - A ik.1 ik.2) :=
      ⟨_, rfl⟩
    have hf0 : f none = fun _ => (τ : ℂ) := by
      rw [hf]
      rfl
    have hfs : ∀ ik : ι × ι, f (some ik) = fun p =>
        ContinuousLinearMap.mul ℝ ℂ ((σ ik.1 * σ ik.2 : ℝ) : ℂ) (P ik.1 ik.2 p) - A ik.1 ik.2 := by
      intro ik
      rw [hf]
      rfl
    have hfcd : ∀ o, ContDiffOn ℝ 3 (f o) U := by
      intro o
      cases o with
      | none =>
        rw [hf0]
        exact contDiffOn_const
      | some ik =>
        rw [hfs]
        exact ((ContinuousLinearMap.mul ℝ ℂ _).contDiff.comp_contDiffOn (hPb _ _).1).sub
          contDiffOn_const
    obtain ⟨v, hv⟩ : ∃ v : (Site l → ℝ) × ℝ → PiLp 2 (fun _ : Option (ι × ι) => ℂ),
        v = fun p => WithLp.toLp 2 fun o => f o p := ⟨_, rfl⟩
    have hvn : ∀ p, ‖v p‖ = Real.sqrt (τ ^ 2 + ∑ ik : ι × ι,
        ‖((σ ik.1 * σ ik.2 : ℝ) : ℂ) * P ik.1 ik.2 p - A ik.1 ik.2‖ ^ 2) := by
      intro p
      rw [PiLp.norm_eq_of_L2, Fintype.sum_option, hv, hf]
      change Real.sqrt (‖(τ : ℂ)‖ ^ 2 + _) = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl
    have hev : (fun p => hsRoot τ X A (stateData' H0 E γ p)) = fun p => ‖v p‖ := by
      funext p
      rw [hvn p, add_comm (τ ^ 2)]
      unfold hsRoot hsSq
      rw [Fintype.sum_prod_type]
      refine congrArg (fun x => Real.sqrt (x + τ ^ 2)) ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      have e2 : gramMat (stateData' H0 E γ p) X i k =
          ((σ i * σ k : ℝ) : ℂ) * P i k p := by
        change srcPair (stateData' H0 E γ p) (fun _ => 0) 0 false (colC X i) (colC X k) = _
        rw [hcol i, hcol k, dcaps_pair_smul, hP]
      rw [Matrix.sub_apply, e2]
    have hvlow : ∀ p ∈ U, μ ≤ ‖v p‖ := by
      intro p _
      rw [hvn p]
      refine (hμdef ▸ hτ).trans (Real.le_sqrt_of_sq_le ?_)
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hfd : ∀ p ∈ U, ∀ n, 1 ≤ n → n ≤ 3 → ∀ o, ‖iteratedFDerivWithin ℝ n (f o) U p‖ ≤
        o.elim 0 (fun ik => σ ik.1 * σ ik.2 * K ^ 3) := by
      intro p hp n hn1 hn o
      have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
      cases o with
      | none =>
        rw [hf0, iteratedFDerivWithin_const_of_ne (by omega : n ≠ 0) (τ : ℂ) U, Pi.zero_apply,
          norm_zero]
        exact le_rfl
      | some ik =>
        have h1 : ContDiffOn ℝ 3 (fun p => ContinuousLinearMap.mul ℝ ℂ
            ((σ ik.1 * σ ik.2 : ℝ) : ℂ) (P ik.1 ik.2 p)) U :=
          (ContinuousLinearMap.mul ℝ ℂ _).contDiff.comp_contDiffOn (hPb _ _).1
        have e5 : f (some ik) = (fun p => ContinuousLinearMap.mul ℝ ℂ
            ((σ ik.1 * σ ik.2 : ℝ) : ℂ) (P ik.1 ik.2 p)) - fun _ => A ik.1 ik.2 := by
          rw [hfs]
          rfl
        rw [e5, iteratedFDerivWithin_sub_apply ((h1 p hp).of_le hn') contDiffWithinAt_const
          hU.uniqueDiffOn hp,
          iteratedFDerivWithin_const_of_ne (by omega : n ≠ 0) (A ik.1 ik.2) U, Pi.zero_apply,
          sub_zero]
        refine ((ContinuousLinearMap.mul ℝ ℂ _).norm_iteratedFDerivWithin_comp_left
          ((hPb _ _).1 p hp) hU.uniqueDiffOn hp hn').trans ?_
        refine mul_le_mul ?_ ((hPb _ _).2 p hp n hn) (norm_nonneg _)
          (mul_nonneg (hσ0 _) (hσ0 _))
        refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hσ0 _) (hσ0 _))]
    have hvcd : ContDiffOn ℝ 3 v U := by
      have e : v = (PiLp.continuousLinearEquiv 2 ℝ fun _ : Option (ι × ι) => ℂ).symm ∘
          fun p o => f o p := by
        rw [hv]
        rfl
      rw [e]
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Option (ι × ι) => ℂ).symm.contDiff
        |>.comp_contDiffOn (contDiffOn_pi.2 hfcd)
    have hvd : ∀ p ∈ U, ∀ n, 1 ≤ n → n ≤ 3 → ‖iteratedFDerivWithin ℝ n v U p‖ ≤ K ^ 4 := by
      intro p hp n hn1 hn
      rw [hv]
      refine (dcaps_vec hU hfcd hp hn (hfd p hp n hn1 hn)).2.trans ?_
      have e2 : ∑ o : Option (ι × ι), (o.elim 0 (fun ik => σ ik.1 * σ ik.2 * K ^ 3)) ^ 2 =
          (K ^ 3 * ∑ i, σ i ^ 2) ^ 2 := by
        rw [Fintype.sum_option]
        change (0 : ℝ) ^ 2 + ∑ ik : ι × ι, (σ ik.1 * σ ik.2 * K ^ 3) ^ 2 = _
        rw [Fintype.sum_prod_type, mul_pow, sq (∑ i, σ i ^ 2), Finset.sum_mul_sum,
          zero_pow two_ne_zero, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e2, Real.sqrt_sq (mul_nonneg (pow_nonneg hK0 _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)), pow_succ K 3]
      exact mul_le_mul_of_nonneg_left hw (pow_nonneg hK0 _)
    obtain ⟨hncd, hnd⟩ := dcaps_norm hU hvcd (D := K ^ 4) (μ := μ) (one_le_pow₀ hK1) hμ hμ1
      hvlow hvd
    have h3 : ∀ p ∈ U, ∀ n, 1 ≤ n → n ≤ 3 →
        ‖iteratedFDerivWithin ℝ n (fun p => ‖v p‖) U p‖ ≤ K ^ 31 := by
      intro p hp n hn1 hn
      refine (hnd p hp n hn1 hn).trans ?_
      have h4 : (μ ^ 5)⁻¹ ≤ K ^ 6 := by
        refine le_trans ?_ hμK
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg hμ.le 5)) (by norm_num)
      rw [div_eq_mul_inv]
      have h5 : 12288 * (K ^ 4) ^ 6 * (μ ^ 5)⁻¹ ≤ K * (K ^ 4) ^ 6 * K ^ 6 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h12288 (pow_nonneg (pow_nonneg hK0 _) _)) h4
          (inv_nonneg.2 (pow_nonneg hμ.le 5)) (mul_nonneg hK0 (pow_nonneg (pow_nonneg hK0 _) _))
      refine h5.trans ?_
      rw [← pow_mul, ← pow_succ', ← pow_add]
    rw [hev]
    rw [hUdef] at hncd h3
    exact dcaps_joint hncd h3 hr (pow_le_pow_right₀ hK1 (by omega))

/-- The caps of `N_j/H`, `S_j/H` and `‖A_j(Y, X)‖²/H²` of §37.3 [sub:discard-3] at a capped point,
for `H = κ₀(uβ_s)^λ + h`, `κ₀ ≤ (3V)^{C_r}`, `h ≥ (3V)⁻¹` and a floor `fl` with
`(3V)^{−(e+2)} ≤ fl ≤ 1`; the numbers of columns of `X` and `Y` do not enter. -/
theorem high_caps (q : ℝ) (hq : 0 ≤ q ∧ q < 1) (aH Cr : ℝ) (hCr : 0 ≤ Cr) (m e : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ a₀ a₂ C : ℝ, ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ)
      (E γ V s : ℝ) (Z : Site l → ℝ), BaseMat H0 aH V → |E| ≤ 4 → 0 < γ → γ ≤ 1 → 1 ≤ V →
      1 / γ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ s → s ≤ 1 + Real.log V → CappedPt H0 E γ q V Z s →
      ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (Y : Matrix (Site l) κ ℝ) (X : Matrix (Site l) ι ℝ)
        (φ : Site l → ℝ) (j : ℕ) (fl h κ₀ lam : ℝ), IsLip φ → j ≤ m →
        firstSq X ≤ V ^ e → firstSq Y ≤ V ^ e → (1 / (3 * V)) ^ (e + 2) ≤ fl → fl ≤ 1 →
        1 / (3 * V) ≤ h → 0 < κ₀ → κ₀ ≤ (3 * V) ^ Cr → 0 ≤ lam → lam ≤ 1 →
        JointCap (fun p => sumN (stateData' H0 E γ p) φ j X / compH κ₀ lam h (stateData' H0 E γ p))
          Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => sumSe fl (stateData' H0 E γ p) φ j X /
          compH κ₀ lam h (stateData' H0 E γ p)) Z s (c * V ^ (-a₀)) (C * V ^ a₂) ∧
        JointCap (fun p => hsSq (pairMat (stateData' H0 E γ p) φ j Y X) /
          compH κ₀ lam h (stateData' H0 E γ p) ^ 2) Z s (c * V ^ (-a₀)) (C * V ^ a₂) := by
  obtain ⟨c, hc, a₀, A₀, bb, hA₀, hbb, G⟩ := dcaps_node q hq aH
  obtain ⟨N, hN⟩ : ∃ N, N = 12 * m + 10 * e + 100 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 10 ^ 6 * ((m : ℝ) + 1) ^ 3 * Real.exp ((m : ℝ) + 1) * A₀ :=
    ⟨_, rfl⟩
  refine ⟨c / 2, half_pos hc, a₀, (bb + e + 4) * N, Q ^ N, ?_⟩
  intro l _ H0 E γ V s Z hH hE hγ hγ1 hV hγV hlV h0 hsT hcp κ ι _ _ Y X φ j fl h κ₀ lam hφ hj hX
    hY hfl hfl1 hh hκ₀ _ hlam hlam1
  have hV0 : 0 < V := lt_of_lt_of_le one_pos hV
  obtain ⟨hU2, hyb, hGb⟩ := G l H0 E γ V s Z hH hE hγ hγ1 hV hγV hlV h0 hsT hcp
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c * V ^ (-a₀) := ⟨_, rfl⟩
  rw [← hρ] at hU2 hyb hGb
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hc (Real.rpow_pos_of_pos hV0 _)
  have hr : c / 2 * V ^ (-a₀) < ρ := by
    have e2 : c / 2 * V ^ (-a₀) = ρ / 2 := by
      rw [hρ]
      ring
    rw [e2]
    exact half_lt_self hρ0
  obtain ⟨U, hUdef⟩ : ∃ U, U = Metric.ball (Z, s) ρ := ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸ Metric.isOpen_ball
  rw [← hUdef] at hU2 hyb hGb
  obtain ⟨K, hKdef⟩ : ∃ K, K = Q * V ^ (bb + e + 4) := ⟨_, rfl⟩
  have hKM : K ^ N = Q ^ N * V ^ ((bb + e + 4) * N) := by
    rw [hKdef, dcaps_pow hV0.le]
  rw [← hKM]
  obtain ⟨h36, -, h3V, hVK, hVe, hAK, hKm, hKe⟩ :=
    dcaps_K (m := m) (e := e) hA₀ hbb hV (K := K) (by rw [hKdef, hQ])
  have hK0 : 0 ≤ K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hl2 : (l : ℝ) ^ 2 ≤ K := hlV.trans hVK
  have hl : (l : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
    exact (le_self_pow₀ h1 two_ne_zero).trans hl2
  have hyK : ∀ a, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).y a) 1 := fun a =>
    dcaps_up (hyb a) (mul_nonneg (zero_le_one.trans hA₀) (Real.rpow_nonneg hV0.le _)) hAK hK1
      le_rfl
  have hGK : ∀ a b, derivCaps_bnd U K (fun p => (stateData' H0 E γ p).G a b) 1 := fun a b =>
    dcaps_up (hGb a b) (mul_nonneg (zero_le_one.trans hA₀) (Real.rpow_nonneg hV0.le _)) hAK hK1
      le_rfl
  have hy0 : ∀ p ∈ U, ∀ a, 0 < (stateData' H0 E γ p).y a := fun p hp => (hU2 p hp).2
  have h2 : ∀ p ∈ U, -1 ≤ p.2 := fun p hp => (hU2 p hp).1
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  -- the columns
  obtain ⟨σ, hσ⟩ : ∃ σ : ι → ℝ, σ = fun i => ∑ y, |X y i| := ⟨_, rfl⟩
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ι → Site l → ℝ, ξ = fun i y => X y i / σ i := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : κ → ℝ, τ = fun k => ∑ y, |Y y k| := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : κ → Site l → ℝ, η = fun k y => Y y k / τ k := ⟨_, rfl⟩
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => by
    rw [hσ]
    exact Finset.sum_nonneg fun y _ => abs_nonneg _
  have hξ : ∀ i, ∑ y, |ξ i y| ≤ 1 := fun i => by
    rw [hξdef, hσ]
    exact (dcaps_col X i).1
  have hcol : ∀ i, colC X i = ((σ i : ℝ) : ℂ) • fun y => ((ξ i y : ℝ) : ℂ) := fun i => by
    rw [hξdef, hσ]
    exact (dcaps_col X i).2
  have hη : ∀ k, ∑ y, |η k y| ≤ 1 := fun k => by
    rw [hηdef, hτ]
    exact (dcaps_col Y k).1
  have hrow : ∀ k, colC Y k = ((τ k : ℝ) : ℂ) • fun y => ((η k y : ℝ) : ℂ) := fun k => by
    rw [hηdef, hτ]
    exact (dcaps_col Y k).2
  have e2X : firstSq X = ∑ i, σ i ^ 2 := by
    rw [hσ]
    rfl
  have e2Y : firstSq Y = ∑ k, τ k ^ 2 := by
    rw [hτ]
    rfl
  have hw : ∑ i, σ i ^ 2 ≤ K := e2X ▸ hX.trans hVe
  have hwY : ∑ k, τ k ^ 2 ≤ K := e2Y ▸ hY.trans hVe
  obtain ⟨S, hSdef⟩ : ∃ S : ι → (Site l → ℝ) × ℝ → ℝ, S = fun i p =>
      Real.sqrt (outF (stateData' H0 E γ p) φ j false (fun y => (ξ i y : ℂ)) + fl ^ 2) :=
    ⟨_, rfl⟩
  have hS : ∀ i, derivCaps_bnd U K (S i) (12 * m + 10 * e + 80) := by
    intro i
    rw [hSdef]
    exact (dcaps_S hU hγ hγ1 (m := m) (e := e) hV hfl hfl1 h3V h36 hKm hKe hl hl2 h2 hy0 hGK hφ
      hj (hξ i)).1
  have hNc : ∀ i, derivCaps_bnd U K (fun p => outN (stateData' H0 E γ p) φ j false
      (fun y => (ξ i y : ℂ))) (2 * m + 12) := fun i =>
    dcaps_N hU hγ hγ1 (m := m) h36 hKm hKe hl hl2 h2 hy0 hyK hGK hφ hj (hξ i)
  have hFc := fun i => dcaps_F hU hγ hγ1 (m := m) h36 hKm hKe hl hl2 h2 hy0 hGK hφ hj (hξ i)
  have hPc : ∀ k i, derivCaps_bnd U K (fun p => srcPair (stateData' H0 E γ p) φ j false
      (fun y => (η k y : ℂ)) (fun y => (ξ i y : ℂ))) (m + 3) := fun k i =>
    dcaps_P hU hγ hγ1 (m := m) h36 hKm hl h2 hGK hφ hj (hη k) (hξ i)
  -- the three numerators
  have hsumN : derivCaps_bnd U K (fun p => sumN (stateData' H0 E γ p) φ j X)
      (1 + (2 * m + 12)) := by
    refine dcaps_congr (dcaps_wsum hU (fun i => sq_nonneg (σ i)) hK0 hw hNc) fun p hp => ?_
    have hβ : 0 ≤ (stateData' H0 E γ p).β := by
      rw [(dcaps_state H0 E γ p).2, remVar]
      positivity
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcol i, dcaps_outN _ hβ (fun a => (hy0 p hp a).le),
      dcaps_outN _ hβ (fun a => (hy0 p hp a).le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ0 i)]
    ring
  have hsumSe : derivCaps_bnd U K (fun p => sumSe fl (stateData' H0 E γ p) φ j X)
      (1 + (12 * m + 10 * e + 80)) := by
    refine dcaps_congr (dcaps_wsum hU (fun i => sq_nonneg (σ i)) hK0 hw hS) fun p hp => ?_
    have hm : 0 < (stateData' H0 E γ p).m := by
      rw [(dcaps_state H0 E γ p).1]
      positivity
    have hβ : 0 < (stateData' H0 E γ p).β := by
      rw [(dcaps_state H0 E γ p).2, remVar]
      positivity
    refine Finset.sum_congr rfl fun i _ => ?_
    have hF0 := (hFc i).2 p hp
    have e2 : (∑ y, |X y i|) = σ i := by rw [hσ]
    have e4 : outF (stateData' H0 E γ p) φ j false (colC X i) =
        σ i ^ 4 * outF (stateData' H0 E γ p) φ j false (fun y => (ξ i y : ℂ)) := by
      rw [hcol i, dcaps_outF _ hm hβ (hy0 p hp), dcaps_outF _ hm hβ (hy0 p hp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ0 i)]
      ring
    have e3 : σ i ^ 4 * outF (stateData' H0 E γ p) φ j false (fun y => (ξ i y : ℂ)) +
        (fl * σ i ^ 2) ^ 2 = σ i ^ 4 *
          (outF (stateData' H0 E γ p) φ j false (fun y => (ξ i y : ℂ)) + fl ^ 2) := by
      ring
    rw [e4, e2, e3, Real.sqrt_mul (pow_nonneg (hσ0 i) 4), hSdef,
      show σ i ^ 4 = (σ i ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hhs : derivCaps_bnd U K (fun p => hsSq (pairMat (stateData' H0 E γ p) φ j Y X))
      (2 * m + 9) := by
    have hw2 : ∑ ki : κ × ι, (τ ki.1 * σ ki.2) ^ 2 ≤ K ^ 2 := by
      have e3 : ∑ ki : κ × ι, (τ ki.1 * σ ki.2) ^ 2 = (∑ k, τ k ^ 2) * ∑ i, σ i ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      rw [e3, sq]
      exact mul_le_mul hwY hw (Finset.sum_nonneg fun i _ => sq_nonneg _) hK0
    have hL : ∑ ki : κ × ι, ‖(τ ki.1 * σ ki.2) ^ 2 • ContinuousLinearMap.id ℝ ℝ‖ ≤ K ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun ki _ => ?_) hw2
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) ContinuousLinearMap.norm_id_le
    have h1 := dcaps_lsum hU Finset.univ
      (fun ki : κ × ι => (τ ki.1 * σ ki.2) ^ 2 • ContinuousLinearMap.id ℝ ℝ) hL hK0
      fun ki _ => dcaps_sq hU h36 (hPc ki.1 ki.2)
    refine dcaps_up (dcaps_congr h1 fun p _ => ?_) hK0 le_rfl hK1 (by omega)
    unfold hsSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have e3 : pairMat (stateData' H0 E γ p) φ j Y X k i = ((τ k * σ i : ℝ) : ℂ) *
        srcPair (stateData' H0 E γ p) φ j false (fun y => (η k y : ℂ))
          (fun y => (ξ i y : ℂ)) := by
      change srcPair (stateData' H0 E γ p) φ j false (colC Y k) (colC X i) = _
      rw [hrow k, hcol i, dcaps_pair_smul]
    rw [e3, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  -- the reciprocal of `H`
  obtain ⟨Hf, hHf⟩ : ∃ Hf : (Site l → ℝ) × ℝ → ℝ,
      Hf = fun p => κ₀ * Real.exp (-lam * p.2) + h := ⟨_, rfl⟩
  have hHc : ∀ p, compH κ₀ lam h (stateData' H0 E γ p) = Hf p := by
    intro p
    have e3 : (stateData' H0 E γ p).m * (stateData' H0 E γ p).β = Real.exp (-p.2) := by
      rw [(dcaps_state H0 E γ p).1, (dcaps_state H0 E γ p).2, remVar]
      field_simp
    unfold compH regOf
    rw [e3, ← Real.exp_mul, hHf]
    change κ₀ * Real.exp (-p.2 * lam) + h = κ₀ * Real.exp (-lam * p.2) + h
    rw [show -p.2 * lam = -lam * p.2 by ring]
  have hHpos : ∀ p, 0 < Hf p := fun p => by
    rw [hHf]
    exact add_pos (mul_pos hκ₀ (Real.exp_pos _)) hh0
  have hHcd : ContDiff ℝ 3 Hf := by
    rw [hHf]
    exact (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_snd))).add contDiff_const
  have hHlow : ∀ p, (Hf p)⁻¹ ≤ 3 * V := by
    intro p
    have h1 : 1 / (3 * V) ≤ Hf p := by
      refine hh.trans ?_
      rw [hHf]
      exact le_add_of_nonneg_left (mul_nonneg hκ₀.le (Real.exp_pos _).le)
    have h3 := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (3 * V)) h1
    rwa [one_div, inv_inv] at h3
  have hrinv : derivCaps_bnd U K (fun p => (Hf p)⁻¹) 2 := by
    refine ⟨(hHcd.inv fun p => (hHpos p).ne').contDiffOn, fun p hp i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDerivWithin_zero, Real.norm_of_nonneg (inv_nonneg.2 (hHpos p).le)]
      exact ((hHlow p).trans h3V).trans (le_self_pow₀ hK1 two_ne_zero)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Hf p := ⟨_, rfl⟩
    have hc0 : 0 < c₀ := hc₀ ▸ hHpos p
    obtain ⟨g, hg⟩ : ∃ g : (Site l → ℝ) × ℝ → ℝ, g = c₀⁻¹ • Hf := ⟨_, rfl⟩
    have hgcd : ContDiff ℝ 3 g := hg ▸ hHcd.const_smul c₀⁻¹
    have hgp : g p = 1 := by
      rw [hg, Pi.smul_apply, smul_eq_mul, ← hc₀, inv_mul_cancel₀ hc0.ne']
    have hgpos : Set.MapsTo g Set.univ (Set.Ioi 0) := by
      intro x _
      rw [hg]
      exact mul_pos (inv_pos.2 hc0) (hHpos x)
    have hgd : ∀ k, 1 ≤ k → k ≤ 3 → ‖iteratedFDerivWithin ℝ k g Set.univ p‖ ≤ 1 ^ k := by
      intro k hk1 hk
      have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
      obtain ⟨a, ha⟩ : ∃ a, a = c₀⁻¹ * κ₀ := ⟨_, rfl⟩
      have hex : ContDiff ℝ 3 (fun x : (Site l → ℝ) × ℝ => Real.exp (-lam * x.2)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
      have e3 : g = a • (fun x : (Site l → ℝ) × ℝ => Real.exp (-lam * x.2)) +
          fun _ => c₀⁻¹ * h := by
        funext x
        rw [hg, hHf, ha]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have ha0 : 0 ≤ a := ha ▸ mul_nonneg (inv_nonneg.2 hc0.le) hκ₀.le
      have ha1 : a * Real.exp (-lam * p.2) ≤ 1 := by
        have h1 : κ₀ * Real.exp (-lam * p.2) ≤ c₀ := by
          rw [hc₀, hHf]
          exact le_add_of_nonneg_right hh0.le
        rw [ha, mul_assoc]
        refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc0.le)).trans_eq ?_
        exact inv_mul_cancel₀ hc0.ne'
      rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (Set.mem_univ p), e3,
        iteratedFDeriv_add_apply (f := a • fun x : (Site l → ℝ) × ℝ => Real.exp (-lam * x.2))
          (g := fun _ => c₀⁻¹ * h) ((hex.const_smul a).contDiffAt.of_le hk') contDiffAt_const,
        iteratedFDeriv_const_of_ne (by omega : k ≠ 0) (c₀⁻¹ * h), Pi.zero_apply, add_zero,
        iteratedFDeriv_const_smul_apply (hex.contDiffAt.of_le hk'), norm_smul,
        Real.norm_of_nonneg ha0, one_pow]
      have h1 : |-lam| ^ k ≤ 1 := by
        refine pow_le_one₀ (abs_nonneg _) ?_
        rw [abs_neg, abs_of_nonneg hlam]
        exact hlam1
      refine (mul_le_mul_of_nonneg_left (dcaps_expD (-lam) p hk) ha0).trans ?_
      refine le_trans ?_ ha1
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le h1) ha0
    have hC : ∀ k, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k (Inv.inv : ℝ → ℝ) (g p)‖ ≤ 6 := by
      intro k _ hk
      have h1 := dcaps_dinv (μ := 1) (t := g p) one_pos le_rfl hgp.ge hk
      simpa using h1
    have hinv : ContDiffOn ℝ 3 (Inv.inv : ℝ → ℝ) (Set.Ioi 0) :=
      contDiffOn_id.inv fun x (hx : (0 : ℝ) < x) => hx.ne'
    have hcomp := dcaps_comp isOpen_univ isOpen_Ioi hinv hgcd.contDiffOn hgpos (Set.mem_univ p)
      (by norm_num : (0 : ℝ) ≤ 6) hC le_rfl hgd hi0 hi
    have hfun : (fun x => (Hf x)⁻¹) = c₀⁻¹ • fun x => (g x)⁻¹ := by
      funext x
      rw [Pi.smul_apply, hg, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_inv, inv_inv,
        inv_mul_cancel_left₀ hc0.ne']
    have hgicd : ContDiff ℝ 3 (fun x => (g x)⁻¹) := hgcd.inv fun x => by
      rw [hg]
      exact (mul_pos (inv_pos.2 hc0) (hHpos x)).ne'
    have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_univ (Set.mem_univ p)] at hcomp
    rw [iteratedFDerivWithin_of_isOpen i hU hp, hfun,
      iteratedFDeriv_const_smul_apply (hgicd.contDiffAt.of_le hi'), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hc0.le)]
    refine (mul_le_mul (hc₀ ▸ hHlow p) hcomp (norm_nonneg _) (by positivity)).trans ?_
    rw [sq]
    have h36' : 3 * V * (6 * 6 * 1 ^ 3) = 36 * (3 * V) := by ring
    rw [h36']
    exact mul_le_mul h36 h3V (by positivity) hK0
  refine ⟨?_, ?_, ?_⟩
  · have h1 := dcaps_mul hU (by linarith) hsumN hrinv
    have h3 : derivCaps_bnd (Metric.ball (Z, s) ρ) K (fun p =>
        sumN (stateData' H0 E γ p) φ j X / compH κ₀ lam h (stateData' H0 E γ p))
        (1 + (2 * m + 12) + 2 + 1) := by
      rw [← hUdef]
      refine dcaps_congr h1 fun p _ => ?_
      simp only [hHc, div_eq_mul_inv]
    exact dcaps_jointB h3 hr (pow_le_pow_right₀ hK1 (by omega))
  · have h1 := dcaps_mul hU (by linarith) hsumSe hrinv
    have h3 : derivCaps_bnd (Metric.ball (Z, s) ρ) K (fun p =>
        sumSe fl (stateData' H0 E γ p) φ j X / compH κ₀ lam h (stateData' H0 E γ p))
        (1 + (12 * m + 10 * e + 80) + 2 + 1) := by
      rw [← hUdef]
      refine dcaps_congr h1 fun p _ => ?_
      simp only [hHc, div_eq_mul_inv]
    exact dcaps_jointB h3 hr (pow_le_pow_right₀ hK1 (by omega))
  · have h1 := dcaps_mul hU (by linarith) hhs (dcaps_mul hU (by linarith) hrinv hrinv)
    have h3 : derivCaps_bnd (Metric.ball (Z, s) ρ) K (fun p =>
        hsSq (pairMat (stateData' H0 E γ p) φ j Y X) /
          compH κ₀ lam h (stateData' H0 E γ p) ^ 2) (2 * m + 9 + (2 + 2 + 1) + 1) := by
      rw [← hUdef]
      refine dcaps_congr h1 fun p _ => ?_
      simp only [hHc, div_eq_mul_inv, sq, mul_inv]
    exact dcaps_jointB h3 hr (pow_le_pow_right₀ hK1 (by omega))

/-- The sums and the tested variables are Borel in the state, the maps and the subtracted matrix,
for every number of columns; the first exits of §37 are first nodes of finitely many of them. -/
theorem disc_measurable {l : ℕ} [NeZero l] {α : Type*} [MeasurableSpace α] {d : α → RespData l}
    (hm : Measurable fun a => (d a).m) (hβ : Measurable fun a => (d a).β)
    (hG : Measurable fun a => (d a).G) (hν : Measurable fun a => (d a).ν) (φ : Site l → ℝ) (j : ℕ)
    {κ ι : Type} [Fintype κ] [Fintype ι] {Y : α → Matrix (Site l) κ ℝ}
    {X : α → Matrix (Site l) ι ℝ} {A : α → Matrix ι ι ℂ} (hY : Measurable Y) (hX : Measurable X)
    (hA : Measurable A) (fl τ κ₀ lam h : ℝ) :
    (Measurable fun a => firstSq (X a)) ∧ (Measurable fun a => sumN (d a) φ j (X a)) ∧
      (Measurable fun a => sumS (d a) φ j (X a)) ∧
      (Measurable fun a => sumSe fl (d a) φ j (X a)) ∧
      (Measurable fun a => pairMat (d a) φ j (Y a) (X a)) ∧
      (Measurable fun a => hsSq (pairMat (d a) φ j (Y a) (X a))) ∧
      (Measurable fun a => diagRoot fl (X a) (A a) (d a)) ∧
      (Measurable fun a => hsRoot τ (X a) (A a) (d a)) ∧
      Measurable fun a => compH κ₀ lam h (d a) := by
  have hh : Measurable fun a => (d a).h := hβ.div hm
  have hy : ∀ x, Measurable fun a => (d a).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hmass : ∀ x, Measurable fun a => (d a).mass x := fun x => hh.mul ((hy x).pow_const 2)
  have hGe : ∀ x z, Measurable fun a => (d a).G x z := fun x z => hG.eval_matrix
  have hder : ∀ (ψ : Site l → ℝ) (i : ℕ) x z,
      Measurable fun a => srcDer (d a) ψ i false x z := by
    intro ψ i x z
    simp only [dcaps_srcDer]
    have hw : ∀ y, Measurable fun a => lipW (d a) ψ y := fun y => hh.sqrt.mul measurable_const
    exact (Complex.measurable_ofReal.comp (((hw x).sub (hw z)).pow_const i)).mul (hGe x z)
  have hmv : ∀ (M : α → Matrix (Site l) (Site l) ℂ), (∀ x z, Measurable fun a => M a x z) →
      ∀ (v : α → Site l → ℂ), (∀ x, Measurable fun a => v a x) →
      ∀ x, Measurable fun a => (M a *ᵥ v a) x := by
    intro M hM v hv x
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun z _ => (hM x z).mul (hv z)
  have hout : ∀ (ψ : Site l → ℝ) (i : ℕ) (ξ : α → Site l → ℂ),
      (∀ y, Measurable fun a => ξ a y) →
      ∀ x, Measurable fun a => srcOut (d a) ψ i false (ξ a) x := by
    intro ψ i ξ hξ x
    have e : ∀ a, srcOut (d a) ψ i false (ξ a) =
        Anderson2D.Return.Rmat (d a) *ᵥ (srcDer (d a) ψ i false *ᵥ ξ a) := fun a => by
      unfold srcOut
      rw [mulVec_mulVec _ (Anderson2D.Return.Rmat (d a))]
    simp only [e, Anderson2D.Return.Rmat, mulVec_diagonal]
    exact (Complex.measurable_ofReal.comp (hβ.mul (hy x)).sqrt).mul
      (hmv _ (hder ψ i) _ hξ x)
  have hN : ∀ (ψ : Site l → ℝ) (i : ℕ) (ξ : α → Site l → ℂ),
      (∀ y, Measurable fun a => ξ a y) → Measurable fun a => outN (d a) ψ i false (ξ a) := by
    intro ψ i ξ hξ
    unfold outN Anderson2D.Return.l2sq
    exact Finset.measurable_sum _ fun x _ => (hout ψ i ξ hξ x).norm.pow_const 2
  have hF : ∀ (ψ : Site l → ℝ) (i : ℕ) (ξ : α → Site l → ℂ),
      (∀ y, Measurable fun a => ξ a y) → Measurable fun a => outF (d a) ψ i false (ξ a) := by
    intro ψ i ξ hξ
    unfold outF wNorm
    refine Measurable.pow_const (Measurable.pow_const (Finset.measurable_sum _ fun x _ => ?_) _) _
    exact ((hmass x).pow_const _).mul ((hout ψ i ξ hξ x).norm.pow_const _)
  have hP : ∀ (ψ : Site l → ℝ) (i : ℕ) (η ξ : α → Site l → ℂ),
      (∀ y, Measurable fun a => η a y) → (∀ y, Measurable fun a => ξ a y) →
      Measurable fun a => srcPair (d a) ψ i false (η a) (ξ a) := by
    intro ψ i η ξ hη hξ
    unfold srcPair
    simp only [dotProduct, Pi.star_apply]
    exact Finset.measurable_sum _ fun x _ =>
      (continuous_star.measurable.comp (hη x)).mul (hmv _ (hder ψ i) _ hξ x)
  have hcX : ∀ i y, Measurable fun a => colC (X a) i y := fun i y =>
    Complex.measurable_ofReal.comp hX.eval_matrix
  have hcY : ∀ k y, Measurable fun a => colC (Y a) k y := fun k y =>
    Complex.measurable_ofReal.comp hY.eval_matrix
  have hl1 : ∀ i, Measurable fun a => ∑ y, |X a y i| := fun i =>
    Finset.measurable_sum _ fun y _ => continuous_abs.measurable.comp hX.eval_matrix
  have hgram : ∀ i k, Measurable fun a => gramMat (d a) (X a) i k := fun i k =>
    hP (fun _ => 0) 0 _ _ (hcX i) (hcX k)
  have hdiff : ∀ i k, Measurable fun a => gramMat (d a) (X a) i k - A a i k := fun i k =>
    (hgram i k).sub hA.eval_matrix
  have hfl : ∀ i, Measurable fun a => (fl * (∑ y, |X a y i|) ^ 2) ^ 2 := fun i =>
    (measurable_const.mul ((hl1 i).pow_const 2)).pow_const 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun i _ => (hl1 i).pow_const 2
  · exact Finset.measurable_sum _ fun i _ => hN φ j _ (hcX i)
  · exact Finset.measurable_sum _ fun i _ => (hF φ j _ (hcX i)).sqrt
  · exact Finset.measurable_sum _ fun i _ => ((hF φ j _ (hcX i)).add (hfl i)).sqrt
  · exact Measurable.of_eval_matrix _ fun k i => hP φ j _ _ (hcY k) (hcX i)
  · unfold hsSq
    exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
      (hP φ j _ _ (hcY k) (hcX i)).norm.pow_const 2
  · exact Finset.measurable_sum _ fun i _ =>
      ((((hdiff i i).norm.pow_const 2).add (hF (fun _ => 0) 0 _ (hcX i))).add (hfl i)).sqrt
  · unfold hsRoot hsSq
    refine ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      ?_).add_const _).sqrt
    simp only [Matrix.sub_apply]
    exact (hdiff i k).norm.pow_const 2
  · exact (((hm.mul hβ).pow_const lam).const_mul κ₀).add_const h

/-- The draw with index `k` is known at node `k + 1`. -/
private theorem dcaps_drawAt {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (k : ℕ) :
    Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen state of a run and the event "alive" are known at the node. -/
private theorem dcaps_st {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (r : Run l n Ωs) (hγ : 0 < r.γ) (hbase : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  have hguard := stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac r.gp.KV
    r.gp.K40 ((l : ℝ) ^ 2) 40 r.g
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      dcaps_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

/-- The data of a state are Borel functions of the real symmetric matrix at the start and of the
state, and along a leg the data at a node and the event "alive" are known at the node. -/
theorem leg_measurable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (L : Leg l n Ωs) (hγ : 0 < L.γ) (hB : L.BaseOK)
    (hz : Measurable[gridPast L.k₀] L.z₀) :
    ((Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
        (stateData' q.1.val L.E L.γ q.2).β) ∧
      (Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
        (stateData' q.1.val L.E L.γ q.2).G) ∧
      Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ) =>
        (stateData' q.1.val L.E L.γ q.2).ν) ∧
    ∀ j, Measurable[gridPast (L.k₀ + j)] (fun ω => (L.dat ω j).G) ∧
      Measurable[gridPast (L.k₀ + j)] (fun ω => (L.dat ω j).ν) ∧
      MeasurableSet[gridPast (L.k₀ + j)] {ω | (L.st ω j).1 = true} := by
  have hrf := rootField_smooth' (l := l) L.E L.γ hγ
  have hG : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => (stateData' q.1.val L.E L.γ q.2).G := by
    simp only [stateData']
    exact hrf.2.2
  have hν : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => (stateData' q.1.val L.E L.γ q.2).ν := by
    simp only [stateData']
    exact hrf.2.1
  refine ⟨⟨?_, hG, hν⟩, fun j => ?_⟩
  · simp only [stateData', remVar]
    exact measurable_const.mul (Real.measurable_exp.comp (measurable_snd.comp measurable_snd).neg)
  · have hst := dcaps_st L.toRun hγ hB hz j
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (L.k₀ + j)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : GridSpace (Site l) n Ωs →
        {H : Matrix (Site l) (Site l) ℂ // RealSym H} × ((Site l → ℝ) × ℝ),
        Φ = fun ω => (⟨L.H0 ω, hB.2 ω⟩, ((L.st ω j).2, L.t j)) := ⟨_, rfl⟩
    have hH : Measurable fun ω : GridSpace (Site l) n Ωs =>
        (⟨L.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hB.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hΦm : Measurable Φ := by
      rw [hΦ]
      exact hH.prodMk (hst.1.prodMk measurable_const)
    have eG : (fun ω => (L.dat ω j).G) =
        fun ω => (stateData' (Φ ω).1.val L.E L.γ (Φ ω).2).G := by
      funext ω
      rw [hΦ]
      simp only [Run.dat]
    have eν : (fun ω => (L.dat ω j).ν) =
        fun ω => (stateData' (Φ ω).1.val L.E L.γ (Φ ω).2).ν := by
      funext ω
      rw [hΦ]
      simp only [Run.dat]
    refine ⟨?_, ?_, hst.2⟩
    · rw [eG]
      exact hG.comp hΦm
    · rw [eν]
      exact hν.comp hΦm

/-- The tests of the common stop form an admissible schedule, with constants that are read from the
stop before any leg; and a node of a leg inside the guard is a capped point at `V = L²`. These are
the hypotheses under which the rates and the caps are applied along a leg. -/
theorem leg_capped {S : LegStop} {low : Finset ℕ} (hS : S.Ok low) :
    (S.sc.Valid S.δ S.Amp ∧ S.sc.k = S.k) ∧
      ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
        (L : Leg l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ),
        (L.st ω j).2 ∈ L.guard ω (L.k₀ + j) →
        CappedPt (L.H0 ω) L.E L.γ L.gp.q ((l : ℝ) ^ 2) (L.st ω j).2 (L.t j) := by
  refine ⟨⟨?_, by simp only [LegStop.sc]⟩, fun l _ n Ωs _ L ω j h => ?_⟩
  · exact ⟨hS.order.1, Or.inl rfl, hS.weight.1, fun _ => rfl,
      fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne,
      fun j hj hne => absurd (Finset.mem_singleton.1 hj) hne, continuous_const,
      fun _ _ _ => le_rfl, ⟨S.Amp, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩, hS.amp.1,
      fun _ => le_rfl, hS.weight.2.1, hS.weight.2.2⟩
  · exact derivCaps_guard_capped L.toRun ω (L.k₀ + j) _ h

end AndersonEdge
