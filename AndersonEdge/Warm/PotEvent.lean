module

public import AndersonEdge.Warm.EdgeDefs
public import AndersonEdge.Warm.FreeFourth
public import Anderson2D.Native.FubiniMax
public import Mathlib.Analysis.PSeries

/-!
# The smoothed potential and its event (§18.2)
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.Stage Anderson2D.Spatial Anderson2D.PathWarm
open Anderson2D.Warm
open scoped Real

noncomputable section

namespace AndersonEdge

/-! ### Characters of the torus -/

private lemma potEvent_char {l : ℕ} [NeZero l] (j : ZMod l) :
    (ZMod.stdAddChar j : ℂ) = Complex.exp ((freq l j : ℂ) * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  simp only [freq]
  push_cast
  ring

private lemma potEvent_char_re {l : ℕ} [NeZero l] (j : ZMod l) :
    (ZMod.stdAddChar j : ℂ).re = Real.cos (freq l j) := by
  rw [potEvent_char, Complex.exp_ofReal_mul_I_re]

private lemma potEvent_char_im {l : ℕ} [NeZero l] (j : ZMod l) :
    (ZMod.stdAddChar j : ℂ).im = Real.sin (freq l j) := by
  rw [potEvent_char, Complex.exp_ofReal_mul_I_im]

private lemma potEvent_cos_neg {l : ℕ} [NeZero l] (j : ZMod l) :
    Real.cos (freq l (-j)) = Real.cos (freq l j) := by
  rw [← potEvent_char_re, ← potEvent_char_re, AddChar.map_neg_eq_conj, Complex.conj_re]

private lemma potEvent_phase_comm {l : ℕ} [NeZero l] (k x : Site l) :
    phase l k x = phase l x k := by
  simp only [phase, mul_comm]

private lemma potEvent_phase_add {l : ℕ} [NeZero l] (k x y : Site l) :
    phase l k (x + y) = phase l k x * phase l k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private lemma potEvent_phase_shifts {l : ℕ} [NeZero l] (k : Site l) :
    phase l k (1, 0) + phase l k (-(1, 0)) + phase l k (0, 1) + phase l k (-(0, 1)) =
      (dispersion l k : ℂ) := by
  have h : ∀ j : ZMod l, (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) =
      ((2 * Real.cos (freq l j) : ℝ) : ℂ) := fun j => by
    rw [AddChar.map_neg_eq_conj, Complex.add_conj, potEvent_char_re]
  simp only [phase, Prod.fst_neg, Prod.snd_neg, neg_zero, mul_zero, mul_one, mul_neg,
    AddChar.map_zero_eq_one, one_mul]
  rw [add_assoc, h, h]
  simp only [dispersion, symbol]
  push_cast
  ring

private lemma potEvent_hopping_mul {l : ℕ} [NeZero l] (M : Matrix (Site l) (Site l) ℂ)
    (a b : Site l) : (hopping l * M) a b =
      M (a + (1, 0)) b + M (a - (1, 0)) b + M (a + (0, 1)) b + M (a - (0, 1)) b := by
  simp only [Matrix.mul_apply, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### The Fourier form of the inverse of `4 + κ − A` -/

private lemma potEvent_sub_pos {l : ℕ} [NeZero l] {κ : ℝ} (hκ : 0 < κ) (k : Site l) :
    0 < 4 + κ - dispersion l k := by
  have : dispersion l k ≤ 4 := by
    change 2 * Real.cos _ + 2 * Real.cos _ ≤ 4
    linarith [Real.cos_le_one (freq l k.1), Real.cos_le_one (freq l k.2)]
  linarith

private lemma potEvent_mul_inverse {l : ℕ} [NeZero l] {κ : ℝ} (hκ : 0 < κ) :
    (((4 + κ : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *
      Matrix.of (fun a b : Site l => ((l : ℂ) ^ 2)⁻¹ *
        ∑ k : Site l, phase l k (a - b) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ)) = 1 := by
  ext a b
  have hshift : ∀ k s : Site l, phase l k (a + s - b) = phase l k (a - b) * phase l k s := by
    intro k s
    rw [← potEvent_phase_add, sub_add_eq_add_sub]
  have hterm : ∀ k : Site l,
      ((4 + κ : ℝ) : ℂ) * (phase l k (a - b) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ)) -
        (phase l k (a + (1, 0) - b) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) +
          phase l k (a - (1, 0) - b) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) +
          phase l k (a + (0, 1) - b) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) +
          phase l k (a - (0, 1) - b) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ)) =
        phase l (a - b) k := by
    intro k
    have hg : (((4 + κ : ℝ) : ℂ) - (dispersion l k : ℂ)) *
        (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (potEvent_sub_pos hκ k).ne', Complex.ofReal_one]
    rw [← potEvent_phase_shifts k] at hg
    generalize (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) = g at hg ⊢
    rw [sub_eq_add_neg a (1, 0), sub_eq_add_neg a (0, 1), hshift, hshift, hshift, hshift,
      potEvent_phase_comm (a - b) k]
    linear_combination phase l k (a - b) * hg
  rw [sub_mul, Matrix.sub_apply, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul,
    potEvent_hopping_mul]
  simp only [Matrix.of_apply]
  rw [mul_left_comm _ (((l : ℂ) ^ 2)⁻¹), ← mul_add, ← mul_add, ← mul_add, ← mul_sub,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [hterm]
  rw [phase_sum]
  have hl : (l : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne l))
  by_cases hab : a = b
  · subst hab
    simp [hl]
  · rw [ite_eq_right (sub_ne_zero.mpr hab), mul_zero, Matrix.one_apply_ne hab]

private lemma potEvent_inv_apply {l : ℕ} [NeZero l] {κ : ℝ} (hκ : 0 < κ) (a z : Site l) :
    (((4 + κ : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l)⁻¹ a z =
      ((l : ℂ) ^ 2)⁻¹ *
        ∑ k : Site l, phase l k (a - z) * (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) := by
  rw [Matrix.inv_eq_right_inv (potEvent_mul_inverse hκ)]
  rfl

/-- The matrix `4 + κ − A` of §18.2 is invertible for `κ > 0`, with a real inverse. -/
theorem edgeGreen_real (l : ℕ) [NeZero l] {κ : ℝ} (hκ : 0 < κ) :
    let N := ((4 + κ : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l
    IsUnit N.det ∧ ∀ x y, (N⁻¹ x y).im = 0 := by
  intro N
  have hdet : IsUnit N.det := Matrix.isUnit_det_of_right_inverse (potEvent_mul_inverse hκ)
  refine ⟨hdet, fun x y => ?_⟩
  have hN : N.map (starRingEnd ℂ) = N := by
    ext a b
    simp [N, hopping, Matrix.one_apply, apply_ite (starRingEnd ℂ), map_add, map_ofNat,
      Complex.conj_ofReal]
  have h1 : N * (N⁻¹).map (starRingEnd ℂ) = 1 := by
    conv_lhs => arg 1; rw [← hN]
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : N⁻¹ = (N⁻¹).map (starRingEnd ℂ) := Matrix.inv_eq_right_inv h1
  have h3 := congrFun (congrFun h2 x) y
  rw [Matrix.map_apply] at h3
  exact Complex.conj_eq_iff_im.1 h3.symm

/-! ### Lattice sums -/

private lemma potEvent_cyclic_lt {l : ℕ} [NeZero l] (j : ZMod l) : cyclicDist j 0 < l := by
  unfold cyclicDist
  rw [sub_zero]
  exact (min_le_left _ _).trans_lt (ZMod.val_lt j)

private lemma potEvent_cyclic_half {l : ℕ} [NeZero l] (j : ZMod l) : 2 * cyclicDist j 0 ≤ l := by
  unfold cyclicDist
  rw [sub_zero, zero_sub, ZMod.neg_val]
  have := ZMod.val_lt j
  split_ifs with h
  · subst h
    simp
  · omega

/-- At most two residues have a given distance from `0`. -/
private lemma potEvent_sum_cyclic {l : ℕ} [NeZero l] (g : ℕ → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∑ j : ZMod l, g (cyclicDist j 0) ≤ 2 * ∑ r ∈ Finset.range (l + 1), g r := by
  have hmap : ∀ j ∈ (Finset.univ : Finset (ZMod l)), cyclicDist j 0 ∈ Finset.range (l + 1) :=
    fun j _ => Finset.mem_range.2 (Nat.lt_succ_of_lt (potEvent_cyclic_lt j))
  rw [← Finset.sum_fiberwise_of_maps_to' hmap g, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg r)
  have h : (Finset.univ.filter fun j : ZMod l => cyclicDist j 0 = r) ⊆
      {(r : ZMod l), -(r : ZMod l)} := by
    intro j hj
    have hj := (Finset.mem_filter.1 hj).2
    unfold cyclicDist at hj
    rw [sub_zero, zero_sub] at hj
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases min_choice j.val (-j).val with h | h
    · left
      rw [← hj, h, ZMod.natCast_zmod_val]
    · right
      rw [← hj, h, ZMod.natCast_zmod_val, neg_neg]
  exact_mod_cast (Finset.card_le_card h).trans Finset.card_le_two

/-- A sum over the torus of a nonnegative function of the maximum distance from `0`. -/
private lemma potEvent_sum_max {l : ℕ} [NeZero l] (F : ℕ → ℝ) (hF : ∀ r, 0 ≤ F r) :
    ∑ k : Site l, F (max (cyclicDist k.1 0) (cyclicDist k.2 0)) ≤
      8 * ∑ r ∈ Finset.range (l + 1), ((r : ℝ) + 1) * F r := by
  have hcard : ∀ m : ℕ, ∑ j : ZMod l, (if cyclicDist j 0 ≤ m then (1 : ℝ) else 0) ≤
      2 * ((m : ℝ) + 1) := by
    intro m
    refine (potEvent_sum_cyclic (l := l) (fun r => if r ≤ m then (1 : ℝ) else 0)
      (fun r => by split_ifs <;> norm_num)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_boole]
    have : (Finset.range (l + 1)).filter (fun r => r ≤ m) ⊆ Finset.range (m + 1) := by
      intro r hr
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hr).2)
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hone : ∑ a : ZMod l, ∑ b : ZMod l,
      (if cyclicDist b 0 ≤ cyclicDist a 0 then F (cyclicDist a 0) else 0) ≤
      4 * ∑ r ∈ Finset.range (l + 1), ((r : ℝ) + 1) * F r := by
    have h1 : ∀ a : ZMod l, ∑ b : ZMod l,
        (if cyclicDist b 0 ≤ cyclicDist a 0 then F (cyclicDist a 0) else 0) ≤
        2 * (((cyclicDist a 0 : ℕ) : ℝ) + 1) * F (cyclicDist a 0) := by
      intro a
      have h2 : ∑ b : ZMod l,
          (if cyclicDist b 0 ≤ cyclicDist a 0 then F (cyclicDist a 0) else 0) =
          (∑ b : ZMod l, (if cyclicDist b 0 ≤ cyclicDist a 0 then (1 : ℝ) else 0)) *
            F (cyclicDist a 0) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right (hcard _) (hF _)
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    refine (potEvent_sum_cyclic (l := l) (fun r => 2 * ((r : ℝ) + 1) * F r)
      (fun r => mul_nonneg (by positivity) (hF r))).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hpt : ∀ a b : ℕ, F (max a b) ≤
      (if b ≤ a then F a else 0) + (if a ≤ b then F b else 0) := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      simp only [h, ite_true]
      exact le_add_of_nonneg_left (by split_ifs; exacts [hF _, le_rfl])
    · rw [max_eq_left h]
      simp only [h, ite_true]
      exact le_add_of_nonneg_right (by split_ifs; exacts [hF _, le_rfl])
  refine (Finset.sum_le_sum fun k _ => hpt (cyclicDist k.1 0) (cyclicDist k.2 0)).trans ?_
  rw [Finset.sum_add_distrib]
  have e1 : ∑ k : Site l, (if cyclicDist k.2 0 ≤ cyclicDist k.1 0 then F (cyclicDist k.1 0)
      else 0) = ∑ a : ZMod l, ∑ b : ZMod l,
      (if cyclicDist b 0 ≤ cyclicDist a 0 then F (cyclicDist a 0) else 0) :=
    Fintype.sum_prod_type _
  have e2 : ∑ k : Site l, (if cyclicDist k.1 0 ≤ cyclicDist k.2 0 then F (cyclicDist k.2 0)
      else 0) = ∑ a : ZMod l, ∑ b : ZMod l,
      (if cyclicDist b 0 ≤ cyclicDist a 0 then F (cyclicDist a 0) else 0) :=
    Fintype.sum_prod_type_right _
  rw [e1, e2]
  linarith

private lemma potEvent_sum_harmonic (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ Finset.Ioc a b, ((r : ℝ))⁻¹ ≤ Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (ha.trans hn))
    have h1 : (((n + 1 : ℕ)) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h2
      have h3 : (n : ℝ) / (n + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      push_cast
      linarith
    linarith

/-- The two one-dimensional sums of `(16r²/l² + κ)⁻¹`, for `κ ≤ 1 ≤ κl²`. -/
private lemma potEvent_sum_radial {l : ℕ} [NeZero l] {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hκl : 1 ≤ κ * (l : ℝ) ^ 2) :
    (∀ r : ℕ, 16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2 + κ ≠ 0) ∧
      ∑ r ∈ Finset.range (l + 1), (16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2 + κ)⁻¹ ≤
        3 * l / Real.sqrt κ ∧
      ∑ r ∈ Finset.range (l + 1), ((r : ℝ) + 1) * (16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2 + κ)⁻¹ ≤
        (l : ℝ) ^ 2 * (5 + Real.log (1 / κ) / 16) := by
  set F : ℕ → ℝ := fun r => (16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2 + κ)⁻¹ with hF
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hs : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hs2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hs1 : Real.sqrt κ ≤ 1 := Real.sqrt_le_one.2 hκ1
  have hls : 1 ≤ (l : ℝ) * Real.sqrt κ := by
    have h : 1 ≤ ((l : ℝ) * Real.sqrt κ) ^ 2 := by
      rw [mul_pow, hs2, mul_comm]
      exact hκl
    nlinarith [mul_pos hl hs]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊(l : ℝ) * Real.sqrt κ⌋₊ := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ Nat.le_floor (by exact_mod_cast hls)
  have hRs : (R : ℝ) ≤ (l : ℝ) * Real.sqrt κ := hR ▸ Nat.floor_le (by positivity)
  have hRs2 : (l : ℝ) * Real.sqrt κ ≤ 2 * R := by
    have h := Nat.lt_floor_add_one ((l : ℝ) * Real.sqrt κ)
    rw [← hR] at h
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have hRl : R ≤ l := by
    have : (R : ℝ) ≤ l := hRs.trans (mul_le_of_le_one_right hl.le hs1)
    exact_mod_cast this
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hR1)
  have hFκ : ∀ r, F r ≤ κ⁻¹ := fun r => inv_anti₀ hκ (le_add_of_nonneg_left (by positivity))
  have hF0 : ∀ r, 0 ≤ F r := fun r => by rw [hF]; positivity
  have hFr : ∀ r : ℕ, 1 ≤ r → F r ≤ (l : ℝ) ^ 2 / 16 * ((r : ℝ) ^ 2)⁻¹ := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hr)
    have e : (l : ℝ) ^ 2 / 16 * ((r : ℝ) ^ 2)⁻¹ = (16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2)⁻¹ := by
      field_simp
    rw [e]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right hκ.le)
  have hsplit : ∀ f : ℕ → ℝ, ∑ r ∈ Finset.range (l + 1), f r =
      (∑ r ∈ Finset.range (R + 1), f r) + ∑ r ∈ Finset.Ioc R l, f r := by
    intro f
    rw [← Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hRl)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    simp
  have hR12 : (R : ℝ) + 1 ≤ 2 * R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  refine ⟨fun r => (show 0 < 16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2 + κ by positivity).ne', ?_, ?_⟩
  · change ∑ r ∈ Finset.range (l + 1), F r ≤ _
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (R + 1), F r ≤ 2 * (l : ℝ) / Real.sqrt κ := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun r _ => hFκ r).trans ?_
      rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      calc ((R : ℝ) + 1) * κ⁻¹ ≤ (2 * ((l : ℝ) * Real.sqrt κ)) * κ⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (l : ℝ) / Real.sqrt κ := by
            rw [eq_div_iff hs.ne']
            field_simp
            rw [hs2]
    have h2 : ∑ r ∈ Finset.Ioc R l, F r ≤ (l : ℝ) / (8 * Real.sqrt κ) := by
      refine (Finset.sum_le_sum fun r hr => hFr r
        (hR1.trans (Finset.mem_Ioc.1 hr).1.le)).trans ?_
      rw [← Finset.mul_sum]
      have h3 := sum_Ioc_inv_sq_le_sub (α := ℝ) (Nat.one_le_iff_ne_zero.1 hR1) hRl
      have h4 : ∑ r ∈ Finset.Ioc R l, ((r : ℝ) ^ 2)⁻¹ ≤ (R : ℝ)⁻¹ :=
        h3.trans (sub_le_self _ (by positivity))
      have h5 : (R : ℝ)⁻¹ ≤ 2 / ((l : ℝ) * Real.sqrt κ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hR0 (by positivity)]
        linarith
      calc (l : ℝ) ^ 2 / 16 * ∑ r ∈ Finset.Ioc R l, ((r : ℝ) ^ 2)⁻¹
          ≤ (l : ℝ) ^ 2 / 16 * (2 / ((l : ℝ) * Real.sqrt κ)) :=
            mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
        _ = (l : ℝ) / (8 * Real.sqrt κ) := by
            field_simp
            ring
    have h6 : (l : ℝ) / (8 * Real.sqrt κ) ≤ (l : ℝ) / Real.sqrt κ :=
      div_le_div_of_nonneg_left hl.le hs (by linarith)
    have h7 : 2 * (l : ℝ) / Real.sqrt κ + (l : ℝ) / Real.sqrt κ = 3 * l / Real.sqrt κ := by ring
    linarith
  · change ∑ r ∈ Finset.range (l + 1), ((r : ℝ) + 1) * F r ≤ _
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (R + 1), ((r : ℝ) + 1) * F r ≤ 4 * (l : ℝ) ^ 2 := by
      have h : ∀ r ∈ Finset.range (R + 1), ((r : ℝ) + 1) * F r ≤ ((R : ℝ) + 1) * κ⁻¹ := by
        intro r hr
        have : (r : ℝ) ≤ R := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        exact mul_le_mul (by linarith) (hFκ r) (hF0 r) (by positivity)
      refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
      rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      calc ((R : ℝ) + 1) * (((R : ℝ) + 1) * κ⁻¹)
          ≤ (2 * ((l : ℝ) * Real.sqrt κ)) * ((2 * ((l : ℝ) * Real.sqrt κ)) * κ⁻¹) := by
            have h2 : (R : ℝ) + 1 ≤ 2 * ((l : ℝ) * Real.sqrt κ) := by linarith
            gcongr
        _ = 4 * (l : ℝ) ^ 2 := by
            field_simp
            rw [hs2]
            ring
    have h2 : ∑ r ∈ Finset.Ioc R l, ((r : ℝ) + 1) * F r ≤
        (l : ℝ) ^ 2 / 8 * (0.7 + Real.log (1 / κ) / 2) := by
      have h : ∀ r ∈ Finset.Ioc R l, ((r : ℝ) + 1) * F r ≤ (l : ℝ) ^ 2 / 8 * (r : ℝ)⁻¹ := by
        intro r hr
        have hr1 : 1 ≤ r := hR1.trans (Finset.mem_Ioc.1 hr).1.le
        have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        have hr0 : (0 : ℝ) < r := lt_of_lt_of_le one_pos hr'
        calc ((r : ℝ) + 1) * F r ≤ (2 * r) * ((l : ℝ) ^ 2 / 16 * ((r : ℝ) ^ 2)⁻¹) :=
              mul_le_mul (by linarith) (hFr r hr1) (hF0 r) (by positivity)
          _ = (l : ℝ) ^ 2 / 8 * (r : ℝ)⁻¹ := by
              field_simp
              ring
      refine (Finset.sum_le_sum h).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (potEvent_sum_harmonic R l hR1 hRl).trans ?_
      have h3 : Real.log l + Real.log (Real.sqrt κ) ≤ Real.log 2 + Real.log R := by
        rw [← Real.log_mul hl.ne' hs.ne', ← Real.log_mul (by norm_num) hR0.ne']
        exact Real.log_le_log (mul_pos hl hs) hRs2
      rw [Real.log_sqrt hκ.le] at h3
      rw [one_div, Real.log_inv]
      have := Real.log_two_lt_d9
      linarith
    have hlg : 0 ≤ Real.log (1 / κ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith)
    have h8 : (l : ℝ) ^ 2 / 8 * (0.7 + Real.log (1 / κ) / 2) + 4 * (l : ℝ) ^ 2 ≤
        (l : ℝ) ^ 2 * (5 + Real.log (1 / κ) / 16) := by
      nlinarith [sq_nonneg (l : ℝ)]
    linarith

/-! ### The gap of the symbol and the increments of the characters -/

/-- `2 − 2 cos p ≥ (4/π²)p²` at the centred grid frequency. -/
private lemma potEvent_gap {l : ℕ} [NeZero l] (j : ZMod l) :
    16 * (cyclicDist j 0 : ℝ) ^ 2 / (l : ℝ) ^ 2 ≤ 2 - 2 * Real.cos (freq l j) := by
  have hcos : Real.cos (freq l j) = Real.cos (2 * π * (cyclicDist j 0 : ℝ) / l) := by
    unfold cyclicDist
    rw [sub_zero, zero_sub]
    rcases min_choice j.val (-j).val with h | h
    · rw [h]
      rfl
    · rw [h, ← potEvent_cos_neg]
      rfl
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hhalf : 2 * (cyclicDist j 0 : ℝ) ≤ l := by exact_mod_cast potEvent_cyclic_half j
  have hx0 : 0 ≤ 2 * π * (cyclicDist j 0 : ℝ) / l := by positivity
  have hx : |2 * π * (cyclicDist j 0 : ℝ) / l| ≤ π := by
    rw [abs_of_nonneg hx0, div_le_iff₀ hl]
    nlinarith [Real.pi_pos]
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have e : 2 / π ^ 2 * (2 * π * (cyclicDist j 0 : ℝ) / l) ^ 2 =
      8 * (cyclicDist j 0 : ℝ) ^ 2 / (l : ℝ) ^ 2 := by
    field_simp
    ring
  rw [e] at h
  have e2 : 16 * (cyclicDist j 0 : ℝ) ^ 2 / (l : ℝ) ^ 2 =
      2 * (8 * (cyclicDist j 0 : ℝ) ^ 2 / (l : ℝ) ^ 2) := by ring
  rw [hcos, e2]
  linarith

private lemma potEvent_near {l : ℕ} [NeZero l] {a b : ZMod l} (h : cyclicDist a b ≤ 1) :
    b - a = 0 ∨ b - a = 1 ∨ b - a = -1 := by
  have h01 : ∀ v : ZMod l, v.val ≤ 1 → v = 0 ∨ v = 1 := by
    intro v hv
    have e := ZMod.natCast_zmod_val v
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv with h0 | h1
    · left
      rw [← e, h0, Nat.cast_zero]
    · right
      rw [← e, h1, Nat.cast_one]
  unfold cyclicDist at h
  rcases min_le_iff.1 h with h | h
  · rcases h01 _ h with e | e
    · left
      rw [← neg_sub, e, neg_zero]
    · right
      right
      rw [← neg_sub, e]
  · rcases h01 _ h with e | e
    exacts [Or.inl e, Or.inr (Or.inl e)]

/-- The increment of a character over the displacement to a neighbour. -/
private lemma potEvent_one_sub_phase {l : ℕ} [NeZero l] (k : Site l) {x y : Site l}
    (hxy : torusDist x y ≤ 1) :
    ‖1 - phase l k (y - x)‖ ^ 2 ≤ 2 * (4 - dispersion l k) := by
  have hχ : ∀ i : ZMod l, ‖1 - (ZMod.stdAddChar i : ℂ)‖ ^ 2 = 2 - 2 * Real.cos (freq l i) := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, potEvent_char_re, potEvent_char_im]
    nlinarith [Real.sin_sq_add_cos_sq (freq l i)]
  have hd : ∀ (j d : ZMod l), (d = 0 ∨ d = 1 ∨ d = -1) →
      ‖1 - (ZMod.stdAddChar (j * d) : ℂ)‖ ^ 2 ≤ 2 - 2 * Real.cos (freq l j) := by
    intro j d hd
    rcases hd with rfl | rfl | rfl
    · rw [mul_zero, AddChar.map_zero_eq_one, sub_self, norm_zero]
      linarith [Real.cos_le_one (freq l j)]
    · rw [mul_one, hχ]
    · rw [mul_neg_one, hχ, potEvent_cos_neg]
  have h1 := hd k.1 (y.1 - x.1) (potEvent_near (le_of_max_le_left hxy))
  have h2 := hd k.2 (y.2 - x.2) (potEvent_near (le_of_max_le_right hxy))
  have hphase : phase l k (y - x) = ZMod.stdAddChar (k.1 * (y.1 - x.1)) *
      ZMod.stdAddChar (k.2 * (y.2 - x.2)) := rfl
  rw [hphase]
  have ha1 : ‖(ZMod.stdAddChar (k.1 * (y.1 - x.1)) : ℂ)‖ = 1 := by
    rw [potEvent_char, Complex.norm_exp_ofReal_mul_I]
  generalize (ZMod.stdAddChar (k.1 * (y.1 - x.1)) : ℂ) = a at h1 ha1 ⊢
  generalize (ZMod.stdAddChar (k.2 * (y.2 - x.2)) : ℂ) = b at h2 ⊢
  have h3 : ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
    have e : 1 - a * b = (1 - a) + a * (1 - b) := by ring
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, ha1, one_mul]
  have h4 : ‖1 - a * b‖ ^ 2 ≤ 2 * ‖1 - a‖ ^ 2 + 2 * ‖1 - b‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    nlinarith [sq_nonneg (‖1 - a‖ - ‖1 - b‖)]
  have e : 4 - dispersion l k =
      (2 - 2 * Real.cos (freq l k.1)) + (2 - 2 * Real.cos (freq l k.2)) := by
    simp only [dispersion, symbol]
    ring
  rw [e]
  linarith

/-- The variance of the smoothed potential of §18.2: for `κ ≤ 1 ≤ κl²` the inverse of `4 + κ − A`
has square sum at most `C/κ` at a site, and its differences along bonds at most
`C(1 + log(1/κ))`. -/
theorem edgeGreen_sq : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (κ : ℝ), 0 < κ → κ ≤ 1 →
    1 ≤ κ * (l : ℝ) ^ 2 →
    let K := (((4 + κ : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l)⁻¹
    ∀ x y : Site l, ∑ z, ‖K x z‖ ^ 2 ≤ C / κ ∧ (torusDist x y ≤ 1 →
      ∑ z, ‖K x z - K y z‖ ^ 2 ≤ C * (1 + Real.log (1 / κ))) := by
  refine ⟨80, by norm_num, fun l _ κ hκ hκ1 hκl => ?_⟩
  intro K x y
  set g : Site l → ℂ := fun k => (((4 + κ - dispersion l k)⁻¹ : ℝ) : ℂ) with hg
  have hK : ∀ a z : Site l, K a z = ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, phase l k (a - z) * g k :=
    fun a z => potEvent_inv_apply hκ a z
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hng : ∀ k, ‖g k‖ ^ 2 = ((4 + κ - dispersion l k)⁻¹) ^ 2 := fun k => by
    rw [hg]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set F : ℕ → ℝ := fun r => (16 * (r : ℝ) ^ 2 / (l : ℝ) ^ 2 + κ)⁻¹ with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => by rw [hF]; positivity
  obtain ⟨-, hrad1, hrad2⟩ := potEvent_sum_radial (l := l) hκ hκ1 hκl
  have hw : ∀ k : Site l, 4 + κ - dispersion l k =
      (2 - 2 * Real.cos (freq l k.1)) + (2 - 2 * Real.cos (freq l k.2)) + κ := fun k => by
    simp only [dispersion, symbol]
    ring
  have hgap0 : ∀ j : ZMod l, 0 ≤ 2 - 2 * Real.cos (freq l j) := fun j => by
    linarith [Real.cos_le_one (freq l j)]
  have hone : ∀ k : Site l, (4 + κ - dispersion l k)⁻¹ ≤
      F (max (cyclicDist k.1 0) (cyclicDist k.2 0)) := by
    intro k
    refine inv_anti₀ (by positivity) ?_
    rw [hw]
    rcases max_choice (cyclicDist k.1 0) (cyclicDist k.2 0) with h | h <;> rw [h]
    · linarith [potEvent_gap k.1, hgap0 k.2]
    · linarith [potEvent_gap k.2, hgap0 k.1]
  have htwo : ∀ k : Site l, ((4 + κ - dispersion l k)⁻¹) ^ 2 ≤
      F (cyclicDist k.1 0) * F (cyclicDist k.2 0) := by
    intro k
    have h1 : (4 + κ - dispersion l k)⁻¹ ≤ F (cyclicDist k.1 0) :=
      inv_anti₀ (by positivity) (by rw [hw]; linarith [potEvent_gap k.1, hgap0 k.2])
    have h2 : (4 + κ - dispersion l k)⁻¹ ≤ F (cyclicDist k.2 0) :=
      inv_anti₀ (by positivity) (by rw [hw]; linarith [potEvent_gap k.2, hgap0 k.1])
    rw [sq]
    exact mul_le_mul h1 h2 (inv_nonneg.2 (potEvent_sub_pos hκ k).le) (hF0 _)
  constructor
  · have h1 : ∑ z, ‖K x z‖ ^ 2 = ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖g k‖ ^ 2 := by
      simp only [hK]
      exact sum_norm_sq_fourier g x
    have h2 : ∑ k, ‖g k‖ ^ 2 ≤ (2 * (3 * l / Real.sqrt κ)) ^ 2 := by
      have h3 : ∑ j : ZMod l, F (cyclicDist j 0) ≤ 2 * (3 * l / Real.sqrt κ) :=
        (potEvent_sum_cyclic F hF0).trans (mul_le_mul_of_nonneg_left hrad1 (by norm_num))
      calc ∑ k, ‖g k‖ ^ 2 ≤ ∑ k : Site l, F (cyclicDist k.1 0) * F (cyclicDist k.2 0) :=
            Finset.sum_le_sum fun k _ => (hng k).le.trans (htwo k)
        _ = (∑ j : ZMod l, F (cyclicDist j 0)) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
        _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hF0 _) h3 2
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have e : ((l : ℝ) ^ 2)⁻¹ * (2 * (3 * l / Real.sqrt κ)) ^ 2 = 36 / κ := by
      rw [mul_pow, div_pow, Real.sq_sqrt hκ.le]
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) hκ.le
  · intro hxy
    have h1 : ∑ z, ‖K x z - K y z‖ ^ 2 =
        ((l : ℝ) ^ 2)⁻¹ * ∑ k, ‖(1 - phase l k (y - x)) * g k‖ ^ 2 := by
      have h2 : ∀ z, K x z - K y z = ((l : ℂ) ^ 2)⁻¹ *
          ∑ k : Site l, phase l k (x - z) * ((1 - phase l k (y - x)) * g k) := by
        intro z
        rw [hK, hK, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have e : y - z = (x - z) + (y - x) := by abel
        rw [e, potEvent_phase_add]
        ring
      simp only [h2]
      exact sum_norm_sq_fourier (fun k => (1 - phase l k (y - x)) * g k) x
    have h3 : ∀ k : Site l, ‖(1 - phase l k (y - x)) * g k‖ ^ 2 ≤
        2 * F (max (cyclicDist k.1 0) (cyclicDist k.2 0)) := by
      intro k
      have hwp := potEvent_sub_pos (l := l) hκ k
      have h4 := potEvent_one_sub_phase k hxy
      rw [norm_mul, mul_pow, hng]
      have h5 : (4 - dispersion l k) * (4 + κ - dispersion l k)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hwp]
        linarith
      calc ‖1 - phase l k (y - x)‖ ^ 2 * ((4 + κ - dispersion l k)⁻¹) ^ 2
          ≤ (2 * (4 - dispersion l k)) * ((4 + κ - dispersion l k)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ = 2 * ((4 - dispersion l k) * (4 + κ - dispersion l k)⁻¹) *
              (4 + κ - dispersion l k)⁻¹ := by ring
        _ ≤ 2 * 1 * (4 + κ - dispersion l k)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num))
              (inv_nonneg.2 hwp.le)
        _ ≤ 2 * F (max (cyclicDist k.1 0) (cyclicDist k.2 0)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (hone k) (by norm_num)
    have h6 : ∑ k, ‖(1 - phase l k (y - x)) * g k‖ ^ 2 ≤
        2 * (8 * ((l : ℝ) ^ 2 * (5 + Real.log (1 / κ) / 16))) := by
      refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (potEvent_sum_max F hF0).trans (mul_le_mul_of_nonneg_left hrad2 (by norm_num))
    rw [h1]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
    have e : ((l : ℝ) ^ 2)⁻¹ * (2 * (8 * ((l : ℝ) ^ 2 * (5 + Real.log (1 / κ) / 16)))) =
        80 + Real.log (1 / κ) := by
      field_simp
      ring
    rw [e]
    have hlg : 0 ≤ Real.log (1 / κ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith)
    linarith

/-! ### The maximal inequality for a linear functional of the grid path -/

/-- An orthogonal map of the draws that takes the functional of a unit vector to the coordinate
at `0`. -/
private lemma potEvent_rotation {l : ℕ} [NeZero l] (b : Site l → ℝ) (hb : ∑ z, b z ^ 2 = 1) :
    ∃ R : (Site l → ℝ) → (Site l → ℝ),
      MeasurePreserving R (stdGauss (Site l)) (stdGauss (Site l)) ∧
      ∀ w : Site l → ℝ, R w 0 = ∑ z, b z * w z := by
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Site l), e = EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Site l), v = WithLp.toLp 2 b := ⟨_, rfl⟩
  have hnorm : ‖v‖ = ‖e‖ := by
    rw [he, PiLp.norm_single, norm_one, EuclideanSpace.norm_eq]
    simp [hv, hb]
  set U := (ℝ ∙ (v - e))ᗮ.reflection with hU
  have hUv : U v = e := Submodule.reflection_sub hnorm
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Site l → ℝ)) (stdGauss (Site l))
      (stdGaussian (EuclideanSpace ℝ (Site l))) :=
    ⟨(MeasurableEquiv.toLp 2 (Site l → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving U (stdGaussian (EuclideanSpace ℝ (Site l)))
      (stdGaussian (EuclideanSpace ℝ (Site l))) :=
    ⟨U.continuous.measurable, stdGaussian_map U⟩
  have h3 := h1.symm (MeasurableEquiv.toLp 2 (Site l → ℝ))
  refine ⟨_, h3.comp (h2.comp h1), fun w => ?_⟩
  change (U (WithLp.toLp 2 w)) 0 = _
  have h4 : inner ℝ e (U (WithLp.toLp 2 w)) = inner ℝ v (WithLp.toLp 2 w) := by
    rw [← hUv]
    exact U.inner_map_map _ _
  rw [he, EuclideanSpace.inner_single_left, map_one, one_mul] at h4
  rw [h4, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun z _ => by simp [hv, mul_comm]

private lemma potEvent_gridX_eq {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) {k : ℕ} (hk : k ≤ n)
    (ω : GridSpace (Site l) n Ωs) (x : Site l) :
    gridX g γ k ω x = ∑ m ∈ Finset.Ico 0 k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x := by
  have h1 : gridX g γ k ω x = ∑ j : Fin n,
      (fun m => if m < k then Real.sqrt (g.stepVarN γ m) * drawAt ω m x else 0) (j : ℕ) := by
    unfold gridX
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [GridNodes.stepVarN, drawAt, j.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range
    (fun m => if m < k then Real.sqrt (g.stepVarN γ m) * drawAt ω m x else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp
  omega

/-- The total variance of a grid with at least one step is positive and at most `γ`. -/
private lemma potEvent_variance {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) :
    0 < ∑ m ∈ Finset.Ico 0 n, g.stepVarN γ m ∧ ∑ m ∈ Finset.Ico 0 n, g.stepVarN γ m ≤ γ := by
  have hstep : ∀ m ∈ Finset.range n, g.stepVarN γ m =
      remVar γ (gridTime g m) - remVar γ (gridTime g (m + 1)) := by
    intro m hm
    have hm := Finset.mem_range.1 hm
    have e1 : gridTime g m = g.time (Fin.castSucc ⟨m, hm⟩) :=
      congrArg g.time (Fin.ext (min_eq_left hm.le))
    have e2 : gridTime g (m + 1) = g.time (Fin.succ ⟨m, hm⟩) :=
      congrArg g.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt hm)))
    rw [e1, e2]
    unfold GridNodes.stepVarN GridNodes.stepVar
    rw [dite_eq_left hm]
  have h0 : gridTime g 0 = 0 :=
    (congrArg g.time (Fin.ext (Nat.zero_min n))).trans g.time_zero
  have hlast : gridTime g n = g.time (Fin.last n) := congrArg g.time (Fin.ext (min_self n))
  have hs : 0 < g.time (Fin.last n) := by
    have h : (0 : Fin (n + 1)) < Fin.last n := by
      rw [Fin.lt_def]
      simpa using hn
    have := g.strictMono h
    rwa [g.time_zero] at this
  have hsum : ∑ m ∈ Finset.Ico 0 n, g.stepVarN γ m =
      γ - γ * Real.exp (-g.time (Fin.last n)) := by
    rw [← Finset.range_eq_Ico, Finset.sum_congr rfl hstep,
      Finset.sum_range_sub' (fun m => remVar γ (gridTime g m)), h0, hlast]
    simp [remVar]
  have h1 : Real.exp (-g.time (Fin.last n)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-g.time (Fin.last n))
  rw [hsum]
  constructor
  · nlinarith
  · nlinarith

/-- The maximal inequality over all nodes for the linear functional `a` of the grid path. -/
private lemma potEvent_max {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ σ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (a : Site l → ℝ)
    (ha : ∑ z, a z ^ 2 ≤ σ) :
    gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n,
        lam ≤ |∑ z, a z * gridX g γ k ω z|} ≤
      ENNReal.ofReal (2 * (l : ℝ) ^ 2 * Real.exp (-(lam ^ 2 / (2 * γ * σ)))) := by
  by_cases hempty : n = 0 ∨ ∑ z, a z ^ 2 = 0
  · have : {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, lam ≤ |∑ z, a z * gridX g γ k ω z|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨k, hk, h⟩ => ?_
      have h0 : ∑ z, a z * gridX g γ k ω z = 0 := by
        rcases hempty with hn | ha0
        · refine Finset.sum_eq_zero fun z _ => ?_
          have hk0 : k = 0 := by omega
          subst hk0
          simp [gridX]
        · refine Finset.sum_eq_zero fun z _ => ?_
          have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (a z)).1 ha0 z
            (Finset.mem_univ _)
          rw [pow_eq_zero_iff (two_ne_zero)] at this
          rw [this, zero_mul]
      rw [h0, abs_zero] at h
      linarith
    rw [this]
    simp
  rw [not_or] at hempty
  obtain ⟨hn, ha0⟩ := hempty
  have hA : 0 < ∑ z, a z ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun z _ => sq_nonneg (a z)) (Ne.symm ha0)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (∑ z, a z ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 hA
  have hr2 : r ^ 2 = ∑ z, a z ^ 2 := hr ▸ Real.sq_sqrt hA.le
  have hb : ∑ z, (a z / r) ^ 2 = 1 := by
    simp only [div_pow]
    rw [← Finset.sum_div, ← hr2, div_self (pow_ne_zero 2 hr0.ne')]
  obtain ⟨R, hR, hR0⟩ := potEvent_rotation (fun z => a z / r) hb
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  obtain ⟨T, hTdef⟩ : ∃ T : GridSpace (Site l) n Ωs → GridSpace (Site l) n Ωs,
      T = Prod.map id (Prod.map (fun (w : Fin n → Site l → ℝ) j => R (w j)) id) := ⟨_, rfl⟩
  have hT : MeasurePreserving T (gridMeasure P) (gridMeasure P) := by
    rw [hTdef]
    exact (MeasurePreserving.id _).prod
      ((measurePreserving_pi _ _ fun _ => hR).prod (MeasurePreserving.id _))
  have hX : ∀ (k : ℕ) (ω : GridSpace (Site l) n Ωs),
      gridX g γ k (T ω) 0 = (∑ z, a z * gridX g γ k ω z) / r := by
    intro k ω
    have h1 : gridX g γ k (T ω) 0 = ∑ j : Fin n, ∑ z, a z / r *
        (if (j : ℕ) < k then Real.sqrt (g.stepVar γ j) * ω.2.1 j z else 0) := by
      unfold gridX
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (T ω).2.1 j = R (ω.2.1 j) := by rw [hTdef]; rfl
      split_ifs
      · rw [e, hR0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      · simp
    rw [h1, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum, gridX]
    ring
  have hsub : {ω : GridSpace (Site l) n Ωs | ∃ k ≤ n, lam ≤ |∑ z, a z * gridX g γ k ω z|} ⊆
      T ⁻¹' (Set.univ ∩ {ω | ∃ k, 0 ≤ k ∧ k ≤ n ∧ ∃ x, lam / r ≤
        |∑ m ∈ Finset.Ico 0 k, Real.sqrt (g.stepVarN γ m) * drawAt ω m x|}) := by
    rintro ω ⟨k, hk, h⟩
    refine ⟨Set.mem_univ _, k, Nat.zero_le _, hk, 0, ?_⟩
    rw [← potEvent_gridX_eq g γ hk, hX, abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_right h hr0.le
  refine (measure_mono hsub).trans ((Measure.le_map_apply hT.measurable.aemeasurable _).trans ?_)
  rw [hT.map_eq]
  refine (Anderson2D.Native.grid_maximal P g γ hγ 0 Set.univ MeasurableSet.univ (lam / r)
    (div_pos hlam hr0)).trans ?_
  rw [measure_univ, mul_one]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨hV0, hVγ⟩ := potEvent_variance g hγ (Nat.pos_of_ne_zero hn)
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff]
  have e : (lam / r) ^ 2 / (2 * ∑ m ∈ Finset.Ico 0 n, g.stepVarN γ m) =
      lam ^ 2 / (2 * (∑ m ∈ Finset.Ico 0 n, g.stepVarN γ m) * r ^ 2) := by
    rw [div_pow, div_div]
    ring
  rw [e]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hVγ (by norm_num)) (hr2 ▸ ha) (sq_nonneg _)
    (by positivity)

/-! ### Sizes for large `u` -/

private lemma potEvent_large (M : ℝ) : ∃ u₀ : ℝ, Real.exp 1 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u →
    M * Real.log u ^ 2 ≤ u ^ (0.2 : ℝ) := by
  refine ⟨max (Real.exp 1) ((400 * |M|) ^ 10), le_max_left _ _, fun u hu => ?_⟩
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le ((le_max_left _ _).trans hu)
  have h1 : 400 * |M| ≤ u ^ (0.1 : ℝ) := by
    have h2 : (400 * |M|) ^ (10 : ℕ) ≤ u := (le_max_right _ _).trans hu
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 0.1)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, Real.rpow_one] at h3
  have h4 : Real.log u ≤ 20 * u ^ (0.05 : ℝ) := by
    have h := Real.log_le_rpow_div hu0.le (show (0 : ℝ) < 0.05 by norm_num)
    have e : u ^ (0.05 : ℝ) / 0.05 = 20 * u ^ (0.05 : ℝ) := by ring
    linarith
  have h5 : 0 ≤ Real.log u :=
    Real.log_nonneg ((Real.one_le_exp zero_le_one).trans ((le_max_left _ _).trans hu))
  have h6 : (u ^ (0.05 : ℝ)) ^ 2 = u ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have h7 : u ^ (0.2 : ℝ) = u ^ (0.1 : ℝ) * u ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hu0]
    norm_num
  calc M * Real.log u ^ 2 ≤ |M| * (20 * u ^ (0.05 : ℝ)) ^ 2 :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h5 h4 2) (sq_nonneg _) (abs_nonneg _)
    _ = (400 * |M|) * u ^ (0.1 : ℝ) := by
        rw [mul_pow, h6]
        ring
    _ ≤ u ^ (0.1 : ℝ) * u ^ (0.1 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := h7.symm

/-- A polynomial number of events of probability `e^{−E}` has probability at most `u^{−D}`. -/
private lemma potEvent_absorb {u q D E N : ℝ} (hu : Real.exp 1 ≤ u) (hNq : N ≤ u ^ q)
    (hE : (D + q + 2) * Real.log u ≤ E) : 4 * N * Real.exp (-E) ≤ u ^ (-D) := by
  have hu0 : 0 < u := (Real.exp_pos 1).trans_le hu
  have h2 : 4 ≤ u ^ (2 : ℝ) := by
    have : 2 ≤ u := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hu
    rw [Real.rpow_two]
    nlinarith
  have h3 : Real.exp (-E) ≤ u ^ (-(D + q + 2)) := by
    rw [Real.rpow_def_of_pos hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : 4 * N ≤ u ^ (2 : ℝ) * u ^ q :=
    (mul_le_mul_of_nonneg_left hNq (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu0.le _))
  refine (mul_le_mul h4 h3 (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
  congr 1
  ring

/-! ### The events -/

/-- The smoothed potential of §18.2 along the whole grid, `X_k = (4 + κ − A)⁻¹Z_k`, `κ = γu`:
outside probability `u^{−D_*}`, at every node `|X_k| ≤ u^{−.4}`, and `|X_k(x) − X_k(y)| ≤ u^{−.4}√κ`
for neighbours. -/
theorem edgePot_smoothed (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ Ab B₀ DS : ℝ, 1 ≤ Ab → 40 < B₀ → 0 < DS →
    ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → ∀ (L : ℕ) [NeZero L] (E : ℝ) (m : ℂ),
    EdgeClean Ab B₀ c C u γ 𝔟 L E m →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) = dExp * Real.log 𝔟 → g.MeshCond ((L : ℝ) ^ 2) Ag →
    let κ := γ * u
    let K := (((4 + κ : ℝ) : ℂ) • (1 : Matrix (Site L) (Site L) ℂ) - hopping L)⁻¹
    (gridMeasure P).real {ω : GridSpace (Site L) n Ωs | ¬ ∀ k : ℕ, k ≤ n →
      let X := K *ᵥ fun x => ((gridX g γ k ω x : ℝ) : ℂ)
      (∀ x, ‖X x‖ ≤ u ^ (-(0.4 : ℝ))) ∧ ∀ x y, torusDist x y ≤ 1 →
        ‖X x - X y‖ ≤ u ^ (-(0.4 : ℝ)) * Real.sqrt κ} ≤ u ^ (-DS) := by
  intro Ab B₀ DS _ hB₀ hDS
  obtain ⟨C₂, hC₂, hsq⟩ := edgeGreen_sq
  obtain ⟨u₀, hu₀, hlarge⟩ :=
    potEvent_large (2 * C₂ * (1 + 2 * B₀) * (DS + (6 * B₀ + 6) + 2))
  refine ⟨1, u₀, fun u γ 𝔟 hu L _ E m h n Ωs _ P _ g _ _ => ?_⟩
  intro κ K
  obtain ⟨hγ, hγu, -, -, -, -, h63, hlB, -⟩ := h.base
  have he : Real.exp 1 ≤ u := hu₀.trans hu
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans he
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hlog : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 he
  have hκ : 0 < κ := mul_pos hγ hu0
  have hκ1 : κ ≤ 1 := hγu
  have h64 : u ^ 64 ≤ κ * (L : ℝ) ^ 2 := by
    calc u ^ 64 = u * u ^ 63 := by ring
      _ ≤ u * (γ * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h63 hu0.le
      _ = κ * (L : ℝ) ^ 2 := by simp only [κ]; ring
  have hκL : 1 ≤ κ * (L : ℝ) ^ 2 := (one_le_pow₀ hu1).trans h64
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  have hlg0 : 0 ≤ Real.log (1 / κ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith)
  have hlg : Real.log (1 / κ) ≤ 2 * B₀ * Real.log u := by
    have h1 := Real.log_le_log (pow_pos hu0 64) h64
    rw [Real.log_pow, Real.log_mul hκ.ne' (pow_ne_zero 2 hL0.ne'), Real.log_pow] at h1
    have h2 := Real.log_le_log hL0 hlB
    rw [Real.log_rpow hu0] at h2
    rw [one_div, Real.log_inv]
    push_cast at h1
    linarith
  -- the exponent of every tail
  obtain ⟨Ed, hEd⟩ : ∃ Ed : ℝ,
      Ed = u ^ (0.2 : ℝ) / (2 * C₂ * (1 + 2 * B₀ * Real.log u)) := ⟨_, rfl⟩
  have hB : 0 < 2 * C₂ * (1 + 2 * B₀ * Real.log u) := by
    have : 0 ≤ 2 * B₀ * Real.log u := by
      have : (0 : ℝ) ≤ B₀ := by linarith
      positivity
    positivity
  have hEd_large : (DS + (6 * B₀ + 6) + 2) * Real.log u ≤ Ed := by
    rw [hEd, le_div_iff₀ hB]
    have h1 := hlarge u hu
    have h2 : 1 + 2 * B₀ * Real.log u ≤ (1 + 2 * B₀) * Real.log u := by nlinarith
    have h3 : 0 ≤ (DS + (6 * B₀ + 6) + 2) * Real.log u := by
      have : 0 ≤ DS + (6 * B₀ + 6) + 2 := by linarith
      positivity
    refine le_trans ?_ h1
    calc (DS + (6 * B₀ + 6) + 2) * Real.log u * (2 * C₂ * (1 + 2 * B₀ * Real.log u))
        ≤ (DS + (6 * B₀ + 6) + 2) * Real.log u * (2 * C₂ * ((1 + 2 * B₀) * Real.log u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
      _ = _ := by ring
  have hpow : (u ^ (-(0.4 : ℝ))) ^ 2 * u = u ^ (0.2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le, ← Real.rpow_add_one hu0.ne']
    norm_num
  have hlam : 0 < u ^ (-(0.4 : ℝ)) := Real.rpow_pos_of_pos hu0 _
  -- the two families of events
  have him : ∀ x z : Site L, (K x z).im = 0 := (edgeGreen_real L hκ).2
  have hX : ∀ (Z : Site L → ℝ) (x : Site L), (K *ᵥ fun y => (Z y : ℂ)) x =
      ((∑ z, (K x z).re * Z z : ℝ) : ℂ) := by
    intro Z x
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e : K x z = ((K x z).re : ℂ) := Complex.ext rfl (by simpa using him x z)
    change K x z * (Z z : ℂ) = _
    rw [Complex.ofReal_mul, ← e]
  obtain ⟨V, hV⟩ : ∃ V : Site L → Set (GridSpace (Site L) n Ωs), ∀ x, V x =
      {ω | ∃ k ≤ n, u ^ (-(0.4 : ℝ)) ≤ |∑ z, (K x z).re * gridX g γ k ω z|} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Site L × Site L → Set (GridSpace (Site L) n Ωs), ∀ p, D p =
      {ω | torusDist p.1 p.2 ≤ 1 ∧ ∃ k ≤ n, u ^ (-(0.4 : ℝ)) * Real.sqrt κ ≤
        |∑ z, (K p.1 z - K p.2 z).re * gridX g γ k ω z|} := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * (L : ℝ) ^ 2 * Real.exp (-Ed) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hmono : ∀ E' : ℝ, Ed ≤ E' →
      ENNReal.ofReal (2 * (L : ℝ) ^ 2 * Real.exp (-E')) ≤ ENNReal.ofReal t := by
    intro E' hE'
    rw [ht]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg hE')) (by positivity))
  have hsqre : ∀ w : Site L → ℂ, ∑ z, (w z).re ^ 2 ≤ ∑ z, ‖w z‖ ^ 2 := fun w =>
    Finset.sum_le_sum fun z _ => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (w z).im]
  have hVle : ∀ x, gridMeasure P (V x) ≤ ENNReal.ofReal t := by
    intro x
    rw [hV]
    have h1 : ∑ z, (K x z).re ^ 2 ≤ C₂ / κ :=
      (hsqre (K x)).trans (hsq L κ hκ hκ1 hκL x x).1
    refine (potEvent_max P g hγ hlam _ h1).trans (hmono _ ?_)
    have e : (u ^ (-(0.4 : ℝ))) ^ 2 / (2 * γ * (C₂ / κ)) = u ^ (0.2 : ℝ) / (2 * C₂) := by
      have e1 : (u ^ (-(0.4 : ℝ))) ^ 2 / (2 * γ * (C₂ / κ)) =
          ((u ^ (-(0.4 : ℝ))) ^ 2 * u) / (2 * C₂) := by
        simp only [κ]
        field_simp
      rw [e1, hpow]
    rw [e, hEd]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le _) (by positivity) ?_
    have : 0 ≤ 2 * B₀ * Real.log u := by
      have : (0 : ℝ) ≤ B₀ := by linarith
      positivity
    nlinarith
  have hDle : ∀ p, gridMeasure P (D p) ≤ ENNReal.ofReal t := by
    intro p
    rw [hD]
    by_cases hp : torusDist p.1 p.2 ≤ 1
    swap
    · simp [hp]
    have h1 : ∑ z, (K p.1 z - K p.2 z).re ^ 2 ≤ C₂ * (1 + Real.log (1 / κ)) :=
      (hsqre fun z => K p.1 z - K p.2 z).trans ((hsq L κ hκ hκ1 hκL p.1 p.2).2 hp)
    have hlam' : 0 < u ^ (-(0.4 : ℝ)) * Real.sqrt κ := mul_pos hlam (Real.sqrt_pos.2 hκ)
    refine (measure_mono (t := {ω : GridSpace (Site L) n Ωs | ∃ k ≤ n,
        u ^ (-(0.4 : ℝ)) * Real.sqrt κ ≤ |∑ z, (K p.1 z - K p.2 z).re * gridX g γ k ω z|})
      (fun ω hω => by exact hω.2)).trans
      ((potEvent_max P g hγ hlam' _ h1).trans (hmono _ ?_))
    have e : (u ^ (-(0.4 : ℝ)) * Real.sqrt κ) ^ 2 / (2 * γ * (C₂ * (1 + Real.log (1 / κ)))) =
        u ^ (0.2 : ℝ) / (2 * C₂ * (1 + Real.log (1 / κ))) := by
      have h1p : 0 < 1 + Real.log (1 / κ) := by linarith
      have e1 : (u ^ (-(0.4 : ℝ)) * Real.sqrt κ) ^ 2 /
          (2 * γ * (C₂ * (1 + Real.log (1 / κ)))) =
          ((u ^ (-(0.4 : ℝ))) ^ 2 * u) / (2 * C₂ * (1 + Real.log (1 / κ))) := by
        rw [mul_pow, Real.sq_sqrt hκ.le]
        simp only [κ] at h1p ⊢
        field_simp
      rw [e1, hpow]
    rw [e, hEd]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hu0.le _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsub : {ω : GridSpace (Site L) n Ωs | ¬ ∀ k : ℕ, k ≤ n →
      let X := K *ᵥ fun x => ((gridX g γ k ω x : ℝ) : ℂ)
      (∀ x, ‖X x‖ ≤ u ^ (-(0.4 : ℝ))) ∧ ∀ x y, torusDist x y ≤ 1 →
        ‖X x - X y‖ ≤ u ^ (-(0.4 : ℝ)) * Real.sqrt κ} ⊆ (⋃ x, V x) ∪ ⋃ p, D p := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, Set.mem_iUnion, Set.mem_iUnion, not_or, not_exists, not_exists] at hcon
    refine hω fun k hk => ⟨fun x => ?_, fun x y hxy => ?_⟩
    · rw [hX, Complex.norm_real, Real.norm_eq_abs]
      by_contra hlt
      exact hcon.1 x (by rw [hV]; exact ⟨k, hk, (not_le.1 hlt).le⟩)
    · rw [hX, hX, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Finset.sum_sub_distrib]
      by_contra hlt
      refine hcon.2 (x, y) ?_
      rw [hD]
      refine ⟨hxy, k, hk, ?_⟩
      simpa only [Complex.sub_re, sub_mul] using (not_le.1 hlt).le
  have hcard : Fintype.card (Site L) = L * L := by
    unfold Site
    rw [Fintype.card_prod, ZMod.card]
  have htot : gridMeasure P ((⋃ x, V x) ∪ ⋃ p, D p) ≤
      ENNReal.ofReal (4 * (L : ℝ) ^ 6 * Real.exp (-Ed)) := by
    have h1 : gridMeasure P (⋃ x, V x) ≤ ENNReal.ofReal (∑ _x : Site L, t) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ht0]
      exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => hVle x)
    have h2 : gridMeasure P (⋃ p, D p) ≤ ENNReal.ofReal (∑ _p : Site L × Site L, t) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ht0]
      exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun p _ => hDle p)
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => ht0)
      (Finset.sum_nonneg fun _ _ => ht0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard2 : Fintype.card (Site L × Site L) = (L * L) * (L * L) := by
      rw [Fintype.card_prod, hcard]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hcard2, hcard,
      nsmul_eq_mul, nsmul_eq_mul, ht]
    push_cast
    have h3 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have h4 : 0 ≤ 2 * (L : ℝ) ^ 2 * Real.exp (-Ed) := by positivity
    calc (L : ℝ) * L * (2 * (L : ℝ) ^ 2 * Real.exp (-Ed)) +
          (L : ℝ) * L * ((L : ℝ) * L) * (2 * (L : ℝ) ^ 2 * Real.exp (-Ed))
        = ((L : ℝ) ^ 2 + (L : ℝ) ^ 4) * (2 * (L : ℝ) ^ 2 * Real.exp (-Ed)) := by ring
      _ ≤ ((L : ℝ) ^ 4 + (L : ℝ) ^ 4) * (2 * (L : ℝ) ^ 2 * Real.exp (-Ed)) :=
          mul_le_mul_of_nonneg_right (by linarith) h4
      _ = 4 * (L : ℝ) ^ 6 * Real.exp (-Ed) := by ring
  have hL6 : (L : ℝ) ^ 6 ≤ u ^ (6 * B₀ + 6) := by
    refine (pow_le_pow_left₀ hL0.le hlB 6).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    congr 1
    push_cast
    ring
  refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hu0.le _)
    ((measure_mono hsub).trans (htot.trans (ENNReal.ofReal_le_ofReal ?_)))
  exact potEvent_absorb he hL6 hEd_large

end AndersonEdge
