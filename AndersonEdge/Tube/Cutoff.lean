module

public import AndersonEdge.Tube.Defs
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Cutoffs on the square

The properties of the sampled cutoffs of §73.2 [tube:aux], the commutator bound (73.7) [tube:comm]
with its rough form, and the energy of a localized solution.
-/

@[expose] public section

open Matrix

noncomputable section

namespace AndersonEdge

/-! ### The profile -/

/-- The profile of the cutoff takes values in `[0, 1]`, §73.2 [tube:aux]. -/
private theorem tubeCutoff_bump_mem (a t : ℝ) : 0 ≤ tubeBump a t ∧ tubeBump a t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

/-- The absolute value of the profile is at most one, §73.2 [tube:aux]. -/
private theorem tubeCutoff_bump_abs (a t : ℝ) : |tubeBump a t| ≤ 1 :=
  abs_le.2 ⟨by linarith [(tubeCutoff_bump_mem a t).1], (tubeCutoff_bump_mem a t).2⟩

/-- The profile is one on the plateau, §73.2 [tube:aux]. -/
private theorem tubeCutoff_bump_one {a t : ℝ} (h1 : a + 16⁻¹ ≤ t) (h2 : t ≤ 15 / 16 - a) :
    tubeBump a t = 1 := by
  rw [tubeBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The set where the profile does not vanish, §73.2 [tube:aux]. -/
private theorem tubeCutoff_bump_supp {a t : ℝ} (h : tubeBump a t ≠ 0) : a < t ∧ t < 1 - a := by
  unfold tubeBump at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have h3 : 0 < 16 * (t - a) := not_le.1 fun h => h1 (Real.smoothTransition.zero_of_nonpos h)
  have h4 : 0 < 16 * (1 - a - t) := not_le.1 fun h => h2 (Real.smoothTransition.zero_of_nonpos h)
  exact ⟨by linarith, by linarith⟩

/-- The profile repeated with period one is smooth, §73.2 [tube:aux]. -/
private theorem tubeCutoff_fract {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ContDiff ℝ N fun t => tubeBump a (Int.fract t) := by
  have hsmooth : ContDiff ℝ N (tubeBump a) := by
    unfold tubeBump
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  rw [contDiff_iff_contDiffAt]
  intro t₀
  have hsum : ContDiff ℝ N fun t => ∑ m ∈ Finset.Icc (⌊t₀⌋ - 1) (⌊t₀⌋ + 1),
      tubeBump a (t - m) :=
    ContDiff.sum fun m _ => hsmooth.comp (by fun_prop)
  refine hsum.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show t₀ - 1 < t₀ by linarith) (show t₀ < t₀ + 1 by linarith)]
    with t ht
  have hm : ⌊t⌋ ∈ Finset.Icc (⌊t₀⌋ - 1) (⌊t₀⌋ + 1) := by
    rw [Finset.mem_Icc]
    constructor
    · rw [← Int.floor_sub_one]; exact Int.floor_le_floor ht.1.le
    · rw [← Int.floor_add_one]; exact Int.floor_le_floor ht.2.le
  rw [Finset.sum_eq_single_of_mem ⌊t⌋ hm, Int.self_sub_floor]
  intro m _ hne
  by_contra h
  have h' := tubeCutoff_bump_supp h
  exact hne (Int.floor_eq_iff.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩).symm

/-- A forward difference of order `j` is bounded by the `j`-th derivative, §73.2 [tube:aux]. -/
private theorem tubeCutoff_fwd {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    ∀ F : ℝ → ℝ, (∀ N : ℕ, ContDiff ℝ N F) → ∀ M : ℝ, (∀ x, |iteratedDeriv j F x| ≤ M) →
      ∀ x, |(fwdDiff h)^[j] F x| ≤ M * h ^ j := by
  induction j with
  | zero => intro F _ M hM x; simpa using hM x
  | succ j ih =>
    intro F hF M hM x
    rw [Function.iterate_succ_apply]
    have hG : ∀ N : ℕ, ContDiff ℝ N (fwdDiff h F) := fun N =>
      ((hF N).comp (contDiff_id.add contDiff_const)).sub (hF N)
    refine (ih _ hG (M * h) (fun y => ?_) x).trans_eq (by ring)
    have e : iteratedDeriv j (fwdDiff h F) y =
        iteratedDeriv j F (y + h) - iteratedDeriv j F y := by
      have h1 : ContDiffAt ℝ j (fun t => F (t + h)) y :=
        ((hF j).comp (contDiff_id.add contDiff_const)).contDiffAt
      have h2 := iteratedDeriv_fun_sub h1 (hF j).contDiffAt
      rw [iteratedDeriv_comp_add_const] at h2
      exact h2
    have hd : Differentiable ℝ (iteratedDeriv j F) :=
      (hF (j + 1)).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j)
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (C := M)
      (f := iteratedDeriv j F) (fun z _ => hd z)
      (fun z _ => by rw [← iteratedDeriv_succ]; exact hM z) convex_univ (Set.mem_univ y)
      (Set.mem_univ (y + h))
    rw [e]
    simpa [abs_of_nonneg hh] using this

/-- The differences of order `j` of the samples of the profile on the cycle of length `n` are
`O(n^{-j})`, also across the seam, §73.2 [tube:aux]. -/
private theorem tubeCutoff_diff {a : ℝ} (ha : 0 < a) (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (n : ℕ) [NeZero n] (k : ZMod n),
      |(fwdDiff (1 : ZMod n))^[j] (fun i : ZMod n => tubeBump a (i.val / n)) k| ≤
        M / (n : ℝ) ^ j := by
  set F : ℝ → ℝ := fun t => tubeBump a (Int.fract t) with hF
  have hsm : ∀ N : ℕ, ContDiff ℝ N F := tubeCutoff_fract ha
  have hper : Function.Periodic F 1 := fun t => by simp only [hF, Int.fract_add_one]
  have hper' : Function.Periodic (iteratedDeriv j F) 1 := fun t => by
    have h := congrFun (iteratedDeriv_comp_add_const j F 1) t
    rw [show (fun z => F (z + 1)) = F from funext hper] at h
    exact h.symm
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hper'.isBounded_of_continuous one_ne_zero
    ((hsm j).continuous_iteratedDeriv j le_rfl))
  have hM' : ∀ x, |iteratedDeriv j F x| ≤ M := fun x => hM _ (Set.mem_range_self x)
  refine ⟨M, (abs_nonneg _).trans (hM' 0), fun n _ k => ?_⟩
  have hsample : ∀ i : ℕ, tubeBump a ((k + i • (1 : ZMod n)).val / n) =
      F ((k.val / n : ℝ) + i • (n : ℝ)⁻¹) := by
    intro i
    have e1 : (k + i • (1 : ZMod n)).val = (k.val + i) % n := by
      rw [nsmul_one, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have e2 : (k.val / n : ℝ) + i • (n : ℝ)⁻¹ = ((k.val + i : ℕ) : ℝ) / n := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [e1, e2, hF]
    simp only [Int.fract_div_natCast_eq_div_natCast_mod]
  have e : (fwdDiff (1 : ZMod n))^[j] (fun i : ZMod n => tubeBump a (i.val / n)) k =
      (fwdDiff (n : ℝ)⁻¹)^[j] F (k.val / n) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    exact Finset.sum_congr rfl fun i _ => by rw [hsample]
  rw [e]
  refine (tubeCutoff_fwd (by positivity) j F hsm M hM' _).trans_eq ?_
  rw [inv_pow, div_eq_mul_inv]

/-- The first differences of the samples are `O(1/n)`, §73.2 [tube:aux]. -/
private theorem tubeCutoff_first {a : ℝ} (ha : 0 < a) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (n : ℕ) [NeZero n] (k : ZMod n),
      |tubeBump a ((k + 1).val / n) - tubeBump a (k.val / n)| ≤ M / n := by
  obtain ⟨M, hM, h⟩ := tubeCutoff_diff ha 1
  refine ⟨M, hM, fun n _ k => ?_⟩
  simpa [fwdDiff] using h n k

/-- The second differences of the samples are `O(1/n²)`, §73.2 [tube:aux]. -/
private theorem tubeCutoff_second {a : ℝ} (ha : 0 < a) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (n : ℕ) [NeZero n] (k : ZMod n),
      |tubeBump a ((k + 1).val / n) - 2 * tubeBump a (k.val / n) +
        tubeBump a ((k + -1).val / n)| ≤ M / (n : ℝ) ^ 2 := by
  obtain ⟨M, hM, h⟩ := tubeCutoff_diff ha 2
  refine ⟨M, hM, fun n _ k => ?_⟩
  have e : (fwdDiff (1 : ZMod n))^[2] (fun i : ZMod n => tubeBump a (i.val / n)) (k + -1) =
      tubeBump a ((k + 1).val / n) - 2 * tubeBump a (k.val / n) +
        tubeBump a ((k + -1).val / n) := by
    have h1 : k + -1 + 1 = k := by ring
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, fwdDiff, h1]
    ring
  rw [← e]
  exact h n (k + -1)

/-! ### Coefficients of the samples -/

/-- The sine at a point of the cycle in terms of the distance to zero, §73.2 [tube:aux]. -/
private theorem tubeCutoff_sin {n : ℕ} [NeZero n] (j : ZMod n) :
    2 * (j.valMinAbs.natAbs : ℝ) / n ≤ |Real.sin (Real.pi * j.val / n)| ∧
      |Real.sin (Real.pi * j.val / n)| ≤ Real.pi * j.valMinAbs.natAbs / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd := ZMod.valMinAbs_natAbs_eq_min j
  have hlt := j.val_lt
  set d := j.valMinAbs.natAbs
  have h2d : 2 * (d : ℝ) ≤ n := by exact_mod_cast (show 2 * d ≤ n by omega)
  have hx0 : 0 ≤ Real.pi * d / n := by positivity
  have hx1 : Real.pi * d / n ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn two_pos]; nlinarith [Real.pi_pos]
  have e : |Real.sin (Real.pi * j.val / n)| = Real.sin (Real.pi * d / n) := by
    have hs : 0 ≤ Real.sin (Real.pi * d / n) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
    have : d = j.val ∨ j.val + d = n := by omega
    rcases this with h | h
    · rw [← h, abs_of_nonneg hs]
    · have h' : (j.val : ℝ) = n - d := by
        have := congrArg (Nat.cast : ℕ → ℝ) h
        push_cast at this
        linarith
      have : Real.pi * j.val / n = Real.pi - Real.pi * d / n := by rw [h']; field_simp
      rw [this, Real.sin_pi_sub, abs_of_nonneg hs]
  rw [e]
  refine ⟨?_, Real.sin_le hx0⟩
  refine le_of_eq_of_le ?_ (Real.mul_le_sin hx0 hx1)
  field_simp

/-- The distance of a character value from one, §73.2 [tube:aux]. -/
private theorem tubeCutoff_char {n : ℕ} [NeZero n] (j : ZMod n) :
    4 * (j.valMinAbs.natAbs : ℝ) / n ≤ ‖(ZMod.stdAddChar j : ℂ) - 1‖ := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / n : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * j.val / n / 2 = Real.pi * j.val / n by ring]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (tubeCutoff_sin j).1 two_pos.le)
  ring

/-- Summation by parts of order `j` against a character, §73.2 [tube:aux]. -/
private theorem tubeCutoff_parts {n : ℕ} [NeZero n] (m : ZMod n) (j : ℕ) :
    ∀ f : ZMod n → ℂ, ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * (fwdDiff 1)^[j] f k =
      ((ZMod.stdAddChar m : ℂ) - 1) ^ j * ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * f k := by
  have hone : ∀ f : ZMod n → ℂ, ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * fwdDiff 1 f k =
      ((ZMod.stdAddChar m : ℂ) - 1) * ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * f k := by
    intro f
    have h1 : (ZMod.stdAddChar m : ℂ) * star (ZMod.stdAddChar m : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', ZMod.stdAddChar_apply, Circle.norm_coe]
      simp
    have hshift : ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * f (k + 1) =
        (ZMod.stdAddChar m : ℂ) * ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * f k := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun k => ?_
      simp only [Equiv.coe_addRight, mul_add, mul_one, AddChar.map_add_eq_mul, star_mul']
      linear_combination (-(star (ZMod.stdAddChar (m * k) : ℂ) * f (k + 1))) * h1
    simp only [fwdDiff, mul_sub, Finset.sum_sub_distrib, hshift]
    ring
  induction j with
  | zero => simp
  | succ j ih =>
    intro f
    rw [Function.iterate_succ_apply, ih, hone]
    ring

/-- The coefficients of the samples of the profile decay as the fourth power of the distance,
§73.2 [tube:aux]. -/
private theorem tubeCutoff_decay {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) [NeZero n] (m : ZMod n),
      (1 + (m.valMinAbs.natAbs : ℝ)) ^ 4 *
        ‖(n : ℂ)⁻¹ * ∑ k : ZMod n, star (ZMod.stdAddChar (m * k) : ℂ) *
          (tubeBump a (k.val / n) : ℂ)‖ ≤ C := by
  obtain ⟨M, hM, h⟩ := tubeCutoff_diff ha 4
  refine ⟨1 + M, by positivity, fun n _ m => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set φ : ZMod n → ℝ := fun i => tubeBump a (i.val / n) with hφ
  set S : ℂ := ∑ k : ZMod n, star (ZMod.stdAddChar (m * k) : ℂ) * (φ k : ℂ) with hS
  have hchar : ∀ x : ZMod n, ‖star (ZMod.stdAddChar x : ℂ)‖ = 1 := fun x => by
    rw [norm_star, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hcast : ∀ k, (fwdDiff 1)^[4] (fun i => (φ i : ℂ)) k =
      (((fwdDiff (1 : ZMod n))^[4] φ k : ℝ) : ℂ) := by
    intro k
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hpow : ‖(ZMod.stdAddChar m : ℂ) - 1‖ ^ 4 * ‖S‖ ≤ n * (M / (n : ℝ) ^ 4) := by
    rw [← norm_pow, ← norm_mul, hS, ← tubeCutoff_parts m 4]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq
      (show ∑ _k : ZMod n, M / (n : ℝ) ^ 4 = n * (M / (n : ℝ) ^ 4) by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul])
    rw [norm_mul, hchar, one_mul, hcast, Complex.norm_real, Real.norm_eq_abs]
    exact h n k
  have hS1 : ‖S‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq
      (show ∑ _k : ZMod n, (1 : ℝ) = n by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one])
    rw [norm_mul, hchar, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact tubeCutoff_bump_abs _ _
  have hc : ‖(n : ℂ)⁻¹ * S‖ = ‖S‖ / n := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  have hc1 : ‖(n : ℂ)⁻¹ * S‖ ≤ 1 := by
    rw [hc, div_le_one hn]; exact hS1
  have hd4 : 256 * (m.valMinAbs.natAbs : ℝ) ^ 4 * ‖(n : ℂ)⁻¹ * S‖ ≤ M := by
    have h1 : (4 * (m.valMinAbs.natAbs : ℝ) / n) ^ 4 * ‖S‖ ≤ n * (M / (n : ℝ) ^ 4) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (tubeCutoff_char m) 4)
        (norm_nonneg _)).trans hpow
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)
    have e1 : (n : ℝ) ^ 3 * ((4 * (m.valMinAbs.natAbs : ℝ) / n) ^ 4 * ‖S‖) =
        256 * (m.valMinAbs.natAbs : ℝ) ^ 4 * (‖S‖ / n) := by
      field_simp
      ring
    have e2 : (n : ℝ) ^ 3 * (n * (M / (n : ℝ) ^ 4)) = M := by field_simp
    rw [e1, e2] at h2
    rwa [hc]
  rcases Nat.eq_zero_or_pos m.valMinAbs.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, add_zero, one_pow, one_mul]
    linarith
  · have h1 : (1 : ℝ) ≤ m.valMinAbs.natAbs := by exact_mod_cast h0
    have h2 : (1 + (m.valMinAbs.natAbs : ℝ)) ^ 4 ≤ 256 * (m.valMinAbs.natAbs : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity)
        (show 1 + (m.valMinAbs.natAbs : ℝ) ≤ 4 * m.valMinAbs.natAbs by linarith) 4
      rw [mul_pow] at this
      linarith
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (hd4.trans (by linarith))

/-- The sum of the inverse squares of one plus the distance to zero over the cycle,
§73.2 [tube:aux]. -/
private theorem tubeCutoff_squares (n : ℕ) [NeZero n] :
    (∀ m : ZMod n, (1 + (m.valMinAbs.natAbs : ℝ)) ^ 2 ≠ 0) ∧
      ∑ m : ZMod n, ((1 + (m.valMinAbs.natAbs : ℝ)) ^ 2)⁻¹ ≤ 4 := by
  refine ⟨fun m => by positivity, ?_⟩
  have hrange : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((1 + (i : ℝ)) ^ 2)⁻¹ ≤
      2 - (1 + (k : ℝ))⁻¹ := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk : (0 : ℝ) < 1 + k := by positivity
      have h : ((1 + ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
          (1 + (k : ℝ))⁻¹ - (1 + ((k + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast
        rw [inv_sub_inv hk.ne' (by positivity),
          show (1 + ((k : ℝ) + 1) - (1 + k)) = 1 by ring, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith)
      linarith
  have hval : ∑ m : ZMod n, ((1 + (m.val : ℝ)) ^ 2)⁻¹ ≤ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
      ⟨n - 1, by have := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩
    have e : ∑ m : ZMod (k + 1), ((1 + (m.val : ℝ)) ^ 2)⁻¹ =
        ∑ i ∈ Finset.range (k + 1), ((1 + (i : ℝ)) ^ 2)⁻¹ :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ((1 + (i : ℝ)) ^ 2)⁻¹) (k + 1)
    rw [e]
    have : (0 : ℝ) ≤ (1 + (k : ℝ))⁻¹ := by positivity
    linarith [hrange k]
  have hneg : ∑ m : ZMod n, ((1 + ((-m).val : ℝ)) ^ 2)⁻¹ =
      ∑ m : ZMod n, ((1 + (m.val : ℝ)) ^ 2)⁻¹ :=
    Equiv.sum_comp (Equiv.neg (ZMod n)) fun m => ((1 + (m.val : ℝ)) ^ 2)⁻¹
  have hterm : ∀ m : ZMod n, ((1 + (m.valMinAbs.natAbs : ℝ)) ^ 2)⁻¹ ≤
      ((1 + (m.val : ℝ)) ^ 2)⁻¹ + ((1 + ((-m).val : ℝ)) ^ 2)⁻¹ := by
    intro m
    have hd := ZMod.valMinAbs_natAbs_eq_min m
    have hlt := m.val_lt
    have : m.valMinAbs.natAbs = m.val ∨ m.valMinAbs.natAbs = (-m).val := by
      rw [ZMod.neg_val]
      split_ifs with h
      · subst h; simp
      · omega
    rcases this with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
  rw [Finset.sum_add_distrib, hneg]
  linarith

/-! ### The transform of a product and of the commutator -/

/-- The coefficients of a product of one-variable samples factor, §73.2 [tube:aux]. -/
private theorem tubeCutoff_factor {n : ℕ} [NeZero n] (φ : ZMod n → ℝ) (r : Site n) :
    gridHat (fun x : Site n => ((φ x.1 * φ x.2 : ℝ) : ℂ)) r =
      ((n : ℂ)⁻¹ * ∑ k, star (ZMod.stdAddChar (r.1 * k) : ℂ) * (φ k : ℂ)) *
        ((n : ℂ)⁻¹ * ∑ k, star (ZMod.stdAddChar (r.2 * k) : ℂ) * (φ k : ℂ)) := by
  have h : ∀ x1 x2 : ZMod n,
      star (Anderson2D.Fourier.phase n r (x1, x2)) * ((φ x1 * φ x2 : ℝ) : ℂ) =
        (star (ZMod.stdAddChar (r.1 * x1) : ℂ) * (φ x1 : ℂ)) *
          (star (ZMod.stdAddChar (r.2 * x2) : ℂ) * (φ x2 : ℂ)) := by
    intro x1 x2
    simp only [Anderson2D.Fourier.phase, star_mul', Complex.ofReal_mul]
    ring
  rw [gridHat, Fintype.sum_prod_type]
  simp only [h]
  rw [← Finset.sum_mul_sum]
  ring

/-- A product in position space is a convolution of the coefficients, §73.2 [tube:aux]. -/
private theorem tubeCutoff_conv {n : ℕ} [NeZero n] (χ : Site n → ℝ) (h : Site n → ℂ)
    (p : Site n) : tubeHat (fun x => (χ x : ℂ) * h x) p =
      ∑ q, gridHat (fun x => (χ x : ℂ)) (p - q) * tubeHat h q := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : ∀ x, ((-(n * (-χ x / n)) : ℝ) : ℂ) = (χ x : ℂ) := by
    intro x
    congr 1
    field_simp
  have := tubeHat_mul (fun x => -χ x / n) h p
  simp only [tubeXi, e] at this
  exact this

/-- `A_n` multiplies the coefficients by the symbol, §73.1 [tube:fourier]. -/
private theorem tubeCutoff_lap {n : ℕ} [NeZero n] (h : Site n → ℂ) (p : Site n) :
    tubeHat (gridLap h) p = (gridSymbol p : ℂ) * tubeHat h p := by
  have h0 := congrFun (tubeHat_op 0 (fun _ : Site n => (0 : ℝ)) h) p
  have e : (fun x => gridLap h x +
      (((0 : ℝ) ^ 2 * tubeConst n - 0 * n * 0 : ℝ) : ℂ) * h x) = gridLap h := by
    funext x; simp
  rw [e] at h0
  rw [h0, tubeOp, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

/-- The transform is additive on differences, §73.1 [tube:fourier]. -/
private theorem tubeCutoff_hat_sub {n : ℕ} [NeZero n] (u v : Site n → ℂ) (p : Site n) :
    tubeHat (fun x => u x - v x) p = tubeHat u p - tubeHat v p := by
  simp only [tubeHat, gridHat, mul_sub, Finset.sum_sub_distrib]

/-- The Fourier kernel of the commutator, §73.2 [tube:aux]. -/
private theorem tubeCutoff_kernel {n : ℕ} [NeZero n] (χ : Site n → ℝ) (g : Site n → ℂ)
    (p : Site n) : tubeHat (tubeComm χ g) p =
      ∑ q, ((gridSymbol p - gridSymbol q : ℝ) : ℂ) *
        (gridHat (fun x => (χ x : ℂ)) (p - q) * tubeHat g q) := by
  have e : tubeHat (tubeComm χ g) p =
      tubeHat (gridLap fun x => (χ x : ℂ) * g x) p -
        tubeHat (fun y => (χ y : ℂ) * gridLap g y) p :=
    tubeCutoff_hat_sub _ _ p
  rw [e, tubeCutoff_lap, tubeCutoff_conv, tubeCutoff_conv, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tubeCutoff_lap]
  push_cast
  ring

/-- The unitary transform preserves inner products, §73.1 [tube:fourier]. -/
private theorem tubeCutoff_inner {n : ℕ} [NeZero n] (f g : Site n → ℂ) :
    star (tubeHat f) ⬝ᵥ tubeHat g = star f ⬝ᵥ g := by
  have hg : ∀ p, tubeHat g p =
      (n : ℂ)⁻¹ * ∑ x, star (Anderson2D.Fourier.phase n p x) * g x := by
    intro p
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [tubeHat, gridHat]
    field_simp
  have hf : ∀ x, star (f x) =
      (n : ℂ)⁻¹ * ∑ p, star (tubeHat f p) * star (Anderson2D.Fourier.phase n p x) := by
    intro x
    conv_lhs => rw [← (tubeHat_inv f).1]
    simp only [tubeInv, star_mul', star_inv₀, star_natCast, star_sum]
  simp only [dotProduct, Pi.star_apply, hg, hf, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-! ### The symbol between two frequencies -/

/-- `|p|²` through the distances of the coordinates to zero, §73.1 [tube:fourier]. -/
private theorem tubeCutoff_freq {n : ℕ} [NeZero n] (p : Site n) :
    freqSq p = (p.1.valMinAbs.natAbs : ℝ) ^ 2 + (p.2.valMinAbs.natAbs : ℝ) ^ 2 := by
  simp only [freqSq, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- The triangle inequality for the distance to zero on the cycle, §73.2 [tube:aux]. -/
private theorem tubeCutoff_triangle {n : ℕ} (j k : ZMod n) :
    (j + k).valMinAbs.natAbs ≤ j.valMinAbs.natAbs + k.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le j k).trans (Int.natAbs_add_le _ _)

/-- The weights of two frequencies differ at most by the factor of their difference,
§73.2 [tube:aux]. -/
private theorem tubeCutoff_weight {n : ℕ} [NeZero n] (p q : Site n) :
    1 + freqSq p ≤ (1 + freqSq q) *
      ((1 + ((p - q).1.valMinAbs.natAbs : ℝ)) * (1 + ((p - q).2.valMinAbs.natAbs : ℝ))) ^ 2 := by
  have key : ∀ x y : ℝ, 0 ≤ y → x ≤ x ^ 2 → (x + y) ^ 2 ≤ y ^ 2 + x ^ 2 * (1 + y) ^ 2 := by
    intro x y hy hx
    nlinarith [mul_le_mul_of_nonneg_left hx hy, sq_nonneg (x * y)]
  have hnat : ∀ k : ℕ, (k : ℝ) ≤ (k : ℝ) ^ 2 := fun k => by
    exact_mod_cast Nat.le_self_pow two_ne_zero k
  have htri : ∀ j k : ZMod n,
      (j.valMinAbs.natAbs : ℝ) ≤ k.valMinAbs.natAbs + (j - k).valMinAbs.natAbs := by
    intro j k
    have h := tubeCutoff_triangle k (j - k)
    rw [add_sub_cancel] at h
    exact_mod_cast h
  have h1 := htri p.1 q.1
  have h2 := htri p.2 q.2
  rw [tubeCutoff_freq, tubeCutoff_freq, Prod.fst_sub, Prod.snd_sub]
  set a1 : ℝ := (q.1.valMinAbs.natAbs : ℝ) with ha1
  set a2 : ℝ := (q.2.valMinAbs.natAbs : ℝ) with ha2
  set b1 : ℝ := ((p.1 - q.1).valMinAbs.natAbs : ℝ) with hb1
  set b2 : ℝ := ((p.2 - q.2).valMinAbs.natAbs : ℝ) with hb2
  have hb10 : 0 ≤ b1 := by rw [hb1]; positivity
  have hb20 : 0 ≤ b2 := by rw [hb2]; positivity
  have k1 := key a1 b1 hb10 (by rw [ha1]; exact hnat _)
  have k2 := key a2 b2 hb20 (by rw [ha2]; exact hnat _)
  have e1 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have e2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  have g1 : (1 + b1) ^ 2 ≤ ((1 + b1) * (1 + b2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) (by linarith)) 2
  have g2 : (1 + b2) ^ 2 ≤ ((1 + b1) * (1 + b2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) (by linarith)) 2
  have g0 : 1 + b1 ^ 2 + b2 ^ 2 ≤ ((1 + b1) * (1 + b2)) ^ 2 := by
    have h3 : 1 + b1 ^ 2 ≤ (1 + b1) ^ 2 := by nlinarith
    have h4 : 1 + b2 ^ 2 ≤ (1 + b2) ^ 2 := by nlinarith
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg b1) (sq_nonneg b2)]
  have m1 := mul_le_mul_of_nonneg_left g1 (sq_nonneg a1)
  have m2 := mul_le_mul_of_nonneg_left g2 (sq_nonneg a2)
  linear_combination e1 + e2 + k1 + k2 + g0 + m1 + m2

/-- The difference of the squared sines of two points of the cycle, §73.2 [tube:aux]. -/
private theorem tubeCutoff_sinsq {n : ℕ} [NeZero n] (j k : ZMod n) :
    |4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * j.val / n) ^ 2 -
        4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * k.val / n) ^ 2| ≤
      4 * Real.pi ^ 2 * (j - k).valMinAbs.natAbs *
        (2 * k.valMinAbs.natAbs + (j - k).valMinAbs.natAbs) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set A := Real.pi * j.val / n with hA
  set B := Real.pi * k.val / n with hB
  have hD : |Real.sin (A - B)| = |Real.sin (Real.pi * (j - k).val / n)| := by
    have h1 : (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ZMod n) = j - k := by
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
    have h2 : (((j - k).val : ℕ) : ℤ) = ((j.val : ℤ) - (k.val : ℤ)) % n := by
      rw [← h1, ZMod.val_intCast]
    have h3 := Int.emod_add_mul_ediv ((j.val : ℤ) - (k.val : ℤ)) n
    rw [← h2] at h3
    have h4 := congrArg (Int.cast : ℤ → ℝ) h3
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub] at h4
    have h5 : A - B = Real.pi * (j - k).val / n +
        ((((j.val : ℤ) - (k.val : ℤ)) / n : ℤ) : ℝ) * Real.pi := by
      rw [hA, hB]
      field_simp
      linear_combination (-1 : ℝ) * h4
    rw [h5, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul]
  have hD' : |Real.sin (A - B)| ≤ Real.pi * (j - k).valMinAbs.natAbs / n :=
    hD.le.trans (tubeCutoff_sin (j - k)).2
  have hB' : |Real.sin B| ≤ Real.pi * k.valMinAbs.natAbs / n := (tubeCutoff_sin k).2
  have hid : Real.sin A ^ 2 - Real.sin B ^ 2 = Real.sin (A + B) * Real.sin (A - B) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination (-(Real.sin A) ^ 2) * Real.sin_sq_add_cos_sq B +
      (Real.sin B) ^ 2 * Real.sin_sq_add_cos_sq A
  have hsum : |Real.sin (A + B)| ≤ 2 * |Real.sin B| + |Real.sin (A - B)| := by
    have e : A + B = 2 * B + (A - B) := by ring
    conv_lhs => rw [e, Real.sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, Real.sin_two_mul, abs_mul, abs_mul, abs_two]
      refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), hid, abs_mul]
  have h1 : |Real.sin (A + B)| ≤ 2 * (Real.pi * k.valMinAbs.natAbs / n) +
      Real.pi * (j - k).valMinAbs.natAbs / n :=
    hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hB' two_pos.le) hD')
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 hD' (abs_nonneg _) (by positivity))
    (by positivity)).trans_eq ?_
  field_simp

/-- The difference of the symbol at two frequencies, proof of the second commutator bound of
§73.2 [tube:aux]. -/
private theorem tubeCutoff_symbol {n : ℕ} [NeZero n] (p q : Site n) :
    |gridSymbol p - gridSymbol q| ≤ 12 * Real.pi ^ 2 *
      ((1 + ((p - q).1.valMinAbs.natAbs : ℝ)) * (1 + ((p - q).2.valMinAbs.natAbs : ℝ))) *
        (Real.sqrt (1 + freqSq p) + Real.sqrt (1 + freqSq q)) := by
  have hco : ∀ s : Site n, (s.1.valMinAbs.natAbs : ℝ) ≤ Real.sqrt (1 + freqSq s) ∧
      (s.2.valMinAbs.natAbs : ℝ) ≤ Real.sqrt (1 + freqSq s) := by
    intro s
    constructor <;> refine Real.le_sqrt_of_sq_le ?_ <;> rw [tubeCutoff_freq]
    · nlinarith [sq_nonneg (s.2.valMinAbs.natAbs : ℝ)]
    · nlinarith [sq_nonneg (s.1.valMinAbs.natAbs : ℝ)]
  have htri : ∀ j k : ZMod n,
      ((j - k).valMinAbs.natAbs : ℝ) ≤ j.valMinAbs.natAbs + k.valMinAbs.natAbs := by
    intro j k
    have h := tubeCutoff_triangle j (-k)
    rw [ZMod.natAbs_valMinAbs_neg, ← sub_eq_add_neg] at h
    exact_mod_cast h
  have h1 := tubeCutoff_sinsq p.1 q.1
  have h2 := tubeCutoff_sinsq p.2 q.2
  have c1 := htri p.1 q.1
  have c2 := htri p.2 q.2
  set W := Real.sqrt (1 + freqSq p) + Real.sqrt (1 + freqSq q) with hW
  have hc1 : ((p.1 - q.1).valMinAbs.natAbs : ℝ) ≤ W := c1.trans (add_le_add (hco p).1 (hco q).1)
  have hc2 : ((p.2 - q.2).valMinAbs.natAbs : ℝ) ≤ W := c2.trans (add_le_add (hco p).2 (hco q).2)
  have hq : Real.sqrt (1 + freqSq q) ≤ W := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hb1 : (q.1.valMinAbs.natAbs : ℝ) ≤ W := (hco q).1.trans hq
  have hb2 : (q.2.valMinAbs.natAbs : ℝ) ≤ W := (hco q).2.trans hq
  have hW0 : 0 ≤ W := by positivity
  have e : gridSymbol p - gridSymbol q =
      (4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * p.1.val / n) ^ 2 -
        4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * q.1.val / n) ^ 2) +
      (4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * p.2.val / n) ^ 2 -
        4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * q.2.val / n) ^ 2) := by
    simp only [gridSymbol]
    ring
  rw [e, Prod.fst_sub, Prod.snd_sub]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  set r1 : ℝ := ((p.1 - q.1).valMinAbs.natAbs : ℝ) with hr1
  set r2 : ℝ := ((p.2 - q.2).valMinAbs.natAbs : ℝ) with hr2
  have hr10 : 0 ≤ r1 := by rw [hr1]; positivity
  have hr20 : 0 ≤ r2 := by rw [hr2]; positivity
  have m1 : 4 * Real.pi ^ 2 * r1 * (2 * q.1.valMinAbs.natAbs + r1) ≤
      4 * Real.pi ^ 2 * r1 * (3 * W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have m2 : 4 * Real.pi ^ 2 * r2 * (2 * q.2.valMinAbs.natAbs + r2) ≤
      4 * Real.pi ^ 2 * r2 * (3 * W) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum : r1 + r2 ≤ (1 + r1) * (1 + r2) := by nlinarith [mul_nonneg hr10 hr20]
  have m3 : 12 * Real.pi ^ 2 * (r1 + r2) * W ≤ 12 * Real.pi ^ 2 * ((1 + r1) * (1 + r2)) * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) hW0
  linear_combination m1 + m2 + m3

/-- The sum of two fourth powers that are comparable up to `H`, proof of the second commutator
bound of §73.2 [tube:aux]. -/
private theorem tubeCutoff_interp {P Q H : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (h1 : P ^ 4 ≤ H * Q ^ 4) (h2 : Q ^ 4 ≤ H * P ^ 4) : P ^ 4 + Q ^ 4 ≤ 2 * H * (P * Q ^ 3) := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have k1 : P ^ 3 ≤ H * Q ^ 3 := by
    rcases le_or_gt P Q with h | h
    · exact (pow_le_pow_left₀ hP0.le h 3).trans (le_mul_of_one_le_left (by positivity) hH)
    · refine le_of_mul_le_mul_right ?_ hP0
      calc P ^ 3 * P = P ^ 4 := by ring
        _ ≤ H * Q ^ 4 := h1
        _ = H * Q ^ 3 * Q := by ring
        _ ≤ H * Q ^ 3 * P := by gcongr
  have k2 : Q ≤ H * P := by
    rcases le_or_gt Q P with h | h
    · exact h.trans (le_mul_of_one_le_left hP0.le hH)
    · refine le_of_mul_le_mul_right ?_ (pow_pos hQ0 3)
      calc Q * Q ^ 3 = Q ^ 4 := by ring
        _ ≤ H * P ^ 4 := h2
        _ = H * P * P ^ 3 := by ring
        _ ≤ H * P * Q ^ 3 := by gcongr
  have m1 := mul_le_mul_of_nonneg_left k1 hP0.le
  have m2 := mul_le_mul_of_nonneg_left k2 (pow_nonneg hQ0.le 3)
  linear_combination m1 + m2

/-- Schur's test for a convolution kernel on a finite group, proof of the second commutator bound
of §73.2 [tube:aux]. -/
private theorem tubeCutoff_schur {G : Type*} [Fintype G] [AddCommGroup G] (K u v : G → ℝ)
    (hK : ∀ r, 0 ≤ K r) : ∑ p, ∑ q, u p * K (p - q) * v q ≤
      (∑ r, K r) * (Real.sqrt (∑ p, u p ^ 2) * Real.sqrt (∑ q, v q ^ 2)) := by
  have hS : 0 ≤ ∑ r, K r := Finset.sum_nonneg fun r _ => hK r
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (G × G))
    (fun x => Real.sqrt (K (x.1 - x.2)) * u x.1) (fun x => Real.sqrt (K (x.1 - x.2)) * v x.2)
  have e1 : ∑ x : G × G, Real.sqrt (K (x.1 - x.2)) * u x.1 *
      (Real.sqrt (K (x.1 - x.2)) * v x.2) = ∑ p, ∑ q, u p * K (p - q) * v q := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    linear_combination (u p * v q) * Real.mul_self_sqrt (hK (p - q))
  have e2 : ∑ x : G × G, (Real.sqrt (K (x.1 - x.2)) * u x.1) ^ 2 =
      (∑ r, K r) * ∑ p, u p ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : ∑ q, K (p - q) = ∑ r, K r := Equiv.sum_comp (Equiv.subLeft p) K
    rw [← hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, Real.sq_sqrt (hK _)]
  have e3 : ∑ x : G × G, (Real.sqrt (K (x.1 - x.2)) * v x.2) ^ 2 =
      (∑ r, K r) * ∑ q, v q ^ 2 := by
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq : ∑ p, K (p - q) = ∑ r, K r := Equiv.sum_comp (Equiv.subRight q) K
    rw [← hq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_pow, Real.sq_sqrt (hK _)]
  rw [e1, e2, e3, Real.sqrt_mul hS, Real.sqrt_mul hS] at h
  refine h.trans_eq ?_
  linear_combination (Real.sqrt (∑ p, u p ^ 2) * Real.sqrt (∑ q, v q ^ 2)) *
    Real.mul_self_sqrt hS

/-! ### The cutoffs -/

/-- The cutoffs of §73.2 [tube:aux]: the range, the plateau, the distance from the boundary, and
`χ' = 1` on `supp χ` and on its neighbours. -/
theorem tubeChi_facts (n : ℕ) [NeZero n] (hn : 32 ≤ n) (y : Site n) :
    (∀ a : ℝ, 0 ≤ tubeChi a y ∧ tubeChi a y ≤ 1) ∧
      (4⁻¹ ≤ (y.1.val / n : ℝ) → (y.1.val / n : ℝ) ≤ 3 / 4 → 4⁻¹ ≤ (y.2.val / n : ℝ) →
        (y.2.val / n : ℝ) ≤ 3 / 4 → tubeChi (3 / 16) y = 1) ∧
      (tubeChi (1 / 16) y ≠ 0 → 2 ≤ y.1.val ∧ y.1.val + 3 ≤ n ∧ 2 ≤ y.2.val ∧ y.2.val + 3 ≤ n) ∧
      ∀ e : Site n, (e = 0 ∨ e = (1, 0) ∨ e = -(1, 0) ∨ e = (0, 1) ∨ e = -(0, 1)) →
        tubeChi (3 / 16) y ≠ 0 → tubeChi (1 / 16) (y + e) = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn32 : (32 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun a => ?_, fun h1 h2 h3 h4 => ?_, fun h => ?_, fun e he h => ?_⟩
  · have h1 := tubeCutoff_bump_mem a (y.1.val / n)
    have h2 := tubeCutoff_bump_mem a (y.2.val / n)
    exact ⟨mul_nonneg h1.1 h2.1,
      (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  · rw [tubeChi, tubeCutoff_bump_one (by linarith) (by linarith),
      tubeCutoff_bump_one (by linarith) (by linarith), mul_one]
  · rw [tubeChi] at h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have key : ∀ k : ℕ, tubeBump (1 / 16) (k / n) ≠ 0 → 2 ≤ k ∧ k + 3 ≤ n := by
      intro k hk
      obtain ⟨a1, a2⟩ := tubeCutoff_bump_supp hk
      rw [lt_div_iff₀ hn0] at a1
      rw [div_lt_iff₀ hn0] at a2
      have b1 : (2 : ℝ) ≤ k := by linarith
      have b2 : (k : ℝ) + 2 < n := by linarith
      have c1 : 2 ≤ k := by exact_mod_cast b1
      have c2 : k + 2 < n := by exact_mod_cast b2
      omega
    obtain ⟨p1, p2⟩ := key _ h1
    obtain ⟨p3, p4⟩ := key _ h2
    exact ⟨p1, p2, p3, p4⟩
  · rw [tubeChi] at h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have key : ∀ (k : ZMod n) (d : ℤ), -1 ≤ d → d ≤ 1 → tubeBump (3 / 16) (k.val / n) ≠ 0 →
        tubeBump (1 / 16) ((k + d).val / n) = 1 := by
      intro k d hd1 hd2 hk
      obtain ⟨a1, a2⟩ := tubeCutoff_bump_supp hk
      rw [lt_div_iff₀ hn0] at a1
      rw [div_lt_iff₀ hn0] at a2
      have b1 : (6 : ℝ) ≤ k.val := by linarith
      have b2 : (k.val : ℝ) + 6 ≤ n := by linarith
      have c1 : 6 ≤ k.val := by exact_mod_cast b1
      have c2 : k.val + 6 ≤ n := by exact_mod_cast b2
      have hval : (((k + (d : ZMod n)).val : ℕ) : ℤ) = k.val + d := by
        have e : k + (d : ZMod n) = (((k.val : ℤ) + d : ℤ) : ZMod n) := by
          push_cast
          simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
        rw [e, ZMod.val_intCast]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have hval' : ((k + (d : ZMod n)).val : ℝ) = k.val + d := by exact_mod_cast hval
      have d1 : (-1 : ℝ) ≤ d := by exact_mod_cast hd1
      have d2 : (d : ℝ) ≤ 1 := by exact_mod_cast hd2
      refine tubeCutoff_bump_one ?_ ?_
      · rw [hval', le_div_iff₀ hn0]; linarith
      · rw [hval', div_le_iff₀ hn0]; linarith
    have step : ∀ d1 d2 : ℤ, -1 ≤ d1 → d1 ≤ 1 → -1 ≤ d2 → d2 ≤ 1 →
        e = ((d1 : ZMod n), (d2 : ZMod n)) → tubeChi (1 / 16) (y + e) = 1 := by
      intro d1 d2 a1 a2 a3 a4 he'
      subst he'
      rw [tubeChi, Prod.fst_add, Prod.snd_add, key y.1 d1 a1 a2 h1, key y.2 d2 a3 a4 h2, mul_one]
    rcases he with he | he | he | he | he
    · exact step 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [he, Prod.ext_iff])
    · exact step 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [he])
    · exact step (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [he])
    · exact step 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [he])
    · exact step 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [he])

/-! ### The commutator bounds -/

/-- The commutator as a sum over the four neighbours, §73.2 [tube:aux]. -/
private theorem tubeCutoff_comm_eq {n : ℕ} [NeZero n] (χ : Site n → ℝ) (g : Site n → ℂ)
    (y : Site n) : tubeComm χ g y = (n : ℂ) ^ 2 *
      (((χ y - χ (y + (1, 0)) : ℝ) : ℂ) * g (y + (1, 0)) +
        ((χ y - χ (y + -(1, 0)) : ℝ) : ℂ) * g (y + -(1, 0)) +
        ((χ y - χ (y + (0, 1)) : ℝ) : ℂ) * g (y + (0, 1)) +
        ((χ y - χ (y + -(0, 1)) : ℝ) : ℂ) * g (y + -(0, 1))) := by
  simp only [tubeComm, gridLap, nbrSum, Complex.real_smul, ← sub_eq_add_neg]
  push_cast
  ring

/-- Cauchy--Schwarz with a bounded weight, §73.2 [tube:aux]. -/
private theorem tubeCutoff_cs {ι : Type*} [Fintype ι] {α : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hα : ∀ y, |α y| ≤ B) (g h : ι → ℂ) : ‖∑ y, g y * ((α y : ℂ) * h y)‖ ≤
      B * (Real.sqrt (∑ y, ‖g y‖ ^ 2) * Real.sqrt (∑ y, ‖h y‖ ^ 2)) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ y, ‖g y * ((α y : ℂ) * h y)‖ ≤ B * (‖g y‖ * ‖h y‖) := by
    intro y
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hα y) (by positivity)
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hB

/-- (73.7) [tube:comm] at `m = 1`, where `‖z‖ ≤ ‖z‖_{H¹}`. -/
theorem tube_comm : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (z g : Site n → ℂ),
    ‖star z ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16)) g)‖ ≤
      C * tubeSob 1 z * Real.sqrt (∑ y, ‖g y‖ ^ 2) := by
  obtain ⟨M1, hM1, h1⟩ := tubeCutoff_first (a := 3 / 16) (by norm_num)
  obtain ⟨M2, hM2, h2⟩ := tubeCutoff_second (a := 3 / 16) (by norm_num)
  refine ⟨8 * Real.pi * M1 + 2 * M2 + 1, by positivity, fun n _ z g => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set Z := tubeInv z with hZ
  have hz : tubeHat Z = z := (tubeHat_inv z).2.1
  set φ : ZMod n → ℝ := fun k => tubeBump (3 / 16) (k.val / n) with hφ
  set χ : Site n → ℝ := tubeChi (3 / 16) with hχ
  have hχφ : ∀ x, χ x = φ x.1 * φ x.2 := fun x => by rw [hχ, hφ, tubeChi]
  have hφ1 : ∀ k, |φ k| ≤ 1 := fun k => tubeCutoff_bump_abs _ _
  set S := tubeSob 1 z with hSdef
  set G := Real.sqrt (∑ y, ‖g y‖ ^ 2) with hG
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hfq : ∀ p : Site n, 0 ≤ freqSq p := fun p => by unfold freqSq; positivity
  have hS2 : S ^ 2 = ∑ p, (1 + freqSq p) * ‖z p‖ ^ 2 := by
    rw [hSdef, tubeSob, Real.sq_sqrt]
    · exact Finset.sum_congr rfl fun p _ => by rw [Real.rpow_one]
    · exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (Real.rpow_nonneg (by linarith [hfq p]) _) (sq_nonneg _)
  have hZS : Real.sqrt (∑ y, ‖Z y‖ ^ 2) ≤ S := by
    rw [Real.sqrt_le_left hS0, hS2, ← (tubeHat_inv Z).2.2, hz]
    exact Finset.sum_le_sum fun p _ =>
      le_mul_of_one_le_left (sq_nonneg _) (by linarith [hfq p])
  have henergy : (n : ℝ) ^ 2 * gridEnergy Z ≤ (2 * Real.pi * S) ^ 2 := by
    have e : (n : ℝ) ^ 2 * gridEnergy Z = ∑ p, gridSymbol p * ‖z p‖ ^ 2 := by
      rw [← gridSymbol_energy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← congrFun hz p, tubeHat, norm_mul, Complex.norm_natCast]
      ring
    rw [e, mul_pow, hS2, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h3 : gridSymbol p ≤ (2 * Real.pi) ^ 2 * (1 + freqSq p) :=
      (gridSymbol_bounds p).2.trans (by nlinarith [sq_nonneg Real.pi])
    exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hdiff : ∀ s : Site n, (∑ y, ‖Z (y + s) - Z y‖ ^ 2) ≤ gridEnergy Z →
      (n : ℝ) * Real.sqrt (∑ y, ‖Z (y + s) - Z y‖ ^ 2) ≤ 2 * Real.pi * S := by
    intro s hs
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans henergy
  have hneg : ∀ s : Site n,
      ∑ y, ‖Z (y + -s) - Z y‖ ^ 2 = ∑ y, ‖Z (y + s) - Z y‖ ^ 2 := by
    intro s
    refine (Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_).symm
    rw [Equiv.coe_addRight, add_neg_cancel_right, norm_sub_rev]
  have he1 : ∑ y, ‖Z (y + (1, 0)) - Z y‖ ^ 2 ≤ gridEnergy Z :=
    Finset.sum_le_sum fun y _ => le_add_of_nonneg_right (sq_nonneg _)
  have he2 : ∑ y, ‖Z (y + (0, 1)) - Z y‖ ^ 2 ≤ gridEnergy Z :=
    Finset.sum_le_sum fun y _ => le_add_of_nonneg_left (sq_nonneg _)
  -- first differences of the cutoff
  have hstep : ∀ k : ZMod n, |φ (k + -1) - φ k| ≤ M1 / n := by
    intro k
    have h := h1 n (k + -1)
    rw [neg_add_cancel_right, abs_sub_comm] at h
    exact h
  have hprod : ∀ α β : ℝ, |α| ≤ M1 / n → |β| ≤ 1 → |α * β| ≤ M1 / n := by
    intro α β hα hβ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hβ).trans hα
  have hχ1 : ∀ y, |χ (y + (1, 0)) - χ y| ≤ M1 / n := by
    intro y
    have e : χ (y + (1, 0)) - χ y = (φ (y.1 + 1) - φ y.1) * φ y.2 := by
      rw [hχφ, hχφ, Prod.fst_add, Prod.snd_add, add_zero]; ring
    rw [e]
    exact hprod _ _ (h1 n _) (hφ1 _)
  have hχ2 : ∀ y, |χ (y + -(1, 0)) - χ y| ≤ M1 / n := by
    intro y
    have e : χ (y + -(1, 0)) - χ y = (φ (y.1 + -1) - φ y.1) * φ y.2 := by
      rw [hχφ, hχφ, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero, add_zero]
      ring
    rw [e]
    exact hprod _ _ (hstep _) (hφ1 _)
  have hχ3 : ∀ y, |χ (y + (0, 1)) - χ y| ≤ M1 / n := by
    intro y
    have e : χ (y + (0, 1)) - χ y = (φ (y.2 + 1) - φ y.2) * φ y.1 := by
      rw [hχφ, hχφ, Prod.fst_add, Prod.snd_add, add_zero]; ring
    rw [e]
    exact hprod _ _ (h1 n _) (hφ1 _)
  have hχ4 : ∀ y, |χ (y + -(0, 1)) - χ y| ≤ M1 / n := by
    intro y
    have e : χ (y + -(0, 1)) - χ y = (φ (y.2 + -1) - φ y.2) * φ y.1 := by
      rw [hχφ, hχφ, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero, add_zero]
      ring
    rw [e]
    exact hprod _ _ (hstep _) (hφ1 _)
  set L : Site n → ℝ := fun y => (χ (y + (1, 0)) - χ y) + (χ (y + -(1, 0)) - χ y) +
    (χ (y + (0, 1)) - χ y) + (χ (y + -(0, 1)) - χ y) with hL
  have hLb : ∀ y, |L y| ≤ 2 * M2 / (n : ℝ) ^ 2 := by
    intro y
    have e : L y = (φ (y.1 + 1) - 2 * φ y.1 + φ (y.1 + -1)) * φ y.2 +
        (φ (y.2 + 1) - 2 * φ y.2 + φ (y.2 + -1)) * φ y.1 := by
      simp only [hL, hχφ, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
        add_zero]
      ring
    have hb : ∀ α β : ℝ, |α| ≤ M2 / (n : ℝ) ^ 2 → |β| ≤ 1 → |α * β| ≤ M2 / (n : ℝ) ^ 2 := by
      intro α β hα hβ
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hβ).trans hα
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (hb _ _ (h2 n _) (hφ1 _))
      (hb _ _ (h2 n _) (hφ1 _))).trans_eq ?_)
    ring
  -- summation by parts
  set T : Site n → ℂ := fun s => ∑ y, g y * (((χ (y + s) - χ y : ℝ) : ℂ) * star (Z (y + s)))
    with hT
  set U : Site n → ℂ := fun s =>
    ∑ y, g y * (((χ (y + s) - χ y : ℝ) : ℂ) * (star (Z (y + s)) - star (Z y))) with hU
  have hmove : ∀ s : Site n,
      ∑ x, star (Z x) * (((χ x - χ (x + s) : ℝ) : ℂ) * g (x + s)) = T (-s) := by
    intro s
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, add_neg_cancel_right]
    ring
  have hinner : star z ⬝ᵥ tubeHat (tubeComm χ g) =
      (n : ℂ) ^ 2 * (T (1, 0) + T (-(1, 0)) + T (0, 1) + T (-(0, 1))) := by
    have e : star z ⬝ᵥ tubeHat (tubeComm χ g) = star Z ⬝ᵥ tubeComm χ g := by
      rw [← hz, tubeCutoff_inner]
    have h4 : ∀ x, star (Z x) * tubeComm χ g x = (n : ℂ) ^ 2 *
        (star (Z x) * (((χ x - χ (x + (1, 0)) : ℝ) : ℂ) * g (x + (1, 0))) +
          star (Z x) * (((χ x - χ (x + -(1, 0)) : ℝ) : ℂ) * g (x + -(1, 0))) +
          star (Z x) * (((χ x - χ (x + (0, 1)) : ℝ) : ℂ) * g (x + (0, 1))) +
          star (Z x) * (((χ x - χ (x + -(0, 1)) : ℝ) : ℂ) * g (x + -(0, 1)))) := by
      intro x
      rw [tubeCutoff_comm_eq]
      ring
    rw [e]
    simp only [dotProduct, Pi.star_apply, h4]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hmove, hmove, hmove, hmove, neg_neg, neg_neg]
    ring
  have hsplit : ∀ s, T s = U s + ∑ y, g y * (((χ (y + s) - χ y : ℝ) : ℂ) * star (Z y)) := by
    intro s
    rw [hT, hU, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hrest : (∑ y, g y * (((χ (y + (1, 0)) - χ y : ℝ) : ℂ) * star (Z y))) +
      (∑ y, g y * (((χ (y + -(1, 0)) - χ y : ℝ) : ℂ) * star (Z y))) +
      (∑ y, g y * (((χ (y + (0, 1)) - χ y : ℝ) : ℂ) * star (Z y))) +
      (∑ y, g y * (((χ (y + -(0, 1)) - χ y : ℝ) : ℂ) * star (Z y))) =
        ∑ y, g y * ((L y : ℂ) * star (Z y)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hL]
    push_cast
    ring
  have hUb : ∀ s : Site n, (∀ y, |χ (y + s) - χ y| ≤ M1 / n) →
      (n : ℝ) * Real.sqrt (∑ y, ‖Z (y + s) - Z y‖ ^ 2) ≤ 2 * Real.pi * S →
      (n : ℝ) ^ 2 * ‖U s‖ ≤ 2 * Real.pi * M1 * S * G := by
    intro s hs hd
    have h3 := tubeCutoff_cs (α := fun y => χ (y + s) - χ y) (B := M1 / n) (by positivity) hs g
      (fun y => star (Z (y + s)) - star (Z y))
    have e : ∀ y, ‖star (Z (y + s)) - star (Z y)‖ = ‖Z (y + s) - Z y‖ := fun y => by
      rw [← star_sub, norm_star]
    simp only [e] at h3
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ?_
    have e2 : (n : ℝ) ^ 2 * (M1 / n * (G * Real.sqrt (∑ y, ‖Z (y + s) - Z y‖ ^ 2))) =
        M1 * G * ((n : ℝ) * Real.sqrt (∑ y, ‖Z (y + s) - Z y‖ ^ 2)) := by
      field_simp
    rw [← hG, e2]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
  have hLsum : (n : ℝ) ^ 2 * ‖∑ y, g y * ((L y : ℂ) * star (Z y))‖ ≤ 2 * M2 * S * G := by
    have h3 := tubeCutoff_cs (α := L) (B := 2 * M2 / (n : ℝ) ^ 2) (by positivity) hLb g
      (fun y => star (Z y))
    simp only [norm_star] at h3
    refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ?_
    have e2 : (n : ℝ) ^ 2 * (2 * M2 / (n : ℝ) ^ 2 * (G * Real.sqrt (∑ y, ‖Z y‖ ^ 2))) =
        2 * M2 * G * Real.sqrt (∑ y, ‖Z y‖ ^ 2) := by
      field_simp
    rw [← hG, e2]
    exact (mul_le_mul_of_nonneg_left hZS (by positivity)).trans_eq (by ring)
  have u1 := hUb (1, 0) hχ1 (hdiff _ he1)
  have u2 := hUb (-(1, 0)) hχ2 (hdiff _ ((hneg _).le.trans he1))
  have u3 := hUb (0, 1) hχ3 (hdiff _ he2)
  have u4 := hUb (-(0, 1)) hχ4 (hdiff _ ((hneg _).le.trans he2))
  have htot : T (1, 0) + T (-(1, 0)) + T (0, 1) + T (-(0, 1)) =
      U (1, 0) + U (-(1, 0)) + U (0, 1) + U (-(0, 1)) +
        ∑ y, g y * ((L y : ℂ) * star (Z y)) := by
    rw [← hrest, hsplit (1, 0), hsplit (-(1, 0)), hsplit (0, 1), hsplit (-(0, 1))]
    ring
  have hnorm : ‖U (1, 0) + U (-(1, 0)) + U (0, 1) + U (-(0, 1)) +
      ∑ y, g y * ((L y : ℂ) * star (Z y))‖ ≤ ‖U (1, 0)‖ + ‖U (-(1, 0))‖ + ‖U (0, 1)‖ +
        ‖U (-(0, 1))‖ + ‖∑ y, g y * ((L y : ℂ) * star (Z y))‖ :=
    (norm_add_le _ _).trans (add_le_add norm_add₄_le le_rfl)
  rw [hinner, htot, norm_mul, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)).trans ?_
  have hSG : 0 ≤ S * G := mul_nonneg hS0 hG0
  linear_combination u1 + u2 + u3 + u4 + hLsum + hSG

/-- The second bound of the commutator after (73.7) [tube:comm], at `α = 3/4`. -/
theorem tube_comm_rough : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (z g : Site n → ℂ),
    ‖star z ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16)) g)‖ ≤
      C * tubeSob (1 / 4) z * tubeSob (3 / 4) (tubeHat g) := by
  obtain ⟨M, hM, hdec⟩ := tubeCutoff_decay (a := 3 / 16) (by norm_num)
  refine ⟨24 * Real.pi ^ 2 * (4 * M) ^ 2 + 1, by positivity, fun n _ z g => ?_⟩
  set φ : ZMod n → ℝ := fun k => tubeBump (3 / 16) (k.val / n) with hφ
  set c : ZMod n → ℂ := fun m => (n : ℂ)⁻¹ * ∑ k, star (ZMod.stdAddChar (m * k) : ℂ) * (φ k : ℂ)
    with hc
  set d : ZMod n → ℝ := fun m => (m.valMinAbs.natAbs : ℝ) with hd
  set w : ZMod n → ℝ := fun m => (1 + d m) ^ 2 * ‖c m‖ with hw
  set K : Site n → ℝ := fun r => w r.1 * w r.2 with hK
  have hd0 : ∀ m, 0 ≤ d m := fun m => by simp only [hd]; positivity
  have hw0 : ∀ m, 0 ≤ w m := fun m => by simp only [hw]; positivity
  have hwsum : ∑ m, w m ≤ 4 * M := by
    have h1 : ∀ m, w m ≤ M * ((1 + d m) ^ 2)⁻¹ := by
      intro m
      have hpos : 0 < (1 + d m) ^ 2 := by have := hd0 m; positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      have e : w m * (1 + d m) ^ 2 = (1 + d m) ^ 4 * ‖c m‖ := by simp only [hw]; ring
      rw [e]
      exact hdec n m
    refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
    rw [← Finset.mul_sum, mul_comm 4 M]
    exact mul_le_mul_of_nonneg_left (tubeCutoff_squares n).2 hM
  have hKsum : ∑ r, K r ≤ (4 * M) ^ 2 := by
    have e : ∑ r, K r = (∑ m, w m) * ∑ m, w m := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [e, sq]
    exact mul_le_mul hwsum hwsum (Finset.sum_nonneg fun m _ => hw0 m) (by positivity)
  have hchi : ∀ r : Site n, gridHat (fun x => (tubeChi (3 / 16) x : ℂ)) r = c r.1 * c r.2 := by
    intro r
    exact tubeCutoff_factor φ r
  have hfq : ∀ p : Site n, 0 ≤ freqSq p := fun p => by unfold freqSq; positivity
  set P : Site n → ℝ := fun p => (1 + freqSq p) ^ (1 / 8 : ℝ) with hP
  have hP1 : ∀ p, 1 ≤ P p := fun p =>
    Real.one_le_rpow (by linarith [hfq p]) (by norm_num)
  have hPpow : ∀ (p : Site n) (k : ℕ), P p ^ k = (1 + freqSq p) ^ ((k : ℝ) / 8) := by
    intro p k
    simp only [hP]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hfq p])]
    congr 1
    ring
  set u : Site n → ℝ := fun p => ‖z p‖ * P p with hu
  set v : Site n → ℝ := fun q => ‖tubeHat g q‖ * P q ^ 3 with hv
  have hu2 : Real.sqrt (∑ p, u p ^ 2) = tubeSob (1 / 4) z := by
    rw [tubeSob]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hu]
    rw [mul_pow, hPpow, mul_comm]
    norm_num
  have hv2 : Real.sqrt (∑ q, v q ^ 2) = tubeSob (3 / 4) (tubeHat g) := by
    rw [tubeSob]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hv]
    rw [mul_pow, ← pow_mul, hPpow, mul_comm]
    norm_num
  have hbound : ∀ p q : Site n,
      ‖star (z p) * (((gridSymbol p - gridSymbol q : ℝ) : ℂ) *
        (gridHat (fun x => (tubeChi (3 / 16) x : ℂ)) (p - q) * tubeHat g q))‖ ≤
        24 * Real.pi ^ 2 * (u p * K (p - q) * v q) := by
    intro p q
    set H : ℝ := (1 + d (p - q).1) * (1 + d (p - q).2) with hH
    have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by linarith [hd0 (p - q).1])
      (by linarith [hd0 (p - q).2])
    have hHsymm : (1 + d (q - p).1) * (1 + d (q - p).2) = H := by
      have e : ∀ m : ZMod n, d (-m) = d m := fun m => by
        simp only [hd, ZMod.natAbs_valMinAbs_neg]
      rw [hH, show q - p = -(p - q) by abel, Prod.fst_neg, Prod.snd_neg, e, e]
    have hcomp : ∀ a b : Site n, (1 + d (a - b).1) * (1 + d (a - b).2) = H →
        P a ^ 4 ≤ H * P b ^ 4 := by
      intro a b hab
      have h1 : 1 + freqSq a ≤ (1 + freqSq b) * H ^ 2 := by
        rw [← hab]
        exact tubeCutoff_weight a b
      have h8 : ∀ s : Site n, P s ^ 8 = 1 + freqSq s := fun s => by
        rw [hPpow]; norm_num
      refine (pow_le_pow_iff_left₀ (pow_nonneg (by linarith [hP1 a]) _)
        (mul_nonneg (by linarith) (pow_nonneg (by linarith [hP1 b]) _)) two_ne_zero).1 ?_
      calc (P a ^ 4) ^ 2 = P a ^ 8 := by rw [← pow_mul]
        _ = 1 + freqSq a := h8 a
        _ ≤ (1 + freqSq b) * H ^ 2 := h1
        _ = P b ^ 8 * H ^ 2 := by rw [h8]
        _ = (H * P b ^ 4) ^ 2 := by ring
    have hsqrt : ∀ s : Site n, Real.sqrt (1 + freqSq s) = P s ^ 4 := fun s => by
      rw [hPpow, Real.sqrt_eq_rpow]; norm_num
    have hsym : |gridSymbol p - gridSymbol q| ≤ 24 * Real.pi ^ 2 * H ^ 2 * (P p * P q ^ 3) := by
      have h1 : |gridSymbol p - gridSymbol q| ≤ 12 * Real.pi ^ 2 * H * (P p ^ 4 + P q ^ 4) := by
        rw [← hsqrt, ← hsqrt]
        exact tubeCutoff_symbol p q
      have h2 := tubeCutoff_interp (hP1 p) (hP1 q) hH1 (hcomp p q hH.symm) (hcomp q p hHsymm)
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
      ring
    have hKpq : K (p - q) = H ^ 2 * (‖c (p - q).1‖ * ‖c (p - q).2‖) := by
      simp only [hK, hw, hH]
      ring
    rw [norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hchi,
      norm_mul, hKpq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsym (by positivity))
      (norm_nonneg _)).trans_eq ?_
    simp only [hu, hv]
    ring
  have hexp : star z ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16)) g) =
      ∑ p, ∑ q, star (z p) * (((gridSymbol p - gridSymbol q : ℝ) : ℂ) *
        (gridHat (fun x => (tubeChi (3 / 16) x : ℂ)) (p - q) * tubeHat g q)) := by
    simp only [dotProduct, Pi.star_apply, tubeCutoff_kernel, Finset.mul_sum]
  have hschur := tubeCutoff_schur K u v (fun r => mul_nonneg (hw0 _) (hw0 _))
  rw [hu2, hv2] at hschur
  have hnn : 0 ≤ tubeSob (1 / 4) z * tubeSob (3 / 4) (tubeHat g) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hmain : ‖star z ⬝ᵥ tubeHat (tubeComm (tubeChi (3 / 16)) g)‖ ≤
      24 * Real.pi ^ 2 * ∑ p, ∑ q, u p * K (p - q) * v q := by
    rw [hexp, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => hbound p q)
  refine hmain.trans ((mul_le_mul_of_nonneg_left (hschur.trans
    (mul_le_mul_of_nonneg_right hKsum hnn)) (by positivity)).trans ?_)
  linear_combination hnn

/-! ### The energy of a localized solution -/

/-- The mass on a square of the plane is the sum over the sites read on it, §73.2 [tube:aux]. -/
private theorem tubeCutoff_mass {n : ℕ} [NeZero n] (z : Plane) (w : Plane → ℂ) :
    ∑ y : Site n, ‖tubeRead n z w y‖ ^ 2 = tubeMass n z w := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine Finset.sum_bij (fun y _ => (z.1 + y.1.val, z.2 + y.2.val)) (fun y _ => ?_)
    (fun y _ y' _ h => ?_) (fun x hx => ?_) (fun y _ => rfl)
  · have h1 := y.1.val_lt
    have h2 := y.2.val_lt
    simp only [square, Finset.mem_product, Finset.mem_Ico]
    omega
  · simp only [Prod.mk.injEq] at h
    have h1 : y.1.val = y'.1.val := by omega
    have h2 : y.2.val = y'.2.val := by omega
    exact Prod.ext (ZMod.val_injective n h1) (ZMod.val_injective n h2)
  · simp only [square, Finset.mem_product, Finset.mem_Ico] at hx
    have key : ∀ a b : ℤ, a ≤ b → b < a + n → a + (((b - a : ℤ) : ZMod n).val : ℤ) = b := by
      intro a b h1 h2
      rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    exact ⟨(((x.1 - z.1 : ℤ) : ZMod n), ((x.2 - z.2 : ℤ) : ZMod n)), Finset.mem_univ _,
      Prod.ext (key _ _ hx.1.1 hx.1.2) (key _ _ hx.2.1 hx.2.2)⟩

/-- The equation of the plane at a site of the square away from the boundary, read on the
square, §73.2 [tube:aux]. -/
private theorem tubeCutoff_interior {lam t : ℝ} {n : ℕ} [NeZero n] (hlam : 0 < lam)
    {z : Plane} {ω : Plane → ℝ} {w p₀ : Plane → ℂ} (heq : TubeEq lam n t z ω w p₀)
    (y : Site n) (h1 : 1 ≤ y.1.val) (h2 : y.1.val + 2 ≤ n) (h3 : 1 ≤ y.2.val)
    (h4 : y.2.val + 2 ≤ n) :
    gridLap (tubeRead n z w) y +
        (((lam * n) ^ 2 * tubeConst n - lam * n * n * tubeRead n z ω y : ℝ) : ℂ) *
          tubeRead n z w y =
      (t : ℂ) * tubeRead n z w y + tubeRead n z p₀ y := by
  have : Fact (1 < n) := ⟨by omega⟩
  have hmem : (z.1 + y.1.val, z.2 + y.2.val) ∈ square (z.1 + 1, z.2 + 1) (n - 2) := by
    simp only [square, Finset.mem_product, Finset.mem_Ico]
    omega
  have h := heq _ hmem
  have hsqrt : Real.sqrt (invDisorder lam) = lam⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hlam.le]
  have up : ∀ k : ZMod n, k.val + 2 ≤ n → (((k + 1).val : ℕ) : ℤ) = k.val + 1 := by
    intro k hk
    rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
    push_cast
    ring
  have down : ∀ k : ZMod n, 1 ≤ k.val → (((k - 1).val : ℕ) : ℤ) = k.val - 1 := by
    intro k hk
    rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
    omega
  have r1 : tubeRead n z w (y + (1, 0)) =
      w ((z.1 + y.1.val, z.2 + y.2.val) + (1, 0)) := by
    unfold tubeRead
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, up y.1 h2]; ring
    · simp only [Prod.snd_add, add_zero]
  have r2 : tubeRead n z w (y - (1, 0)) =
      w ((z.1 + y.1.val, z.2 + y.2.val) - (1, 0)) := by
    unfold tubeRead
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, down y.1 h1]; ring
    · simp only [Prod.snd_sub, sub_zero]
  have r3 : tubeRead n z w (y + (0, 1)) =
      w ((z.1 + y.1.val, z.2 + y.2.val) + (0, 1)) := by
    unfold tubeRead
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, add_zero]
    · simp only [Prod.snd_add, up y.2 h4]; ring
  have r4 : tubeRead n z w (y - (0, 1)) =
      w ((z.1 + y.1.val, z.2 + y.2.val) - (0, 1)) := by
    unfold tubeRead
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, sub_zero]
    · simp only [Prod.snd_sub, down y.2 h3]; ring
  have r0 : tubeRead n z w y = w (z.1 + y.1.val, z.2 + y.2.val) := rfl
  have rω : tubeRead n z ω y = ω (z.1 + y.1.val, z.2 + y.2.val) := rfl
  have rp : tubeRead n z p₀ y = p₀ (z.1 + y.1.val, z.2 + y.2.val) := rfl
  simp only [gridLap, nbrSum, Complex.real_smul, r1, r2, r3, r4, r0, rω, rp]
  rw [← h]
  simp only [planeApply, hsqrt, div_inv_eq_mul]
  push_cast
  ring

/-- The real part of the form of the commutator against the cut function is bounded by the
squares of the differences of the cutoff, §73.2 [tube:aux]. -/
private theorem tubeCutoff_edges {n : ℕ} [NeZero n] (χ : Site n → ℝ) (v : Site n → ℂ) {B : ℝ}
    (h1 : ∀ x, |χ x - χ (x + (1, 0))| ≤ B) (h2 : ∀ x, |χ x - χ (x + (0, 1))| ≤ B) :
    (∑ y, star ((χ y : ℂ) * v y) * tubeComm χ v y).re ≤
      (n : ℝ) ^ 2 * (2 * B ^ 2 * ∑ y, ‖v y‖ ^ 2) := by
  set E : Site n → ℝ := fun s => ∑ y, (χ y - χ (y + s)) * χ y * (star (v y) * v (y + s)).re
    with hE
  have pair : ∀ s : Site n, (∀ x, |χ x - χ (x + s)| ≤ B) →
      E s + E (-s) ≤ B ^ 2 * ∑ y, ‖v y‖ ^ 2 := by
    intro s hs
    have hback : E (-s) = ∑ x, (χ (x + s) - χ x) * χ (x + s) * (star (v x) * v (x + s)).re := by
      refine (Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_).symm
      simp only [Equiv.coe_addRight, add_neg_cancel_right]
      have e : (star (v (x + s)) * v x).re = (star (v x) * v (x + s)).re := by
        rw [← Complex.conj_re (star (v x) * v (x + s)), map_mul, Complex.star_def,
          Complex.conj_conj, mul_comm]
      rw [e]
    have hshift : ∑ x, ‖v (x + s)‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 :=
      Equiv.sum_comp (Equiv.addRight s) fun x => ‖v x‖ ^ 2
    have htot : E s + E (-s) =
        ∑ x, (χ x - χ (x + s)) ^ 2 * (star (v x) * v (x + s)).re := by
      rw [hback, hE, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hterm : ∀ x, (χ x - χ (x + s)) ^ 2 * (star (v x) * v (x + s)).re ≤
        B ^ 2 * ((‖v x‖ ^ 2 + ‖v (x + s)‖ ^ 2) / 2) := by
      intro x
      have h3 : (star (v x) * v (x + s)).re ≤ (‖v x‖ ^ 2 + ‖v (x + s)‖ ^ 2) / 2 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
        linarith [two_mul_le_add_sq ‖v x‖ ‖v (x + s)‖]
      have h4 : (χ x - χ (x + s)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs x) 2
      exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h4 (by positivity))
    rw [htot]
    refine (Finset.sum_le_sum fun x _ => hterm x).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hshift]
    ring
  have hre : ∀ (y s : Site n),
      (star ((χ y : ℂ) * v y) * (((χ y - χ (y + s) : ℝ) : ℂ) * v (y + s))).re =
        (χ y - χ (y + s)) * χ y * (star (v y) * v (y + s)).re := by
    intro y s
    have e : star ((χ y : ℂ) * v y) * (((χ y - χ (y + s) : ℝ) : ℂ) * v (y + s)) =
        (((χ y - χ (y + s)) * χ y : ℝ) : ℂ) * (star (v y) * v (y + s)) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [e, Complex.re_ofReal_mul]
  have hsum : (∑ y, star ((χ y : ℂ) * v y) * tubeComm χ v y).re =
      (n : ℝ) ^ 2 * (E (1, 0) + E (-(1, 0)) + E (0, 1) + E (-(0, 1))) := by
    have h4 : ∀ y, (star ((χ y : ℂ) * v y) * tubeComm χ v y).re = (n : ℝ) ^ 2 *
        ((χ y - χ (y + (1, 0))) * χ y * (star (v y) * v (y + (1, 0))).re +
          (χ y - χ (y + -(1, 0))) * χ y * (star (v y) * v (y + -(1, 0))).re +
          (χ y - χ (y + (0, 1))) * χ y * (star (v y) * v (y + (0, 1))).re +
          (χ y - χ (y + -(0, 1))) * χ y * (star (v y) * v (y + -(0, 1))).re) := by
      intro y
      rw [tubeCutoff_comm_eq, mul_left_comm, show (n : ℂ) ^ 2 = (((n : ℝ) ^ 2 : ℝ) : ℂ) by
        push_cast; rfl, Complex.re_ofReal_mul]
      simp only [mul_add, Complex.add_re, hre]
    rw [Complex.re_sum]
    simp only [h4, hE]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have p1 := pair (1, 0) h1
  have p2 := pair (0, 1) h2
  linear_combination p1 + p2

/-- The energy of `χ w` for a solution of `(K - t) w = p₀` in the interior of a square: the form is
`t ‖χ w‖² + Re ⟨χ² w, p₀⟩ + O(‖w‖²)`, before (73.7) [tube:comm]. -/
theorem tube_cut_energy : ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (n : ℕ) [NeZero n], 0 < lam → 32 ≤ n →
    ∀ (a t : ℝ), a = 1 / 16 ∨ a = 3 / 16 → ∀ (z : Plane) (ω : Plane → ℝ) (w p₀ : Plane → ℂ),
    TubeEq lam n t z ω w p₀ →
      (star (tubeCutHat n a z w) ⬝ᵥ
          (tubeOp (lam * n) (tubeRead n z ω)).mulVec (tubeCutHat n a z w)).re ≤
        t * tubeSob 0 (tubeCutHat n a z w) ^ 2 +
          C * (tubeMass n z w + Real.sqrt (tubeMass n z w * tubeMass n z p₀)) := by
  obtain ⟨M₁, hM₁, h₁⟩ := tubeCutoff_first (a := 1 / 16) (by norm_num)
  obtain ⟨M₂, hM₂, h₂⟩ := tubeCutoff_first (a := 3 / 16) (by norm_num)
  refine ⟨1 + 2 * (M₁ + M₂) ^ 2, by positivity,
    fun lam n _ hlam hn a t ha z ω w p₀ heq => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn32 : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 1 / 16 ≤ a := by rcases ha with rfl | rfl <;> norm_num
  set φ : ZMod n → ℝ := fun k => tubeBump a (k.val / n) with hφ
  set χ : Site n → ℝ := tubeChi a with hχ
  set v : Site n → ℂ := tubeRead n z w with hv
  set f : Site n → ℂ := fun y => (χ y : ℂ) * v y with hf
  set V : Site n → ℝ := tubeRead n z ω with hV
  set Kv : Site n → ℂ := fun y => gridLap v y +
    (((lam * n) ^ 2 * tubeConst n - lam * n * n * V y : ℝ) : ℂ) * v y with hKv
  have hfirst : ∀ k : ZMod n, |φ k - φ (k + 1)| ≤ (M₁ + M₂) / n := by
    intro k
    rw [abs_sub_comm]
    rcases ha with rfl | rfl
    · exact (h₁ n k).trans (by gcongr; linarith)
    · exact (h₂ n k).trans (by gcongr; linarith)
  have hχφ : ∀ x, χ x = φ x.1 * φ x.2 := fun x => by rw [hχ, hφ, tubeChi]
  have hφ1 : ∀ k, |φ k| ≤ 1 := fun k => tubeCutoff_bump_abs _ _
  have hprod : ∀ α β : ℝ, |α| ≤ (M₁ + M₂) / n → |β| ≤ 1 → |α * β| ≤ (M₁ + M₂) / n := by
    intro α β hα hβ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hβ).trans hα
  have hχ1 : ∀ x, |χ x - χ (x + (1, 0))| ≤ (M₁ + M₂) / n := by
    intro x
    have e : χ x - χ (x + (1, 0)) = (φ x.1 - φ (x.1 + 1)) * φ x.2 := by
      rw [hχφ, hχφ, Prod.fst_add, Prod.snd_add, add_zero]; ring
    rw [e]
    exact hprod _ _ (hfirst _) (hφ1 _)
  have hχ2 : ∀ x, |χ x - χ (x + (0, 1))| ≤ (M₁ + M₂) / n := by
    intro x
    have e : χ x - χ (x + (0, 1)) = (φ x.2 - φ (x.2 + 1)) * φ x.1 := by
      rw [hχφ, hχφ, Prod.fst_add, Prod.snd_add, add_zero]; ring
    rw [e]
    exact hprod _ _ (hfirst _) (hφ1 _)
  have hsupp : ∀ y : Site n, χ y ≠ 0 → Kv y = (t : ℂ) * v y + tubeRead n z p₀ y := by
    intro y hy
    rw [hχ, tubeChi] at hy
    obtain ⟨y1, y2⟩ := mul_ne_zero_iff.1 hy
    have key : ∀ k : ℕ, tubeBump a (k / n) ≠ 0 → 1 ≤ k ∧ k + 2 ≤ n := by
      intro k hk
      obtain ⟨a1, a2⟩ := tubeCutoff_bump_supp hk
      have b1 : 1 / 16 < (k : ℝ) / n := lt_of_le_of_lt ha0 a1
      have b2 : (k : ℝ) / n < 15 / 16 := by linarith
      rw [lt_div_iff₀ hn0] at b1
      rw [div_lt_iff₀ hn0] at b2
      have c1 : (1 : ℝ) < k := by linarith
      have c2 : (k : ℝ) + 1 < n := by linarith
      have d1 : 1 < k := by exact_mod_cast c1
      have d2 : k + 1 < n := by exact_mod_cast c2
      omega
    obtain ⟨p1, p2⟩ := key _ y1
    obtain ⟨p3, p4⟩ := key _ y2
    exact tubeCutoff_interior hlam heq y p1 p2 p3 p4
  have hop : (tubeOp (lam * n) V).mulVec (tubeHat f) =
      tubeHat fun x => (χ x : ℂ) * Kv x + tubeComm χ v x := by
    rw [← tubeHat_op]
    congr 1
    funext x
    simp only [tubeComm, hKv, hf]
    ring
  have hcut : tubeCutHat n a z w = tubeHat f := rfl
  have hform : star (tubeCutHat n a z w) ⬝ᵥ
      (tubeOp (lam * n) V).mulVec (tubeCutHat n a z w) =
        (∑ y, star (f y) * ((χ y : ℂ) * Kv y)) + ∑ y, star (f y) * tubeComm χ v y := by
    rw [hcut, hop, tubeCutoff_inner, ← Finset.sum_add_distrib]
    simp only [dotProduct, Pi.star_apply, mul_add]
  have hsob : tubeSob 0 (tubeCutHat n a z w) ^ 2 = ∑ y, ‖f y‖ ^ 2 := by
    rw [tubeSob, Real.sq_sqrt, ← (tubeHat_inv f).2.2, hcut]
    · exact Finset.sum_congr rfl fun p _ => by rw [Real.rpow_zero, one_mul]
    · exact Finset.sum_nonneg fun p _ => by rw [Real.rpow_zero, one_mul]; positivity
  have hmain : (∑ y, star (f y) * ((χ y : ℂ) * Kv y)).re ≤
      t * (∑ y, ‖f y‖ ^ 2) + Real.sqrt (tubeMass n z w * tubeMass n z p₀) := by
    have hterm : ∀ y, (star (f y) * ((χ y : ℂ) * Kv y)).re ≤
        t * ‖f y‖ ^ 2 + ‖v y‖ * ‖tubeRead n z p₀ y‖ := by
      intro y
      by_cases hy : χ y = 0
      · have : f y = 0 := by simp only [hf, hy, Complex.ofReal_zero, zero_mul]
        rw [this]
        simp only [star_zero, zero_mul, Complex.zero_re, norm_zero]
        rw [zero_pow two_ne_zero, mul_zero, zero_add]
        positivity
      · have e : star (f y) * ((χ y : ℂ) * Kv y) =
            (t : ℂ) * (star (f y) * f y) +
              ((χ y ^ 2 : ℝ) : ℂ) * (star (v y) * tubeRead n z p₀ y) := by
          rw [hsupp y hy]
          simp only [hf, star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast
          ring
        have e2 : (star (f y) * f y).re = ‖f y‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, e2]
        refine add_le_add le_rfl ?_
        have hχ01 : χ y ^ 2 ≤ 1 := by
          have h1 := tubeCutoff_bump_mem a (y.1.val / n)
          have h2 := tubeCutoff_bump_mem a (y.2.val / n)
          rw [hχ, tubeChi]
          exact pow_le_one₀ (mul_nonneg h1.1 h2.1)
            ((mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1))
        have h3 : (star (v y) * tubeRead n z p₀ y).re ≤ ‖v y‖ * ‖tubeRead n z p₀ y‖ := by
          refine (Complex.re_le_norm _).trans_eq ?_
          rw [norm_mul, norm_star]
        exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans
          (mul_le_of_le_one_left (by positivity) hχ01)
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
    rw [hv, tubeCutoff_mass, tubeCutoff_mass, ← Real.sqrt_mul]
    unfold tubeMass
    positivity
  have hedge : (∑ y, star (f y) * tubeComm χ v y).re ≤
      2 * (M₁ + M₂) ^ 2 * tubeMass n z w := by
    refine (tubeCutoff_edges χ v hχ1 hχ2).trans_eq ?_
    rw [hv, tubeCutoff_mass]
    field_simp
  have hmass : 0 ≤ tubeMass n z w := by unfold tubeMass; positivity
  rw [hform, hsob, Complex.add_re]
  refine (add_le_add hmain hedge).trans ?_
  have h3 : 0 ≤ (M₁ + M₂) ^ 2 * Real.sqrt (tubeMass n z w * tubeMass n z p₀) := by positivity
  linear_combination hmass + 2 * h3

end AndersonEdge
