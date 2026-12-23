module

public import Anderson2D.Fourier.Torus
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Grid errors and crude decay

The grid average of a Lipschitz test differs from its torus average by at most `2πK/L`
(§5.1.2 [sc-A3-2]); the free averages differ by at most `8π/(L η²)`; and the free kernel decays
exponentially in the periodic graph distance at rate `η/16` (§5.1.7 [sc-A3-7]).
-/

@[expose] public section

open scoped Real
open Filter Topology

noncomputable section

namespace Anderson2D.Fourier

variable {L : ℕ} [NeZero L]

/-! ### Riemann sums -/

/-- A sum over `ℤ/L` of a function of the grid frequency is a sum over `0, …, L − 1`. -/
private lemma sum_freq (F : ℝ → ℂ) :
    ∑ j : ZMod L, F (freq L j) = ∑ n ∈ Finset.range L, F (2 * π * n / L) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => F (2 * π * n / (m.succ : ℕ))) m.succ

/-- The integral over `[0, 2π]` is the sum of the integrals over the `L` grid intervals. -/
private lemma integral_eq_sum_grid (g : ℝ → ℂ) (hg : Continuous g) :
    ∫ p in (0 : ℝ)..2 * π, g p =
      ∑ n ∈ Finset.range L, ∫ p in (2 * π * n / L)..(2 * π * n / L + 2 * π / L), g p := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hstep : ∀ n : ℕ, 2 * π * n / L + 2 * π / L = 2 * π * (n + 1 : ℕ) / L := by
    intro n
    push_cast
    ring
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := g) (a := fun n : ℕ => 2 * π * n / L) (n := L) fun k _ => hg.intervalIntegrable _ _
  simp only [hstep]
  rw [h]
  simp [hL]

/-- The integral over a grid box of the difference between the value of `f` at the lower corner
and `f` is at most `K h³`, `h` the side of the box. -/
private lemma norm_box_le (f : ℝ × ℝ → ℂ) (K : NNReal) (hf : LipschitzWith K f) (a b h : ℝ)
    (hh : 0 ≤ h) :
    ‖∫ p₁ in a..(a + h), ∫ p₂ in b..(b + h), (f (a, b) - f (p₁, p₂))‖ ≤ K * h * h * h := by
  have hpt : ∀ p₁ ∈ Set.uIoc a (a + h), ∀ p₂ ∈ Set.uIoc b (b + h),
      ‖f (a, b) - f (p₁, p₂)‖ ≤ K * h := by
    intro p₁ hp₁ p₂ hp₂
    rw [Set.uIoc_of_le (by linarith)] at hp₁ hp₂
    rw [← dist_eq_norm]
    refine (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [Prod.dist_eq]
    refine max_le ?_ ?_ <;> rw [Real.dist_eq, abs_le] <;> constructor <;>
      linarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * h * h)
    fun p₁ hp₁ => ?_).trans_eq ?_
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * h)
      (hpt p₁ hp₁)).trans_eq ?_
    rw [add_sub_cancel_left, abs_of_nonneg hh]
  · rw [add_sub_cancel_left, abs_of_nonneg hh]

/-- Grid error for a Lipschitz test (sup metric on `ℝ × ℝ`): `|⟨f⟩_L − ∫_p f| ≤ 2πK/L`. -/
theorem gridAvg_sub_torusAvg_le (f : ℝ × ℝ → ℂ) (K : NNReal) (hf : LipschitzWith K f) :
    ‖gridAvg L f - torusAvg f‖ ≤ 2 * π / L * K := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  set h : ℝ := 2 * π / L with hh
  set a : ℕ → ℝ := fun n => 2 * π * n / L with ha
  have hh0 : 0 ≤ h := by positivity
  have hcont : Continuous f := hf.continuous
  have hpair : ∀ p₁ : ℝ, Continuous fun p₂ => f (p₁, p₂) := fun p₁ =>
    hcont.comp (continuous_const.prodMk continuous_id)
  have hinner : ∀ c d : ℝ, Continuous fun p₁ => ∫ p₂ in c..d, f (p₁, p₂) := fun c d =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p₁ p₂ => f (p₁, p₂)) hcont c d
  have htorus : (∫ p₁ in (0 : ℝ)..2 * π, ∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)) =
      ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L,
        ∫ p₁ in a n..(a n + h), ∫ p₂ in a m..(a m + h), f (p₁, p₂) := by
    have h2 : ∀ p₁ : ℝ, (∫ p₂ in (0 : ℝ)..2 * π, f (p₁, p₂)) =
        ∑ m ∈ Finset.range L, ∫ p₂ in a m..(a m + h), f (p₁, p₂) := fun p₁ =>
      integral_eq_sum_grid (L := L) _ (hpair p₁)
    simp only [h2]
    rw [integral_eq_sum_grid (L := L) _
      (continuous_finsetSum _ fun m _ => hinner (a m) (a m + h))]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact intervalIntegral.integral_finsetSum fun m _ =>
      (hinner (a m) (a m + h)).intervalIntegrable _ _
  have hgrid : ∑ k : Site L, f (freq L k.1, freq L k.2) =
      ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L, f (a n, a m) := by
    rw [Fintype.sum_prod_type]
    rw [sum_freq (L := L) fun p₁ => ∑ j : ZMod L, f (p₁, freq L j)]
    exact Finset.sum_congr rfl fun n _ => sum_freq (L := L) fun p₂ => f (a n, p₂)
  have hbox : ∀ n m : ℕ,
      (∫ p₁ in a n..(a n + h), ∫ p₂ in a m..(a m + h), (f (a n, a m) - f (p₁, p₂))) =
        (h : ℂ) ^ 2 * f (a n, a m) -
          ∫ p₁ in a n..(a n + h), ∫ p₂ in a m..(a m + h), f (p₁, p₂) := by
    intro n m
    have hin : ∀ p₁ : ℝ, (∫ p₂ in a m..(a m + h), (f (a n, a m) - f (p₁, p₂))) =
        (h : ℂ) * f (a n, a m) - ∫ p₂ in a m..(a m + h), f (p₁, p₂) := by
      intro p₁
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((hpair p₁).intervalIntegrable _ _), intervalIntegral.integral_const,
        add_sub_cancel_left, Complex.real_smul]
    simp only [hin]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hinner _ _).intervalIntegrable _ _), intervalIntegral.integral_const,
      add_sub_cancel_left, Complex.real_smul, sq, mul_assoc]
  have hdiff : gridAvg L f - torusAvg f = ((2 * π : ℂ) ^ 2)⁻¹ *
      ∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L,
        ∫ p₁ in a n..(a n + h), ∫ p₂ in a m..(a m + h), (f (a n, a m) - f (p₁, p₂)) := by
    have hcoef : ((L : ℂ) ^ 2)⁻¹ = ((2 * π : ℂ) ^ 2)⁻¹ * (h : ℂ) ^ 2 := by
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [hh]
      push_cast
      field_simp
    simp only [hbox, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [gridAvg, torusAvg, htorus, hgrid, hcoef, mul_sub, mul_assoc]
  have hnorm : ‖((2 * π : ℂ) ^ 2)⁻¹‖ = ((2 * π) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
      Complex.norm_ofNat]
  have hsum : ‖∑ n ∈ Finset.range L, ∑ m ∈ Finset.range L,
      ∫ p₁ in a n..(a n + h), ∫ p₂ in a m..(a m + h), (f (a n, a m) - f (p₁, p₂))‖ ≤
      (L : ℝ) * ((L : ℝ) * (K * h * h * h)) := by
    refine (norm_sum_le_of_le _ fun n _ => norm_sum_le_of_le _ fun m _ =>
      norm_box_le f K hf (a n) (a m) h hh0).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdiff, norm_mul, hnorm]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [hh]
  field_simp

/-- The function `p ↦ (e(p) − z)⁻¹` is `4/η²`-Lipschitz, `η = Im z > 0`. -/
private lemma lipschitzWith_resolvent (z : ℂ) (hz : 0 < z.im) :
    LipschitzWith (Real.toNNReal (4 / z.im ^ 2)) fun p : ℝ × ℝ => ((symbol p : ℂ) - z)⁻¹ := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hlow : ∀ r : ℝ × ℝ, z.im ≤ ‖(symbol r : ℂ) - z‖ := by
    intro r
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [abs_of_pos hz]
  have hne : ∀ r : ℝ × ℝ, (symbol r : ℂ) - z ≠ 0 := by
    intro r h
    have := hlow r
    rw [h, norm_zero] at this
    linarith
  have h1 : |q.1 - p.1| ≤ dist p q := by
    rw [abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have h2 : |q.2 - p.2| ≤ dist p q := by
    rw [abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hsym : |symbol q - symbol p| ≤ 4 * dist p q := by
    have c1 := abs_le.mp ((Real.abs_cos_sub_cos_le q.1 p.1).trans h1)
    have c2 := abs_le.mp ((Real.abs_cos_sub_cos_le q.2 p.2).trans h2)
    rw [abs_le]
    unfold symbol
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have hnum : ‖((symbol q : ℂ) - z) - ((symbol p : ℂ) - z)‖ = |symbol q - symbol p| := by
    rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [inv_sub_inv (hne p) (hne q), norm_div, norm_mul, hnum, div_mul_eq_mul_div, sq]
  exact div_le_div₀ (by positivity) hsym (mul_pos hz hz)
    (mul_le_mul (hlow p) (hlow q) hz.le (norm_nonneg _))

/-- Grid error of the free average: `|F_L(z) − F(z)| ≤ 8π/(L η²)` for `η = Im z > 0`. -/
theorem freeGreenAvg_sub_freeTorusAvg (z : ℂ) (hz : 0 < z.im) :
    ‖freeGreenAvg L z - freeTorusAvg z‖ ≤ 8 * π / (L * z.im ^ 2) := by
  refine (gridAvg_sub_torusAvg_le _ _ (lipschitzWith_resolvent z hz)).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp
  ring

/-! ### Crude exponential decay (exponential conjugation) -/

/-- The periodic distance is the absolute value of the representative of the difference that is
closest to zero. -/
private lemma cyclicDist_eq_natAbs (x y : ZMod L) :
    cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- A shift of the first point raises the periodic distance by at most the length of the
shift. -/
private lemma cyclicDist_add_le (x y s : ZMod L) :
    cyclicDist (x + s) y ≤ cyclicDist x y + s.valMinAbs.natAbs := by
  rw [cyclicDist_eq_natAbs, cyclicDist_eq_natAbs, add_sub_right_comm]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The periodic graph distance to `u` changes by at most one under a shift of length at most
one. -/
private lemma cyclicDist_shift (x u s : Site L)
    (hs : s.1.valMinAbs.natAbs + s.2.valMinAbs.natAbs ≤ 1) :
    |((cyclicDist x.1 u.1 + cyclicDist x.2 u.2 : ℕ) : ℝ) -
      ((cyclicDist (x + s).1 u.1 + cyclicDist (x + s).2 u.2 : ℕ) : ℝ)| ≤ 1 := by
  have hback : ∀ a b t : ZMod L, cyclicDist a b ≤ cyclicDist (a + t) b + t.valMinAbs.natAbs := by
    intro a b t
    have h := cyclicDist_add_le (a + t) b (-t)
    rwa [add_neg_cancel_right, ZMod.natAbs_valMinAbs_neg] at h
  have h1 : cyclicDist x.1 u.1 + cyclicDist x.2 u.2 ≤
      cyclicDist (x + s).1 u.1 + cyclicDist (x + s).2 u.2 + 1 := by
    have a1 := hback x.1 u.1 s.1
    have a2 := hback x.2 u.2 s.2
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have h2 : cyclicDist (x + s).1 u.1 + cyclicDist (x + s).2 u.2 ≤
      cyclicDist x.1 u.1 + cyclicDist x.2 u.2 + 1 := by
    have a1 := cyclicDist_add_le x.1 u.1 s.1
    have a2 := cyclicDist_add_le x.2 u.2 s.2
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have h1r : ((cyclicDist x.1 u.1 + cyclicDist x.2 u.2 : ℕ) : ℝ) ≤
      ((cyclicDist (x + s).1 u.1 + cyclicDist (x + s).2 u.2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1
  have h2r : ((cyclicDist (x + s).1 u.1 + cyclicDist (x + s).2 u.2 : ℕ) : ℝ) ≤
      ((cyclicDist x.1 u.1 + cyclicDist x.2 u.2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The unit residue has length at most one. -/
private lemma natAbs_valMinAbs_one_le : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

/-- Energy estimate for one column of a conjugated resolvent. If `v` solves the resolvent
equation with source at `u`, the four hopping terms multiplied by `1 + β` with `|β| ≤ η/8`,
then `|v_x| ≤ 2/η`. -/
private lemma norm_le_of_energy (z : ℂ) (hz : 0 < z.im) (u : Site L) (s : Fin 4 → Site L)
    (hs : ∀ f : Site L → ℂ, ∑ i, f (-(s i)) = ∑ i, f (s i))
    (β : Fin 4 → Site L → ℂ) (hβ : ∀ i y, ‖β i y‖ ≤ z.im / 8) (v : Site L → ℂ)
    (hv : ∀ y, (∑ i, (1 + β i y) * v (y + s i)) - z * v y = if y = u then 1 else 0)
    (x : Site L) : ‖v x‖ ≤ 2 / z.im := by
  set S : ℝ := ∑ y, ‖v y‖ ^ 2 with hS
  set T : ℂ := ∑ y, (starRingEnd ℂ) (v y) * ∑ i, v (y + s i) with hT
  set R : ℂ := ∑ y, (starRingEnd ℂ) (v y) * ∑ i, β i y * v (y + s i) with hR
  have hshift : ∀ t : Site L, ∑ y, ‖v (y + t)‖ ^ 2 = S := fun t =>
    Fintype.sum_equiv (Equiv.addRight t) _ (fun y => ‖v y‖ ^ 2) fun _ => rfl
  have hid : T + R - z * (S : ℂ) = (starRingEnd ℂ) (v u) := by
    have h : ∑ y, (starRingEnd ℂ) (v y) * ((∑ i, (1 + β i y) * v (y + s i)) - z * v y) =
        (starRingEnd ℂ) (v u) := by
      simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← h, hT, hR, hS]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
    rw [← Complex.conj_mul']
    ring
  have hTreal : (starRingEnd ℂ) T = T := by
    have h1 : (starRingEnd ℂ) T = ∑ i, ∑ y, v y * (starRingEnd ℂ) (v (y + s i)) := by
      simp only [hT, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : ∀ i, ∑ y, v y * (starRingEnd ℂ) (v (y + s i)) =
        ∑ y, (starRingEnd ℂ) (v y) * v (y + -(s i)) := fun i =>
      Fintype.sum_equiv (Equiv.addRight (s i)) _ _ fun y => by
        simp only [Equiv.coe_addRight, add_neg_cancel_right]
        rw [mul_comm]
    rw [h1, hT]
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, hs fun t => v (y + t)]
  have hTim : T.im = 0 := Complex.conj_eq_iff_im.mp hTreal
  have him : z.im * S = R.im + (v u).im := by
    have h := congrArg Complex.im hid
    rw [Complex.sub_im, Complex.add_im, Complex.im_mul_ofReal, Complex.conj_im, hTim] at h
    linarith
  have hRle : ‖R‖ ≤ z.im / 2 * S := by
    have hterm : ∀ y i, ‖(starRingEnd ℂ) (v y) * (β i y * v (y + s i))‖ ≤
        z.im / 16 * (‖v y‖ ^ 2 + ‖v (y + s i)‖ ^ 2) := by
      intro y i
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have hsq : 2 * ‖v y‖ * ‖v (y + s i)‖ ≤ ‖v y‖ ^ 2 + ‖v (y + s i)‖ ^ 2 :=
        two_mul_le_add_sq _ _
      calc ‖v y‖ * (‖β i y‖ * ‖v (y + s i)‖)
          ≤ ‖v y‖ * (z.im / 8 * ‖v (y + s i)‖) := by
            gcongr
            exact hβ i y
        _ = z.im / 16 * (2 * ‖v y‖ * ‖v (y + s i)‖) := by ring
        _ ≤ z.im / 16 * (‖v y‖ ^ 2 + ‖v (y + s i)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    have hbound : ‖R‖ ≤ ∑ y, ∑ i, z.im / 16 * (‖v y‖ ^ 2 + ‖v (y + s i)‖ ^ 2) := by
      rw [hR]
      refine norm_sum_le_of_le _ fun y _ => ?_
      rw [Finset.mul_sum]
      exact norm_sum_le_of_le _ fun i _ => hterm y i
    refine hbound.trans_eq ?_
    rw [Finset.sum_comm]
    have hdir : ∀ i, ∑ y, z.im / 16 * (‖v y‖ ^ 2 + ‖v (y + s i)‖ ^ 2) = z.im / 8 * S := by
      intro i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift, ← hS]
      ring
    simp only [hdir, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hmem : ∀ y, ‖v y‖ ≤ Real.sqrt S := by
    intro y
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun w => ‖v w‖ ^ 2) (fun w _ => sq_nonneg _)
      (Finset.mem_univ y)
  have hS0 : 0 ≤ S := by positivity
  have hquad : z.im / 2 * Real.sqrt S ^ 2 ≤ Real.sqrt S := by
    rw [Real.sq_sqrt hS0]
    have h1 : R.im ≤ z.im / 2 * S := (Complex.im_le_norm R).trans hRle
    have h2 : (v u).im ≤ Real.sqrt S := (Complex.im_le_norm _).trans (hmem u)
    linarith
  refine (hmem x).trans ?_
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ hz]
    have h : z.im / 2 * Real.sqrt S ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hpos
      rw [one_mul, mul_assoc, ← sq]
      exact hquad
    linarith

/-- The equation `(A − z) F = 1` at the entry `(y, u)`. -/
private lemma freeKernel_resolvent_entry (z : ℂ) (hz : z.im ≠ 0) (y u : Site L) :
    freeKernel L z (y + (1, 0)) u + freeKernel L z (y + -(1, 0)) u +
        freeKernel L z (y + (0, 1)) u + freeKernel L z (y + -(0, 1)) u -
        z * freeKernel L z y u = if y = u then 1 else 0 := by
  have h := congrFun (congrFun (hopping_sub_smul_mul_freeKernel (L := L) z hz) y) u
  rw [sub_mul, Matrix.sub_apply, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at h
  rw [← h]
  simp only [← sub_eq_add_neg, Matrix.mul_apply, hopping, Matrix.of_apply, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `|F_xu| ≤ (2/η) exp(−(η/16) d_g(x,u))` for `0 < η = Im z ≤ 1`, with the periodic graph
distance `d_g`. -/
theorem freeKernel_norm_le_exp (z : ℂ) (hz : 0 < z.im) (hz1 : z.im ≤ 1) (x u : Site L) :
    ‖freeKernel L z x u‖ ≤
      2 / z.im * Real.exp (-(z.im / 16) *
        ((cyclicDist x.1 u.1 + cyclicDist x.2 u.2 : ℕ) : ℝ)) := by
  set φ : Site L → ℝ := fun y => ((cyclicDist y.1 u.1 + cyclicDist y.2 u.2 : ℕ) : ℝ) with hφ
  set κ : ℝ := z.im / 16 with hκ
  set s : Fin 4 → Site L := ![(1, 0), -(1, 0), (0, 1), -(0, 1)] with hsdef
  set v : Site L → ℂ := fun y => (Real.exp (κ * φ y) : ℂ) * freeKernel L z y u with hvdef
  set β : Fin 4 → Site L → ℂ :=
    fun i y => ((Real.exp (κ * (φ y - φ (y + s i))) - 1 : ℝ) : ℂ) with hβdef
  have hs : ∀ f : Site L → ℂ, ∑ i, f (-(s i)) = ∑ i, f (s i) := by
    intro f
    simp only [hsdef, Fin.sum_univ_four, Matrix.cons_val, neg_neg]
    ring
  have hlen : ∀ i, (s i).1.valMinAbs.natAbs + (s i).2.valMinAbs.natAbs ≤ 1 := by
    have h1 := natAbs_valMinAbs_one_le (L := L)
    intro i
    fin_cases i <;> simpa [hsdef, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_zero] using h1
  have hκ0 : 0 ≤ κ := by positivity
  have hβ : ∀ i y, ‖β i y‖ ≤ z.im / 8 := by
    intro i y
    have ht : |κ * (φ y - φ (y + s i))| ≤ κ := by
      rw [abs_mul, abs_of_nonneg hκ0]
      exact mul_le_of_le_one_right hκ0 (cyclicDist_shift y u (s i) (hlen i))
    have hκ1 : κ ≤ 1 := by
      rw [hκ]
      linarith
    simp only [hβdef, Complex.norm_real, Real.norm_eq_abs]
    refine (Real.abs_exp_sub_one_le (ht.trans hκ1)).trans ?_
    rw [hκ] at ht ⊢
    linarith
  have hφu : φ u = 0 := by
    simp [hφ, cyclicDist]
  have hv : ∀ y, (∑ i, (1 + β i y) * v (y + s i)) - z * v y = if y = u then 1 else 0 := by
    intro y
    have hterm : ∀ i, (1 + β i y) * v (y + s i) =
        (Real.exp (κ * φ y) : ℂ) * freeKernel L z (y + s i) u := by
      intro i
      have hexp : Real.exp (κ * φ y) =
          Real.exp (κ * (φ y - φ (y + s i))) * Real.exp (κ * φ (y + s i)) := by
        rw [← Real.exp_add]
        ring_nf
      simp only [hβdef, hvdef]
      rw [hexp]
      push_cast
      ring
    have hres := freeKernel_resolvent_entry z hz.ne' y u
    have hfour : ∑ i, freeKernel L z (y + s i) u =
        freeKernel L z (y + (1, 0)) u + freeKernel L z (y + -(1, 0)) u +
          freeKernel L z (y + (0, 1)) u + freeKernel L z (y + -(0, 1)) u := by
      simp only [hsdef, Fin.sum_univ_four, Matrix.cons_val]
    simp only [hterm]
    rw [← Finset.mul_sum, hfour, hvdef, mul_left_comm z, ← mul_sub, hres]
    split_ifs with h
    · rw [h, hφu, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
    · rw [mul_zero]
  have hmain := norm_le_of_energy z hz u s hs β hβ v hv x
  rw [hvdef] at hmain
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at hmain
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact hmain

end Anderson2D.Fourier
