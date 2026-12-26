module

public import AndersonEdge.Action.Lattice
public import AndersonEdge.Gs.ClassH

/-!
# Interpolation between the lattice and the plane

The step function and an interpolant in `H¹` of a lattice vector on the mesh `h`, and the samples
of a smooth function, proof of Lemma 14 [pt:compact].
-/

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace AndersonEdge

open scoped ENNReal NNReal

/-! ### Integrals of functions that are constant on the cells of the mesh -/

/-- The integer part is measurable. -/
private lemma actInterp_floor_measurable : Measurable (Int.floor : ℝ → ℤ) :=
  Monotone.measurable Int.floor_mono

/-- The index of the cell of a point is measurable. -/
private lemma actInterp_cell_measurable (h : ℝ) :
    Measurable fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane) :=
  (actInterp_floor_measurable.comp (measurable_fst.div_const h)).prodMk
    (actInterp_floor_measurable.comp (measurable_snd.div_const h))

/-- The cells partition the plane and have area `h²`. -/
private lemma actInterp_lintegral_cell {h : ℝ} (hh : 0 < h) (g : Plane → ℝ≥0∞) :
    ∫⁻ x : ℝ × ℝ, g (⌊x.1 / h⌋, ⌊x.2 / h⌋) = ∑' n, g n * ENNReal.ofReal (h ^ 2) := by
  have hc := actInterp_cell_measurable h
  rw [← lintegral_map (measurable_of_countable g) hc, lintegral_countable']
  refine tsum_congr fun n => ?_
  have e : (fun x : ℝ × ℝ => ((⌊x.1 / h⌋, ⌊x.2 / h⌋) : Plane)) ⁻¹' {n} =
      Set.Ico (h * n.1) (h * n.1 + h) ×ˢ Set.Ico (h * n.2) (h * n.2 + h) := by
    have key : ∀ (y : ℝ) (k : ℤ), ⌊y / h⌋ = k ↔ y ∈ Set.Ico (h * k) (h * k + h) := fun y k => by
      rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, Set.mem_Ico, add_mul, one_mul,
        mul_comm (k : ℝ)]
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, Set.mem_prod, key]
  rw [Measure.map_apply hc (measurableSet_singleton n), e, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, add_sub_cancel_left,
    add_sub_cancel_left, ← ENNReal.ofReal_mul hh.le, sq]

/-- The integral of a nonnegative function of the cell is `h²` times its sum. -/
private lemma actInterp_integral_cell {h : ℝ} (hh : 0 < h) {g : Plane → ℝ} (g0 : ∀ n, 0 ≤ g n) :
    ∫ x : ℝ × ℝ, g (⌊x.1 / h⌋, ⌊x.2 / h⌋) = h ^ 2 * ∑' n, g n := by
  have m := (measurable_of_countable g).comp (actInterp_cell_measurable h)
  rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun x : ℝ × ℝ => g (⌊x.1 / h⌋, ⌊x.2 / h⌋))
      (Eventually.of_forall fun _ => g0 _) m.aestronglyMeasurable,
    actInterp_lintegral_cell hh fun n => ENNReal.ofReal (g n), ENNReal.tsum_mul_right,
    ENNReal.toReal_mul, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sq_nonneg h), mul_comm]
  simp only [ENNReal.toReal_ofReal (g0 _)]

/-- A nonnegative summable function of the cell is integrable. -/
private lemma actInterp_integrable_cell {h : ℝ} (hh : 0 < h) {g : Plane → ℝ} (g0 : ∀ n, 0 ≤ g n)
    (gs : Summable g) : Integrable fun x : ℝ × ℝ => g (⌊x.1 / h⌋, ⌊x.2 / h⌋) := by
  have m := (measurable_of_countable g).comp (actInterp_cell_measurable h)
  refine ⟨m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => g0 _),
    actInterp_lintegral_cell hh fun n => ENNReal.ofReal (g n), ENNReal.tsum_mul_right,
    ← ENNReal.ofReal_tsum_of_nonneg g0 gs]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ### Sums over the lattice -/

/-- A vector in `ℓ²` has summable squared norms. -/
private lemma actInterp_summable {f : Plane → ℂ} (hf : Memℓp f 2) :
    Summable fun n => ‖f n‖ ^ 2 := by
  simpa using (memℓp_gen_iff (p := 2) (by norm_num)).1 hf

/-- The squared differences along a shift are summable, with sum at most four times the mass. -/
private lemma actInterp_summable_diff {g : Plane → ℂ} (hg : Summable fun n => ‖g n‖ ^ 2)
    (e : Plane) : (Summable fun n => ‖g (n + e) - g n‖ ^ 2) ∧
      ∑' n, ‖g (n + e) - g n‖ ^ 2 ≤ 4 * ∑' n, ‖g n‖ ^ 2 := by
  have h1 : Summable fun n => ‖g (n + e)‖ ^ 2 := hg.comp_injective (add_left_injective e)
  have le : ∀ n, ‖g (n + e) - g n‖ ^ 2 ≤ 2 * (‖g (n + e)‖ ^ 2 + ‖g n‖ ^ 2) := fun n =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
  have hd := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) le ((h1.add hg).mul_left 2)
  refine ⟨hd, (hd.tsum_le_tsum le ((h1.add hg).mul_left 2)).trans_eq ?_⟩
  have e1 : ∑' n, ‖g (n + e)‖ ^ 2 = ∑' n, ‖g n‖ ^ 2 :=
    (Equiv.addRight e).tsum_eq fun n => ‖g n‖ ^ 2
  rw [tsum_mul_left, h1.tsum_add hg, e1]
  ring

/-! ### The interpolant on the cells -/

/-- Convexity of the squared norm. -/
private lemma actInterp_convex {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (a b : ℂ) :
    ‖(1 - t) • a + t • b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have h1 : ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t1), Real.norm_of_nonneg t0]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sq_nonneg (‖a‖ - ‖b‖))]

/-- A weight that is invariant under the translation by one cell averages a function of the cell
and its neighbour to the sum of that function. -/
private lemma actInterp_shift {h : ℝ} (hh : 0 < h) {A : Plane → ℝ} (A0 : ∀ n, 0 ≤ A n)
    (As : Summable A) {w : ℝ × ℝ → ℝ} (wm : Measurable w) (w0 : ∀ x, 0 ≤ w x)
    (w1 : ∀ x, w x ≤ 1) (v : ℝ × ℝ) (e : Plane) (wv : ∀ x, w (x + v) = w x)
    (cv : ∀ x : ℝ × ℝ, ((⌊(x + v).1 / h⌋, ⌊(x + v).2 / h⌋) : Plane) =
      (⌊x.1 / h⌋, ⌊x.2 / h⌋) + e) :
    Integrable (fun x : ℝ × ℝ => (1 - w x) * A (⌊x.1 / h⌋, ⌊x.2 / h⌋) +
        w x * A ((⌊x.1 / h⌋, ⌊x.2 / h⌋) + e)) ∧
      ∫ x : ℝ × ℝ, ((1 - w x) * A (⌊x.1 / h⌋, ⌊x.2 / h⌋) +
        w x * A ((⌊x.1 / h⌋, ⌊x.2 / h⌋) + e)) = h ^ 2 * ∑' n, A n := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set F : ℝ × ℝ → ℝ := fun x => w x * A (⌊x.1 / h⌋, ⌊x.2 / h⌋) with hF
  have iA := actInterp_integrable_cell hh A0 As
  have iF : Integrable F := by
    refine iA.mono' (wm.mul ((measurable_of_countable A).comp
      (actInterp_cell_measurable h))).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖w x * A _‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (w0 x) (A0 _))]
    exact mul_le_of_le_one_left (A0 _) (w1 x)
  have e1 : (fun x : ℝ × ℝ => (1 - w x) * A (⌊x.1 / h⌋, ⌊x.2 / h⌋) +
      w x * A ((⌊x.1 / h⌋, ⌊x.2 / h⌋) + e)) =
      fun x => (A (⌊x.1 / h⌋, ⌊x.2 / h⌋) - F x) + F (x + v) := by
    funext x
    simp only [hF, wv, cv]
    ring
  have iFv : Integrable fun x => F (x + v) := iF.comp_add_right v
  have iS : Integrable fun x : ℝ × ℝ => A (⌊x.1 / h⌋, ⌊x.2 / h⌋) - F x := iA.sub iF
  rw [e1]
  refine ⟨iS.add iFv, ?_⟩
  rw [integral_add iS iFv, integral_sub iA iF, integral_add_right_eq_self F v, sub_add_cancel,
    actInterp_integral_cell hh A0]

/-- The values of the hat `max 0 (1 - |·|)` at the integer translates of a point of `[0, 1)`. -/
private lemma actInterp_hat {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (k : ℤ) :
    max 0 (1 - |s - k|) = if k = 0 then 1 - s else if k = 1 then s else 0 := by
  split_ifs with h0 h1
  · subst h0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg s0, max_eq_right (by linarith)]
  · subst h1
    rw [Int.cast_one, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · refine max_eq_left (sub_nonpos.2 ?_)
    rcases (show k ≤ -1 ∨ 2 ≤ k by omega) with h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : (2 : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith

/-- For a finitely supported lattice function the sum of the product hats is the bilinear
interpolation of the four corner values of the cell. -/
private lemma actInterp_hatSum {h : ℝ} (g : Plane → ℂ) (S : Finset Plane) (hS : ∀ n ∉ S, g n = 0)
    (x : ℝ × ℝ) :
    ∑ n ∈ S, (max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|)) • g n =
      (1 - Int.fract (x.2 / h)) • ((1 - Int.fract (x.1 / h)) • g (⌊x.1 / h⌋, ⌊x.2 / h⌋) +
          Int.fract (x.1 / h) • g ((⌊x.1 / h⌋, ⌊x.2 / h⌋) + (1, 0))) +
        Int.fract (x.2 / h) •
          ((1 - Int.fract (x.1 / h)) • g ((⌊x.1 / h⌋, ⌊x.2 / h⌋) + (0, 1)) +
            Int.fract (x.1 / h) • g ((⌊x.1 / h⌋, ⌊x.2 / h⌋) + (1, 1))) := by
  classical
  set m : Plane := (⌊x.1 / h⌋, ⌊x.2 / h⌋) with hm
  set s := Int.fract (x.1 / h) with hs
  set t := Int.fract (x.2 / h) with ht
  have T : ∀ i j : ℤ, max 0 (1 - |x.1 / h - ((m.1 + i : ℤ) : ℝ)|) *
      max 0 (1 - |x.2 / h - ((m.2 + j : ℤ) : ℝ)|) =
      (if i = 0 then 1 - s else if i = 1 then s else 0) *
        (if j = 0 then 1 - t else if j = 1 then t else 0) := by
    intro i j
    have e1 : x.1 / h - ((m.1 + i : ℤ) : ℝ) = s - i := by
      rw [hs, ← Int.self_sub_floor, hm]
      push_cast
      ring
    have e2 : x.2 / h - ((m.2 + j : ℤ) : ℝ) = t - j := by
      rw [ht, ← Int.self_sub_floor, hm]
      push_cast
      ring
    rw [e1, e2, actInterp_hat (Int.fract_nonneg _) (Int.fract_lt_one _),
      actInterp_hat (Int.fract_nonneg _) (Int.fract_lt_one _)]
  have out : ∀ n ∉ ({m, m + (1, 0), m + (0, 1), m + (1, 1)} : Finset Plane),
      (max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|)) • g n = 0 := by
    intro n hn
    have k := T (n.1 - m.1) (n.2 - m.2)
    rw [add_sub_cancel, add_sub_cancel] at k
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add,
      Prod.snd_add, not_or] at hn
    rw [k]
    split_ifs <;> first | (exfalso; omega) | simp
  have a := T 0 0
  have b := T 1 0
  have c := T 0 1
  have d := T 1 1
  simp only [add_zero, ite_true, ite_eq_right one_ne_zero] at a b c d
  refine (tsum_eq_sum (L := SummationFilter.unconditional _) (s := S)
    (f := fun n : Plane => (max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|)) • g n)
    fun n hn => by rw [hS n hn, smul_zero]).symm.trans
    ((tsum_eq_sum (L := SummationFilter.unconditional _) out).trans ?_)
  rw [Finset.sum_insert (by simp [Prod.ext_iff]), Finset.sum_insert (by simp [Prod.ext_iff]),
    Finset.sum_insert (by simp [Prod.ext_iff]), Finset.sum_singleton]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [a, b, c, d]
  module

/-- A finite sum of product hats on the mesh `h` is Lipschitz with compact support. -/
private lemma actInterp_lipschitz {h : ℝ} (hh : 0 < h) (g : Plane → ℂ) (S : Finset Plane) :
    (∃ K, LipschitzWith K fun x : ℝ × ℝ => h⁻¹ • ∑ n ∈ S,
      (max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|)) • g n) ∧
    HasCompactSupport fun x : ℝ × ℝ => h⁻¹ • ∑ n ∈ S,
      (max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|)) • g n := by
  have lip : ∀ a b : ℝ, |max 0 (1 - |a|) - max 0 (1 - |b|)| ≤ |a - b| := fun a b => by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm a b]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have h01 : ∀ a : ℝ, 0 ≤ max 0 (1 - |a|) ∧ max 0 (1 - |a|) ≤ 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩
  have coord : ∀ (a b k d : ℝ), |a - b| ≤ d →
      |max 0 (1 - |a / h - k|) - max 0 (1 - |b / h - k|)| ≤ d / h := fun a b k d hd => by
    refine (lip _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hd hh.le
  have prod : ∀ (x y : ℝ × ℝ) (n : Plane),
      |max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|) -
        max 0 (1 - |y.1 / h - n.1|) * max 0 (1 - |y.2 / h - n.2|)| ≤ 2 / h * dist x y := by
    intro x y n
    have d1 := coord x.1 y.1 n.1 (dist x y) (by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _)
    have d2 := coord x.2 y.2 n.2 (dist x y) (by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _)
    have key : ∀ p q p' q' : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ p' → p' ≤ 1 →
        |p * q - p' * q'| ≤ |p - p'| + |q - q'| := fun p q p' q' q0 q1 p0 p1 => by
      rw [show p * q - p' * q' = (p - p') * q + p' * (q - q') by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg q0]
        exact mul_le_of_le_one_right (abs_nonneg _) q1
      · rw [abs_mul, abs_of_nonneg p0]
        exact mul_le_of_le_one_left (abs_nonneg _) p1
    refine (key _ _ _ _ (h01 _).1 (h01 _).2 (h01 _).1 (h01 _).2).trans ?_
    refine (add_le_add d1 d2).trans_eq ?_
    ring
  constructor
  · refine ⟨_, LipschitzWith.of_dist_le' (K := h⁻¹ * ∑ n ∈ S, 2 / h * ‖g n‖) fun x y => ?_⟩
    rw [dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hh.le), mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hh.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (prod x y n) (norm_nonneg _)
  · refine HasCompactSupport.intro (S.isCompact_biUnion fun n _ =>
      isCompact_closedBall ((h * n.1, h * n.2) : ℝ × ℝ) h) fun x hx => ?_
    rw [Finset.sum_eq_zero, smul_zero]
    intro n hn
    have far : ∀ (y : ℝ) (k : ℤ), ¬ dist y (h * k) ≤ h → max 0 (1 - |y / h - k|) = 0 := by
      intro y k hy
      refine max_eq_left (sub_nonpos.2 ?_)
      rw [not_le, Real.dist_eq] at hy
      rw [show y / h - k = (y - h * k) / h by rw [sub_div, mul_div_cancel_left₀ _ hh.ne'],
        abs_div, abs_of_pos hh, le_div_iff₀ hh, one_mul]
      exact hy.le
    have : ¬ dist x (h * n.1, h * n.2) ≤ h := fun hd =>
      hx (Set.mem_biUnion hn (Metric.mem_closedBall.2 hd))
    rw [Prod.dist_eq, max_le_iff, not_and_or] at this
    rcases this with h1 | h1
    · rw [far _ _ h1, zero_mul, zero_smul]
    · rw [far _ _ h1, mul_zero, zero_smul]

/-- The derivative in a direction is read off from a short segment on which the function is
affine. -/
private lemma actInterp_pd {u : ℝ × ℝ → ℂ} {x e : ℝ × ℝ} {D : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hu : DifferentiableAt ℝ u x)
    (hline : ∀ r ∈ Set.Ico 0 δ, u (x + r • e) = u x + r • D) : pd e u x = D := by
  have l : HasDerivAt (fun r : ℝ => x + r • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hfd : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hu.hasFDerivAt
  have h1 := (hfd.comp_hasDerivAt (0 : ℝ) l).hasDerivWithinAt (s := Set.Ici 0)
  have h2 : HasDerivWithinAt (u ∘ fun r : ℝ => x + r • e) D (Set.Ici 0) 0 := by
    have p : HasDerivAt (fun r : ℝ => u x + r • D) D 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (u x)
    refine p.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [Ico_mem_nhdsGE hδ] with r hr
    exact hline r hr
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h2

/-! ### Limits in `L²` -/

/-- A function whose squared norm has an integrable majorant is in `L²`. -/
private lemma actInterp_sq {F : ℝ × ℝ → ℂ} (mF : Measurable F) {M : ℝ × ℝ → ℝ} (iM : Integrable M)
    (le : ∀ x, ‖F x‖ ^ 2 ≤ M x) : MemLp F 2 ∧ ∫ x, ‖F x‖ ^ 2 ≤ ∫ x, M x := by
  have i : Integrable fun x => ‖F x‖ ^ 2 :=
    iM.mono' (mF.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le x)
  exact ⟨(memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).2 i, integral_mono i iM le⟩

/-- Convergence of the masses to zero is convergence to zero in `L²`. -/
private lemma actInterp_tendsto_L2 {ι : Type*} {l : Filter ι} {F : ι → ℝ × ℝ → ℂ}
    (mF : ∀ i, MemLp (F i) 2) {b : ι → ℝ} (le : ∀ i, ∫ x, ‖F i x‖ ^ 2 ≤ b i)
    (hb : Tendsto b l (𝓝 0)) : Tendsto (fun i => eLpNorm (F i) 2) l (𝓝 0) := by
  have e : ∀ i, eLpNorm (F i) 2 = ENNReal.ofReal (Real.sqrt (∫ x, ‖F i x‖ ^ 2)) := fun i => by
    rw [(mF i).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    norm_num
  simp only [e]
  have : Tendsto (fun i => ∫ x, ‖F i x‖ ^ 2) l (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) le hb
  simpa using ENNReal.tendsto_ofReal this.sqrt

/-- The class of (5.3) [pt:action] at mesh zero is closed for convergence in `L²` of the function
and of both entries of its gradient, along any filter. -/
private lemma actInterp_memH_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f f₁ f₂ : ℝ × ℝ → ℂ}
    {g g₁ g₂ : ι → ℝ × ℝ → ℂ} (hf : MemLp f 2) (hf1 : MemLp f₁ 2) (hf2 : MemLp f₂ 2)
    (hg : ∀ i, MemH (g i) (g₁ i) (g₂ i))
    (t0 : Tendsto (fun i => eLpNorm (g i - f) 2) l (𝓝 0))
    (t1 : Tendsto (fun i => eLpNorm (g₁ i - f₁) 2) l (𝓝 0))
    (t2 : Tendsto (fun i => eLpNorm (g₂ i - f₂) 2) l (𝓝 0)) : MemH f f₁ f₂ := by
  obtain ⟨K, hK, hmem⟩ := memH_closed (𝕜 := ℂ)
  let v : ι → PiLp 2 fun _ : Fin 3 => Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun i =>
    WithLp.toLp 2 ![(hg i).1.toLp _, (hg i).2.1.toLp _, (hg i).2.2.1.toLp _]
  let w : PiLp 2 fun _ : Fin 3 => Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    WithLp.toLp 2 ![hf.toLp _, hf1.toLp _, hf2.toLp _]
  have hv : ∀ i, v i ∈ K := fun i => (hmem _).2
    (memH_congr (hg i) (hg i).1.coeFn_toLp.symm (hg i).2.1.coeFn_toLp.symm
      (hg i).2.2.1.coeFn_toLp.symm)
  have t : Tendsto v l (𝓝 w) := by
    refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
    fin_cases j
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (fun i => (hg i).1) f hf).2 t0
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g₁ (fun i => (hg i).2.1) f₁ hf1).2 t1
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g₂ (fun i => (hg i).2.2.1) f₂ hf2).2 t2
  have hw : w ∈ K := hK.mem_of_tendsto t (Eventually.of_forall hv)
  exact memH_congr ((hmem _).1 hw) hf.coeFn_toLp hf1.coeFn_toLp hf2.coeFn_toLp

/-! ### The step function and the interpolant -/

/-- The mass and the quartic integral of the step function of Lemma 14 [pt:compact] are those of the
lattice vector. -/
theorem step_integrals {h : ℝ} (hh : 0 < h) {f : Plane → ℂ} (hf : Memℓp f 2) :
    MemLp (stepFun h f) 2 ∧ MemLp (stepFun h f) 4 ∧ cMass (stepFun h f) = mass f ∧
      cQuart (stepFun h f) = meshQuart h f := by
  have s2 := actInterp_summable hf
  have s4 : Summable fun n => ‖f n‖ ^ 4 := by
    refine .of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (s2.mul_left (∑' m, ‖f m‖ ^ 2))
    rw [show ‖f n‖ ^ 4 = ‖f n‖ ^ 2 * ‖f n‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (s2.le_tsum n fun _ _ => sq_nonneg _) (sq_nonneg _)
  have m : AEStronglyMeasurable (stepFun h f) :=
    ((measurable_of_countable fun n => f n / (h : ℂ)).comp
      (actInterp_cell_measurable h)).aestronglyMeasurable
  have e : ∀ (k : ℕ) (x : ℝ × ℝ), ‖stepFun h f x‖ ^ k =
      (fun n => ‖f n‖ ^ k / h ^ k) (⌊x.1 / h⌋, ⌊x.2 / h⌋) := fun k x => by
    simp [stepFun, abs_of_pos hh, div_pow]
  have i : ∀ k : ℕ, (Summable fun n => ‖f n‖ ^ k) →
      Integrable fun x => ‖stepFun h f x‖ ^ k := fun k s => by
    simp only [e k]
    exact actInterp_integrable_cell hh (g := fun n => ‖f n‖ ^ k / h ^ k)
      (fun _ => by positivity) (s.div_const _)
  have v : ∀ k : ℕ, ∫ x, ‖stepFun h f x‖ ^ k = h ^ 2 * ((∑' n, ‖f n‖ ^ k) / h ^ k) := fun k => by
    simp only [e k]
    rw [actInterp_integral_cell hh (g := fun n => ‖f n‖ ^ k / h ^ k) fun _ => by positivity,
      tsum_div_const]
  have h0 := hh.ne'
  refine ⟨(memLp_two_iff_integrable_sq_norm m).2 (i 2 s2), ?_, ?_, ?_⟩
  · refine (integrable_norm_rpow_iff m (p := 4) (by norm_num) (by norm_num)).1 ?_
    simpa using i 4 s4
  · rw [cMass, v 2, mass]
    field_simp
  · rw [cQuart, v 4, meshQuart]
    field_simp

/-- The interpolation in the proof of Lemma 14 [pt:compact]: an element of `H¹` whose kinetic energy
is at most `d_h(f)` and whose distance to the step function is `O(h)` in `L²`, with an explicit
bound in `L⁴`. -/
theorem step_interp {h : ℝ} (hh : 0 < h) {f : Plane → ℂ} (hf : Memℓp f 2) :
    ∃ u u₁ u₂ : ℝ × ℝ → ℂ, MemH u u₁ u₂ ∧ cKin u₁ u₂ ≤ kinetic h f ∧
      cMass (fun x => u x - stepFun h f x) ≤ 6 * h ^ 2 * kinetic h f ∧
      cQuart (fun x => u x - stepFun h f x) ≤ 54 * h ^ 2 * kinetic h f ^ 2 := by
  classical
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h0 := hh.ne'
  -- the cell and the local coordinates of a point
  let c : ℝ × ℝ → Plane := fun x => (⌊x.1 / h⌋, ⌊x.2 / h⌋)
  let s : ℝ × ℝ → ℝ := fun x => Int.fract (x.1 / h)
  let t : ℝ × ℝ → ℝ := fun x => Int.fract (x.2 / h)
  have s0 : ∀ x, 0 ≤ s x := fun _ => Int.fract_nonneg _
  have s1 : ∀ x, s x ≤ 1 := fun _ => (Int.fract_lt_one _).le
  have t0 : ∀ x, 0 ≤ t x := fun _ => Int.fract_nonneg _
  have t1 : ∀ x, t x ≤ 1 := fun _ => (Int.fract_lt_one _).le
  -- the bilinear interpolant of a lattice function and its two partial derivatives
  let U : (Plane → ℂ) → ℝ × ℝ → ℂ := fun g x => h⁻¹ •
    ((1 - t x) • ((1 - s x) • g (c x) + s x • g (c x + (1, 0))) +
      t x • ((1 - s x) • g (c x + (0, 1)) + s x • g (c x + (1, 1))))
  let V : (Plane → ℂ) → ℝ × ℝ → ℂ := fun g x => (h ^ 2)⁻¹ •
    ((1 - t x) • (g (c x + (1, 0)) - g (c x)) +
      t x • (g (c x + (1, 1)) - g (c x + (0, 1))))
  let W : (Plane → ℂ) → ℝ × ℝ → ℂ := fun g x => (h ^ 2)⁻¹ •
    ((1 - s x) • (g (c x + (0, 1)) - g (c x)) +
      s x • (g (c x + (1, 1)) - g (c x + (1, 0))))
  let A : (Plane → ℂ) → Plane → ℝ := fun g n => ‖g (n + (1, 0)) - g n‖ ^ 2
  let B : (Plane → ℂ) → Plane → ℝ := fun g n => ‖g (n + (0, 1)) - g n‖ ^ 2
  have A0 : ∀ g n, 0 ≤ A g n := fun _ _ => sq_nonneg _
  have B0 : ∀ g n, 0 ≤ B g n := fun _ _ => sq_nonneg _
  have c01 : ∀ n : Plane, n + (0, 1) + (1, 0) = n + (1, 1) := fun n => by
    rw [add_assoc]
    rfl
  have c10 : ∀ n : Plane, n + (1, 0) + (0, 1) = n + (1, 1) := fun n => by
    rw [add_assoc]
    rfl
  have mc : Measurable c := actInterp_cell_measurable h
  have mf : Measurable (Int.fract : ℝ → ℝ) :=
    measurable_id.sub
      ((measurable_of_countable fun k : ℤ => (k : ℝ)).comp actInterp_floor_measurable)
  have ms : Measurable s := mf.comp (measurable_fst.div_const h)
  have mt : Measurable t := mf.comp (measurable_snd.div_const h)
  have mg : ∀ g : Plane → ℂ, Measurable fun x => g (c x) := fun g =>
    (measurable_of_countable g).comp mc
  have mg' : ∀ (g : Plane → ℂ) (e : Plane), Measurable fun x => g (c x + e) := fun g e =>
    mg fun n => g (n + e)
  have mU : ∀ g, Measurable (U g) := fun g =>
    (((measurable_const.sub mt).smul (((measurable_const.sub ms).smul (mg g)).add
        (ms.smul (mg' g _)))).add
      (mt.smul (((measurable_const.sub ms).smul (mg' g _)).add
        (ms.smul (mg' g _))))).const_smul h⁻¹
  have mV : ∀ g, Measurable (V g) := fun g =>
    (((measurable_const.sub mt).smul ((mg' g _).sub (mg g))).add
      (mt.smul ((mg' g _).sub (mg' g _)))).const_smul (h ^ 2)⁻¹
  have mW : ∀ g, Measurable (W g) := fun g =>
    (((measurable_const.sub ms).smul ((mg' g _).sub (mg g))).add
      (ms.smul ((mg' g _).sub (mg' g _)))).const_smul (h ^ 2)⁻¹
  -- membership and bounds in `L²`
  have est : ∀ g : Plane → ℂ, (Summable fun n => ‖g n‖ ^ 2) →
      (MemLp (U g) 2 ∧ ∫ x, ‖U g x‖ ^ 2 ≤ 4 * ∑' n, ‖g n‖ ^ 2) ∧
      (MemLp (V g) 2 ∧ ∫ x, ‖V g x‖ ^ 2 ≤ (h ^ 2)⁻¹ * ∑' n, A g n) ∧
      (MemLp (W g) 2 ∧ ∫ x, ‖W g x‖ ^ 2 ≤ (h ^ 2)⁻¹ * ∑' n, B g n) := by
    intro g sg
    have sh : ∀ e : Plane, Summable fun n => ‖g (n + e)‖ ^ 2 := fun e =>
      sg.comp_injective (add_left_injective e)
    have eh : ∀ e : Plane, ∑' n, ‖g (n + e)‖ ^ 2 = ∑' n, ‖g n‖ ^ 2 := fun e =>
      (Equiv.addRight e).tsum_eq fun n => ‖g n‖ ^ 2
    refine ⟨?_, ?_, ?_⟩
    · let M : Plane → ℝ := fun n =>
        ‖g n‖ ^ 2 + ‖g (n + (1, 0))‖ ^ 2 + ‖g (n + (0, 1))‖ ^ 2 + ‖g (n + (1, 1))‖ ^ 2
      have M0 : ∀ n, 0 ≤ M n := fun n => by positivity
      have Ms : Summable M := ((sg.add (sh _)).add (sh _)).add (sh _)
      have Me : ∑' n, M n = 4 * ∑' n, ‖g n‖ ^ 2 := by
        rw [((sg.add (sh _)).add (sh _)).tsum_add (sh _), (sg.add (sh _)).tsum_add (sh _),
          sg.tsum_add (sh _), eh, eh, eh]
        ring
      have le : ∀ x, ‖U g x‖ ^ 2 ≤ (h ^ 2)⁻¹ * M (c x) := fun x => by
        have a := actInterp_convex (s0 x) (s1 x) (g (c x)) (g (c x + (1, 0)))
        have b := actInterp_convex (s0 x) (s1 x) (g (c x + (0, 1))) (g (c x + (1, 1)))
        have d := actInterp_convex (t0 x) (t1 x)
          ((1 - s x) • g (c x) + s x • g (c x + (1, 0)))
          ((1 - s x) • g (c x + (0, 1)) + s x • g (c x + (1, 1)))
        have w : ∀ {r p q : ℝ}, 0 ≤ r → r ≤ 1 → 0 ≤ p → 0 ≤ q →
            (1 - r) * p + r * q ≤ p + q := fun r0 r1 p0 q0 =>
          add_le_add (mul_le_of_le_one_left p0 (sub_le_self _ r0)) (mul_le_of_le_one_left q0 r1)
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hh.le), inv_pow]
        refine mul_le_mul_of_nonneg_left (d.trans ?_) (inv_nonneg.2 (sq_nonneg _))
        refine (w (t0 x) (t1 x) (sq_nonneg _) (sq_nonneg _)).trans ?_
        refine (add_le_add (a.trans (w (s0 x) (s1 x) (sq_nonneg _) (sq_nonneg _)))
          (b.trans (w (s0 x) (s1 x) (sq_nonneg _) (sq_nonneg _)))).trans_eq ?_
        simp only [M]
        ring
      have H := actInterp_sq (mU g) ((actInterp_integrable_cell hh M0 Ms).const_mul (h ^ 2)⁻¹) le
      refine ⟨H.1, H.2.trans_eq ?_⟩
      rw [integral_const_mul, actInterp_integral_cell hh M0,
        inv_mul_cancel_left₀ (pow_ne_zero 2 h0), Me]
    · have I := actInterp_shift hh (A0 g) (actInterp_summable_diff sg (1, 0)).1 mt t0 t1
        (0, h) (0, 1)
        (fun x => by
          change Int.fract ((x.2 + h) / h) = Int.fract (x.2 / h)
          rw [add_div, div_self h0, Int.fract_add_one])
        (fun x => by
          change ((⌊(x.1 + 0) / h⌋, ⌊(x.2 + h) / h⌋) : Plane) = c x + (0, 1)
          rw [add_zero, add_div, div_self h0, Int.floor_add_one]
          exact Prod.ext (add_zero _).symm rfl)
      have le : ∀ x, ‖V g x‖ ^ 2 ≤
          ((h ^ 2)⁻¹) ^ 2 * ((1 - t x) * A g (c x) + t x * A g (c x + (0, 1))) := fun x => by
        have d := actInterp_convex (t0 x) (t1 x) (g (c x + (1, 0)) - g (c x))
          (g (c x + (1, 1)) - g (c x + (0, 1)))
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg h))]
        refine mul_le_mul_of_nonneg_left (d.trans_eq ?_) (sq_nonneg _)
        simp only [A, c01]
      have H := actInterp_sq (mV g) (I.1.const_mul (((h ^ 2)⁻¹) ^ 2)) le
      refine ⟨H.1, H.2.trans_eq ?_⟩
      rw [integral_const_mul]
      refine (congrArg _ I.2).trans ?_
      field_simp
    · have I := actInterp_shift hh (B0 g) (actInterp_summable_diff sg (0, 1)).1 ms s0 s1
        (h, 0) (1, 0)
        (fun x => by
          change Int.fract ((x.1 + h) / h) = Int.fract (x.1 / h)
          rw [add_div, div_self h0, Int.fract_add_one])
        (fun x => by
          change ((⌊(x.1 + h) / h⌋, ⌊(x.2 + 0) / h⌋) : Plane) = c x + (1, 0)
          rw [add_zero, add_div, div_self h0, Int.floor_add_one]
          exact Prod.ext rfl (add_zero _).symm)
      have le : ∀ x, ‖W g x‖ ^ 2 ≤
          ((h ^ 2)⁻¹) ^ 2 * ((1 - s x) * B g (c x) + s x * B g (c x + (1, 0))) := fun x => by
        have d := actInterp_convex (s0 x) (s1 x) (g (c x + (0, 1)) - g (c x))
          (g (c x + (1, 1)) - g (c x + (1, 0)))
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg h))]
        refine mul_le_mul_of_nonneg_left (d.trans_eq ?_) (sq_nonneg _)
        simp only [B, c10]
      have H := actInterp_sq (mW g) (I.1.const_mul (((h ^ 2)⁻¹) ^ 2)) le
      refine ⟨H.1, H.2.trans_eq ?_⟩
      rw [integral_const_mul]
      refine (congrArg _ I.2).trans ?_
      field_simp
  -- a finitely supported lattice function: the interpolant is Lipschitz
  have fin : ∀ (g : Plane → ℂ) (S : Finset Plane), (∀ n ∉ S, g n = 0) →
      MemH (U g) (V g) (W g) := by
    intro g S hS
    obtain ⟨⟨K, hK⟩, hcs⟩ := actInterp_lipschitz hh g S
    have e : (fun x : ℝ × ℝ => h⁻¹ • ∑ n ∈ S,
        (max 0 (1 - |x.1 / h - n.1|) * max 0 (1 - |x.2 / h - n.2|)) • g n) = U g := by
      funext x
      rw [actInterp_hatSum g S hS x]
    rw [e] at hK hcs
    have d := hK.ae_differentiableAt (μ := volume)
    refine memH_congr (memH_of_lipschitz hK hcs) (EventuallyEq.refl _ _)
      (d.mono fun x hx => ?_) (d.mono fun x hx => ?_)
    · refine actInterp_pd (δ := h * (1 - s x))
        (mul_pos hh (sub_pos.2 (Int.fract_lt_one _))) hx fun r hr => ?_
      have r0 : 0 ≤ r / h := div_nonneg hr.1 hh.le
      have r1 : s x + r / h < 1 := by
        rw [← lt_sub_iff_add_lt', div_lt_iff₀' hh]
        exact hr.2
      have fl : ⌊(x.1 + r) / h⌋ = ⌊x.1 / h⌋ := by
        have a : (⌊x.1 / h⌋ : ℝ) + s x = x.1 / h := Int.floor_add_fract _
        rw [Int.floor_eq_iff, add_div]
        exact ⟨by linarith [s0 x], by linarith⟩
      have fr : s (x + r • (1, 0)) = s x + r / h := by
        change Int.fract ((x.1 + r * 1) / h) = Int.fract (x.1 / h) + r / h
        rw [mul_one, ← Int.self_sub_floor, ← Int.self_sub_floor, fl, add_div]
        ring
      have ft : t (x + r • (1, 0)) = t x := by
        change Int.fract ((x.2 + r * 0) / h) = Int.fract (x.2 / h)
        rw [mul_zero, add_zero]
      have fc : c (x + r • (1, 0)) = c x := by
        change ((⌊(x.1 + r * 1) / h⌋, ⌊(x.2 + r * 0) / h⌋) : Plane) = _
        rw [mul_one, mul_zero, add_zero, fl]
      simp only [U, V, fr, ft, fc]
      module
    · refine actInterp_pd (δ := h * (1 - t x))
        (mul_pos hh (sub_pos.2 (Int.fract_lt_one _))) hx fun r hr => ?_
      have r0 : 0 ≤ r / h := div_nonneg hr.1 hh.le
      have r1 : t x + r / h < 1 := by
        rw [← lt_sub_iff_add_lt', div_lt_iff₀' hh]
        exact hr.2
      have fl : ⌊(x.2 + r) / h⌋ = ⌊x.2 / h⌋ := by
        have a : (⌊x.2 / h⌋ : ℝ) + t x = x.2 / h := Int.floor_add_fract _
        rw [Int.floor_eq_iff, add_div]
        exact ⟨by linarith [t0 x], by linarith⟩
      have ft : t (x + r • (0, 1)) = t x + r / h := by
        change Int.fract ((x.2 + r * 1) / h) = Int.fract (x.2 / h) + r / h
        rw [mul_one, ← Int.self_sub_floor, ← Int.self_sub_floor, fl, add_div]
        ring
      have fr : s (x + r • (0, 1)) = s x := by
        change Int.fract ((x.1 + r * 0) / h) = Int.fract (x.1 / h)
        rw [mul_zero, add_zero]
      have fc : c (x + r • (0, 1)) = c x := by
        change ((⌊(x.1 + r * 0) / h⌋, ⌊(x.2 + r * 1) / h⌋) : Plane) = _
        rw [mul_one, mul_zero, add_zero, fl]
      simp only [U, W, fr, ft, fc]
      module
  -- a general lattice function: truncation and closedness of `H¹`
  have sf := actInterp_summable hf
  let gS : Finset Plane → Plane → ℂ := fun S n => if n ∈ S then f n else 0
  let eS : Finset Plane → Plane → ℂ := fun S n => if n ∈ S then 0 else f n
  have split : ∀ S, f = gS S + eS S := fun S => by
    funext n
    by_cases hn : n ∈ S <;> simp [gS, eS, hn]
  have se : ∀ S, Summable fun n => ‖eS S n‖ ^ 2 := fun S =>
    .of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      by_cases hn : n ∈ S <;> simp [eS, hn]) sf
  have tail : Tendsto (fun S => ∑' n, ‖eS S n‖ ^ 2) atTop (𝓝 0) := by
    refine (tendsto_tsum_compl_atTop_zero fun n => ‖f n‖ ^ 2).congr fun S => ?_
    refine (tsum_subtype {n | n ∉ S} fun n => ‖f n‖ ^ 2).trans (tsum_congr fun n => ?_)
    by_cases hn : n ∈ S <;> simp [eS, hn]
  have addU : ∀ g e x, U (g + e) x = U g x + U e x := fun g e x => by
    simp only [U, Pi.add_apply]
    module
  have addV : ∀ g e x, V (g + e) x = V g x + V e x := fun g e x => by
    simp only [V, Pi.add_apply]
    module
  have addW : ∀ g e x, W (g + e) x = W g x + W e x := fun g e x => by
    simp only [W, Pi.add_apply]
    module
  have conv : ∀ Φ : (Plane → ℂ) → ℝ × ℝ → ℂ, (∀ g e x, Φ (g + e) x = Φ g x + Φ e x) →
      (∀ S, MemLp (Φ (eS S)) 2) → ∀ b : Finset Plane → ℝ,
      (∀ S, ∫ x, ‖Φ (eS S) x‖ ^ 2 ≤ b S) → Tendsto b atTop (𝓝 0) →
      Tendsto (fun S => eLpNorm (Φ (gS S) - Φ f) 2) atTop (𝓝 0) := by
    intro Φ add m b le hb
    refine (actInterp_tendsto_L2 m le hb).congr fun S => ?_
    have e : Φ (gS S) - Φ f = -Φ (eS S) := by
      funext x
      have := add (gS S) (eS S) x
      rw [← split S] at this
      rw [Pi.sub_apply, Pi.neg_apply, this]
      abel
    rw [e, eLpNorm_neg]
  have dtail : ∀ e : Plane, ∀ S, ∑' n, ‖eS S (n + e) - eS S n‖ ^ 2 ≤
      4 * ∑' n, ‖eS S n‖ ^ 2 := fun e S => (actInterp_summable_diff (se S) e).2
  have dlim : Tendsto (fun S => (h ^ 2)⁻¹ * (4 * ∑' n, ‖eS S n‖ ^ 2)) atTop (𝓝 0) := by
    simpa using (tail.const_mul 4).const_mul (h ^ 2)⁻¹
  have hH : MemH (U f) (V f) (W f) := by
    refine actInterp_memH_of_tendsto (l := atTop) (g := fun S => U (gS S)) (g₁ := fun S => V (gS S))
      (g₂ := fun S => W (gS S)) (est f sf).1.1 (est f sf).2.1.1 (est f sf).2.2.1
      (fun S => fin (gS S) S fun n hn => ite_eq_right hn) ?_ ?_ ?_
    · exact conv U addU (fun S => (est _ (se S)).1.1) _ (fun S => (est _ (se S)).1.2)
        (by simpa using tail.const_mul 4)
    · exact conv V addV (fun S => (est _ (se S)).2.1.1) _ (fun S => (est _ (se S)).2.1.2.trans
        (mul_le_mul_of_nonneg_left (dtail _ S) (inv_nonneg.2 (sq_nonneg _)))) dlim
    · exact conv W addW (fun S => (est _ (se S)).2.2.1) _ (fun S => (est _ (se S)).2.2.2.trans
        (mul_le_mul_of_nonneg_left (dtail _ S) (inv_nonneg.2 (sq_nonneg _)))) dlim
  -- the bounds
  have sA : Summable (A f) := (actInterp_summable_diff sf (1, 0)).1
  have sB : Summable (B f) := (actInterp_summable_diff sf (0, 1)).1
  obtain ⟨D, hD⟩ : ∃ D, D = (∑' n, A f n) + ∑' n, B f n := ⟨_, rfl⟩
  have hkin : kinetic h f = (h ^ 2)⁻¹ * D := by
    rw [hD]
    exact congrArg ((h ^ 2)⁻¹ * ·) (sA.tsum_add sB)
  have D0 : 0 ≤ D := hD ▸ add_nonneg (tsum_nonneg (A0 f)) (tsum_nonneg (B0 f))
  let E : Plane → ℝ := fun n => A f n + A f (n + (0, 1)) + B f n + B f (n + (1, 0))
  have E0 : ∀ n, 0 ≤ E n := fun n =>
    add_nonneg (add_nonneg (add_nonneg (A0 _ _) (A0 _ _)) (B0 _ _)) (B0 _ _)
  have sA' : Summable fun n => A f (n + (0, 1)) := sA.comp_injective (add_left_injective _)
  have sB' : Summable fun n => B f (n + (1, 0)) := sB.comp_injective (add_left_injective _)
  have sE : Summable E := ((sA.add sA').add sB).add sB'
  have eE : ∑' n, E n = 2 * D := by
    have a : ∑' n, A f (n + (0, 1)) = ∑' n, A f n := (Equiv.addRight _).tsum_eq (A f)
    have b : ∑' n, B f (n + (1, 0)) = ∑' n, B f n := (Equiv.addRight _).tsum_eq (B f)
    rw [((sA.add sA').add sB).tsum_add sB', (sA.add sA').tsum_add sB, sA.tsum_add sA', a, b, hD]
    ring
  have diff : ∀ x, ‖U f x - stepFun h f x‖ ^ 2 ≤ (h ^ 2)⁻¹ * E (c x) := by
    intro x
    have v : stepFun h f x = h⁻¹ • f (c x) := by
      rw [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]
      rfl
    have e : U f x - stepFun h f x = h⁻¹ •
        (((1 - t x) * s x) • (f (c x + (1, 0)) - f (c x)) +
          (t x * (1 - s x)) • (f (c x + (0, 1)) - f (c x)) +
          (t x * s x) • (f (c x + (1, 1)) - f (c x))) := by
      rw [v]
      simp only [U]
      module
    have a : ‖f (c x + (1, 0)) - f (c x)‖ ^ 2 = A f (c x) := rfl
    have b : ‖f (c x + (0, 1)) - f (c x)‖ ^ 2 = B f (c x) := rfl
    have a' : ‖f (c x + (1, 1)) - f (c x + (0, 1))‖ ^ 2 = A f (c x + (0, 1)) := by
      simp only [A, c01]
    have b' : ‖f (c x + (1, 1)) - f (c x + (1, 0))‖ ^ 2 = B f (c x + (1, 0)) := by
      simp only [B, c10]
    have tri : ∀ p q r : ℂ, ‖r - p‖ ^ 2 ≤ 2 * (‖q - p‖ ^ 2 + ‖r - q‖ ^ 2) := fun p q r => by
      have k : ‖r - p‖ ≤ ‖q - p‖ + ‖r - q‖ := by
        rw [add_comm]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) k 2).trans add_sq_le
    have d : ‖f (c x + (1, 1)) - f (c x)‖ ^ 2 ≤ E (c x) := by
      have d1 := tri (f (c x)) (f (c x + (1, 0))) (f (c x + (1, 1)))
      have d2 := tri (f (c x)) (f (c x + (0, 1))) (f (c x + (1, 1)))
      rw [a, b'] at d1
      rw [b, a'] at d2
      simp only [E]
      linarith
    have le : ∀ z : ℂ, ‖z‖ ^ 2 ≤ E (c x) → ‖z‖ ≤ Real.sqrt (E (c x)) := fun z hz =>
      Real.le_sqrt_of_sq_le hz
    have k1 := le (f (c x + (1, 0)) - f (c x)) (by
      rw [a]
      simp only [E]
      linarith [A0 f (c x + (0, 1)), B0 f (c x), B0 f (c x + (1, 0))])
    have k2 := le (f (c x + (0, 1)) - f (c x)) (by
      rw [b]
      simp only [E]
      linarith [A0 f (c x), A0 f (c x + (0, 1)), B0 f (c x + (1, 0))])
    have k3 := le _ d
    have w1 : 0 ≤ (1 - t x) * s x := mul_nonneg (sub_nonneg.2 (t1 x)) (s0 x)
    have w2 : 0 ≤ t x * (1 - s x) := mul_nonneg (t0 x) (sub_nonneg.2 (s1 x))
    have w3 : 0 ≤ t x * s x := mul_nonneg (t0 x) (s0 x)
    have wsum : (1 - t x) * s x + t x * (1 - s x) + t x * s x ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 (t1 x)) (sub_nonneg.2 (s1 x))]
    have nb : ‖((1 - t x) * s x) • (f (c x + (1, 0)) - f (c x)) +
        (t x * (1 - s x)) • (f (c x + (0, 1)) - f (c x)) +
        (t x * s x) • (f (c x + (1, 1)) - f (c x))‖ ≤ Real.sqrt (E (c x)) := by
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg w1, Real.norm_of_nonneg w2,
        Real.norm_of_nonneg w3]
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left k1 w1)
        (mul_le_mul_of_nonneg_left k2 w2)) (mul_le_mul_of_nonneg_left k3 w3)).trans ?_
      rw [← add_mul, ← add_mul]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) wsum
    rw [e, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hh.le), inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) nb 2).trans_eq (Real.sq_sqrt (E0 _))
  refine ⟨U f, V f, W f, hH, ?_, ?_, ?_⟩
  · have iV := (memLp_two_iff_integrable_sq_norm (mV f).aestronglyMeasurable).1 (est f sf).2.1.1
    have iW := (memLp_two_iff_integrable_sq_norm (mW f).aestronglyMeasurable).1 (est f sf).2.2.1
    rw [cKin, integral_add iV iW, hkin, hD, mul_add]
    exact add_le_add (est f sf).2.1.2 (est f sf).2.2.2
  · have H : cMass (fun x => U f x - stepFun h f x) ≤ ∫ x, (h ^ 2)⁻¹ * E (c x) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((actInterp_integrable_cell hh E0 sE).const_mul _) (Eventually.of_forall diff)
    rw [integral_const_mul, actInterp_integral_cell hh E0,
      inv_mul_cancel_left₀ (pow_ne_zero 2 h0), eE] at H
    refine H.trans ?_
    rw [hkin, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero 2 h0)]
    linarith
  · have E3 : ∀ n, E n ≤ 3 * D := fun n => by
      have sS : Summable fun m => A f m + B f m := sA.add sB
      have le : ∀ m, A f m + B f m ≤ D := fun m => by
        rw [hD, ← sA.tsum_add sB]
        exact sS.le_tsum m fun _ _ => add_nonneg (A0 _ _) (B0 _ _)
      have k1 := le n
      have k2 := le (n + (0, 1))
      have k3 := le (n + (1, 0))
      simp only [E]
      linarith [B0 f (n + (0, 1)), A0 f (n + (1, 0))]
    have sq : ∀ n, E n ^ 2 ≤ 3 * D * E n := fun n => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (E3 n) (E0 n)
    have sE2 : Summable fun n => E n ^ 2 :=
      .of_nonneg_of_le (fun _ => _root_.sq_nonneg _) sq (sE.mul_left _)
    have tE2 : ∑' n, E n ^ 2 ≤ 6 * D ^ 2 := by
      refine (sE2.tsum_le_tsum sq (sE.mul_left _)).trans_eq ?_
      rw [tsum_mul_left, eE]
      ring
    have le4 : ∀ x, ‖U f x - stepFun h f x‖ ^ 4 ≤ ((h ^ 2)⁻¹) ^ 2 * E (c x) ^ 2 := fun x => by
      rw [show ‖U f x - stepFun h f x‖ ^ 4 = (‖U f x - stepFun h f x‖ ^ 2) ^ 2 by ring,
        ← mul_pow]
      exact pow_le_pow_left₀ (_root_.sq_nonneg _) (diff x) 2
    have H : cQuart (fun x => U f x - stepFun h f x) ≤
        ∫ x, ((h ^ 2)⁻¹) ^ 2 * E (c x) ^ 2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
        ((actInterp_integrable_cell hh (g := fun n => E n ^ 2) (fun _ => _root_.sq_nonneg _)
          sE2).const_mul _) (Eventually.of_forall le4)
    rw [integral_const_mul,
      actInterp_integral_cell hh (g := fun n => E n ^ 2) fun _ => _root_.sq_nonneg _] at H
    refine H.trans ?_
    have e1 : ((h ^ 2)⁻¹) ^ 2 * (h ^ 2 * ∑' n, E n ^ 2) = (h ^ 2)⁻¹ * ∑' n, E n ^ 2 := by
      field_simp
    have e2 : 54 * h ^ 2 * kinetic h f ^ 2 = (h ^ 2)⁻¹ * (54 * D ^ 2) := by
      rw [hkin]
      field_simp
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (tE2.trans ?_) (inv_nonneg.2 (_root_.sq_nonneg _))
    linarith [_root_.sq_nonneg D]

/-! ### The samples of a smooth function -/

/-- The corner `h ⌊y / h⌋` of the cell of `y` is within `h` of `y`. -/
private lemma actInterp_corner {h : ℝ} (hh : 0 < h) (y : ℝ) : |y - h * ⌊y / h⌋| ≤ h := by
  have e : y - h * ⌊y / h⌋ = h * Int.fract (y / h) := by
    rw [← Int.self_sub_floor, mul_sub, mul_div_cancel₀ _ hh.ne']
  rw [e, abs_of_nonneg (mul_nonneg hh.le (Int.fract_nonneg _))]
  exact mul_le_of_le_one_right hh.le (Int.fract_lt_one _).le

/-- The corner of the cell of `y` tends to `y` with the mesh. -/
private lemma actInterp_corner_tendsto (y : ℝ) :
    Tendsto (fun h : ℝ => h * ⌊y / h⌋) (𝓝[>] 0) (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun h : ℝ => h) (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact actInterp_corner hh y

/-- Dominated convergence for functions with a common bound and support. -/
private lemma actInterp_dct {F : ℝ → ℝ × ℝ → ℝ} {L : ℝ × ℝ → ℝ} (R C : ℝ)
    (Fm : ∀ h, Measurable (F h))
    (bound : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ y,
      |F h y| ≤ (Metric.closedBall (0 : ℝ × ℝ) R).indicator (fun _ => C) y)
    (lim : ∀ y, Tendsto (fun h => F h y) (𝓝[>] 0) (𝓝 (L y))) :
    Tendsto (fun h => ∫ y, F h y) (𝓝[>] 0) (𝓝 (∫ y, L y)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : ℝ × ℝ) R).indicator fun _ => C)
    (Eventually.of_forall fun h => (Fm h).aestronglyMeasurable) ?_ ?_ (Eventually.of_forall lim)
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with h hh
    exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using bound h hh y
  · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

/-- The difference quotients of a `C¹` function at points that tend to `y` tend to the derivative
at `y`. -/
private lemma actInterp_quot {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) {z : ℝ → ℝ × ℝ} {y e : ℝ × ℝ}
    (hz : Tendsto z (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun h => (φ (z h + h • e) - φ (z h)) / h) (𝓝[>] 0) (𝓝 (pd e φ y)) := by
  have sd : HasStrictFDerivAt φ (fderiv ℝ φ y) y := h1.hasStrictFDerivAt one_ne_zero
  have ha : Tendsto (fun h => z h + h • e) (𝓝[>] 0) (𝓝 y) := by
    have i : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hz.add (i.smul_const e)
  have o := sd.isLittleO.comp_tendsto (ha.prodMk_nhds hz)
  have O : (fun h => (z h + h • e) - z h) =O[𝓝[>] 0] fun h : ℝ => h :=
    .of_bound ‖e‖ (Eventually.of_forall fun h => by rw [add_sub_cancel_left, norm_smul, mul_comm])
  have t := (o.trans_isBigO O).tendsto_div_nhds_zero.add_const (pd e φ y)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have h0 := hh.ne'
  simp only [Function.comp_apply, add_sub_cancel_left, map_smul, smul_eq_mul, pd]
  field_simp
  ring

/-- The samples `h φ(h x)` of a `C¹` function of compact support, for the upper bound at mesh zero
in the proof of Lemma 14 [pt:compact] and the trial vector of §5.3 [ext:4.3]. -/
theorem step_sample {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (h0 : HasCompactSupport φ) :
    let f : ℝ → Plane → ℂ := fun h x => ((h * φ (h * x.1, h * x.2) : ℝ) : ℂ)
    Tendsto (fun h => mass (f h)) (𝓝[>] 0) (𝓝 (cMass φ)) ∧
      Tendsto (fun h => kinetic h (f h)) (𝓝[>] 0) (𝓝 (cKin (pd (1, 0) φ) (pd (0, 1) φ))) ∧
      Tendsto (fun h => meshQuart h (f h)) (𝓝[>] 0) (𝓝 (cQuart φ)) := by
  intro f
  obtain ⟨R, -, hR⟩ := h0.exists_pos_le_norm
  obtain ⟨M, hM⟩ := h0.exists_bound_of_continuous h1.continuous
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) h0 h1 one_ne_zero
  -- the corner of the cell of a point
  let z : ℝ → ℝ × ℝ → ℝ × ℝ := fun h y => (h * ⌊y.1 / h⌋, h * ⌊y.2 / h⌋)
  have zlim : ∀ y, Tendsto (fun h => z h y) (𝓝[>] 0) (𝓝 y) := fun y =>
    (actInterp_corner_tendsto y.1).prodMk_nhds (actInterp_corner_tendsto y.2)
  have mz : ∀ (h : ℝ) (G : ℝ × ℝ → ℝ), Measurable fun y => G (z h y) := fun h G =>
    (measurable_of_countable fun n : Plane => G (h * n.1, h * n.2)).comp
      (actInterp_cell_measurable h)
  have near : ∀ h, 0 < h → ∀ y : ℝ × ℝ, ‖y‖ ≤ ‖z h y‖ + h := fun h hh y => by
    have k : ‖y - z h y‖ ≤ h := by
      rw [Prod.norm_def]
      exact max_le (actInterp_corner hh y.1) (actInterp_corner hh y.2)
    have := norm_le_norm_add_norm_sub' y (z h y)
    linarith
  -- the three sums are integrals of step functions
  have cell : ∀ h, 0 < h → ∀ G : ℝ × ℝ → ℝ, (∀ p, 0 ≤ G p) →
      ∫ y, G (z h y) = h ^ 2 * ∑' n : Plane, G (h * n.1, h * n.2) := fun h hh G G0 =>
    actInterp_integral_cell hh (g := fun n => G (h * n.1, h * n.2)) fun _ => G0 _
  have pow : ∀ k : ℕ, Even k → k ≠ 0 →
      Tendsto (fun h => ∫ y, φ (z h y) ^ k) (𝓝[>] 0) (𝓝 (∫ y, φ y ^ k)) := by
    intro k _ hk
    refine actInterp_dct (R + 1) (M ^ k) (fun h => mz h fun p => φ p ^ k) (fun h hh y => ?_)
      fun y => ((h1.continuous.tendsto y).comp (zlim y)).pow k
    by_cases hz : φ (z h y) = 0
    · rw [hz, zero_pow hk, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => pow_nonneg ((norm_nonneg _).trans (hM 0)) k) _
    have hzR : ‖z h y‖ < R := lt_of_not_ge fun k => hz (hR _ k)
    have hy : y ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 1) := by
      rw [mem_closedBall_zero_iff]
      linarith [near h hh.1 y, hh.2]
    rw [Set.indicator_of_mem hy, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) k
  have sq : ∀ {a : ℝ}, ‖(a : ℂ)‖ ^ 2 = a ^ 2 := fun {a} => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have m2 : cMass φ = ∫ y, φ y ^ 2 := by
    simp only [cMass, Real.norm_eq_abs, sq_abs]
  have m4 : cQuart φ = ∫ y, φ y ^ 4 := by
    simp only [cQuart, Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
  refine ⟨?_, ?_, ?_⟩
  · rw [m2]
    refine (pow 2 even_two two_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [cell h hh (fun p => φ p ^ 2) fun _ => _root_.sq_nonneg _, mass, ← tsum_mul_left]
    exact tsum_congr fun x => by simp only [f, sq, mul_pow]
  · -- the difference quotients
    let q : ℝ × ℝ → ℝ → ℝ × ℝ → ℝ := fun e h p => (φ (p + h • e) - φ p) / h
    have qb : ∀ e : ℝ × ℝ, ‖e‖ = 1 → ∀ h, 0 < h → ∀ p, |q e h p| ≤ K := by
      intro e he h hh p
      have k := hK.dist_le_mul (p + h • e) p
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg hh.le] at k
      simp only [q]
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      exact k
    have qs : ∀ e : ℝ × ℝ, ‖e‖ = 1 → ∀ h, 0 < h → ∀ p, R + h ≤ ‖p‖ → q e h p = 0 := by
      intro e he h hh p hp
      have a : φ p = 0 := hR _ (by linarith)
      have b : φ (p + h • e) = 0 := by
        refine hR _ ?_
        have k := norm_le_norm_add_norm_sub' p (p + h • e)
        rw [sub_add_cancel_left, norm_neg, norm_smul, he, mul_one,
          Real.norm_of_nonneg hh.le] at k
        linarith
      simp only [q, a, b, sub_self, zero_div]
    have e1 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have e2 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
    have lim : Tendsto (fun h => ∫ y, (q (1, 0) h (z h y) ^ 2 + q (0, 1) h (z h y) ^ 2))
        (𝓝[>] 0) (𝓝 (∫ y, (pd (1, 0) φ y ^ 2 + pd (0, 1) φ y ^ 2))) := by
      refine actInterp_dct (R + 2) (2 * (K : ℝ) ^ 2)
        (fun h => mz h fun p => q (1, 0) h p ^ 2 + q (0, 1) h p ^ 2) (fun h hh y => ?_)
        fun y => ((actInterp_quot h1 (zlim y)).pow 2).add ((actInterp_quot h1 (zlim y)).pow 2)
      rw [abs_of_nonneg (by positivity)]
      by_cases hz : R + h ≤ ‖z h y‖
      · rw [qs _ e1 h hh.1 _ hz, qs _ e2 h hh.1 _ hz]
        simpa using Set.indicator_nonneg (fun _ _ => by positivity) _
      have hy : y ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 2) := by
        rw [mem_closedBall_zero_iff]
        linarith [near h hh.1 y, hh.2, not_le.1 hz]
      rw [Set.indicator_of_mem hy, two_mul]
      refine add_le_add ?_ ?_
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (qb _ e1 h hh.1 _) 2
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (qb _ e2 h hh.1 _) 2
    have mk : cKin (pd (1, 0) φ) (pd (0, 1) φ) =
        ∫ y, (pd (1, 0) φ y ^ 2 + pd (0, 1) φ y ^ 2) := by
      simp only [cKin, Real.norm_eq_abs, sq_abs]
    rw [mk]
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [cell h hh (fun p => q (1, 0) h p ^ 2 + q (0, 1) h p ^ 2) fun _ => by positivity,
      kinetic, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    have h0' := hh.ne'
    have p1 : ((h * ((x + (1, 0)).1 : ℝ), h * ((x + (1, 0)).2 : ℝ)) : ℝ × ℝ) =
        (h * x.1, h * x.2) + h • (1, 0) := by
      ext <;> simp [mul_add]
    have p2 : ((h * ((x + (0, 1)).1 : ℝ), h * ((x + (0, 1)).2 : ℝ)) : ℝ × ℝ) =
        (h * x.1, h * x.2) + h • (0, 1) := by
      ext <;> simp [mul_add]
    simp only [f, q, p1, p2, ← Complex.ofReal_sub, sq]
    field_simp
  · rw [m4]
    refine (pow 4 (by decide) four_ne_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have h0' := hh.ne'
    rw [cell h hh (fun p => φ p ^ 4) fun _ => by positivity, meshQuart, ← tsum_mul_left,
      ← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp only [f]
    rw [Complex.norm_real, Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
    field_simp

end AndersonEdge
