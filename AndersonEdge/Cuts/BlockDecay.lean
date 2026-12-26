module

public import AndersonEdge.Cuts.Conjugate
public import AndersonEdge.Cuts.Recursion

/-!
# Fractional moments of the resolvent

The contraction and the iteration of §4.4 [ext:3.4], and (4.1) [fmm:block] of
Proposition 13 [fmm:prop].
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

/-- `r = ⌈A log(2 + s)⌉`, §4.1 [ext:3.1]. -/
def cutRad (A s : ℝ) : ℕ := ⌈A * Real.log (2 + s)⌉₊

section Helpers

variable {l : ℕ} [NeZero l]

/-! ### Distances, balls and cutoffs -/

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem decay_symm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, cyclicDist, min_comm]

/-- The triangle inequality for the torus distance. -/
private theorem decay_tri (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have c : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := by
    intro a b
    rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · rfl
  have h : ∀ a b d : ZMod l, cyclicDist a d ≤ cyclicDist a b + cyclicDist b d := by
    intro a b d
    simp only [c]
    have := ZMod.natAbs_valMinAbs_add_le (a - b) (b - d)
    rw [sub_add_sub_cancel] at this
    exact this.trans (Int.natAbs_add_le _ _)
  have h1 := h x.1 y.1 z.1
  have h2 := h x.2 y.2 z.2
  simp only [torusDist]
  omega

/-- Membership in a ball. -/
private theorem decay_mem {x z : Site l} {r : ℕ} : z ∈ tball x r ↔ torusDist z x ≤ r := by
  simp [tball]

omit [NeZero l] in
/-- The radial cutoff is one up to distance `R`. -/
private theorem decay_one {x z : Site l} {R w : ℕ} (hw : 1 ≤ w) (h : torusDist z x ≤ R) :
    radCut x R w z = 1 := by
  have h1 : (torusDist z x : ℝ) ≤ R := by exact_mod_cast h
  have h2 : (0 : ℝ) < w := by exact_mod_cast hw
  have : 1 ≤ ((R : ℝ) + w - torusDist z x) / w := by
    rw [le_div_iff₀ h2]
    linarith
  rw [radCut, min_eq_left this, max_eq_right zero_le_one]

omit [NeZero l] in
/-- The radial cutoff vanishes from distance `R + w` on. -/
private theorem decay_zero {x z : Site l} {R w : ℕ} (h : R + w ≤ torusDist z x) :
    radCut x R w z = 0 := by
  have h1 : (R : ℝ) + w ≤ torusDist z x := by exact_mod_cast h
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))

/-- Balls about distant centres are disjoint. -/
private theorem decay_disjoint {x y : Site l} {r r' : ℕ} (h : r + r' < torusDist x y) :
    Disjoint (tball x r) (tball y r') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h1 := decay_mem.1 hz
  have h2 := decay_mem.1 hz'
  have := decay_tri x z y
  rw [decay_symm x z] at this
  omega

/-- The complement of a cutoff has the same active centres. -/
private theorem decay_nodes_compl (L : ℕ) (φ : Site l → ℝ) :
    cutNodes L (fun z => 1 - φ z) = cutNodes L φ := by
  classical
  unfold cutNodes
  refine Finset.filter_congr fun i _ => ?_
  simp only [ne_eq, sub_right_inj]

/-- The signs of the parameters of §4 [ext:3]. -/
private theorem decay_scale {lam s κ : ℝ} (hS : IsScale lam s κ) :
    0 < κ ∧ 1 ≤ scaleLen lam s := by
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hh : 0 < lam * Real.sqrt s := mul_pos hS.lam_pos (Real.sqrt_pos.2 hs0)
  refine ⟨?_, Nat.one_le_ceil_iff.2 (by positivity)⟩
  by_contra hc
  linarith [hS.le_kappa, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
    (sq_nonneg (lam * Real.sqrt s))]

/-- A ball of radius `r` on a torus of side at least `2 r + 1` has `(2 r + 1)²` sites or more. -/
private theorem decay_card_ge (x : Site l) {r : ℕ} (hr : 2 * r + 1 ≤ l) :
    (2 * r + 1) ^ 2 ≤ (tball x r).card := by
  have near : ∀ (a : ZMod l) (k : ℕ), k < 2 * r + 1 →
      cyclicDist (a - (r : ZMod l) + (k : ZMod l)) a ≤ r := by
    intro a k hk
    rcases le_total r k with h | h
    · refine min_le_of_left_le ?_
      rw [show a - (r : ZMod l) + (k : ZMod l) - a = ((k - r : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · refine min_le_of_right_le ?_
      rw [show a - (a - (r : ZMod l) + (k : ZMod l)) = ((r - k : ℕ) : ZMod l) by
          rw [Nat.cast_sub h]; ring,
        ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  have cast : ∀ a b : ℕ, a < 2 * r + 1 → b < 2 * r + 1 → (a : ZMod l) = (b : ZMod l) → a = b := by
    intro a b ha hb hab
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hle : (Finset.range (2 * r + 1) ×ˢ Finset.range (2 * r + 1)).card ≤ (tball x r).card := by
    refine Finset.card_le_card_of_injOn (fun p => ((x.1 - (r : ZMod l) + (p.1 : ZMod l),
      x.2 - (r : ZMod l) + (p.2 : ZMod l)) : Site l)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have h := Finset.mem_product.1 hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, max_le (near _ _ (Finset.mem_range.1 h.1))
        (near _ _ (Finset.mem_range.1 h.2))⟩
    · have hp' := Finset.mem_product.1 hp
      have hq' := Finset.mem_product.1 hq
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext
        (cast _ _ (Finset.mem_range.1 hp'.1) (Finset.mem_range.1 hq'.1) h.1)
        (cast _ _ (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h.2)
  rwa [Finset.card_product, Finset.card_range, ← sq] at hle

/-- The Hilbert–Schmidt norm is nonnegative. -/
private theorem decay_hs_nonneg {n k : Type*} (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : 0 ≤ hsOn G X Y := Real.sqrt_nonneg _

/-- The operator norm is nonnegative. -/
private theorem decay_op_nonneg {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ)
    (X : Finset n) (Y : Finset k) : 0 ≤ opOn G X Y := norm_nonneg _

/-- The Hilbert–Schmidt norm of a block is monotone in the two sets. -/
private theorem decay_hs_mono {n k : Type*} (G : Matrix n k ℂ) {X X' : Finset n}
    {Y Y' : Finset k} (hX : X ⊆ X') (hY : Y ⊆ Y') : hsOn G X Y ≤ hsOn G X' Y' := by
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg hY
    fun _ _ _ => sq_nonneg _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg hX
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The operator norm of a block is at most its Hilbert–Schmidt norm. -/
private theorem decay_op_le {n k : Type*} [DecidableEq k] (G : Matrix n k ℂ) (X : Finset n)
    (Y : Finset k) : opOn G X Y ≤ hsOn G X Y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (decay_hs_nonneg G X Y) fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsOn,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_coe_sort X, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : ‖∑ y : Y, G x y * v.ofLp y‖ ≤ ∑ y : Y, ‖G x y‖ * ‖v.ofLp y‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_mul_le _ _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y : Y => ‖G x y‖)
    fun y : Y => ‖v.ofLp y‖
  rw [Finset.sum_coe_sort Y fun y => ‖G x y‖ ^ 2] at h3
  exact h2.trans h3

/-- A sum over the part of a set inside `D` of a function vanishing outside `D`. -/
private theorem decay_sum_subtype {n M : Type*} [AddCommMonoid M] [DecidableEq n]
    (D s : Finset n) (f : n → M) (h : ∀ x ∉ D, f x = 0) :
    ∑ x ∈ s.subtype (· ∈ D), f x = ∑ x ∈ s, f x := by
  rw [Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_filter_of_ne fun x _ hx => by_contra fun hD => hx (h x hD)

/-- The Hilbert–Schmidt norm of a block of a matrix extended by zero. -/
private theorem decay_hsOn_extend {n : Type*} [DecidableEq n] {D : Finset n}
    (N : Matrix D D ℂ) (X Y : Finset n) :
    hsOn (extendOn N) X Y = hsOn N (X.subtype (· ∈ D)) (Y.subtype (· ∈ D)) := by
  unfold hsOn
  congr 1
  rw [← decay_sum_subtype D X _ (fun x hx => by simp [extendOn, hx])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← decay_sum_subtype D Y _ (fun y hy => by simp [extendOn, hy])]
  exact Finset.sum_congr rfl fun y _ => by simp [extendOn]

/-- The entries of `K` are measurable in the potential. -/
private theorem decay_entry (sg lam κ E : ℝ) (x y : Site l) :
    Measurable fun V : Site l → ℝ => torusK sg lam κ E V x y := by
  by_cases h : x = y
  · subst h
    simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq]
    fun_prop
  · simp only [torusK, torusH, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- A compression of `K` depends only on the potential on the set. -/
private theorem decay_compress_congr (sg lam κ E : ℝ) {D : Finset (Site l)} {V V' : Site l → ℝ}
    (h : ∀ x ∈ D, V x = V' x) :
    compress (torusK sg lam κ E V) D = compress (torusK sg lam κ E V') D := by
  ext x y
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply]
  by_cases hxy : (x : Site l) = y
  · rw [hxy, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h _ y.property]
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]

/-- The weight with the mean removed is at least one. -/
private theorem decay_bar_one (sg lam κ E : ℝ) (D : Finset (Site l)) (V : Site l → ℝ) :
    1 ≤ barWeight sg lam κ E D V := (opWeight_spec _).1

/-- The weight with the mean removed is measurable in the potential. -/
private theorem decay_bar_measurable (sg lam κ E : ℝ) (D : Finset (Site l)) :
    Measurable fun V : Site l → ℝ => barWeight sg lam κ E D V := by
  refine (opWeight_continuous (fun V : Site l → ℝ => compress_isHermitian
    (torusK_isHermitian sg lam κ E (centreOn D V)) D) ?_).measurable
  refine continuous_matrix fun x y => ?_
  simp only [compress, torusK, torusH, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases h : (x : Site l) = y
  · rw [h]
    simp only [Matrix.diagonal_apply_eq, centreOn]
    fun_prop
  · simp only [Matrix.diagonal_apply_ne _ h]
    fun_prop

/-- The Hilbert–Schmidt norm of a block of a measurable matrix is measurable. -/
private theorem decay_hs_measurable {Ω n k : Type*} [MeasurableSpace Ω] {A : Ω → Matrix n k ℂ}
    (hA : ∀ x y, Measurable fun ω => A ω x y) (X : Finset n) (Y : Finset k) :
    Measurable fun ω => hsOn (A ω) X Y :=
  (Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ =>
    (hA x y).norm.pow_const 2).sqrt

/-- The noise law is a probability measure. -/
private theorem decay_prob (l : ℕ) [NeZero l] : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw
  infer_instance

/-- The sum of the new field. -/
private theorem decay_mean_sum {B : Finset (Site l)} (hB : 0 < B.card) (g : ℝ)
    (V : Site l → ℝ) : (∑ z ∈ B, withMean B g V z) / B.card = g / Real.sqrt B.card := by
  have hB0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have h1 : ∑ z ∈ B, withMean B g V z =
      ∑ z ∈ B, ((V z - (∑ y ∈ B, V y) / B.card) + g / Real.sqrt B.card) :=
    Finset.sum_congr rfl fun z hz => ite_eq_left hz
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_cancel₀ _ hB0, sub_self, zero_add,
    mul_div_cancel_left₀ _ hB0]

/-- The shift of the new field is `-σ g`, §4.2 [ext:3.2]. -/
private theorem decay_mean_shift {lam κ σ : ℝ} {B : Finset (Site l)} (hB : 0 < B.card)
    (hσ : σ = κ * lam / Real.sqrt B.card) (g : ℝ) (V : Site l → ℝ) :
    meanShift lam κ B (withMean B g V) = -σ * g := by
  rw [meanShift, decay_mean_sum hB, hσ]
  ring

/-- The torus distance is at most half the side. -/
private theorem decay_half (x y : Site l) : 2 * torusDist x y ≤ l := by
  have h : ∀ a b : ZMod l, 2 * cyclicDist a b ≤ l := by
    intro a b
    have h1 := ZMod.val_lt (a - b)
    rw [cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp
    · omega
  have h1 := h x.1 y.1
  have h2 := h x.2 y.2
  simp only [torusDist]
  omega

/-! ### The mean over a ball and the first factor -/

/-- The shift by the mean over a ball of radius `10 L` has a bounded first moment,
§4.2 [ext:3.2]. -/
private theorem decay_mean_moment : ∃ M : ℝ, 0 < M ∧ ∀ lam s κ : ℝ, IsScale lam s κ →
    ∀ (l : ℕ) [NeZero l] (i : Site l), 20 * scaleLen lam s + 1 ≤ l →
      ∫⁻ V, ENNReal.ofReal (1 + |meanShift lam κ (tball i (10 * scaleLen lam s)) V|)
        ∂noiseLaw l ≤ ENNReal.ofReal M := by
  have hi : Integrable (fun g : ℝ => 1 + 2 * |g|) (ProbabilityTheory.gaussianReal 0 1) := by
    have h := (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
    exact (integrable_const _).add (h.abs.const_mul 2)
  refine ⟨(∫⁻ g, ENNReal.ofReal (1 + 2 * |g|) ∂ProbabilityTheory.gaussianReal 0 1).toReal + 1,
    by positivity, fun lam s κ hS l _ i hl => ?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_toReal hi.lintegral_lt_top.ne]
  obtain ⟨hκ0, hL1⟩ := decay_scale hS
  have hcard := decay_card_ge i (r := 10 * scaleLen lam s) (by omega)
  have hs0 : 0 < s := by linarith [hS.one_le]
  have hr1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.2 hS.one_le
  have hl0 := hS.lam_pos
  have hh : 0 < lam * Real.sqrt s := by positivity
  have hLu : (scaleLen lam s : ℝ) < 1 / (lam * Real.sqrt s) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hκL : κ ≤ (scaleLen lam s : ℝ) ^ 2 := hS.kappa_le
  have hh1 := hS.h_le
  generalize scaleLen lam s = L at hcard hL1 hLu hκL ⊢
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hB : 0 < (tball i (10 * L)).card := lt_of_lt_of_le (by positivity) hcard
  have hB' : (L : ℝ) ≤ Real.sqrt (tball i (10 * L)).card := by
    refine Real.le_sqrt_of_sq_le ?_
    have : L ^ 2 ≤ (tball i (10 * L)).card := le_trans (Nat.pow_le_pow_left (by omega) 2) hcard
    exact_mod_cast this
  have hLh : L * (lam * Real.sqrt s) ≤ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hLu.le hh.le
    rw [add_mul, one_div, inv_mul_cancel₀ hh.ne'] at h3
    linarith
  have h1 : lam * L ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ lam * L)]
  have hσ : κ * lam / Real.sqrt (tball i (10 * L)).card ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc κ * lam ≤ (L : ℝ) ^ 2 * lam := by gcongr
      _ = lam * L * L := by ring
      _ ≤ 2 * Real.sqrt (tball i (10 * L)).card := by gcongr
  have := decay_prob l
  rw [noise_split_mean (tball i (10 * L))
    (F := fun V => ENNReal.ofReal (1 + |meanShift lam κ (tball i (10 * L)) V|))
    (by unfold meanShift; fun_prop)]
  calc _ ≤ ∫⁻ _, ∫⁻ g, ENNReal.ofReal (1 + 2 * |g|) ∂ProbabilityTheory.gaussianReal 0 1
        ∂noiseLaw l := by
        refine lintegral_mono fun V => lintegral_mono fun g => ENNReal.ofReal_le_ofReal ?_
        rw [decay_mean_shift hB rfl, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        gcongr
    _ = _ := by simp

/-- Hölder with exponents 2, 4, 4 on an exceptional event, §4.4 [ext:3.4]: the first factor of the
recursion from a bound off the event and a moment on it. -/
private theorem decay_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T F H : Ω → ℝ} {B : Set Ω} {a b M N : ℝ} (hT : ∀ ω, 1 ≤ T ω)
    (hTm : Measurable T) (hF : ∀ ω, 0 ≤ F ω) (hFH : ∀ ω, F ω ≤ H ω) (hHm : Measurable H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hN : 0 ≤ N) (hgood : ∀ ω ∉ B, F ω ≤ a)
    (hB : μ B ≤ ENNReal.ofReal b) (hTM : ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ ≤ ENNReal.ofReal M)
    (hHN : ∫⁻ ω, ENNReal.ofReal (H ω ^ (1 / 2 : ℝ)) ∂μ ≤ ENNReal.ofReal N) :
    (∫⁻ ω, ENNReal.ofReal (T ω ^ (1 / 8 : ℝ) * F ω ^ (1 / 8 : ℝ)) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((M * a ^ (1 / 8 : ℝ)) ^ (1 / 2 : ℝ) +
        (b ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨B', hBB, hB'm, hB'⟩ := exists_measurable_superset μ B
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => zero_le_one.trans (hT ω)
  have hH0 : ∀ ω, 0 ≤ H ω := fun ω => (hF ω).trans (hFH ω)
  let f : Fin 3 → Ω → ℝ≥0∞ := ![B'.indicator 1, fun ω => ENNReal.ofReal (T ω),
    fun ω => ENNReal.ofReal (H ω ^ (1 / 2 : ℝ))]
  let q : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hpt : ∀ ω, ENNReal.ofReal (T ω ^ (1 / 8 : ℝ) * F ω ^ (1 / 8 : ℝ)) ≤
      ENNReal.ofReal (T ω) * ENNReal.ofReal (a ^ (1 / 8 : ℝ)) + ∏ i, f i ω ^ q i := by
    intro ω
    by_cases hω : ω ∈ B'
    · refine le_add_left ?_
      simp only [f, q, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Set.indicator_of_mem hω, Pi.one_apply, ENNReal.one_rpow, one_mul]
      rw [ENNReal.ofReal_rpow_of_nonneg (hT0 ω) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hH0 ω) _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hT0 ω) _), ← Real.rpow_mul (hH0 ω)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : T ω ^ (1 / 8 : ℝ) ≤ T ω ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (hT ω) (by norm_num)
      have h2 : F ω ^ (1 / 8 : ℝ) ≤ H ω ^ (1 / 2 * (1 / 4) : ℝ) := by
        rw [show (1 / 2 * (1 / 4) : ℝ) = 1 / 8 by norm_num]
        exact Real.rpow_le_rpow (hF ω) (hFH ω) (by norm_num)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (hF ω) _) (Real.rpow_nonneg (hT0 ω) _)
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_mul (hT0 ω)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : T ω ^ (1 / 8 : ℝ) ≤ T ω := by
        simpa using Real.rpow_le_rpow_of_exponent_le (hT ω) (by norm_num : (1 / 8 : ℝ) ≤ 1)
      exact mul_le_mul h1 (Real.rpow_le_rpow (hF ω) (hgood ω fun h => hω (hBB h)) (by norm_num))
        (Real.rpow_nonneg (hF ω) _) (hT0 ω)
  have hfm : ∀ i ∈ Finset.univ, AEMeasurable (f i) μ := by
    intro i _
    fin_cases i
    · exact (measurable_one.indicator hB'm).aemeasurable
    · exact hTm.ennreal_ofReal.aemeasurable
    · exact (hHm.pow_const _).ennreal_ofReal.aemeasurable
  have hHol := ENNReal.lintegral_prod_norm_pow_le (μ := μ) Finset.univ (f := f) hfm (p := q)
    (by simp only [q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num)
    (by intro i _; fin_cases i <;> norm_num [q])
  have hbad : ∫⁻ ω, ∏ i, f i ω ^ q i ∂μ ≤
      ENNReal.ofReal (b ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ)) := by
    refine hHol.trans ?_
    simp only [f, q, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hM (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hN (by norm_num)]
    have h0 : ∫⁻ ω, B'.indicator 1 ω ∂μ ≤ ENNReal.ofReal b := by
      rw [lintegral_indicator_one hB'm, hB']
      exact hB
    gcongr
  have hall : ∫⁻ ω, ENNReal.ofReal (T ω ^ (1 / 8 : ℝ) * F ω ^ (1 / 8 : ℝ)) ∂μ ≤
      ENNReal.ofReal (M * a ^ (1 / 8 : ℝ)) +
        ENNReal.ofReal (b ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * N ^ (1 / 4 : ℝ)) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (hTm.ennreal_ofReal.mul_const _),
      lintegral_mul_const _ hTm.ennreal_ofReal, ENNReal.ofReal_mul hM]
    gcongr
  refine (ENNReal.rpow_le_rpow hall (by norm_num)).trans
    ((ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The powers of `r` and `s` on the exceptional event in §4.4 [ext:3.4]: at most `r s`. -/
private theorem decay_bad_real {C₁ C₂ M c r s : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 0 < M)
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((C₁ * (6 * r) ^ 2 * Real.exp (-c * s)) ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) *
        (C₂ * Real.sqrt s * (6 * r) ^ 3) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ((36 * C₁) ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * (216 * C₂) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
        r * s * Real.exp (-(c / 4) * s) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : (C₁ * (6 * r) ^ 2 * Real.exp (-c * s)) ^ (1 / 2 : ℝ) =
      (36 * C₁) ^ (1 / 2 : ℝ) * r * Real.exp (-(c / 4) * s) ^ 2 := by
    rw [show C₁ * (6 * r) ^ 2 * Real.exp (-c * s) =
        36 * C₁ * (r * Real.exp (-(c / 4) * s) ^ 2) ^ 2 by
      have : Real.exp (-c * s) = Real.exp (-(c / 4) * s) ^ 4 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [this]
      ring]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow (_ ^ 2),
      Real.sqrt_sq (by positivity), mul_assoc]
  have h2 : (C₂ * Real.sqrt s * (6 * r) ^ 3) ^ (1 / 4 : ℝ) ≤
      (216 * C₂) ^ (1 / 4 : ℝ) * (r * s) := by
    have h3 : Real.sqrt s ≤ s ^ 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc s ≤ s ^ 8 := le_self_pow₀ hs (by norm_num)
        _ = (s ^ 4) ^ 2 := by ring
    calc (C₂ * Real.sqrt s * (6 * r) ^ 3) ^ (1 / 4 : ℝ)
        ≤ (216 * C₂ * (r * s) ^ 4) ^ (1 / 4 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          calc C₂ * Real.sqrt s * (6 * r) ^ 3 = 216 * C₂ * (Real.sqrt s * r ^ 3) := by ring
            _ ≤ 216 * C₂ * (s ^ 4 * r ^ 4) := by
                gcongr
                norm_num
            _ = 216 * C₂ * (r * s) ^ 4 := by ring
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          norm_num
  have h4 : r * s ≤ r * s ^ 2 := by nlinarith [mul_pos hr0 hs0]
  rw [h1]
  calc _ ≤ ((36 * C₁) ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) * (216 * C₂) ^ (1 / 4 : ℝ) *
        (r * s * Real.exp (-(c / 4) * s)) ^ 2) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        calc _ ≤ (36 * C₁) ^ (1 / 2 : ℝ) * r * Real.exp (-(c / 4) * s) ^ 2 * M ^ (1 / 4 : ℝ) *
              ((216 * C₂) ^ (1 / 4 : ℝ) * (r * s ^ 2)) := by
              gcongr
              exact h2.trans (by gcongr)
          _ = _ := by ring
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow (_ ^ 2),
          Real.sqrt_sq (by positivity)]
        ring

end Helpers

/-- The first factor of the recursion at exponent `p = 1/16`, before the contraction in
§4.4 [ext:3.4]: exponential decay in `r` on the gap event, and the exceptional event with powers of
`r` and `s` that do not depend on `r`. -/
theorem cut_factor_le {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ (r₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ →
      shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E → ∀ (l : ℕ) [NeZero l] (r : ℕ),
      r₀ ≤ r → 1 ≤ r → 12 * r * scaleLen lam s + 2 ≤ l → ∀ x i : Site l,
      (r + 15) * scaleLen lam s ≤ torusDist i x → (∫⁻ V, ENNReal.ofReal
          ((1 + |meanShift lam κ (tball i (10 * scaleLen lam s)) V|) ^ (1 / 8 : ℝ) *
            opOn (extendOn (compress (torusK sg lam κ E V) (tball x (6 * r * scaleLen lam s)))⁻¹)
              (tball i (5 * scaleLen lam s)) (tball x (10 * scaleLen lam s)) ^ (1 / 8 : ℝ))
            ∂noiseLaw l) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * Real.exp (-(conjRate (τ₀ / 4) * r / 16)) +
          C * r * s * Real.exp (-c * s)) := by
  obtain ⟨b₀, c₁, C₁, hc₁, hC₁, hgap⟩ := dirGap_prob hτ
  obtain ⟨C₂, hC₂, hinv⟩ := dirInv_moment (q := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hmean⟩ := decay_mean_moment
  set K₁ : ℝ := (M * (2 / (τ₀ / 4)) ^ (1 / 8 : ℝ)) ^ (1 / 2 : ℝ) with hK₁
  set K₂ : ℝ := ((36 * C₁) ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) *
    (216 * C₂) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨max b₀ 2, c₁ / 4, max K₁ K₂, by positivity, lt_max_of_lt_left hK₁0, ?_⟩
  intro sg lam s κ E hsg hS hE l _ r hr₀ hr1 hl x i hix
  obtain ⟨hκ, hL⟩ := decay_scale hS
  have hb₀ : b₀ ≤ r := (le_max_left _ _).trans hr₀
  have hr2 : 2 ≤ r := (le_max_right _ _).trans hr₀
  have hE0 : shiftedEdge lam ≤ E + (1 - 1) * (lam * Real.sqrt s) ^ 2 := by
    have : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith
  have hLr : scaleLen lam s ≤ r * scaleLen lam s := Nat.le_mul_of_pos_left _ (by omega)
  have hLr2 : 2 * scaleLen lam s ≤ r * scaleLen lam s := Nat.mul_le_mul_right _ hr2
  have hbr : b₀ * scaleLen lam s ≤ r * scaleLen lam s := Nat.mul_le_mul_right _ hb₀
  have e6 : 6 * r * scaleLen lam s = 6 * (r * scaleLen lam s) := by ring
  have e12 : 12 * r * scaleLen lam s = 12 * (r * scaleLen lam s) := by ring
  have e15 : (r + 15) * scaleLen lam s = r * scaleLen lam s + 15 * scaleLen lam s := by ring
  have hratio : ((6 * r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = 6 * r := by
    have : (scaleLen lam s : ℝ) ≠ 0 := by exact_mod_cast (by omega : scaleLen lam s ≠ 0)
    push_cast
    field_simp
  have hcard : scaleLen lam s ^ 2 ≤ (tball x (6 * r * scaleLen lam s)).card :=
    (Nat.pow_le_pow_left (by omega) 2).trans (decay_card_ge x (by omega))
  have h1 := hgap sg lam s κ E hsg hS hE l (by omega) x (6 * r * scaleLen lam s) (by omega) _
    (Finset.Subset.refl _)
  have h2 := hinv sg lam s κ E 1 hsg hS le_rfl hE0 l (by omega) x (6 * r * scaleLen lam s)
    (by omega) _ (Finset.Subset.refl _) hcard
  have h3 := hmean lam s κ hS l i (by omega)
  rw [hratio] at h1 h2
  rw [Real.one_rpow, mul_one] at h2
  have hs1 := hS.one_le
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hgood : ∀ V ∉ {V : Site l → ℝ |
      ¬HasGap sg lam κ E (τ₀ / 4) (tball x (6 * r * scaleLen lam s)) V},
      opOn (extendOn (compress (torusK sg lam κ E V) (tball x (6 * r * scaleLen lam s)))⁻¹)
        (tball i (5 * scaleLen lam s)) (tball x (10 * scaleLen lam s)) ≤
          2 / (τ₀ / 4) * Real.exp (-(conjRate (τ₀ / 4) * r)) := by
    intro V hV
    have h := gapInv_opOn_le hsg hS (by positivity) (not_not.1 hV)
      (X := tball i (5 * scaleLen lam s)) (Y := tball x (10 * scaleLen lam s))
      (m := r * scaleLen lam s) (fun u hu v hv => by
        have hu' := decay_mem.1 hu
        have hv' := decay_mem.1 hv
        have h4 := decay_tri i u x
        have h5 := decay_tri u v x
        rw [decay_symm i u] at h4
        omega)
    refine h.trans_eq ?_
    have : (scaleLen lam s : ℝ) ≠ 0 := by exact_mod_cast (by omega : scaleLen lam s ≠ 0)
    congr 3
    push_cast
    field_simp
  have h4 := decay_holder (μ := noiseLaw l)
    (T := fun V => 1 + |meanShift lam κ (tball i (10 * scaleLen lam s)) V|)
    (F := fun V => opOn (extendOn (compress (torusK sg lam κ E V)
      (tball x (6 * r * scaleLen lam s)))⁻¹) (tball i (5 * scaleLen lam s))
        (tball x (10 * scaleLen lam s)))
    (H := fun V => hsOn (compress (torusK sg lam κ E V) (tball x (6 * r * scaleLen lam s)))⁻¹
      Finset.univ Finset.univ)
    (fun V => le_add_of_nonneg_right (abs_nonneg _)) (by unfold meanShift; fun_prop)
    (fun V => decay_op_nonneg _ _ _)
    (fun V => (decay_op_le _ _ _).trans ((decay_hsOn_extend _ _ _).trans_le
      (decay_hs_mono _ (Finset.subset_univ _) (Finset.subset_univ _))))
    (decay_hs_measurable (fun a b => matrix_inv_measurable (fun a b => by
      simp only [compress, Matrix.submatrix_apply]
      exact decay_entry sg lam κ E (a : Site l) (b : Site l)) a b) _ _)
    (by positivity) (by positivity) hM.le (by positivity) hgood h1 h3 h2
  refine h4.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂)
      (Real.exp_pos _).le)
    rw [hK₁, Real.mul_rpow (x := 2 / (τ₀ / 4)) (by positivity) (Real.exp_pos _).le, ← mul_assoc,
      Real.mul_rpow (x := M * _) (by positivity) (by positivity), ← Real.exp_mul, ← Real.exp_mul]
    congr 2
    ring
  · refine (decay_bad_real hC₁ hC₂ hM hr1' hs1).trans ?_
    rw [← hK₂]
    gcongr
    exact le_max_right _ _

/-! ### The contraction -/

/-- The choice of `s₀` after `A` in §4.4 [ext:3.4]: all powers of `r` and `s` are absorbed, and the
rate `a / 64` that remains does not depend on `A`. -/
private theorem decay_absorb {a c A K : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K)
    (hA : 64 / a ≤ A) (R : ℕ) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → R ≤ cutRad A s ∧
      K * Real.sqrt s * (cutRad A s : ℝ) ^ 4 * (Real.exp (-(a * cutRad A s / 16)) +
        cutRad A s * s * Real.exp (-c * s)) ≤ Real.exp (-(a / 64) * cutRad A s) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have haA : 64 ≤ a * A := by rwa [div_le_iff₀' ha] at hA
  set B : ℝ := 4 * A + 1 with hB
  have hB0 : 0 < B := by positivity
  have htu : Filter.Tendsto (fun s : ℝ => 2 + s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id
  have e1 : ∀ᶠ s : ℝ in Filter.atTop, (R : ℝ) ≤ A * Real.log (2 + s) :=
    ((Real.tendsto_log_atTop.comp htu).const_mul_atTop hA0).eventually_ge_atTop _
  have e2 : ∀ᶠ s : ℝ in Filter.atTop, 2 * K * B ^ 4 ≤ 2 + s := htu.eventually_ge_atTop _
  have e3 : ∀ᶠ s : ℝ in Filter.atTop, K * B ^ 5 * Real.exp (2 * c + a / 64) *
      ((2 + s) ^ (4 + a / 64 * A) * Real.exp (-c * (2 + s))) ≤ 1 / 2 := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 + a / 64 * A) c hc).comp
      htu).const_mul (K * B ^ 5 * Real.exp (2 * c + a / 64))
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨max 1 s₁, le_max_left _ _, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs₁ s ((le_max_right _ _).trans hs)
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hru : A * Real.log (2 + s) ≤ cutRad A s := Nat.le_ceil _
  have hlog0 : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
  have hrl : (cutRad A s : ℝ) < A * Real.log (2 + s) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by exact_mod_cast h1.trans hru, ?_⟩
  generalize (cutRad A s : ℝ) = r at hru hrl ⊢
  have hr0 : 0 ≤ r := le_trans (by positivity) hru
  have hsu : s = (2 + s) - 2 := by ring
  have hsu' : s ≤ 2 + s := by linarith
  have hsq : Real.sqrt s ≤ 2 + s := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hce : Real.exp (-c * s) = Real.exp (2 * c) * Real.exp (-c * (2 + s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hce]
  have hu1 : 1 ≤ 2 + s := by linarith
  generalize 2 + s = u at *
  have hu0 : 0 < u := by linarith
  set v : ℝ := u ^ (1 / 4 : ℝ) with hv
  have hv1 : 1 ≤ v := Real.one_le_rpow hu1 (by norm_num)
  have hv4 : v ^ 4 = u := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    norm_num
  have hrv : r ≤ B * v := by
    have h4 := Real.log_le_rpow_div hu0.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← hv] at h4
    nlinarith [mul_le_mul_of_nonneg_left h4 hA0.le]
  have hr4 : r ^ 4 ≤ B ^ 4 * u := by
    rw [← hv4, ← mul_pow]
    exact pow_le_pow_left₀ hr0 hrv 4
  have hr5 : r ^ 5 ≤ B ^ 5 * u ^ 2 := by
    calc r ^ 5 ≤ (B * v) ^ 5 := pow_le_pow_left₀ hr0 hrv 5
      _ = B ^ 5 * v ^ 5 := mul_pow _ _ _
      _ ≤ B ^ 5 * v ^ 8 := by
          gcongr
          norm_num
      _ = B ^ 5 * u ^ 2 := by rw [← hv4]; ring
  set X : ℝ := Real.exp (a / 64 * r) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hXu : u ≤ X := by
    rw [← Real.exp_log hu0, hX]
    refine Real.exp_le_exp.2 ?_
    have : a * A * Real.log u ≤ a * r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hru ha.le
    nlinarith
  have hXp : X ≤ Real.exp (a / 64) * u ^ (a / 64 * A) := by
    rw [Real.rpow_def_of_pos hu0, ← Real.exp_add, hX]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hrl.le (by positivity : 0 ≤ a / 64)
    linarith
  have hgood : Real.exp (-(a * r / 16)) * X = (X⁻¹) ^ 3 := by
    rw [hX, ← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hXinv : Real.exp (-(a / 64) * r) = X⁻¹ := by
    rw [hX, ← Real.exp_neg]
    congr 1
    ring
  rw [hXinv, ← one_div, le_div_iff₀ hX0]
  have hXi : X⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 hXu
  have g1 : K * Real.sqrt s * r ^ 4 * (Real.exp (-(a * r / 16)) * X) ≤ 1 / 2 := by
    rw [hgood]
    calc K * Real.sqrt s * r ^ 4 * (X⁻¹) ^ 3 ≤ K * u * (B ^ 4 * u) * (u⁻¹) ^ 3 := by gcongr
      _ = K * B ^ 4 / u := by field_simp
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hu0]
          linarith
  have g2 : K * Real.sqrt s * r ^ 4 *
      (r * s * (Real.exp (2 * c) * Real.exp (-c * u)) * X) ≤ 1 / 2 := by
    refine le_trans ?_ h3
    calc _ = K * Real.sqrt s * r ^ 5 * s * Real.exp (2 * c) * Real.exp (-c * u) * X := by ring
      _ ≤ K * u * (B ^ 5 * u ^ 2) * u * Real.exp (2 * c) * Real.exp (-c * u) *
          (Real.exp (a / 64) * u ^ (a / 64 * A)) := by gcongr
      _ = _ := by
          rw [Real.rpow_add hu0, Real.exp_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          ring
  calc _ = K * Real.sqrt s * r ^ 4 * (Real.exp (-(a * r / 16)) * X) + K * Real.sqrt s * r ^ 4 *
      (r * s * (Real.exp (2 * c) * Real.exp (-c * u)) * X) := by ring
    _ ≤ 1 := by linarith

/-- The factor of the weights in the recursion, (D2) of §4.1 [ext:3.1]. -/
private theorem decay_weights : ∃ M : ℝ, 0 < M ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
    IsScale lam s κ → shiftedEdge lam ≤ E → ∀ (l : ℕ) [NeZero l], 20 * scaleLen lam s + 1 ≤ l →
    ∀ x i : Site l,
      (∫⁻ V, ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * scaleLen lam s)) V ^ 2 *
        barWeight sg lam κ E (tball i (10 * scaleLen lam s)) V ^ (4 * (1 / 16 : ℝ)))
          ∂noiseLaw l) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M := by
  obtain ⟨C, h⟩ := dirWeight_centred_moment
  set N : ℝ := max (C 3 * (10 ^ 2 * 1) ^ 3) 1 with hN
  have hN0 : 0 < N := lt_max_of_lt_right one_pos
  refine ⟨(N + N) ^ (1 / 2 : ℝ), by positivity, fun sg lam s κ E hsg hS hE l _ hl x i => ?_⟩
  obtain ⟨-, hL⟩ := decay_scale hS
  have h1 : ∀ z : Site l, ∫⁻ V, ENNReal.ofReal
      (barWeight sg lam κ E (tball z (10 * scaleLen lam s)) V ^ 3) ∂noiseLaw l ≤
        ENNReal.ofReal N := by
    intro z
    have hcard : scaleLen lam s ^ 2 ≤ (tball z (10 * scaleLen lam s)).card :=
      (Nat.pow_le_pow_left (by omega) 2).trans (decay_card_ge z (by omega))
    have h2 := h sg lam s κ E 1 hsg hS le_rfl (by linarith) l (by omega) z (10 * scaleLen lam s)
      (by omega) _ (Finset.Subset.refl _) _ hcard 3
    have hratio : ((10 * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = 10 := by
      have : (scaleLen lam s : ℝ) ≠ 0 := by exact_mod_cast (by omega : scaleLen lam s ≠ 0)
      push_cast
      field_simp
    rw [hratio] at h2
    exact h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hpt : ∀ V : Site l → ℝ, ENNReal.ofReal
      (barWeight sg lam κ E (tball x (10 * scaleLen lam s)) V ^ 2 *
        barWeight sg lam κ E (tball i (10 * scaleLen lam s)) V ^ (4 * (1 / 16 : ℝ))) ≤
      ENNReal.ofReal (barWeight sg lam κ E (tball x (10 * scaleLen lam s)) V ^ 3) +
        ENNReal.ofReal (barWeight sg lam κ E (tball i (10 * scaleLen lam s)) V ^ 3) := by
    intro V
    have hu := decay_bar_one sg lam κ E (tball x (10 * scaleLen lam s)) V
    have hv := decay_bar_one sg lam κ E (tball i (10 * scaleLen lam s)) V
    generalize barWeight sg lam κ E (tball x (10 * scaleLen lam s)) V = u at hu ⊢
    generalize barWeight sg lam κ E (tball i (10 * scaleLen lam s)) V = v at hv ⊢
    have hv0 : 0 ≤ v := by linarith
    have hu0 : 0 ≤ u := by linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : v ^ (4 * (1 / 16 : ℝ)) ≤ v := by
      simpa using Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (4 * (1 / 16) : ℝ) ≤ 1)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rcases le_total u v with h3 | h3
    · have : u ^ 2 * v ≤ v ^ 2 * v := by gcongr
      nlinarith [pow_nonneg hu0 3]
    · have : u ^ 2 * v ≤ u ^ 2 * u := by gcongr
      nlinarith [pow_nonneg hv0 3]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left ((decay_bar_measurable sg lam κ E _).pow_const 3).ennreal_ofReal,
    ENNReal.ofReal_add hN0.le hN0.le]
  exact add_le_add (h1 x) (h1 i)

/-- The contraction of §4.4 [ext:3.4] at `p = 1/16`. The rate `c` does not depend on `A`. -/
theorem cut_contraction {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ A₁ c : ℝ, 0 < A₁ ∧ 0 < c ∧ ∀ A : ℝ, A₁ ≤ A →
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg → IsScale lam s κ → s₀ ≤ s →
      shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E → ∀ (l : ℕ) [NeZero l] (x y : Site l),
      20 * cutRad A s * scaleLen lam s ≤ torusDist x y →
        cutB sg lam κ E (scaleLen lam s) (1 / 16) x y ≤
          ENNReal.ofReal (Real.exp (-c * cutRad A s)) *
            ⨆ (j : Site l) (_ : torusDist x y ≤ torusDist j y + 10 * cutRad A s * scaleLen lam s),
              cutB sg lam κ E (scaleLen lam s) (1 / 16) j y := by
  obtain ⟨r₀, c₁, C₁, hc₁, hC₁, hfac⟩ := cut_factor_le hτ
  obtain ⟨C₂, hC₂, hrec⟩ := cut_recursion (p := 1 / 16) (Λ := 1) (by norm_num) le_rfl le_rfl
  obtain ⟨C₃, hC₃, hnod⟩ := cutNodes_radCut
  obtain ⟨M, hM, hwt⟩ := decay_weights
  have ha : 0 < conjRate (τ₀ / 4) := lt_min one_pos (by positivity)
  refine ⟨64 / conjRate (τ₀ / 4), conjRate (τ₀ / 4) / 64, by positivity, by positivity,
    fun A hA => ?_⟩
  obtain ⟨s₀, hs₀, habs⟩ := decay_absorb (K := C₂ * (8 * C₃) * (20 * C₃) * M * C₁) ha hc₁
    (by positivity) hA (max r₀ 16)
  refine ⟨s₀, hs₀, fun sg lam s κ E hsg hS hs hE l _ x y hxy => ?_⟩
  obtain ⟨hr, hab⟩ := habs s hs
  generalize cutRad A s = r at hr hab hxy ⊢
  obtain ⟨hκ, hL⟩ := decay_scale hS
  have hr₀ : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr16 : 16 ≤ r := (le_max_right _ _).trans hr
  have hs1 : 1 ≤ s := hS.one_le
  have hE0 : shiftedEdge lam ≤ E := by
    have : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith
  have hhalf := decay_half x y
  have hP : 16 * scaleLen lam s ≤ r * scaleLen lam s := Nat.mul_le_mul_right _ hr16
  have e6 : 6 * r * scaleLen lam s = 6 * (r * scaleLen lam s) := by ring
  have e10 : 10 * r * scaleLen lam s = 10 * (r * scaleLen lam s) := by ring
  have e12 : 12 * r * scaleLen lam s = 12 * (r * scaleLen lam s) := by ring
  have e15 : (r + 15) * scaleLen lam s = r * scaleLen lam s + 15 * scaleLen lam s := by ring
  have e20 : 20 * r * scaleLen lam s = 20 * (r * scaleLen lam s) := by ring
  have hL0 : (scaleLen lam s : ℝ) ≠ 0 := by exact_mod_cast (by omega : scaleLen lam s ≠ 0)
  have hw : 1 ≤ r * scaleLen lam s := by omega
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hcut := fun R => radCut_isCut hL (Λ := 1) (w := r * scaleLen lam s)
    (by rw [one_mul]; exact_mod_cast (by omega : scaleLen lam s ≤ r * scaleLen lam s)) x R
  obtain ⟨hcφ, hnφ⟩ := hnod l (scaleLen lam s) (2 * (r * scaleLen lam s)) (r * scaleLen lam s) x
    hL (by omega) hw
  obtain ⟨hcψ, hnψ⟩ := hnod l (scaleLen lam s) (8 * (r * scaleLen lam s)) (r * scaleLen lam s) x
    hL (by omega) hw
  have hfar : ∀ z : Site l, torusDist x y ≤ torusDist z x + torusDist z y := fun z => by
    have := decay_tri x z y
    rwa [decay_symm x z] at this
  have h1 := hrec sg lam s κ E hsg hS l (by omega) x y (tball x (6 * r * scaleLen lam s))
    (fun V => compress (torusK sg lam κ E V) (tball x (6 * r * scaleLen lam s)))
    (radCut x (2 * (r * scaleLen lam s)) (r * scaleLen lam s))
    (fun z => 1 - radCut x (8 * (r * scaleLen lam s)) (r * scaleLen lam s) z)
    (fun V => compress_isHermitian (torusK_isHermitian sg lam κ E V) _)
    (fun a b => by
      simp only [compress, Matrix.submatrix_apply]
      exact decay_entry sg lam κ E (a : Site l) (b : Site l))
    (fun V V' h => decay_compress_congr sg lam κ E h)
    ((torusK_ae_isUnit sg E hS.lam_pos.ne' hκ.ne').mono fun V h => h.2 _) (fun _ _ _ _ => rfl)
    (hcut _).1 (hcut _).2
    (fun z hz => decay_zero (by rw [decay_mem] at hz; omega))
    (fun z hz => by
      rw [decay_mem] at hz
      rw [decay_one hw (by omega), sub_self])
    (fun z hz => decay_one hw (by rw [decay_mem] at hz; omega))
    (fun z hz => by
      rw [decay_mem] at hz
      have := hfar z
      rw [decay_zero (by omega), sub_zero])
    (fun i hi => by
      have h2 := hnφ i hi
      refine ⟨fun z hz => ?_, decay_disjoint (by omega)⟩
      rw [decay_mem] at hz ⊢
      have := decay_tri z i x
      omega)
    (fun j hj => by
      rw [decay_nodes_compl] at hj
      have h2 := hnψ j hj
      have := hfar j
      exact ⟨decay_disjoint (by omega), decay_disjoint (by omega)⟩)
  set S : ℝ≥0∞ := ⨆ (j : Site l) (_ : torusDist x y ≤ torusDist j y + 10 * r * scaleLen lam s),
    cutB sg lam κ E (scaleLen lam s) (1 / 16) j y with hS'
  rw [decay_nodes_compl] at h1
  have hq : (2 * (1 / 16) : ℝ) = 1 / 8 := by norm_num
  rw [hq] at h1
  set Z : ℝ := C₁ * Real.exp (-(conjRate (τ₀ / 4) * r / 16)) + C₁ * r * s * Real.exp (-c₁ * s)
    with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hcard : ∀ (n : ℕ) (c : ℝ), (n : ℝ) ≤ c → (n : ℝ≥0∞) ≤ ENNReal.ofReal c := fun n c h => by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h
  have hr2 : (r : ℝ) ≤ r ^ 2 := by nlinarith
  have hφ : ((cutNodes (scaleLen lam s)
      (radCut x (2 * (r * scaleLen lam s)) (r * scaleLen lam s))).card : ℝ) ≤
        8 * C₃ * r ^ 2 := by
    refine hcφ.trans ?_
    have e1 : (((2 * (r * scaleLen lam s) : ℕ) : ℝ) + ((r * scaleLen lam s : ℕ) : ℝ)) /
        scaleLen lam s = 3 * r := by
      push_cast
      field_simp
      ring
    have e2 : ((r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = r := by
      push_cast
      field_simp
    rw [e1, e2, mul_assoc]
    calc C₃ * ((1 + 3 * r) * (1 + r)) ≤ C₃ * (8 * r ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC₃.le
      _ = _ := by ring
  have hψ : ((cutNodes (scaleLen lam s)
      (radCut x (8 * (r * scaleLen lam s)) (r * scaleLen lam s))).card : ℝ) ≤
        20 * C₃ * r ^ 2 := by
    refine hcψ.trans ?_
    have e1 : (((8 * (r * scaleLen lam s) : ℕ) : ℝ) + ((r * scaleLen lam s : ℕ) : ℝ)) /
        scaleLen lam s = 9 * r := by
      push_cast
      field_simp
      ring
    have e2 : ((r * scaleLen lam s : ℕ) : ℝ) / scaleLen lam s = r := by
      push_cast
      field_simp
    rw [e1, e2, mul_assoc]
    calc C₃ * ((1 + 9 * r) * (1 + r)) ≤ C₃ * (20 * r ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hC₃.le
      _ = _ := by ring
  refine h1.trans ?_
  calc _ ≤ ENNReal.ofReal (C₂ * Real.sqrt s) * (ENNReal.ofReal (8 * C₃ * r ^ 2) *
        (ENNReal.ofReal (20 * C₃ * r ^ 2) * (ENNReal.ofReal M * ENNReal.ofReal Z * S))) := by
        refine mul_le_mul_right ?_ _
        refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (20 * C₃ * r ^ 2) *
          (ENNReal.ofReal M * ENNReal.ofReal Z * S)) fun i hi => ?_).trans ?_
        · refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal M * ENNReal.ofReal Z * S)
            fun j hj => ?_).trans ?_
          · have h2 := hnφ i hi
            have h3 := hnψ j hj
            have h4 := hfar j
            refine mul_le_mul' (mul_le_mul' (hwt sg lam s κ E hsg hS hE0 l (by omega) x i) ?_) ?_
            · exact hfac sg lam s κ E hsg hS hE l r hr₀ (by omega) (by omega) x i (by omega)
            · exact le_iSup₂_of_le j (by omega) le_rfl
          · rw [nsmul_eq_mul]
            exact mul_le_mul_left (hcard _ _ hψ) _
        · rw [nsmul_eq_mul]
          exact mul_le_mul_left (hcard _ _ hφ) _
    _ = ENNReal.ofReal (C₂ * Real.sqrt s * (8 * C₃ * r ^ 2) * (20 * C₃ * r ^ 2) * M * Z) * S := by
        rw [ENNReal.ofReal_mul (p := C₂ * Real.sqrt s * (8 * C₃ * r ^ 2) * (20 * C₃ * r ^ 2) * M)
            (by positivity),
          ENNReal.ofReal_mul (p := C₂ * Real.sqrt s * (8 * C₃ * r ^ 2) * (20 * C₃ * r ^ 2))
            (by positivity),
          ENNReal.ofReal_mul (p := C₂ * Real.sqrt s * (8 * C₃ * r ^ 2)) (by positivity),
          ENNReal.ofReal_mul (p := C₂ * Real.sqrt s) (by positivity)]
        simp only [mul_assoc]
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hab)) _
        rw [hZ]
        ring

/-! ### The iteration -/

/-- `n` steps of the contraction in §4.4 [ext:3.4]. -/
private theorem decay_steps {β : ℕ → ℝ≥0∞} {a : ℝ} {m : ℕ}
    (h : ∀ ρ, 2 * m ≤ ρ → β ρ ≤ ENNReal.ofReal (Real.exp (-a)) * β (ρ - m)) (n : ℕ) :
    ∀ ρ, (n + 1) * m ≤ ρ → β ρ ≤ ENNReal.ofReal (Real.exp (-(n * a))) * β (ρ - n * m) := by
  induction n with
  | zero => intro ρ _; simp
  | succ n ih =>
    intro ρ hρ
    have e1 : (n + 1 + 1) * m = n * m + 2 * m := by ring
    have e2 : (n + 1) * m = n * m + m := by ring
    refine (ih ρ (by omega)).trans ?_
    refine (mul_le_mul_right (h (ρ - n * m) (by omega)) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      Nat.sub_sub, ← e2]
    congr 3
    push_cast
    ring

/-- The iteration at the end of §4.4 [ext:3.4]: a contraction by `e^{-a}` over the length `m`,
valid from distance `2m` on, gives at least `ρ / (2m)` factors from distance `4m` on. -/
theorem cut_iterate {β : ℕ → ℝ≥0∞} {a : ℝ} {m : ℕ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (h : ∀ ρ, 2 * m ≤ ρ → β ρ ≤ ENNReal.ofReal (Real.exp (-a)) * β (ρ - m)) {ρ : ℕ}
    (hρ : 4 * m ≤ ρ) : β ρ ≤ ENNReal.ofReal (Real.exp (-(a * ρ / (2 * m)))) * ⨆ ρ', β ρ' := by
  obtain ⟨n, hn⟩ : ∃ n, ρ / m = n + 1 :=
    ⟨ρ / m - 1, by have := (Nat.le_div_iff_mul_le (by omega)).2 hρ; omega⟩
  have h4 : 4 ≤ n + 1 := hn ▸ (Nat.le_div_iff_mul_le (by omega)).2 hρ
  have h1 : (n + 1) * m ≤ ρ := hn ▸ Nat.div_mul_le_self ρ m
  have h2 : ρ < (n + 1 + 1) * m := by
    have := Nat.lt_div_mul_add (a := ρ) (b := m) (by omega)
    rw [hn] at this
    calc ρ < (n + 1) * m + m := this
      _ = _ := by ring
  refine (decay_steps h n ρ h1).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 (neg_le_neg ?_))) (le_iSup β _))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  have h5 : (ρ : ℝ) ≤ n * (2 * m) := by
    have : (n + 1 + 1) * m ≤ n * (2 * m) := by nlinarith
    exact_mod_cast h2.le.trans this
  calc a * ρ ≤ a * (n * (2 * m)) := by gcongr
    _ = _ := by ring

/-! ### The decay of a block -/

/-- Jensen's inequality for the exponents `p ≤ 1/16` in (4.1) [fmm:block]: a bound of the weighted
moment at `1/16` gives the moment at `p` with the power `16 p`. -/
private theorem decay_jensen {l : ℕ} [NeZero l] {sg lam κ E X p : ℝ} {L : ℕ} {x y : Site l}
    (hX : 0 ≤ X) (hp : 0 < p) (hp' : p ≤ 1 / 16)
    (h : cutB sg lam κ E L (1 / 16) x y ≤ ENNReal.ofReal X) :
    ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ p)
      ∂noiseLaw l ≤ ENNReal.ofReal (X ^ (16 * p)) := by
  have := decay_prob l
  have hm : Measurable fun V : Site l → ℝ =>
      hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) :=
    decay_hs_measurable (fun a b => matrix_inv_measurable (fun a b => decay_entry sg lam κ E a b)
      a b) _ _
  have h1 : ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L))
      (tball y (10 * L)) ^ (1 / 16 : ℝ)) ∂noiseLaw l ≤ ENNReal.ofReal X :=
    le_trans (lintegral_mono fun V => ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left
      (Real.rpow_nonneg (decay_hs_nonneg _ _ _) _) (decay_bar_one sg lam κ E _ V))) h
  have h2 : ∀ V : Site l → ℝ, ENNReal.ofReal
      (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^ p) =
        ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * L)) (tball y (10 * L)) ^
          (1 / 16 : ℝ)) ^ (16 * p) * 1 ^ (1 - 16 * p) := by
    intro V
    rw [ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (decay_hs_nonneg _ _ _) _) (by positivity),
      ← Real.rpow_mul (decay_hs_nonneg _ _ _)]
    congr 2
    ring
  simp only [h2]
  refine (ENNReal.lintegral_mul_norm_pow_le (hm.pow_const _).ennreal_ofReal.aemeasurable
    aemeasurable_const (by positivity) (by linarith) (by ring)).trans ?_
  rw [lintegral_const, measure_univ, mul_one, ENNReal.one_rpow, mul_one,
    ← ENNReal.ofReal_rpow_of_nonneg hX (by positivity)]
  exact ENNReal.rpow_le_rpow h1 (by positivity)

/-- (4.1) [fmm:block], for every exponent `p ≤ 1/16`, and the bound without a power of `s` from
distance `40 r L` on, which §4.6 [ext:3.6] uses. -/
theorem block_decay {τ₀ : ℝ} (hτ : 0 < τ₀) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ A : ℝ, A₁ ≤ A →
    ∃ s₀ c C : ℝ, 1 ≤ s₀ ∧ 0 < c ∧ 0 < C ∧ ∀ sg lam s κ E : ℝ, IsEdgeSign sg →
      IsScale lam s κ → s₀ ≤ s → shiftedEdge lam + τ₀ * (lam * Real.sqrt s) ^ 2 ≤ E →
      ∀ (l : ℕ) [NeZero l], 500 * scaleLen lam s ≤ l → ∀ (x y : Site l) (p : ℝ), 0 < p →
      p ≤ 1 / 16 →
        ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
            (tball y (10 * scaleLen lam s)) ^ p) ∂noiseLaw l ≤
          ENNReal.ofReal ((C * (1 + s) ^ C *
            Real.exp (-c * torusDist x y / scaleLen lam s)) ^ (16 * p)) ∧
        (40 * cutRad A s * scaleLen lam s ≤ torusDist x y →
          ∫⁻ V, ENNReal.ofReal (hsOn (torusK sg lam κ E V)⁻¹ (tball x (10 * scaleLen lam s))
              (tball y (10 * scaleLen lam s)) ^ p) ∂noiseLaw l ≤
            ENNReal.ofReal ((C * Real.exp (-c * torusDist x y / scaleLen lam s)) ^ (16 * p))) := by
  obtain ⟨A₁, c₀, hA₁, hc₀, hcon⟩ := cut_contraction hτ
  obtain ⟨C₀, hC₀, hap⟩ := cutB_apriori (p := 1 / 16) (by norm_num) (by norm_num)
  refine ⟨max A₁ (1 / c₀), lt_max_of_lt_left hA₁, fun A hA => ?_⟩
  obtain ⟨s₀, hs₀, hstep⟩ := hcon A ((le_max_left _ _).trans hA)
  have hA0 : 0 < A := hA₁.trans_le ((le_max_left _ _).trans hA)
  have hcA : 1 ≤ c₀ * A := (div_le_iff₀' hc₀).1 ((le_max_right _ _).trans hA)
  set C₁ : ℝ := C₀ * Real.exp c₀ * 2 ^ (c₀ * A) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C : ℝ := max C₀ (max C₁ (c₀ * A + 1 / 4)) with hC
  have hCC₀ : C₀ ≤ C := le_max_left _ _
  have hCC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCA : c₀ * A + 1 / 4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := hC₀.trans_le hCC₀
  refine ⟨s₀, c₀ / 40, C, hs₀, by positivity, hC0, ?_⟩
  intro sg lam s κ E hsg hS hs hE l _ hl x y p hp hp'
  obtain ⟨hκ, hL⟩ := decay_scale hS
  have hs1 : 1 ≤ s := hS.one_le
  have hs0 : 0 < s := by linarith
  have hE0 : shiftedEdge lam ≤ E + (1 - 1) * (lam * Real.sqrt s) ^ 2 := by
    have : 0 ≤ τ₀ * (lam * Real.sqrt s) ^ 2 := by positivity
    linarith
  have hL0 : (0 : ℝ) < scaleLen lam s := by exact_mod_cast (by omega : 0 < scaleLen lam s)
  have hapr : ∀ u v : Site l, cutB sg lam κ E (scaleLen lam s) (1 / 16) u v ≤
      ENNReal.ofReal (C₀ * s ^ (1 / 4 : ℝ)) := fun u v => by
    have := hap sg lam s κ E 1 hsg hS le_rfl hE0 l hl u v
    rwa [Real.one_rpow, mul_one] at this
  have hlogr : A * Real.log (2 + s) ≤ cutRad A s := Nat.le_ceil _
  have hlog0 : 0 < Real.log (2 + s) := Real.log_pos (by linarith)
  have hrlog : (cutRad A s : ℝ) < A * Real.log (2 + s) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr0 : 1 ≤ cutRad A s := Nat.one_le_ceil_iff.2 (by positivity)
  have hstep' := fun u v : Site l => hstep sg lam s κ E hsg hS hs hE l u v
  -- the bound from distance `40 r L` on
  have hfar : 40 * cutRad A s * scaleLen lam s ≤ torusDist x y →
      cutB sg lam κ E (scaleLen lam s) (1 / 16) x y ≤
        ENNReal.ofReal (C * Real.exp (-(c₀ / 40) * torusDist x y / scaleLen lam s)) := by
    intro hd
    let β : ℕ → ℝ≥0∞ := fun n => ⨆ (u : Site l) (v : Site l) (_ : n ≤ torusDist u v),
      cutB sg lam κ E (scaleLen lam s) (1 / 16) u v
    have hβ : ∀ ρ, 2 * (10 * cutRad A s * scaleLen lam s) ≤ ρ →
        β ρ ≤ ENNReal.ofReal (Real.exp (-(c₀ * cutRad A s))) *
          β (ρ - 10 * cutRad A s * scaleLen lam s) := by
      intro ρ hρ
      refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
      have e1 : 20 * cutRad A s * scaleLen lam s = 2 * (10 * cutRad A s * scaleLen lam s) := by
        ring
      refine (hstep' u v (by omega)).trans ?_
      rw [neg_mul]
      refine mul_le_mul_right (iSup_le fun j => iSup_le fun hj => ?_) _
      exact le_iSup_of_le j (le_iSup₂_of_le v (by omega) le_rfl)
    have hm : 1 ≤ 10 * cutRad A s * scaleLen lam s := Nat.mul_pos (by omega) hL
    have e2 : 40 * cutRad A s * scaleLen lam s = 4 * (10 * cutRad A s * scaleLen lam s) := by ring
    have hit := cut_iterate (β := β) (by positivity) hm hβ (e2 ▸ hd)
    have hsup : ⨆ ρ', β ρ' ≤ ENNReal.ofReal (C₀ * s ^ (1 / 4 : ℝ)) :=
      iSup_le fun _ => iSup_le fun u => iSup_le fun v => iSup_le fun _ => hapr u v
    have hle : cutB sg lam κ E (scaleLen lam s) (1 / 16) x y ≤ β (torusDist x y) :=
      le_iSup_of_le x (le_iSup₂_of_le y le_rfl le_rfl)
    refine (hle.trans (hit.trans (mul_le_mul_right hsup _))).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr0' : (0 : ℝ) < cutRad A s := by exact_mod_cast hr0
    have hd' : 40 * (cutRad A s : ℝ) * scaleLen lam s ≤ torusDist x y := by exact_mod_cast hd
    set t : ℝ := c₀ / 40 * torusDist x y / scaleLen lam s with ht
    have e3 : c₀ * (cutRad A s : ℝ) * (torusDist x y : ℝ) /
        (2 * ((10 * cutRad A s * scaleLen lam s : ℕ) : ℝ)) = t + t := by
      rw [ht]
      push_cast
      field_simp
      ring
    have e4 : -(c₀ / 40) * (torusDist x y : ℝ) / scaleLen lam s = -t := by rw [ht]; ring
    have hrt : c₀ * cutRad A s ≤ t := by
      rw [ht, le_div_iff₀ hL0]
      calc c₀ * cutRad A s * scaleLen lam s =
            c₀ / 40 * (40 * cutRad A s * scaleLen lam s) := by ring
        _ ≤ _ := by gcongr
    have hst : s ^ (1 / 4 : ℝ) ≤ Real.exp t := by
      have h1 : s ^ (1 / 4 : ℝ) ≤ s := by
        simpa using Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have h2 : Real.log (2 + s) ≤ t := by
        calc Real.log (2 + s) ≤ c₀ * A * Real.log (2 + s) := le_mul_of_one_le_left hlog0.le hcA
          _ = c₀ * (A * Real.log (2 + s)) := by ring
          _ ≤ c₀ * cutRad A s := by gcongr
          _ ≤ t := hrt
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_log (by linarith)] at h3
      linarith
    rw [e3, e4, neg_add, Real.exp_add]
    calc Real.exp (-t) * Real.exp (-t) * (C₀ * s ^ (1 / 4 : ℝ))
        ≤ Real.exp (-t) * Real.exp (-t) * (C * Real.exp t) := by gcongr
      _ = C * Real.exp (-t) * (Real.exp (-t) * Real.exp t) := by ring
      _ = C * Real.exp (-t) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨decay_jensen (by positivity) hp hp' ?_,
    fun hd => decay_jensen (by positivity) hp hp' (hfar hd)⟩
  have h1s : 1 ≤ 1 + s := by linarith
  rcases le_or_gt (40 * cutRad A s * scaleLen lam s) (torusDist x y) with hd | hd
  · refine (hfar hd).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_mul_of_one_le_right hC0.le (Real.one_le_rpow h1s hC0.le)
  · refine (hapr x y).trans (ENNReal.ofReal_le_ofReal ?_)
    have hd' : (torusDist x y : ℝ) ≤ 40 * (cutRad A s : ℝ) * scaleLen lam s := by
      exact_mod_cast hd.le
    set t : ℝ := c₀ / 40 * torusDist x y / scaleLen lam s with ht
    have e4 : -(c₀ / 40) * (torusDist x y : ℝ) / scaleLen lam s = -t := by rw [ht]; ring
    have hrt : t ≤ c₀ * cutRad A s := by
      rw [ht, div_le_iff₀ hL0]
      calc c₀ / 40 * (torusDist x y : ℝ) ≤ c₀ / 40 * (40 * cutRad A s * scaleLen lam s) := by
            gcongr
        _ = _ := by ring
    have hexp : Real.exp t ≤ Real.exp c₀ * 2 ^ (c₀ * A) * (1 + s) ^ (c₀ * A) := by
      have h2 : t ≤ c₀ + Real.log (2 + s) * (c₀ * A) := by nlinarith
      refine (Real.exp_le_exp.2 h2).trans ?_
      rw [Real.exp_add, ← Real.rpow_def_of_pos (by linarith), mul_assoc,
        ← Real.mul_rpow (by norm_num) (by linarith)]
      gcongr
      linarith
    rw [e4, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    calc C₀ * s ^ (1 / 4 : ℝ) * Real.exp t
        ≤ C₀ * (1 + s) ^ (1 / 4 : ℝ) *
            (Real.exp c₀ * 2 ^ (c₀ * A) * (1 + s) ^ (c₀ * A)) := by
          gcongr
          linarith
      _ = C₁ * (1 + s) ^ (c₀ * A + 1 / 4) := by
          rw [Real.rpow_add (by linarith), hC₁]
          ring
      _ ≤ C * (1 + s) ^ C := by gcongr

end AndersonEdge
