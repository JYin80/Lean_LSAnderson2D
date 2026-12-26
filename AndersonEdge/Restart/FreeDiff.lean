module

public import AndersonEdge.Mesh.Kernel
public import AndersonEdge.Restart.Scale
public import AndersonEdge.Annular.Energy

/-!
# The massive free kernel and its first difference

§22.1 [sub:restart-1], removal of the diagonal singularity: the kernel `K_h = h^{−2}(1 + L_h)^{−1}`
in counting entries, its size, its first difference, and the split of the difference of two columns
into a part near the points and a part that is small in `H¹`, before (22.4) [eq:G30].

The first difference is read off the integral over `t > 0` of `e^{−th²}` times the product of the
two one-dimensional kernels of `e^{−t(4 − A)}`; each of these is bounded through its Fourier sum.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow
open AndersonEdge.Annular

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The free kernel `K_h = h^{−2}(1 + L_h)^{−1} = (4 + h² − A)^{−1}`, before (22.4) [eq:G30]. -/
def freeMass (l : ℕ) [NeZero l] (h : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l)⁻¹

/-! ### The symbol of one coordinate -/

/-- The symbol `|e_k(1) − 1|²` of `4 − A` in one coordinate, before (22.4) [eq:G30]. -/
def freeDiff_sym (k : ZMod l) : ℝ := ‖(ZMod.stdAddChar k : ℂ) - 1‖ ^ 2

private lemma freeDiff_sym_nonneg (k : ZMod l) : 0 ≤ freeDiff_sym k := sq_nonneg _

private lemma freeDiff_sym_zero : freeDiff_sym (0 : ZMod l) = 0 := by
  simp [freeDiff_sym]

private lemma freeDiff_char_norm (k : ZMod l) : ‖(ZMod.stdAddChar k : ℂ)‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma freeDiff_char_conj (k : ZMod l) :
    (starRingEnd ℂ) (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [AddChar.map_neg_eq_conj]

private lemma freeDiff_sym_neg (k : ZMod l) : freeDiff_sym (-k) = freeDiff_sym k := by
  rw [freeDiff_sym, freeDiff_sym, ← freeDiff_char_conj,
    ← Complex.norm_conj (ZMod.stdAddChar k - 1), map_sub, map_one]

private lemma freeDiff_sym_add (k : ZMod l) :
    (freeDiff_sym k : ℂ) = 2 - ZMod.stdAddChar k - ZMod.stdAddChar (-k) := by
  have h1 : (ZMod.stdAddChar k : ℂ) * ZMod.stdAddChar (-k) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [freeDiff_sym]
  push_cast
  rw [← Complex.mul_conj', map_sub, map_one, freeDiff_char_conj]
  linear_combination h1

private lemma freeDiff_sym_sin (k : ZMod l) :
    freeDiff_sym k = 4 * Real.sin (Real.pi * k.val / l) ^ 2 := by
  have h : (ZMod.stdAddChar k : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * k.val / l : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have harg : 2 * Real.pi * k.val / l / 2 = Real.pi * k.val / l := by ring
  rw [freeDiff_sym, h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
  ring

private lemma freeDiff_grid (k : Site l) :
    gridSymbol k = (l : ℝ) ^ 2 * (freeDiff_sym k.1 + freeDiff_sym k.2) := by
  rw [freeDiff_sym_sin, freeDiff_sym_sin, gridSymbol]
  ring

private lemma freeDiff_sym_ge (k : ZMod l) :
    16 * (k.valMinAbs.natAbs : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 * freeDiff_sym k := by
  have h := (gridSymbol_bounds (N := l) (k, 0)).1
  have e : freqSq (N := l) (k, 0) = (k.valMinAbs.natAbs : ℝ) ^ 2 := by
    simp [freqSq, ZMod.valMinAbs_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [e, freeDiff_grid, freeDiff_sym_zero, add_zero] at h
  exact h

/-! ### Periodic distances -/

private lemma freeDiff_cyc (a b : ZMod l) : cyclicDist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, show b - a = -(a - b) by ring, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private lemma freeDiff_dist (x y : Site l) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  rw [torusDist, freeDiff_cyc, freeDiff_cyc]

private lemma freeDiff_abs_add (n : ZMod l) (k : ℤ) :
    (n + (k : ZMod l)).valMinAbs.natAbs ≤ n.valMinAbs.natAbs + k.natAbs := by
  have h1 := ZMod.natAbs_min_of_le_div_two l _ k (ZMod.coe_valMinAbs (k : ZMod l))
    (ZMod.natAbs_valMinAbs_le _)
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (add_le_add le_rfl h1))

private lemma freeDiff_sym_one : (l : ℝ) ^ 2 * freeDiff_sym (1 : ZMod l) ≤ 40 := by
  have h := (gridSymbol_bounds (N := l) (1, 0)).2
  have h1 : (1 : ZMod l).valMinAbs.natAbs ≤ 1 := by
    simpa using freeDiff_abs_add (0 : ZMod l) 1
  have e : freqSq (N := l) (1, 0) = ((1 : ZMod l).valMinAbs.natAbs : ℝ) ^ 2 := by
    simp [freqSq, ZMod.valMinAbs_zero, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [e, freeDiff_grid, freeDiff_sym_zero, add_zero] at h
  have h2 : ((1 : ZMod l).valMinAbs.natAbs : ℝ) ^ 2 ≤ 1 :=
    pow_le_one₀ (Nat.cast_nonneg _) (by exact_mod_cast h1)
  have h3 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ 4 * Real.pi ^ 2 * ((1 : ZMod l).valMinAbs.natAbs : ℝ) ^ 2 := h
    _ ≤ 4 * Real.pi ^ 2 * 1 := by gcongr
    _ ≤ 40 := by linarith

/-! ### The sum of `e^{−s|e_k(1) − 1|²}` over the frequencies -/

private lemma freeDiff_tail {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∑ n ∈ Finset.range K, r ^ 2 / (r ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * r := by
  have key : ∑ n ∈ Finset.range K, r ^ 2 / (r ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      2 * r - 2 * r ^ 2 / (r + K) := by
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
      refine le_of_eq ?_
      field_simp
      ring
    | succ K ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_left ih _).trans ?_
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      push_cast
      have h1 : r ^ 2 / (r ^ 2 + ((K : ℝ) + 1) ^ 2) ≤
          2 * r ^ 2 / (r + K) - 2 * r ^ 2 / (r + (K + 1)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (r + K) * (r + (K + 1)) ≤ 2 * (r ^ 2 + ((K : ℝ) + 1) ^ 2) := by
          nlinarith [sq_nonneg (r - (K + 1))]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
        nlinarith
      linarith
  exact key.trans (sub_le_self _ (by positivity))

private lemma freeDiff_heat {s : ℝ} (hs : 0 < s) :
    ∑ k : ZMod l, (if k = 0 then 0 else Real.exp (-(s * freeDiff_sym k))) ≤
      l / Real.sqrt s := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = l / (4 * Real.sqrt s) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ^ 2 = (l : ℝ) ^ 2 / (16 * s) := by
    rw [hr, div_pow, mul_pow, Real.sq_sqrt hs.le]
    norm_num
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ n, F n =
      if n = 0 ∨ n = l then 0 else r ^ 2 / (r ^ 2 + (n : ℝ) ^ 2) := ⟨_, fun _ => rfl⟩
  have hF0 : ∀ n, 0 ≤ F n := fun n => by
    rw [hF]
    split_ifs
    exacts [le_rfl, by positivity]
  have h1 : ∀ k : ZMod l, (if k = 0 then 0 else Real.exp (-(s * freeDiff_sym k))) ≤
      F k.val + F (l - k.val) := by
    intro k
    split_ifs with hk
    · exact add_nonneg (hF0 _) (hF0 _)
    have hv : k.val ≠ 0 := fun h => hk ((ZMod.val_eq_zero k).1 h)
    have hlt := ZMod.val_lt k
    have e : Real.exp (-(s * freeDiff_sym k)) ≤
        r ^ 2 / (r ^ 2 + (k.valMinAbs.natAbs : ℝ) ^ 2) := by
      have h16 := freeDiff_sym_ge k
      set d : ℝ := (k.valMinAbs.natAbs : ℝ)
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 16 * s * d ^ 2 / (l : ℝ) ^ 2 := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := by rw [hy]; positivity
      have hys : y ≤ s * freeDiff_sym k := by
        rw [hy, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h16 hs.le]
      have e1 : r ^ 2 / (r ^ 2 + d ^ 2) = (1 + y)⁻¹ := by
        rw [hr2, hy]
        field_simp
      rw [e1]
      refine (Real.exp_le_exp.2 (neg_le_neg hys)).trans ?_
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp y])
    rw [hF, hF, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hd := ZMod.valMinAbs_natAbs_eq_min k
    rcases min_choice k.val (l - k.val) with h | h <;> rw [h] at hd <;> rw [hd] at e
    · exact e.trans (le_add_of_nonneg_right (by positivity))
    · exact e.trans (le_add_of_nonneg_left (by positivity))
  have h2 : ∀ G : ℕ → ℝ, ∑ a : ZMod l, G a.val = ∑ n ∈ Finset.range l, G n := by
    intro G
    refine Finset.sum_nbij (fun a : ZMod l => a.val) (fun a _ => Finset.mem_range.2 (ZMod.val_lt a))
      (fun a _ b _ hab => ZMod.val_injective l hab) (fun n hn => ?_) fun _ _ => rfl
    exact ⟨(n : ZMod l), Finset.mem_coe.2 (Finset.mem_univ _),
      ZMod.val_cast_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hn))⟩
  have h3 : ∑ n ∈ Finset.range l, F (n + 1) ≤ 2 * r := by
    refine (Finset.sum_le_sum fun n _ => ?_).trans (freeDiff_tail hr0 l)
    by_cases h : n + 1 = 0 ∨ n + 1 = l
    · rw [hF, ite_eq_left h]
      positivity
    · rw [hF, ite_eq_right h]
  have h4 : ∑ n ∈ Finset.range l, F n = ∑ n ∈ Finset.range l, F (n + 1) := by
    have e1 := Finset.sum_range_succ F l
    have e2 := Finset.sum_range_succ' F l
    have a : F 0 = 0 := by rw [hF, ite_eq_left (Or.inl rfl)]
    have b : F l = 0 := by rw [hF, ite_eq_left (Or.inr rfl)]
    linarith
  have h5 : ∑ n ∈ Finset.range l, F (l - n) = ∑ n ∈ Finset.range l, F (n + 1) := by
    rw [← Finset.sum_range_reflect (fun n => F (n + 1)) l]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := Finset.mem_range.1 hn
    rw [show l - 1 - n + 1 = l - n by omega]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [h2 (fun n => F n + F (l - n)), Finset.sum_add_distrib, h4, h5]
  have e : (l : ℝ) / Real.sqrt s = 4 * r := by
    rw [hr]
    field_simp
  linarith

private lemma freeDiff_sum_le {s : ℝ} (hs : 0 < s) :
    ∑ k : ZMod l, Real.exp (-(s * freeDiff_sym k)) ≤ 1 + l / Real.sqrt s := by
  have e : ∀ k : ZMod l, Real.exp (-(s * freeDiff_sym k)) = (if k = 0 then 1 else 0) +
      (if k = 0 then 0 else Real.exp (-(s * freeDiff_sym k))) := by
    intro k
    split_ifs with h
    · rw [h, freeDiff_sym_zero, mul_zero, neg_zero, Real.exp_zero, add_zero]
    · rw [zero_add]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (0 : ZMod l), ite_eq_left (Finset.mem_univ _)]
  exact add_le_add le_rfl (freeDiff_heat hs)

private lemma freeDiff_sum_card {s : ℝ} (hs : 0 ≤ s) :
    ∑ k : ZMod l, Real.exp (-(s * freeDiff_sym k)) ≤ l := by
  have h : ∀ k : ZMod l, Real.exp (-(s * freeDiff_sym k)) ≤ 1 := fun k =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs (freeDiff_sym_nonneg k)))
  exact (Finset.sum_le_sum fun k _ => h k).trans_eq (by simp)

/-! ### Second differences in the frequency -/

private lemma freeDiff_taylor (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| ∧ |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h1 : (1 : ℝ) ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have h2 := Real.add_one_le_exp x
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 ⊢
    have h3 : Real.exp x - 1 ≤ x * Real.exp x := by
      have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
      linarith
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      exact h3
    · rw [abs_of_nonneg (by linarith)]
      have h5 : x * (Real.exp x - 1) ≤ x * (x * Real.exp x) := mul_le_mul_of_nonneg_left h3 hx
      nlinarith
  · have h3 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx.le
    rw [abs_of_neg hx] at h1 ⊢
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      refine le_trans ?_ (le_mul_of_one_le_right (by linarith) h1)
      linarith
    · rw [abs_of_nonneg (by linarith)]
      refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg x) h1)
      rcases le_total (-1) x with h | h
      · exact (le_abs_self _).trans
          (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h, by linarith⟩))
      · nlinarith

/-- The exponentials `e^{−a}`, `e^{−b}` for `|a|, |b| ≤ σ² + 2σX` and `|a + b| ≤ 2σ²`, before
(22.4) [eq:G30]. -/
private lemma freeDiff_exps {a b σ X y E P D : ℝ} (hσ40 : σ ^ 2 ≤ 40)
    (hX2 : X ^ 2 = y) (haA : |a| ≤ σ ^ 2 + 2 * σ * X)
    (hbA : |b| ≤ σ ^ 2 + 2 * σ * X) (hab : |a + b| ≤ 2 * σ ^ 2) (hE : E = Real.exp 200)
    (hP : P = Real.exp (y / 4)) (hD : D = Real.exp (-a) + Real.exp (-b) - 2) :
    |Real.exp (-a) - 1| ≤ (σ ^ 2 + 2 * σ * X) * (E * P) ∧
      |Real.exp (-b) - 1| ≤ (σ ^ 2 + 2 * σ * X) * (E * P) ∧
      |D| ≤ 2 * σ ^ 2 * ((80 + 8 * y) * (E * P) + 1) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = σ ^ 2 + 2 * σ * X := ⟨_, rfl⟩
  rw [← hA] at haA hbA ⊢
  have hA0 : 0 ≤ A := (abs_nonneg a).trans haA
  have hEP0 : 0 ≤ E * P := by rw [hE, hP]; positivity
  have heA : Real.exp A ≤ E * P := by
    rw [hE, hP, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hA, ← hX2]
    nlinarith [sq_nonneg (2 * σ - X / 2)]
  have htay : ∀ c : ℝ, |c| ≤ A → |Real.exp (-c) - 1| ≤ A * (E * P) ∧
      |Real.exp (-c) - 1 + c| ≤ A ^ 2 * (E * P) := by
    intro c hc
    have h := freeDiff_taylor (-c)
    rw [abs_neg, neg_sq, sub_neg_eq_add] at h
    have hec : Real.exp |c| ≤ E * P := (Real.exp_le_exp.2 hc).trans heA
    refine ⟨h.1.trans (mul_le_mul hc hec (Real.exp_pos _).le hA0), h.2.trans ?_⟩
    have h2 : c ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg c) hc 2
    exact mul_le_mul h2 hec (Real.exp_pos _).le (sq_nonneg A)
  refine ⟨(htay a haA).1, (htay b hbA).1, ?_⟩
  have hD1 : |D| ≤ 2 * A ^ 2 * (E * P) + 2 * σ ^ 2 := by
    have e : D = (Real.exp (-a) - 1 + a) + (Real.exp (-b) - 1 + b) - (a + b) := by
      rw [hD]
      ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (htay a haA).2 (htay b hbA).2)) hab).trans_eq ?_)
    ring
  have hA2 : A ^ 2 ≤ σ ^ 2 * (80 + 8 * y) := by
    have e : A ^ 2 = σ ^ 2 * (σ + 2 * X) ^ 2 := by
      rw [hA]
      ring
    rw [e, ← hX2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (σ - 2 * X)]
  have h1 := mul_le_mul_of_nonneg_right hA2 hEP0
  refine hD1.trans ?_
  linear_combination 2 * h1

private lemma freeDiff_poly {X y P : ℝ} (hX2 : X ^ 2 = y)
    (hP : P = Real.exp (y / 4)) :
    (80 + 8 * y) * P ≤ 112 * P ^ 2 ∧ X * ((80 + 8 * y) * P) ≤ 344 * P ^ 2 ∧ X ≤ P ^ 2 := by
  have hy0 : 0 ≤ y := hX2 ▸ sq_nonneg X
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_exp (by linarith)
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hP2 : 1 + y / 4 + (y / 4) ^ 2 / 2 ≤ P :=
    hP ▸ Real.quadratic_le_exp_of_nonneg (by linarith)
  have hXy : X ≤ (1 + y) / 2 := by
    rw [← hX2]
    nlinarith [sq_nonneg (X - 1)]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 80 + 8 * y ≤ 112 * P := by nlinarith [sq_nonneg (y / 4)]
    have h2 := mul_le_mul_of_nonneg_right h1 hP0
    linear_combination h2
  · have h1 : X * (80 + 8 * y) ≤ (1 + y) / 2 * (80 + 8 * y) :=
      mul_le_mul_of_nonneg_right hXy (by linarith)
    have h2 : X * (80 + 8 * y) ≤ 344 * P := by nlinarith [sq_nonneg y]
    have h3 := mul_le_mul_of_nonneg_right h2 hP0
    linear_combination h3
  · have h1 : Real.exp (y / 2) = P ^ 2 := by
      rw [hP, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h2 := Real.add_one_le_exp (y / 2)
    linarith

/-- The size of the second difference of `(w − 1)e^{−t|w − 1|²}` after the exponentials are
bounded, before (22.4) [eq:G30]. -/
private lemma freeDiff_vec {lam τ t σ X y E P D : ℝ} (ht : 0 ≤ t) (hτ0 : 0 ≤ τ)
    (hlam0 : 0 ≤ lam) (hσ : σ = Real.sqrt (t * τ)) (hX : X = Real.sqrt (t * lam))
    (hy : y = t * lam) (hE : E = Real.exp 200) (hP : P = Real.exp (y / 4)) (hσ40 : σ ^ 2 ≤ 40)
    (hD2 : |D| ≤ 2 * σ ^ 2 * ((80 + 8 * y) * (E * P) + 1)) :
    Real.sqrt lam * |D| + τ + Real.sqrt τ * ((σ ^ 2 + 2 * σ * X) * (E * P)) +
        Real.sqrt τ * ((σ ^ 2 + 2 * σ * X) * (E * P)) ≤
      710 * E * τ * (1 + Real.sqrt t) * P ^ 2 := by
  have hσ0 : 0 ≤ σ := hσ ▸ Real.sqrt_nonneg _
  have hX0 : 0 ≤ X := hX ▸ Real.sqrt_nonneg _
  have hX2 : X ^ 2 = y := by rw [hX, hy, Real.sq_sqrt (mul_nonneg ht hlam0)]
  have hσ2 : σ ^ 2 = t * τ := by rw [hσ, Real.sq_sqrt (mul_nonneg ht hτ0)]
  have hσ7 : σ ≤ 7 := by nlinarith
  have hy0 : 0 ≤ y := hX2 ▸ sq_nonneg X
  have hE1 : 1 ≤ E := hE ▸ Real.one_le_exp (by norm_num)
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_exp (by linarith)
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hP2 : 1 + y / 4 + (y / 4) ^ 2 / 2 ≤ P :=
    hP ▸ Real.quadratic_le_exp_of_nonneg (by linarith)
  obtain ⟨-, hXQ, hXP2⟩ := freeDiff_poly hX2 hP
  have hEP : 1 ≤ E * P ^ 2 := one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ hP1)
  have hsqrt : Real.sqrt lam * σ ^ 2 = τ * Real.sqrt t * X := by
    rw [hσ2, hX, Real.sqrt_mul ht]
    linear_combination (-(τ * Real.sqrt lam)) * Real.mul_self_sqrt ht
  have hsqrt' : Real.sqrt τ * σ = Real.sqrt t * τ := by
    rw [hσ, Real.sqrt_mul ht]
    linear_combination (Real.sqrt t) * Real.mul_self_sqrt hτ0
  have h1 : Real.sqrt lam * |D| ≤ 690 * E * Real.sqrt t * τ * P ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hD2 (Real.sqrt_nonneg _)).trans ?_
    have e1 : Real.sqrt lam * (2 * σ ^ 2 * ((80 + 8 * y) * (E * P) + 1)) =
        2 * τ * Real.sqrt t * (E * (X * ((80 + 8 * y) * P)) + X) := by
      linear_combination (2 * ((80 + 8 * y) * (E * P) + 1)) * hsqrt
    have h2 : E * (X * ((80 + 8 * y) * P)) + X ≤ 345 * (E * P ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_left hXQ hE0
      have h4 : P ^ 2 ≤ E * P ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hE1
      linarith
    rw [e1]
    have h5 : 0 ≤ 2 * τ * Real.sqrt t := by positivity
    refine (mul_le_mul_of_nonneg_left h2 h5).trans_eq ?_
    ring
  have h2 : Real.sqrt τ * ((σ ^ 2 + 2 * σ * X) * (E * P)) ≤ 9 * E * Real.sqrt t * τ * P ^ 2 := by
    have e1 : Real.sqrt τ * ((σ ^ 2 + 2 * σ * X) * (E * P)) =
        Real.sqrt t * τ * (σ + 2 * X) * (E * P) := by
      linear_combination ((σ + 2 * X) * (E * P)) * hsqrt'
    have h3 : σ + 2 * X ≤ 9 * P := by
      have h4 : X ≤ 1 + y / 4 := by
        rw [← hX2]
        nlinarith only [sq_nonneg (X / 2 - 1)]
      have h5 : 0 ≤ (y / 4) ^ 2 := sq_nonneg _
      linarith only [h4, h5, hP2, hσ7, hy0]
    rw [e1]
    have h5 : 0 ≤ Real.sqrt t * τ := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h5)
      (mul_nonneg hE0 hP0)).trans_eq ?_
    ring
  have h3 : τ ≤ τ * (E * P ^ 2) := le_mul_of_one_le_right hτ0 hEP
  have h5 : 0 ≤ E * τ * Real.sqrt t * P ^ 2 := by positivity
  have h6 : 0 ≤ E * τ * P ^ 2 := by positivity
  linarith only [h1, h2, h3, h5, h6]

/-- Second differences of `w ↦ e^{−t|w − 1|²}` and of `w ↦ (w − 1)e^{−t|w − 1|²}` along a rotation
`ω` of the unit circle with `t|ω − 1|² ≤ 40`, before (22.4) [eq:G30]. -/
private lemma freeDiff_second {z ω : ℂ} (hz : ‖z‖ = 1) (hω : ‖ω‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hT : t * ‖ω - 1‖ ^ 2 ≤ 40) {μ : ℂ → ℝ}
    (hμ : ∀ w, μ w = Real.exp (-(t * ‖w - 1‖ ^ 2))) :
    ‖(μ (z * ω) : ℂ) + μ (z * (starRingEnd ℂ) ω) - 2 * μ z‖ ≤
        226 * Real.exp 200 * (t * ‖ω - 1‖ ^ 2) * Real.exp (-(t / 2 * ‖z - 1‖ ^ 2)) ∧
      ‖(z * ω - 1) * μ (z * ω) + (z * (starRingEnd ℂ) ω - 1) * μ (z * (starRingEnd ℂ) ω) -
          2 * ((z - 1) * μ z)‖ ≤
        710 * Real.exp 200 * ‖ω - 1‖ ^ 2 * (1 + Real.sqrt t) *
          Real.exp (-(t / 2 * ‖z - 1‖ ^ 2)) := by
  have hn : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun w hw => by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    linear_combination -h
  have hs : ∀ w : ℂ, ‖w‖ = 1 → ‖w - 1‖ ^ 2 = 2 - 2 * w.re := fun w hw => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    linear_combination hn w hw
  have hzw : ‖z * ω‖ = 1 := by rw [norm_mul, hz, hω, mul_one]
  have hzw' : ‖z * (starRingEnd ℂ) ω‖ = 1 := by rw [norm_mul, Complex.norm_conj, hz, hω, mul_one]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ‖z - 1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ‖ω - 1‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = t * (‖z * ω - 1‖ ^ 2 - lam) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = t * (‖z * (starRingEnd ℂ) ω - 1‖ ^ 2 - lam) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := hlam ▸ sq_nonneg _
  have hτ0 : 0 ≤ τ := hτ ▸ sq_nonneg _
  have hlam1 : lam = 2 - 2 * z.re := hlam.trans (hs z hz)
  have hτ1 : τ = 2 - 2 * ω.re := hτ.trans (hs ω hω)
  have ha1 : a = t * (z.re * τ + 2 * z.im * ω.im) := by
    rw [ha, hs _ hzw, hlam1, hτ1, Complex.mul_re]
    ring
  have hb1 : b = t * (z.re * τ - 2 * z.im * ω.im) := by
    rw [hb, hs _ hzw', hlam1, hτ1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hzim : |z.im| ≤ Real.sqrt lam := by
    refine Real.abs_le_sqrt ?_
    have h1 := hn z hz
    nlinarith [sq_nonneg (z.re - 1)]
  have hωim : |ω.im| ≤ Real.sqrt τ := by
    refine Real.abs_le_sqrt ?_
    have h1 := hn ω hω
    nlinarith [sq_nonneg (ω.re - 1)]
  have hzre : |z.re| ≤ 1 := hz ▸ Complex.abs_re_le_norm z
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt (t * τ) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.sqrt (t * lam) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = t * lam := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ Real.sqrt_nonneg _
  have hX0 : 0 ≤ X := hX ▸ Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := hy ▸ mul_nonneg ht hlam0
  have hσ2 : σ ^ 2 = t * τ := by rw [hσ, Real.sq_sqrt (mul_nonneg ht hτ0)]
  have hX2 : X ^ 2 = y := by rw [hX, hy, Real.sq_sqrt (mul_nonneg ht hlam0)]
  have hσ40 : σ ^ 2 ≤ 40 := by rw [hσ2, hτ]; exact hT
  have hσ7 : σ ≤ 7 := by nlinarith
  have hXσ : X * σ = t * (Real.sqrt lam * Real.sqrt τ) := by
    rw [hX, hσ, Real.sqrt_mul ht, Real.sqrt_mul ht]
    linear_combination (Real.sqrt lam * Real.sqrt τ) * Real.mul_self_sqrt ht
  have hprod : t * (|z.im| * |ω.im|) ≤ X * σ := by
    rw [hXσ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hzim hωim (abs_nonneg _) (Real.sqrt_nonneg _)) ht
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = σ ^ 2 + 2 * σ * X := ⟨_, rfl⟩
  have habs : ∀ s : ℝ, |s| = 1 → |t * (z.re * τ + s * (2 * z.im * ω.im))| ≤ A := by
    intro s hs1
    have h1 : |z.re * τ + s * (2 * z.im * ω.im)| ≤ τ + 2 * (|z.im| * |ω.im|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · rw [abs_mul, abs_of_nonneg hτ0]
        exact mul_le_of_le_one_left hτ0 hzre
      · rw [abs_mul, hs1, one_mul, abs_mul, abs_mul, abs_two, mul_assoc]
    rw [abs_mul, abs_of_nonneg ht, hA, hσ2]
    refine (mul_le_mul_of_nonneg_left h1 ht).trans ?_
    linarith
  have haA : |a| ≤ A := by
    have h := habs 1 abs_one
    rwa [one_mul, ← ha1] at h
  have hbA : |b| ≤ A := by
    have h := habs (-1) (by rw [abs_neg, abs_one])
    rwa [neg_one_mul, ← sub_eq_add_neg, ← hb1] at h
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 200 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp (y / 4) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ Real.one_le_exp (by norm_num)
  have hP1 : 1 ≤ P := hP ▸ Real.one_le_exp (by linarith)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.exp (-a) + Real.exp (-b) - 2 := ⟨_, rfl⟩
  have hab : |a + b| ≤ 2 * σ ^ 2 := by
    have e2 : a + b = 2 * σ ^ 2 * z.re := by
      rw [ha1, hb1, hσ2]
      ring
    rw [e2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)]
    exact mul_le_of_le_one_right (by positivity) hzre
  obtain ⟨hga, hgb, hD2⟩ := freeDiff_exps (a := a) (b := b) (D := D) hσ40 hX2
    (hA ▸ haA) (hA ▸ hbA) hab hE hP hD
  rw [← hA] at hga hgb
  obtain ⟨hPP, hXQ, hXP2⟩ := freeDiff_poly hX2 hP
  have hEP : 1 ≤ E * P ^ 2 := one_le_mul_of_one_le_of_one_le hE1 (one_le_pow₀ hP1)
  have hexp : Real.exp (-y) * P ^ 2 = Real.exp (-(t / 2 * ‖z - 1‖ ^ 2)) := by
    rw [hP, ← Real.exp_natCast_mul, ← Real.exp_add, ← hlam, hy]
    congr 1
    push_cast
    ring
  have hμz : μ z = Real.exp (-y) := by rw [hμ, ← hlam, hy]
  have hμa : μ (z * ω) = Real.exp (-y) * Real.exp (-a) := by
    rw [hμ, ← Real.exp_add, hy, ha]
    congr 1
    ring
  have hμb : μ (z * (starRingEnd ℂ) ω) = Real.exp (-y) * Real.exp (-b) := by
    rw [hμ, ← Real.exp_add, hy, hb]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · have e : (μ (z * ω) : ℂ) + μ (z * (starRingEnd ℂ) ω) - 2 * μ z =
        ((Real.exp (-y) * D : ℝ) : ℂ) := by
      rw [hμz, hμa, hμb, hD]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← hexp,
      ← hτ, ← hE, ← hσ2]
    have h1 : |D| ≤ 226 * E * σ ^ 2 * P ^ 2 := by
      refine hD2.trans ?_
      have h2 : (80 + 8 * y) * (E * P) ≤ 112 * (E * P ^ 2) := by
        have := mul_le_mul_of_nonneg_left hPP (zero_le_one.trans hE1)
        linear_combination this
      have := mul_le_mul_of_nonneg_left (add_le_add h2 hEP)
        (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)
      linear_combination this
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
    ring
  · have e : (z * ω - 1) * μ (z * ω) +
          (z * (starRingEnd ℂ) ω - 1) * μ (z * (starRingEnd ℂ) ω) - 2 * ((z - 1) * μ z) =
        (Real.exp (-y) : ℂ) * ((z - 1) * (D : ℂ) + z * (ω + (starRingEnd ℂ) ω - 2) +
          z * (ω - 1) * ((Real.exp (-a) - 1 : ℝ) : ℂ) +
          z * ((starRingEnd ℂ) ω - 1) * ((Real.exp (-b) - 1 : ℝ) : ℂ)) := by
      rw [hμz, hμa, hμb, hD]
      push_cast
      ring
    have hω2 : ω + (starRingEnd ℂ) ω - 2 = ((-τ : ℝ) : ℂ) := by
      rw [Complex.add_conj, hτ1]
      push_cast
      ring
    have nz : ‖z - 1‖ = Real.sqrt lam := by rw [hlam, Real.sqrt_sq (norm_nonneg _)]
    have nω : ‖ω - 1‖ = Real.sqrt τ := by rw [hτ, Real.sqrt_sq (norm_nonneg _)]
    have nω' : ‖(starRingEnd ℂ) ω - 1‖ = Real.sqrt τ := by
      rw [← nω, ← Complex.norm_conj (ω - 1), map_sub, map_one]
    have hin : ‖(z - 1) * (D : ℂ) + z * (ω + (starRingEnd ℂ) ω - 2) +
          z * (ω - 1) * ((Real.exp (-a) - 1 : ℝ) : ℂ) +
          z * ((starRingEnd ℂ) ω - 1) * ((Real.exp (-b) - 1 : ℝ) : ℂ)‖ ≤
        Real.sqrt lam * |D| + τ + Real.sqrt τ * (A * (E * P)) + Real.sqrt τ * (A * (E * P)) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [norm_mul, nz, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, hz, one_mul, hω2, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hτ0]
      · rw [norm_mul, norm_mul, hz, one_mul, nω, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hga (Real.sqrt_nonneg _)
      · rw [norm_mul, norm_mul, hz, one_mul, nω', Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hgb (Real.sqrt_nonneg _)
    have hfin := freeDiff_vec (D := D) ht hτ0 hlam0 hσ hX hy hE hP hσ40 hD2
    rw [← hA] at hfin
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← hexp, ← hτ,
      ← hE]
    refine (mul_le_mul_of_nonneg_left (hin.trans hfin) (Real.exp_pos _).le).trans_eq ?_
    ring

/-! ### The kernel of `e^{−t(4 − A)}` in one coordinate -/

/-- The one-coordinate kernel `l^{−1} ∑_k e^{−t|e_k(1) − 1|²} e_k(n)`, before (22.4) [eq:G30]. -/
def freeDiff_q (t : ℝ) (n : ZMod l) : ℂ :=
  (l : ℂ)⁻¹ * ∑ k : ZMod l, (Real.exp (-(t * freeDiff_sym k)) : ℂ) * ZMod.stdAddChar (k * n)

private lemma freeDiff_q_continuous (n : ZMod l) : Continuous fun t => freeDiff_q t n := by
  unfold freeDiff_q
  fun_prop

private lemma freeDiff_sum_norm (m : ZMod l → ℂ) (n : ZMod l) :
    ‖(l : ℂ)⁻¹ * ∑ k, m k * ZMod.stdAddChar (k * n)‖ ≤ (l : ℝ)⁻¹ * ∑ k, ‖m k‖ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  exact Finset.sum_congr rfl fun k _ => by rw [norm_mul, freeDiff_char_norm, mul_one]

private lemma freeDiff_q_le (t : ℝ) (n : ZMod l) :
    ‖freeDiff_q t n‖ ≤ (l : ℝ)⁻¹ * ∑ k : ZMod l, Real.exp (-(t * freeDiff_sym k)) := by
  refine (freeDiff_sum_norm _ _).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma freeDiff_q_one {t : ℝ} (ht : 0 ≤ t) (n : ZMod l) : ‖freeDiff_q t n‖ ≤ 1 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  refine (freeDiff_q_le t n).trans ?_
  rw [inv_mul_le_iff₀ hl, mul_one]
  exact freeDiff_sum_card ht

private lemma freeDiff_q_small {t : ℝ} (ht : 0 < t) (htl : t ≤ (l : ℝ) ^ 2) (n : ZMod l) :
    ‖freeDiff_q t n‖ ≤ 2 / Real.sqrt t := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hql : Real.sqrt t ≤ l := Real.sqrt_le_iff.2 ⟨hl.le, htl⟩
  refine (freeDiff_q_le t n).trans ?_
  refine (mul_le_mul_of_nonneg_left (freeDiff_sum_le ht) (inv_nonneg.2 hl.le)).trans ?_
  have h1 : (l : ℝ)⁻¹ ≤ (Real.sqrt t)⁻¹ := inv_anti₀ hq hql
  have e : (l : ℝ)⁻¹ * (1 + l / Real.sqrt t) = (l : ℝ)⁻¹ + (Real.sqrt t)⁻¹ := by
    field_simp
  rw [e, div_eq_mul_inv]
  linarith

private lemma freeDiff_q_large {t : ℝ} (ht : 0 < t) (htl : (l : ℝ) ^ 2 ≤ t) (n : ZMod l) :
    ‖freeDiff_q t n‖ ≤ 2 / l := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hql : (l : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le htl
  refine (freeDiff_q_le t n).trans ?_
  refine (mul_le_mul_of_nonneg_left (freeDiff_sum_le ht) (inv_nonneg.2 hl.le)).trans ?_
  have h1 : (Real.sqrt t)⁻¹ ≤ (l : ℝ)⁻¹ := inv_anti₀ hl hql
  have e : (l : ℝ)⁻¹ * (1 + l / Real.sqrt t) = (l : ℝ)⁻¹ + (Real.sqrt t)⁻¹ := by
    field_simp
  rw [e, div_eq_mul_inv]
  linarith

private lemma freeDiff_q_step (t : ℝ) (n : ZMod l) :
    freeDiff_q t (n + 1) - freeDiff_q t n = (l : ℂ)⁻¹ * ∑ k : ZMod l,
      ((ZMod.stdAddChar k - 1) * (Real.exp (-(t * freeDiff_sym k)) : ℂ)) *
        ZMod.stdAddChar (k * n) := by
  unfold freeDiff_q
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_add, mul_one, AddChar.map_add_eq_mul]
  ring

private lemma freeDiff_dq_two {t : ℝ} (ht : 0 ≤ t) (n : ZMod l) :
    ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  linarith [freeDiff_q_one ht (n + 1), freeDiff_q_one ht n]

private lemma freeDiff_dq_le {t : ℝ} (ht : 0 < t) (n : ZMod l) :
    ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤ 2 / t := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have key : ∀ k : ZMod l,
      ‖(ZMod.stdAddChar k - 1) * (Real.exp (-(t * freeDiff_sym k)) : ℂ)‖ ≤
        (if k = 0 then 0 else Real.exp (-(t / 2 * freeDiff_sym k))) / Real.sqrt t := by
    intro k
    split_ifs with hk
    · rw [hk, AddChar.map_zero_eq_one, sub_self, zero_mul, norm_zero, zero_div]
    have hsym : ‖(ZMod.stdAddChar k : ℂ) - 1‖ = Real.sqrt (freeDiff_sym k) := by
      rw [freeDiff_sym, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_mul, hsym, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      le_div_iff₀ hq]
    set v := Real.sqrt (t * freeDiff_sym k) with hv
    have hv2 : v ^ 2 = t * freeDiff_sym k :=
      Real.sq_sqrt (mul_nonneg ht.le (freeDiff_sym_nonneg k))
    have h1 : v ≤ Real.exp (v ^ 2 / 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [sq_nonneg (v - 1)]
    have e1 : Real.sqrt (freeDiff_sym k) * Real.exp (-(t * freeDiff_sym k)) * Real.sqrt t =
        v * Real.exp (-v ^ 2) := by
      rw [hv2, hv, Real.sqrt_mul ht.le]
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, hv2]
    congr 1
    ring
  rw [freeDiff_q_step]
  refine (freeDiff_sum_norm _ _).trans ?_
  have h2 : ∑ k : ZMod l, ‖(ZMod.stdAddChar k - 1) * (Real.exp (-(t * freeDiff_sym k)) : ℂ)‖ ≤
      (l / Real.sqrt (t / 2)) / Real.sqrt t := by
    refine (Finset.sum_le_sum fun k _ => key k).trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (freeDiff_heat (by positivity)) hq.le
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hl.le)).trans ?_
  have e : (l : ℝ)⁻¹ * (l / Real.sqrt (t / 2) / Real.sqrt t) = Real.sqrt 2 / t := by
    rw [Real.sqrt_div ht.le]
    have h3 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have h4 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [e]
  refine div_le_div_of_nonneg_right ?_ ht.le
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- Two summations by parts in the frequency, before (22.4) [eq:G30]. -/
private lemma freeDiff_parts (m : ZMod l → ℂ) (n : ZMod l) :
    16 * (n.valMinAbs.natAbs : ℝ) ^ 2 * ‖(l : ℂ)⁻¹ * ∑ k, m k * ZMod.stdAddChar (k * n)‖ ≤
      l * ∑ k, ‖m (k + 1) + m (k - 1) - 2 * m k‖ := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  set S := ∑ k, m k * ZMod.stdAddChar (k * n) with hS
  have hshift : ∀ a : ZMod l, ∑ k, m (k + a) * ZMod.stdAddChar (k * n) =
      ZMod.stdAddChar (-(a * n)) * S := by
    intro a
    rw [hS, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun k => ?_
    simp only [Equiv.coe_addRight]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul, show -(a * n) + (k + a) * n = k * n by ring]
  have hsum : ∑ k, (m (k + 1) + m (k - 1) - 2 * m k) * ZMod.stdAddChar (k * n) =
      -((freeDiff_sym n : ℂ) * S) := by
    have h1 := hshift 1
    have h2 := hshift (-1)
    rw [one_mul] at h1
    rw [neg_one_mul, neg_neg] at h2
    simp only [← sub_eq_add_neg] at h2
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    rw [h1, h2, ← hS, freeDiff_sym_add]
    ring
  have h3 : freeDiff_sym n * ‖S‖ ≤ ∑ k, ‖m (k + 1) + m (k - 1) - 2 * m k‖ := by
    have e : freeDiff_sym n * ‖S‖ = ‖-((freeDiff_sym n : ℂ) * S)‖ := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (freeDiff_sym_nonneg n)]
    rw [e, ← hsum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [norm_mul, freeDiff_char_norm, mul_one]
  have h4 := freeDiff_sym_ge n
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  have e : (l : ℝ) ^ 2 * freeDiff_sym n * ((l : ℝ)⁻¹ * ‖S‖) = l * (freeDiff_sym n * ‖S‖) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h3 hl.le

/-- The decay in the site of the one-coordinate kernel and of its difference, for times up to
`l²`, before (22.4) [eq:G30]. -/
private lemma freeDiff_far {t : ℝ} (ht : 0 < t) (htl : t ≤ (l : ℝ) ^ 2) (n : ZMod l) :
    (n.valMinAbs.natAbs : ℝ) ^ 2 * ‖freeDiff_q t n‖ ≤ 1695 * Real.exp 200 * Real.sqrt t ∧
      (n.valMinAbs.natAbs : ℝ) ^ 2 * ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤
        7100 * Real.exp 200 := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hqq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hql : Real.sqrt t ≤ l := Real.sqrt_le_iff.2 ⟨hl.le, htl⟩
  have h1 := freeDiff_sym_one (l := l)
  have h10 := freeDiff_sym_nonneg (1 : ZMod l)
  have hT : t * freeDiff_sym (1 : ZMod l) ≤ 40 := (mul_le_mul_of_nonneg_right htl h10).trans h1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k : ZMod l, Real.exp (-(t / 2 * freeDiff_sym k)) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
  have hS1 : S ≤ l := hS ▸ freeDiff_sum_card (by positivity)
  have hS2 : Real.sqrt t * S ≤ 3 * l := by
    have h2 : S ≤ 1 + l / Real.sqrt (t / 2) := hS ▸ freeDiff_sum_le (by positivity)
    have h3 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h4 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    have e : Real.sqrt t * (1 + l / Real.sqrt (t / 2)) = Real.sqrt t + Real.sqrt 2 * l := by
      rw [Real.sqrt_div ht.le]
      field_simp
    refine (mul_le_mul_of_nonneg_left h2 hq.le).trans ?_
    rw [e]
    nlinarith
  have hsec := fun k : ZMod l => freeDiff_second (z := ZMod.stdAddChar k)
    (ω := ZMod.stdAddChar (1 : ZMod l)) (freeDiff_char_norm k) (freeDiff_char_norm 1) ht.le hT
    (μ := fun w => Real.exp (-(t * ‖w - 1‖ ^ 2))) fun _ => rfl
  have hup : ∀ k : ZMod l, (ZMod.stdAddChar (k + 1) : ℂ) =
      ZMod.stdAddChar k * ZMod.stdAddChar (1 : ZMod l) := fun k => AddChar.map_add_eq_mul _ _ _
  have hdown : ∀ k : ZMod l, (ZMod.stdAddChar (k - 1) : ℂ) =
      ZMod.stdAddChar k * (starRingEnd ℂ) (ZMod.stdAddChar (1 : ZMod l)) := fun k => by
    rw [freeDiff_char_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  have hsum : ∀ c : ℝ, ∑ k : ZMod l, c * Real.exp (-(t / 2 * ‖ZMod.stdAddChar k - 1‖ ^ 2)) =
      c * S := fun c => by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [freeDiff_sym]
  refine ⟨?_, ?_⟩
  · have hp := freeDiff_parts (fun k : ZMod l => (Real.exp (-(t * freeDiff_sym k)) : ℂ)) n
    have h2 : ∑ k : ZMod l, ‖(Real.exp (-(t * freeDiff_sym (k + 1))) : ℂ) +
        (Real.exp (-(t * freeDiff_sym (k - 1))) : ℂ) -
          2 * (Real.exp (-(t * freeDiff_sym k)) : ℂ)‖ ≤
        226 * Real.exp 200 * (t * freeDiff_sym (1 : ZMod l)) * S := by
      refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (hsum _)
      simp only [freeDiff_sym, hup, hdown]
      exact (hsec k).1
    have h3 : (l : ℝ) * (t * freeDiff_sym (1 : ZMod l) * S) ≤ 120 * Real.sqrt t := by
      have e : (l : ℝ) * (t * freeDiff_sym (1 : ZMod l) * S) =
          ((l : ℝ) ^ 2 * freeDiff_sym (1 : ZMod l)) * (Real.sqrt t * S) * Real.sqrt t / l := by
        rw [eq_div_iff hl.ne']
        linear_combination (-((l : ℝ) ^ 2 * freeDiff_sym (1 : ZMod l) * S)) * hqq
      rw [e, div_le_iff₀ hl]
      have h4 := mul_le_mul h1 hS2 (mul_nonneg hq.le hS0) (by norm_num : (0 : ℝ) ≤ 40)
      refine (mul_le_mul_of_nonneg_right h4 hq.le).trans_eq ?_
      ring
    have h5 := hp.trans (mul_le_mul_of_nonneg_left h2 hl.le)
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 226 * Real.exp 200)
    unfold freeDiff_q
    linarith
  · have hp := freeDiff_parts (fun k : ZMod l => (ZMod.stdAddChar k - 1) *
      (Real.exp (-(t * freeDiff_sym k)) : ℂ)) n
    rw [← freeDiff_q_step] at hp
    have h2 : ∑ k : ZMod l,
        ‖(ZMod.stdAddChar (k + 1) - 1) * (Real.exp (-(t * freeDiff_sym (k + 1))) : ℂ) +
          (ZMod.stdAddChar (k - 1) - 1) * (Real.exp (-(t * freeDiff_sym (k - 1))) : ℂ) -
          2 * ((ZMod.stdAddChar k - 1) * (Real.exp (-(t * freeDiff_sym k)) : ℂ))‖ ≤
        710 * Real.exp 200 * freeDiff_sym (1 : ZMod l) * (1 + Real.sqrt t) * S := by
      refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (hsum _)
      simp only [freeDiff_sym, hup, hdown]
      exact (hsec k).2
    have h3 : (l : ℝ) * (freeDiff_sym (1 : ZMod l) * (1 + Real.sqrt t) * S) ≤ 160 := by
      have e : (l : ℝ) * (freeDiff_sym (1 : ZMod l) * (1 + Real.sqrt t) * S) =
          ((l : ℝ) ^ 2 * freeDiff_sym (1 : ZMod l)) * (S + Real.sqrt t * S) / l := by
        rw [eq_div_iff hl.ne']
        ring
      rw [e, div_le_iff₀ hl]
      have h4 : S + Real.sqrt t * S ≤ 4 * l := by linarith
      refine (mul_le_mul h1 h4 (add_nonneg hS0 (mul_nonneg hq.le hS0))
        (by norm_num : (0 : ℝ) ≤ 40)).trans_eq ?_
      ring
    have h5 := hp.trans (mul_le_mul_of_nonneg_left h2 hl.le)
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 710 * Real.exp 200)
    linarith

/-! ### The integral over the times -/

private lemma freeDiff_integrable {h : ℝ} (hh : 0 < h) {F : ℝ → ℂ} (hF : Continuous F) {c : ℝ}
    (hb : ∀ t, 0 < t → ‖F t‖ ≤ c) :
    IntegrableOn (fun t => (Real.exp (-(t * h ^ 2)) : ℂ) * F t) (Set.Ioi 0) := by
  have hi : IntegrableOn (fun t => c * Real.exp (-(h ^ 2) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (by positivity)) 0).const_mul c
  have hm : Continuous fun t => (Real.exp (-(t * h ^ 2)) : ℂ) * F t := by fun_prop
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm c,
    show -(t * h ^ 2) = -(h ^ 2) * t by ring]
  exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le

/-- The integral of the difference in one coordinate times the kernel in the other is at most
`C/R`, `R` the larger distance, before (22.4) [eq:G30]. -/
private lemma freeDiff_integral : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h : ℝ), 0 < h →
    2 ≤ h * l → ∀ (n m : ZMod l) (R : ℕ), R = max n.valMinAbs.natAbs m.valMinAbs.natAbs → 1 ≤ R →
      ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t * h ^ 2)) : ℂ) *
        ((freeDiff_q t (n + 1) - freeDiff_q t n) * freeDiff_q t m)‖ ≤ C / R := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8000 * Real.exp 200 := ⟨_, rfl⟩
  have hE : 1 ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
  have hB2 : 2 ≤ B := by rw [hB]; linarith
  have hB0 : 0 ≤ B := by linarith
  refine ⟨5 * B ^ 2, by positivity, fun l _ h hh hR2 n m R hR hR1 => ?_⟩
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hRl : 2 * (R : ℝ) ≤ l := by
    have h1 := ZMod.natAbs_valMinAbs_le n
    have h2 := ZMod.natAbs_valMinAbs_le m
    have : 2 * R ≤ l := by omega
    exact_mod_cast this
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRpos : (0 : ℝ) < R := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (R : ℝ) ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hTl : T ≤ (l : ℝ) ^ 2 := by
    rw [hT]
    exact pow_le_pow_left₀ hRpos.le (by linarith) 2
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun t => (Real.exp (-(t * h ^ 2)) : ℂ) *
      ((freeDiff_q t (n + 1) - freeDiff_q t n) * freeDiff_q t m) := ⟨_, rfl⟩
  have hFn : ∀ t, ‖F t‖ = Real.exp (-(t * h ^ 2)) *
      (‖freeDiff_q t (n + 1) - freeDiff_q t n‖ * ‖freeDiff_q t m‖) := fun t => by
    rw [hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : ∀ t : ℝ, 0 < t → Real.exp (-(t * h ^ 2)) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hFi : IntegrableOn F (Set.Ioi 0) := by
    rw [hF]
    refine freeDiff_integrable hh (((freeDiff_q_continuous _).sub
      (freeDiff_q_continuous _)).mul (freeDiff_q_continuous _)) (c := 2 * 1) fun t ht => ?_
    rw [norm_mul]
    exact mul_le_mul (freeDiff_dq_two ht.le n) (freeDiff_q_one ht.le m) (norm_nonneg _)
      zero_le_two
  have hFa : IntegrableOn (fun t => ‖F t‖) (Set.Ioi 0) := Integrable.norm hFi
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), ‖F t‖ =
      (∫ t in Set.Ioc 0 T, ‖F t‖) + ∫ t in Set.Ioi T, ‖F t‖ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT0.le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hFa.mono_set Set.Ioc_subset_Ioi_self) (hFa.mono_set (Set.Ioi_subset_Ioi hT0.le))
  have hg1 : IntegrableOn (fun t : ℝ => B ^ 2 / T * t ^ (-(1 / 2) : ℝ)) (Set.Ioc 0 T) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1).const_mul _
  have hg2a : IntegrableOn (fun t : ℝ => B ^ 2 * t ^ (-(3 / 2) : ℝ)) (Set.Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hT0).const_mul _
  have hg2b : IntegrableOn (fun t : ℝ => B ^ 2 / (l : ℝ) ^ 3 * Real.exp (-(h ^ 2) * t))
      (Set.Ioi T) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (by positivity)) T).const_mul _
  have hnear : ∫ t in Set.Ioc 0 T, ‖F t‖ ≤
      ∫ t in Set.Ioc 0 T, B ^ 2 / T * t ^ (-(1 / 2) : ℝ) := by
    refine setIntegral_mono_on (hFa.mono_set Set.Ioc_subset_Ioi_self) hg1 measurableSet_Ioc
      fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have htl : t ≤ (l : ℝ) ^ 2 := ht.2.trans hTl
    have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have e : t ^ (-(1 / 2) : ℝ) = (Real.sqrt t)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
    rw [e, hFn]
    refine (mul_le_of_le_one_left (by positivity) (hexp t ht0)).trans ?_
    rcases max_choice n.valMinAbs.natAbs m.valMinAbs.natAbs with hc | hc
    · have hd : (n.valMinAbs.natAbs : ℝ) ^ 2 = T := by rw [hT, hR, hc]
      have h1 : ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤ B / T := by
        rw [le_div_iff₀ hT0, mul_comm, ← hd]
        exact (freeDiff_far ht0 htl n).2.trans (by rw [hB]; linarith)
      have h2 : ‖freeDiff_q t m‖ ≤ B / Real.sqrt t :=
        (freeDiff_q_small ht0 htl m).trans (div_le_div_of_nonneg_right hB2 hq.le)
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    · have hd : (m.valMinAbs.natAbs : ℝ) ^ 2 = T := by rw [hT, hR, hc]
      have h1 : ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤ B / t :=
        (freeDiff_dq_le ht0 n).trans (div_le_div_of_nonneg_right hB2 ht0.le)
      have h2 : ‖freeDiff_q t m‖ ≤ B * Real.sqrt t / T := by
        rw [le_div_iff₀ hT0, mul_comm, ← hd]
        exact (freeDiff_far ht0 htl m).1.trans
          (mul_le_mul_of_nonneg_right (by rw [hB]; linarith) hq.le)
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      have h3 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      field_simp
      rw [Real.sq_sqrt ht0.le]
  have hfar : ∫ t in Set.Ioi T, ‖F t‖ ≤ ∫ t in Set.Ioi T,
      (B ^ 2 * t ^ (-(3 / 2) : ℝ) + B ^ 2 / (l : ℝ) ^ 3 * Real.exp (-(h ^ 2) * t)) := by
    refine setIntegral_mono_on (hFa.mono_set (Set.Ioi_subset_Ioi hT0.le)) (hg2a.add hg2b)
      measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hT0.trans ht
    have hq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have e : t ^ (-(3 / 2) : ℝ) = (t * Real.sqrt t)⁻¹ := by
      rw [Real.rpow_neg ht0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hdq : ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤ B / t :=
      (freeDiff_dq_le ht0 n).trans (div_le_div_of_nonneg_right hB2 ht0.le)
    rw [e, hFn]
    rcases le_or_gt t ((l : ℝ) ^ 2) with htl | htl
    · have h2 : ‖freeDiff_q t m‖ ≤ B / Real.sqrt t :=
        (freeDiff_q_small ht0 htl m).trans (div_le_div_of_nonneg_right hB2 hq.le)
      refine (mul_le_of_le_one_left (by positivity) (hexp t ht0)).trans ?_
      refine (mul_le_mul hdq h2 (norm_nonneg _) (by positivity)).trans ?_
      have e2 : B / t * (B / Real.sqrt t) = B ^ 2 * (t * Real.sqrt t)⁻¹ := by
        rw [div_mul_div_comm, ← sq, div_eq_mul_inv]
      rw [e2]
      exact le_add_of_nonneg_right (by positivity)
    · have h1 : ‖freeDiff_q t (n + 1) - freeDiff_q t n‖ ≤ B / (l : ℝ) ^ 2 :=
        hdq.trans (div_le_div_of_nonneg_left hB0 (by positivity) htl.le)
      have h2 : ‖freeDiff_q t m‖ ≤ B / (l : ℝ) :=
        (freeDiff_q_large ht0 htl.le m).trans (div_le_div_of_nonneg_right hB2 hl.le)
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [show -(h ^ 2) * t = -(t * h ^ 2) by ring]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
        (Real.exp_pos _).le).trans_eq ?_
      ring
  have hI1 : ∫ t in Set.Ioc 0 T, B ^ 2 / T * t ^ (-(1 / 2) : ℝ) = 2 * B ^ 2 / R := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT0.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
      show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      ← Real.sqrt_eq_rpow, hT, Real.sqrt_sq hRpos.le]
    field_simp
    ring
  have hI2 : ∫ t in Set.Ioi T,
      (B ^ 2 * t ^ (-(3 / 2) : ℝ) + B ^ 2 / (l : ℝ) ^ 3 * Real.exp (-(h ^ 2) * t)) ≤
      3 * B ^ 2 / R := by
    rw [integral_add hg2a hg2b, integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hT0,
      integral_exp_mul_Ioi (neg_lt_zero.2 (by positivity)),
      show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hT0.le,
      ← Real.sqrt_eq_rpow, hT, Real.sqrt_sq hRpos.le]
    have h1 : -Real.exp (-h ^ 2 * (R : ℝ) ^ 2) / -h ^ 2 ≤ (h ^ 2)⁻¹ := by
      rw [neg_div_neg_eq, div_eq_mul_inv]
      refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)
      rw [neg_mul]
      exact neg_nonpos.2 (by positivity)
    have h2 : 8 * (R : ℝ) ≤ (l : ℝ) ^ 3 * h ^ 2 := by
      have h3 : (4 : ℝ) ≤ (h * l) ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 hl.le
      have e : (l : ℝ) ^ 3 * h ^ 2 = l * (h * l) ^ 2 := by ring
      rw [e]
      linarith
    have h5 : B ^ 2 / (l : ℝ) ^ 3 * (h ^ 2)⁻¹ ≤ B ^ 2 / R := by
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hRpos (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ B ^ 2 / (l : ℝ) ^ 3)
    have e : B ^ 2 * (-(R : ℝ)⁻¹ / -(1 / 2)) = 2 * B ^ 2 / R := by
      field_simp
    have e2 : 3 * B ^ 2 / (R : ℝ) = 2 * B ^ 2 / R + B ^ 2 / R := by ring
    rw [e, e2]
    exact add_le_add le_rfl (h6.trans h5)
  have hgoal : (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t * h ^ 2)) : ℂ) *
      ((freeDiff_q t (n + 1) - freeDiff_q t n) * freeDiff_q t m)) =
      ∫ t in Set.Ioi (0 : ℝ), F t := by rw [hF]
  rw [hgoal]
  refine (norm_integral_le_integral_norm F).trans ?_
  rw [hsplit]
  refine (add_le_add (hnear.trans_eq hI1) (hfar.trans hI2)).trans_eq ?_
  ring

/-! ### The kernel as a Fourier sum -/

/-- The Fourier sum of the multiplier `(h² + ω)^{−1}`, before (22.4) [eq:G30]. -/
def freeDiff_ker (h : ℝ) (w : Site l) : ℂ :=
  ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, Anderson2D.Fourier.phase l k w /
    ((h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2 : ℝ) : ℂ)

private lemma freeDiff_phase (k w : Site l) :
    Anderson2D.Fourier.phase l k w =
      ZMod.stdAddChar (k.1 * w.1) * ZMod.stdAddChar (k.2 * w.2) := by
  rw [Anderson2D.Fourier.phase]

private lemma freeDiff_phase_add (k w e : Site l) :
    Anderson2D.Fourier.phase l k (w + e) =
      Anderson2D.Fourier.phase l k w * Anderson2D.Fourier.phase l k e := by
  simp only [freeDiff_phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private lemma freeDiff_den {h : ℝ} (hh : 0 < h) (k : Site l) :
    0 < h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2 := by
  have h1 := freeDiff_sym_nonneg k.1
  have h2 := freeDiff_sym_nonneg k.2
  positivity

private lemma freeDiff_ker_neg (h : ℝ) (w : Site l) :
    freeDiff_ker h (-w) = freeDiff_ker h w := by
  unfold freeDiff_ker
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Site l)) _ _ fun k => ?_
  simp only [Equiv.neg_apply, freeDiff_phase, Prod.fst_neg, Prod.snd_neg, freeDiff_sym_neg,
    neg_mul, mul_neg]

private lemma freeDiff_ker_conj (h : ℝ) (w : Site l) :
    (starRingEnd ℂ) (freeDiff_ker h w) = freeDiff_ker h w := by
  conv_rhs => rw [← freeDiff_ker_neg]
  unfold freeDiff_ker
  simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, map_div₀, Complex.conj_ofReal,
    freeDiff_phase, freeDiff_char_conj, Prod.fst_neg, Prod.snd_neg, mul_neg]

private lemma freeDiff_repr {h : ℝ} (hh : 0 < h) (w : Site l) :
    freeDiff_ker h w = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t * h ^ 2)) : ℂ) *
      (freeDiff_q t w.1 * freeDiff_q t w.2) := by
  have e : ∀ t : ℝ, (Real.exp (-(t * h ^ 2)) : ℂ) * (freeDiff_q t w.1 * freeDiff_q t w.2) =
      ∑ k : Site l, (((l : ℂ) ^ 2)⁻¹ * Anderson2D.Fourier.phase l k w) *
        (Real.exp (-(h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2) * t) : ℂ) := by
    intro t
    unfold freeDiff_q
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e1 : Real.exp (-(h ^ 2 + freeDiff_sym a + freeDiff_sym b) * t) =
        Real.exp (-(t * h ^ 2)) * Real.exp (-(t * freeDiff_sym a)) *
          Real.exp (-(t * freeDiff_sym b)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [e1, freeDiff_phase]
    push_cast
    ring
  have hi : ∀ k : Site l, IntegrableOn (fun t : ℝ =>
      (((l : ℂ) ^ 2)⁻¹ * Anderson2D.Fourier.phase l k w) *
        (Real.exp (-(h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2) * t) : ℂ)) (Set.Ioi 0) :=
    fun k => (Integrable.ofReal
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (freeDiff_den hh k)) 0)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun k _ => hi k, freeDiff_ker, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_complex_ofReal,
    integral_exp_mul_Ioi (neg_lt_zero.2 (freeDiff_den hh k)), mul_zero, Real.exp_zero,
    neg_div_neg_eq]
  push_cast
  ring

private lemma freeDiff_hop (f : Site l → ℂ) (x : Site l) :
    (hopping l *ᵥ f) x = f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := by
  simp [hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

private lemma freeDiff_op (h : ℝ) (f : Site l → ℂ) (x : Site l) :
    ((((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ f) x =
      ((4 + h ^ 2 : ℝ) : ℂ) * f x -
        (f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1))) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    freeDiff_hop]

/-- The Fourier sum inverts `4 + h² − A`, before (22.4) [eq:G30]. -/
private lemma freeDiff_mul {h : ℝ} (hh : 0 < h) :
    (((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *
      Matrix.of (fun x y => freeDiff_ker h (x - y)) = 1 := by
  have hl : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  ext x y
  change ((((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ
    fun z => freeDiff_ker h (z - y)) x = _
  rw [freeDiff_op]
  obtain ⟨w, hw⟩ : ∃ w, w = x - y := ⟨_, rfl⟩
  have s1 : x + (1, 0) - y = w + (1, 0) := by rw [hw]; abel
  have s2 : x - (1, 0) - y = w + -(1, 0) := by rw [hw]; abel
  have s3 : x + (0, 1) - y = w + (0, 1) := by rw [hw]; abel
  have s4 : x - (0, 1) - y = w + -(0, 1) := by rw [hw]; abel
  rw [s1, s2, s3, s4, ← hw]
  have hstep : ∀ k : Site l,
      ((4 + h ^ 2 : ℝ) : ℂ) - (Anderson2D.Fourier.phase l k (1, 0) +
        Anderson2D.Fourier.phase l k (-(1, 0)) + Anderson2D.Fourier.phase l k (0, 1) +
        Anderson2D.Fourier.phase l k (-(0, 1))) =
      ((h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2 : ℝ) : ℂ) := fun k => by
    simp only [freeDiff_phase, Prod.fst_neg, Prod.snd_neg, neg_zero, mul_zero, mul_neg, mul_one,
      AddChar.map_zero_eq_one, one_mul]
    push_cast
    rw [freeDiff_sym_add, freeDiff_sym_add]
    ring
  have key : ((4 + h ^ 2 : ℝ) : ℂ) * freeDiff_ker h w -
      (freeDiff_ker h (w + (1, 0)) + freeDiff_ker h (w + -(1, 0)) +
        freeDiff_ker h (w + (0, 1)) + freeDiff_ker h (w + -(0, 1))) =
      ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l, Anderson2D.Fourier.phase l k w := by
    unfold freeDiff_ker
    simp only [freeDiff_phase_add _ w]
    rw [mul_left_comm, ← mul_add, ← mul_add, ← mul_add, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hD : ((h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (freeDiff_den hh k).ne'
    rw [eq_comm, ← sub_eq_zero]
    have h1 := hstep k
    field_simp
    linear_combination (-(Anderson2D.Fourier.phase l k w)) * h1
  rw [key]
  have hcomm : ∀ k : Site l, Anderson2D.Fourier.phase l k w = Anderson2D.Fourier.phase l w k :=
    fun k => by simp only [freeDiff_phase, mul_comm]
  have hsum : ∑ k : Site l, Anderson2D.Fourier.phase l w k =
      if w = 0 then (l : ℂ) ^ 2 else 0 := Anderson2D.Fourier.phase_sum w
  rw [Finset.sum_congr rfl fun k _ => hcomm k, hsum, Matrix.one_apply, hw]
  by_cases hxy : x = y
  · rw [ite_eq_left (sub_eq_zero.2 hxy), ite_eq_left hxy, inv_mul_cancel₀ (pow_ne_zero 2 hl)]
  · rw [ite_eq_right (mt sub_eq_zero.1 hxy), ite_eq_right hxy, mul_zero]

private lemma freeDiff_apply {h : ℝ} (hh : 0 < h) (x y : Site l) :
    freeMass l h x y = freeDiff_ker h (x - y) := by
  rw [freeMass, Matrix.inv_eq_right_inv (freeDiff_mul hh), Matrix.of_apply]

/-- `K_h` is an inverse, is translation invariant and symmetric, and is the kernel of the Fourier
multiplier `(h² + ω)^{−1}`, before (22.4) [eq:G30]. -/
theorem freeMass_kernel {l : ℕ} [NeZero l] {h : ℝ} (hh : 0 < h) :
    IsUnit (((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l).det ∧
    (∀ x y, freeMass l h x y = ((h⁻¹ ^ 2 * massKernel (l * h) (x - y) : ℝ) : ℂ)) ∧
    (∀ x y w : Site l, freeMass l h (x + w) (y + w) = freeMass l h x y) ∧
    ∀ x y, freeMass l h x y = freeMass l h y x := by
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
  refine ⟨Matrix.isUnit_det_of_right_inverse (freeDiff_mul hh), fun x y => ?_, fun x y w => ?_,
    fun x y => ?_⟩
  · rw [freeDiff_apply hh]
    obtain ⟨w, hw⟩ : ∃ w, w = x - y := ⟨_, rfl⟩
    rw [← hw]
    have e : ((l : ℂ) ^ 2)⁻¹ * ∑ k : Site l,
          (((l * h) ^ 2 / ((l * h) ^ 2 + gridSymbol k) : ℝ) : ℂ) *
            Anderson2D.Fourier.phase l k w = ((h ^ 2 : ℝ) : ℂ) * freeDiff_ker h w := by
      unfold freeDiff_ker
      rw [mul_left_comm (((h ^ 2 : ℝ) : ℂ))]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (l * h) ^ 2 / ((l * h) ^ 2 + gridSymbol k) =
          h ^ 2 / (h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2) := by
        have hD := (freeDiff_den hh k).ne'
        rw [freeDiff_grid, show (l * h) ^ 2 + (l : ℝ) ^ 2 * (freeDiff_sym k.1 + freeDiff_sym k.2) =
          (l : ℝ) ^ 2 * (h ^ 2 + freeDiff_sym k.1 + freeDiff_sym k.2) by ring, mul_pow,
          mul_div_mul_left _ _ (pow_ne_zero 2 hl)]
      rw [h1, Complex.ofReal_div]
      ring
    have hre : ((freeDiff_ker h w).re : ℂ) = freeDiff_ker h w :=
      Complex.conj_eq_iff_re.1 (freeDiff_ker_conj h w)
    have h2 : massKernel (l * h) w = h ^ 2 * (freeDiff_ker h w).re := by
      rw [massKernel, e, Complex.re_ofReal_mul]
    have h3 : h⁻¹ ^ 2 * massKernel (l * h) w = (freeDiff_ker h w).re := by
      rw [h2]
      field_simp
    rw [h3, hre]
  · rw [freeDiff_apply hh, freeDiff_apply hh, add_sub_add_right_eq_sub]
  · rw [freeDiff_apply hh, freeDiff_apply hh, ← freeDiff_ker_neg h (x - y), neg_sub]

/-! ### The energy identity and the point bounds -/

/-- The norm `‖φg‖₁²` for a real factor `φ`: the pairing of `φ²g` with `(4 + h² − A)g` and the
squared differences of `φ` on the bonds, before (22.4) [eq:G30]. -/
private lemma freeDiff_energy (h : ℝ) (g : Site l → ℂ) (φ : Site l → ℝ) :
    h1Sq h (fun y => (φ y : ℂ) * g y) =
      (∑ y, ((φ y : ℂ) ^ 2 * star (g y)) *
        ((((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ g) y).re +
      ∑ y, ((φ (y + (1, 0)) - φ y) ^ 2 * (g y * star (g (y + (1, 0)))).re +
        (φ (y + (0, 1)) - φ y) ^ 2 * (g y * star (g (y + (0, 1)))).re) := by
  obtain ⟨F, hF⟩ : ∃ F : Site l → ℂ, ∀ y, F y = (φ y : ℂ) ^ 2 * star (g y) :=
    ⟨_, fun _ => rfl⟩
  have hbond : ∀ y e : Site l, ‖(φ (y + e) : ℂ) * g (y + e) - (φ y : ℂ) * g y‖ ^ 2 =
      ((g (y + e) - g y) * (F (y + e) - F y)).re +
        (φ (y + e) - φ y) ^ 2 * (g y * star (g (y + e))).re := by
    intro y e
    have := bond_energy (g y) (g (y + e)) (φ y) (φ (y + e))
    rw [hF, hF]
    linarith
  have hparts : ∀ e : Site l, ∑ y, (g (y + e) - g y) * (F (y + e) - F y) =
      ∑ y, F y * (2 * g y - g (y + e) - g (y - e)) := by
    intro e
    have s : ∑ y, (g (y + e) - g y) * F (y + e) = ∑ y, (g y - g (y - e)) * F y := by
      rw [← Equiv.sum_comp (Equiv.addRight e) (fun y => (g y - g (y - e)) * F y)]
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    simp only [mul_sub (g (_ + e) - g _)]
    rw [Finset.sum_sub_distrib, s, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hmass : ∀ y, h ^ 2 * ‖(φ y : ℂ) * g y‖ ^ 2 = (F y * ((h : ℂ) ^ 2 * g y)).re := by
    intro y
    have e : F y * ((h : ℂ) ^ 2 * g y) = ((h ^ 2 * ‖(φ y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star (g y) * g y = (‖g y‖ : ℂ) ^ 2 := Complex.conj_mul' _
      rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      linear_combination ((φ y : ℂ) ^ 2 * (h : ℂ) ^ 2) * h1
    rw [e, Complex.ofReal_re]
  have hop : ∀ y, ((((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ g) y =
      (h : ℂ) ^ 2 * g y + (2 * g y - g (y + (1, 0)) - g (y - (1, 0))) +
        (2 * g y - g (y + (0, 1)) - g (y - (0, 1))) := fun y => by
    rw [freeDiff_op]
    push_cast
    ring
  have hsum : ∑ y, F y *
        ((((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ g) y =
      (∑ y, F y * ((h : ℂ) ^ 2 * g y)) +
        (∑ y, (g (y + (1, 0)) - g y) * (F (y + (1, 0)) - F y)) +
        ∑ y, (g (y + (0, 1)) - g y) * (F (y + (0, 1)) - F y) := by
    rw [hparts, hparts, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [hop]; ring
  simp only [← hF]
  rw [hsum]
  simp only [h1Sq, gridEnergy, hbond, Complex.add_re, Complex.re_sum, Finset.mul_sum,
    hmass, Finset.sum_add_distrib]
  ring

private lemma freeDiff_column {h : ℝ} (hh : 0 < h) (z : Site l) :
    (((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ
      (fun y => freeMass l h y z) = fun y => (1 : Matrix (Site l) (Site l) ℂ) y z := by
  funext y
  have h1 := congrFun (congrFun (freeDiff_mul (l := l) hh) y) z
  rw [Matrix.mul_apply] at h1
  rw [← h1]
  simp only [mulVec, dotProduct, Matrix.of_apply, freeDiff_apply hh]

private lemma freeDiff_h1_column {h : ℝ} (hh : 0 < h) (z : Site l) :
    h1Sq h (fun y => freeMass l h y z) = (freeMass l h z z).re := by
  have h1 := freeDiff_energy h (fun y => freeMass l h y z) fun _ => 1
  simp only [Complex.ofReal_one, one_mul, one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, add_zero, Finset.sum_const_zero] at h1
  rw [h1, freeDiff_column hh]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Complex.star_def, Complex.conj_re]

private lemma freeDiff_size : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∀ x z : Site l,
      ‖freeMass l h x z‖ ≤ C * u ∧ h1Sq h (fun y => freeMass l h y z) ≤ C * u := by
  obtain ⟨C, hC, H⟩ := restart_point_le
  refine ⟨C, hC, fun l _ u h E hs x z => ?_⟩
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hu : 0 ≤ C * u := mul_nonneg hC.le (zero_le_one.trans hs.size)
  have hpt : ∀ w : Site l, ‖freeMass l h w z‖ ^ 2 ≤ C * u * (freeMass l h z z).re := fun w => by
    have h2 := (H l h hh hh1 (one_le_two.trans hs.side) (fun y => freeMass l h y z) w).2 u E hs
    rwa [freeDiff_h1_column hh] at h2
  have hz : ‖freeMass l h z z‖ ≤ C * u := by
    have h1 : ‖freeMass l h z z‖ ^ 2 ≤ C * u * ‖freeMass l h z z‖ :=
      (hpt z).trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hu)
    rcases (norm_nonneg (freeMass l h z z)).eq_or_lt with h2 | h2
    · rw [← h2]
      exact hu
    exact le_of_mul_le_mul_right (by rwa [sq] at h1) h2
  have hre : (freeMass l h z z).re ≤ C * u := (Complex.re_le_norm _).trans hz
  refine ⟨?_, (freeDiff_h1_column hh z).le.trans hre⟩
  have h3 : ‖freeMass l h x z‖ ^ 2 ≤ (C * u) ^ 2 := by
    refine (hpt x).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hre hu
  exact (sq_le_sq₀ (norm_nonneg _) hu).1 h3

/-! ### The first difference -/

private lemma freeDiff_step : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h : ℝ), 0 < h →
    2 ≤ h * l → ∀ (a b : ZMod l) (R : ℕ), R = max a.valMinAbs.natAbs b.valMinAbs.natAbs → 1 ≤ R →
      ‖freeDiff_ker h (a + 1, b) - freeDiff_ker h (a, b)‖ ≤ C / R ∧
        ‖freeDiff_ker h (b, a + 1) - freeDiff_ker h (b, a)‖ ≤ C / R := by
  obtain ⟨C, hC, H⟩ := freeDiff_integral
  refine ⟨C, hC, fun l _ h hh hR2 a b R hR hR1 => ?_⟩
  have hi : ∀ w : Site l, IntegrableOn (fun t => (Real.exp (-(t * h ^ 2)) : ℂ) *
      (freeDiff_q t w.1 * freeDiff_q t w.2)) (Set.Ioi 0) := fun w => by
    refine freeDiff_integrable hh ((freeDiff_q_continuous _).mul (freeDiff_q_continuous _))
      (c := 1 * 1) fun t ht => ?_
    rw [norm_mul]
    exact mul_le_mul (freeDiff_q_one ht.le _) (freeDiff_q_one ht.le _) (norm_nonneg _) zero_le_one
  have h1 := H l h hh hR2 a b R hR hR1
  have e1 : freeDiff_ker h (a + 1, b) - freeDiff_ker h (a, b) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t * h ^ 2)) : ℂ) *
        ((freeDiff_q t (a + 1) - freeDiff_q t a) * freeDiff_q t b) := by
    rw [freeDiff_repr hh, freeDiff_repr hh, ← integral_sub (hi (a + 1, b)) (hi (a, b))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  have e2 : freeDiff_ker h (b, a + 1) - freeDiff_ker h (b, a) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t * h ^ 2)) : ℂ) *
        ((freeDiff_q t (a + 1) - freeDiff_q t a) * freeDiff_q t b) := by
    rw [freeDiff_repr hh, freeDiff_repr hh, ← integral_sub (hi (b, a + 1)) (hi (b, a))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  rw [e1, e2]
  exact ⟨h1, h1⟩

omit [NeZero l] in
private lemma freeDiff_path (g : ZMod l → ℂ) (a : ZMod l) (m : ℤ) {M : ℝ}
    (H : ∀ j : ℤ, j.natAbs ≤ m.natAbs → (j + 1).natAbs ≤ m.natAbs →
      ‖g (a + j + 1) - g (a + j)‖ ≤ M) :
    ‖g (a + m) - g a‖ ≤ m.natAbs * M := by
  have bound : ∀ (n : ℕ) (f : ℕ → ℂ), (∀ j < n, ‖f (j + 1) - f j‖ ≤ M) →
      ‖f n - f 0‖ ≤ n * M := by
    intro n f hf
    rw [← Finset.sum_range_sub f n]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have h := bound n (fun j => g (a + (j : ZMod l))) fun j hj => by
      have h1 := H j (by omega) (by omega)
      rw [Int.cast_natCast] at h1
      rwa [Nat.cast_add_one, ← add_assoc]
    simpa using h
  · have h := bound n (fun j => g (a - (j : ZMod l))) fun j hj => by
      have h1 := H (-((j : ℤ) + 1)) (by omega) (by omega)
      have e1 : a + ((-((j : ℤ) + 1) : ℤ) : ZMod l) = a - ((j + 1 : ℕ) : ZMod l) := by
        push_cast
        ring
      have e2 : a - ((j + 1 : ℕ) : ZMod l) + 1 = a - (j : ZMod l) := by
        push_cast
        ring
      rw [e1, e2, norm_sub_rev] at h1
      exact h1
    simpa [sub_eq_add_neg] using h

private lemma freeDiff_first : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h : ℝ), 0 < h →
    2 ≤ h * l → ∀ x x' z : Site l, x ≠ z → 2 * torusDist x x' ≤ torusDist x z →
      ‖freeMass l h x z - freeMass l h x' z‖ ≤ C * torusDist x x' / torusDist x z := by
  obtain ⟨C, hC, H⟩ := freeDiff_step
  refine ⟨4 * C, by positivity, fun l _ h hh hR x x' z hne h2 => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = torusDist x z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = torusDist x x' := ⟨_, rfl⟩
  rw [← hρ, ← hs] at h2 ⊢
  obtain ⟨a, ha⟩ : ∃ a : ZMod l, a = x.1 - z.1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod l, b = x.2 - z.2 := ⟨_, rfl⟩
  obtain ⟨m₁, hm₁⟩ : ∃ m : ℤ, m = (x'.1 - x.1).valMinAbs := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℤ, m = (x'.2 - x.2).valMinAbs := ⟨_, rfl⟩
  have h1s : m₁.natAbs ≤ s := by
    rw [hm₁, hs, freeDiff_dist, ← neg_sub x'.1, ZMod.natAbs_valMinAbs_neg]
    exact le_max_left _ _
  have h2s : m₂.natAbs ≤ s := by
    rw [hm₂, hs, freeDiff_dist, ← neg_sub x'.2, ZMod.natAbs_valMinAbs_neg]
    exact le_max_right _ _
  have hρab : ρ = max a.valMinAbs.natAbs b.valMinAbs.natAbs := by rw [hρ, ha, hb, freeDiff_dist]
  have hρ1 : 1 ≤ ρ := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_
    rw [hρab] at h0
    have e1 : a = 0 := (ZMod.valMinAbs_eq_zero a).1 (by omega)
    have e2 : b = 0 := (ZMod.valMinAbs_eq_zero b).1 (by omega)
    exact Prod.ext (sub_eq_zero.1 (ha ▸ e1)) (sub_eq_zero.1 (hb ▸ e2))
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ1
  have back : ∀ (c : ZMod l) (j : ℤ),
      c.valMinAbs.natAbs ≤ (c + (j : ZMod l)).valMinAbs.natAbs + j.natAbs := fun c j => by
    have h := freeDiff_abs_add (c + (j : ZMod l)) (-j)
    rwa [Int.cast_neg, add_neg_cancel_right, Int.natAbs_neg] at h
  have step : ∀ c e : ZMod l, ρ ≤ max c.valMinAbs.natAbs e.valMinAbs.natAbs + s →
      ‖freeDiff_ker h (c + 1, e) - freeDiff_ker h (c, e)‖ ≤ 2 * C / ρ ∧
        ‖freeDiff_ker h (e, c + 1) - freeDiff_ker h (e, c)‖ ≤ 2 * C / ρ := by
    intro c e hce
    obtain ⟨R, hRm⟩ : ∃ R, R = max c.valMinAbs.natAbs e.valMinAbs.natAbs := ⟨_, rfl⟩
    rw [← hRm] at hce
    have hR2 : ρ ≤ 2 * R := by omega
    have hR1 : 1 ≤ R := by omega
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
    have hle : C / (R : ℝ) ≤ 2 * C / ρ := by
      rw [div_le_div_iff₀ hR0 hρ0]
      have h3 : (ρ : ℝ) ≤ 2 * R := by exact_mod_cast hR2
      have h4 := mul_le_mul_of_nonneg_left h3 hC.le
      linarith
    have h5 := H l h hh hR c e R hRm hR1
    exact ⟨h5.1.trans hle, h5.2.trans hle⟩
  have seg1 := freeDiff_path (fun c => freeDiff_ker h (c, b)) a m₁ (M := 2 * C / ρ)
    fun j hj _ => by
      refine (step (a + (j : ZMod l)) b ?_).1
      have h3 := back a j
      omega
  have seg2 := freeDiff_path (fun c => freeDiff_ker h (a + (m₁ : ZMod l), c)) b m₂
    (M := 2 * C / ρ)
    fun j hj _ => by
      refine (step (b + (j : ZMod l)) (a + (m₁ : ZMod l)) ?_).2
      have h3 := back b j
      have h4 := back a m₁
      omega
  have ex : x - z = (a, b) := Prod.ext ha.symm hb.symm
  have ex' : x' - z = (a + (m₁ : ZMod l), b + (m₂ : ZMod l)) := by
    refine Prod.ext ?_ ?_
    · change x'.1 - z.1 = a + (m₁ : ZMod l)
      rw [ha, hm₁, ZMod.coe_valMinAbs]
      ring
    · change x'.2 - z.2 = b + (m₂ : ZMod l)
      rw [hb, hm₂, ZMod.coe_valMinAbs]
      ring
  rw [freeDiff_apply hh, freeDiff_apply hh, ex, ex', norm_sub_rev]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (freeDiff_ker h (a + (m₁ : ZMod l), b + (m₂ : ZMod l)))
    (freeDiff_ker h (a + (m₁ : ZMod l), b)) (freeDiff_ker h (a, b))
  refine htri.trans ((add_le_add seg2 seg1).trans ?_)
  have h6 : ((m₂.natAbs : ℝ) + m₁.natAbs) ≤ 2 * s := by
    have : m₂.natAbs + m₁.natAbs ≤ 2 * s := by omega
    exact_mod_cast this
  have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 2 * C / ρ)
  rw [add_mul] at h7
  refine h7.trans_eq ?_
  ring

/-- The size and the first difference of `K_h`, before (22.4) [eq:G30]: `|K_h| ≤ Cu`,
`‖K_h(·, z)‖₁ ≤ C√u`, and `|K_h(x, z) − K_h(x′, z)| ≤ C r(x, x′)/r(x, z)` for
`2r(x, x′) ≤ r(x, z)`. -/
theorem freeMass_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∀ x x' z : Site l,
      ‖freeMass l h x z‖ ≤ C * u ∧
      Real.sqrt (h1Sq h fun y => freeMass l h y z) ≤ C * Real.sqrt u ∧
      (x ≠ z → 2 * torusDist x x' ≤ torusDist x z →
        ‖freeMass l h x z - freeMass l h x' z‖ ≤ C * torusDist x x' / torusDist x z) := by
  obtain ⟨C₀, hC₀, H₀⟩ := freeDiff_size
  obtain ⟨C₁, hC₁, H₁⟩ := freeDiff_first
  have hq : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg _
  refine ⟨C₀ + Real.sqrt C₀ + C₁, by linarith, fun l _ u h E hs x x' z => ?_⟩
  have hu : 0 ≤ u := zero_le_one.trans hs.size
  refine ⟨?_, ?_, fun hne h2 => ?_⟩
  · exact (H₀ l u h E hs x z).1.trans (mul_le_mul_of_nonneg_right (by linarith) hu)
  · refine (Real.sqrt_le_sqrt (H₀ l u h E hs x z).2).trans ?_
    rw [Real.sqrt_mul hC₀.le]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · refine (H₁ l h hs.mesh.1 hs.side x x' z hne h2).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-! ### The split of the difference of two columns -/

private lemma freeDiff_h1_sub (h : ℝ) (f g : Site l → ℂ) :
    h1Sq h (fun x => f x - g x) ≤ 2 * (h1Sq h f + h1Sq h g) := by
  have hp : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h0 : ∑ x, ‖f x - g x‖ ^ 2 ≤ 2 * ((∑ x, ‖f x‖ ^ 2) + ∑ x, ‖g x‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hp _ _
  have h1 : gridEnergy (fun x => f x - g x) ≤ 2 * (gridEnergy f + gridEnergy g) := by
    unfold gridEnergy
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∀ v : Site l, f (x + v) - g (x + v) - (f x - g x) =
        (f (x + v) - f x) - (g (x + v) - g x) := fun v => by ring
    rw [e, e]
    have a1 := hp (f (x + (1, 0)) - f x) (g (x + (1, 0)) - g x)
    have a2 := hp (f (x + (0, 1)) - f x) (g (x + (0, 1)) - g x)
    linarith
  unfold h1Sq
  have h2 := mul_le_mul_of_nonneg_left h0 (sq_nonneg h)
  linarith

private lemma freeDiff_ball (a : Site l) (r : ℕ) :
    (Finset.univ.filter fun y : Site l => torusDist a y ≤ r).card ≤ (2 * r + 1) * (2 * r + 1) := by
  have mem : ∀ k : ℤ, k.natAbs ≤ r → k ∈ Finset.Icc (-(r : ℤ)) r := fun k hk =>
    Finset.mem_Icc.mpr (by omega)
  have hsub : (Finset.univ.filter fun y : Site l => torusDist a y ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r).image
        fun p => (a.1 - (p.1 : ZMod l), a.2 - (p.2 : ZMod l)) := by
    intro y hy
    have h1 : torusDist a y ≤ r := (Finset.mem_filter.mp hy).2
    rw [freeDiff_dist] at h1
    refine Finset.mem_image.mpr ⟨((a.1 - y.1).valMinAbs, (a.2 - y.2).valMinAbs),
      Finset.mem_product.mpr ⟨mem _ ((le_max_left _ _).trans h1),
        mem _ ((le_max_right _ _).trans h1)⟩, ?_⟩
    simp only [ZMod.coe_valMinAbs, sub_sub_cancel, Prod.mk.eta]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  have h2 : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [Finset.card_product, Int.card_Icc, h2]

/-- The split of the proof of (22.4) [eq:G30]: for `0 < r = r(x, x′) ≤ 1/16` the difference of the
free columns at `x, x′` is `f₁ + f₂` with `f₁` supported within `2√r` of `x` and `‖f₁‖₁ ≤ Cu`, and
`‖f₂‖₁ ≤ C√r`. -/
theorem freeMass_split : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E : ℝ),
    RestartScale l u h E → ∀ x x' : Site l, x ≠ x' → h * torusDist x x' ≤ 1 / 16 →
      ∃ f₁ f₂ : Site l → ℂ, (∀ y, freeMass l h y x - freeMass l h y x' = f₁ y + f₂ y) ∧
        (∀ y, 2 * Real.sqrt (h * torusDist x x') < h * torusDist x y → f₁ y = 0) ∧
        Real.sqrt (h1Sq h f₁) ≤ C * u ∧
        Real.sqrt (h1Sq h f₂) ≤ C * Real.sqrt (h * torusDist x x') := by
  obtain ⟨C₀, hC₀, H₀⟩ := freeDiff_size
  obtain ⟨C₁, hC₁, H₁⟩ := freeDiff_first
  obtain ⟨Cc, hCc, Hcut⟩ := cut_exists
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 15 * Cc * C₁ := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hq : 0 ≤ Real.sqrt (8 * C₀ + 2 * C₂ ^ 2) := Real.sqrt_nonneg _
  refine ⟨C₂ + Real.sqrt (8 * C₀ + 2 * C₂ ^ 2) + 1, by linarith,
    fun l _ u h E hs x x' hne hclose => ?_⟩
  obtain ⟨hh, hh1⟩ := hs.mesh
  have hsym := (freeMass_kernel (l := l) hh).2.2.2
  have hu : 0 ≤ u := zero_le_one.trans hs.size
  obtain ⟨n, hn⟩ : ∃ n, n = torusDist x x' := ⟨_, rfl⟩
  rw [← hn] at hclose ⊢
  have hn1 : 1 ≤ n := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hne ?_
    rw [hn, freeDiff_dist] at h0
    have e1 : x.1 - x'.1 = 0 := (ZMod.valMinAbs_eq_zero _).1 (by omega)
    have e2 : x.2 - x'.2 = 0 := (ZMod.valMinAbs_eq_zero _).1 (by omega)
    exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = h * n := ⟨_, rfl⟩
  rw [← hd] at hclose ⊢
  have hhd : h ≤ d := hd ▸ le_mul_of_one_le_right hh.le hn1'
  have hd0 : 0 < d := hh.trans_le hhd
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = Real.sqrt d := ⟨_, rfl⟩
  rw [← hsd]
  have hs0 : 0 < s := hsd ▸ Real.sqrt_pos.2 hd0
  have hs2 : s ^ 2 = d := by rw [hsd, Real.sq_sqrt hd0.le]
  have hs4 : s ≤ 1 / 4 := by
    rw [hsd]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hds : d ≤ s / 4 := by
    rw [← hs2, sq]
    exact (mul_le_mul_of_nonneg_left hs4 hs0.le).trans_eq (by ring)
  have hhs : h ≤ s / 4 := hhd.trans hds
  obtain ⟨χ, -, hχ1, hχ0, hχd⟩ := Hcut l h s s x hh (by linarith) hs0.le (by
    have := hs.side
    linarith)
  obtain ⟨g, hg⟩ : ∃ g : Site l → ℂ, g = fun y => freeMass l h y x - freeMass l h y x' :=
    ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Site l → ℝ, ∀ y, φ y = 1 - χ y := ⟨_, fun _ => rfl⟩
  have hg' : ∀ y, g y = freeMass l h y x - freeMass l h y x' := fun y => by rw [hg]
  have hsplit : ∀ y, (χ y : ℂ) * g y + (φ y : ℂ) * g y = g y := fun y => by
    rw [hφ]
    push_cast
    ring
  have hfar : ∀ w : Site l, s - h ≤ h * torusDist x w → ‖g w‖ ≤ 2 * C₁ * s := by
    intro w hw
    have h1 : d + d ≤ h * torusDist x w := by linarith
    have h2 : 2 * torusDist x x' ≤ torusDist x w := by
      have h3 : h * (2 * n : ℝ) ≤ h * torusDist x w := by
        rw [hd] at h1
        linarith
      have h4 := le_of_mul_le_mul_left h3 hh
      rw [← hn]
      exact_mod_cast h4
    have hm : (1 : ℝ) ≤ torusDist x w := by
      have : 1 ≤ torusDist x w := by omega
      exact_mod_cast this
    have hxw : x ≠ w := by
      intro hxw
      have h0 : torusDist x w = 0 := by
        rw [← hxw, freeDiff_dist, sub_self, sub_self, ZMod.valMinAbs_zero]
        simp
      omega
    have h5 := H₁ l h hh hs.side x x' w hxw h2
    rw [hg', hsym w x, hsym w x', ← hn] at *
    refine h5.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h6 : (n : ℝ) ≤ 2 * s * torusDist x w := by
      refine le_of_mul_le_mul_left ?_ hh
      have h7 : d ≤ 2 * s * (h * torusDist x w) := by
        have h8 : 3 * s / 4 ≤ h * torusDist x w := by linarith
        have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * s)
        nlinarith
      rw [← hd]
      linarith
    have := mul_le_mul_of_nonneg_left h6 hC₁.le
    linarith
  have hf2 : h1Sq h (fun y => (φ y : ℂ) * g y) ≤ C₂ ^ 2 * d := by
    have hφx : φ x = 0 := by
      have h0 : torusDist x x = 0 := by
        rw [freeDiff_dist, sub_self, sub_self, ZMod.valMinAbs_zero]
        simp
      rw [hφ, hχ1 x (by rw [h0, Nat.cast_zero, mul_zero]; exact hs0.le), sub_self]
    have hφx' : φ x' = 0 := by
      rw [hφ, hχ1 x' ?_, sub_self]
      rw [← hn, ← hd]
      linarith
    have hPg : (((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ g =
        fun y => (1 : Matrix (Site l) (Site l) ℂ) y x - (1 : Matrix (Site l) (Site l) ℂ) y x' := by
      have e : g = (fun y => freeMass l h y x) - fun y => freeMass l h y x' := hg
      rw [e, mulVec_sub, freeDiff_column hh, freeDiff_column hh]
      rfl
    have hfirst : ∑ y, ((φ y : ℂ) ^ 2 * star (g y)) *
        ((((4 + h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l) *ᵥ g) y = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hPg]
      dsimp only
      rcases eq_or_ne y x with h1 | h1
      · rw [h1, hφx]
        simp
      rcases eq_or_ne y x' with h2 | h2
      · rw [h2, hφx']
        simp
      rw [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2, sub_self, mul_zero]
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊2 * s / h + 1⌋₊ := ⟨_, rfl⟩
    have hbond : ∀ y e : Site l, e = (1, 0) ∨ e = (0, 1) →
        (φ (y + e) - φ y) ^ 2 * (g y * star (g (y + e))).re ≤
          if torusDist x y ≤ M then (Cc * (h / s)) ^ 2 * (2 * C₁ * s) ^ 2 else 0 := by
      intro y e he
      have hdiff : (φ (y + e) - φ y) ^ 2 = (χ (y + e) - χ y) ^ 2 := by
        rw [hφ, hφ]
        ring
      rw [hdiff]
      rcases eq_or_ne (χ (y + e)) (χ y) with h0 | h0
      · rw [h0, sub_self, zero_pow two_ne_zero, zero_mul]
        split_ifs
        exacts [by positivity, le_rfl]
      have hnear : torusDist x (y + e) ≤ torusDist x y + 1 ∧
          torusDist x y ≤ torusDist x (y + e) + 1 := by
        have e1 : ∀ (c : ZMod l) (j : ℤ), j.natAbs ≤ 1 →
            (c + (j : ZMod l)).valMinAbs.natAbs ≤ c.valMinAbs.natAbs + 1 := fun c j hj =>
          (freeDiff_abs_add c j).trans (add_le_add le_rfl hj)
        obtain ⟨j₁, j₂, hj₁, hj₂, rfl⟩ : ∃ j₁ j₂ : ℤ, j₁.natAbs ≤ 1 ∧ j₂.natAbs ≤ 1 ∧
            e = ((j₁ : ZMod l), (j₂ : ZMod l)) := by
          rcases he with rfl | rfl
          · exact ⟨1, 0, by simp, by simp, by simp⟩
          · exact ⟨0, 1, by simp, by simp, by simp⟩
        have u1 := e1 (y.1 - x.1) j₁ hj₁
        have u2 := e1 (y.2 - x.2) j₂ hj₂
        have v1 := e1 (y.1 - x.1 + j₁) (-j₁) (by omega)
        have v2 := e1 (y.2 - x.2 + j₂) (-j₂) (by omega)
        rw [Int.cast_neg, add_neg_cancel_right] at v1 v2
        have sw : ∀ p : Site l, torusDist x p =
            max (p.1 - x.1).valMinAbs.natAbs (p.2 - x.2).valMinAbs.natAbs := fun p => by
          rw [freeDiff_dist, ← neg_sub p.1, ← neg_sub p.2, ZMod.natAbs_valMinAbs_neg,
            ZMod.natAbs_valMinAbs_neg]
        have w1 : (y + ((j₁ : ZMod l), (j₂ : ZMod l))).1 - x.1 = y.1 - x.1 + j₁ := by
          rw [Prod.fst_add]
          ring
        have w2 : (y + ((j₁ : ZMod l), (j₂ : ZMod l))).2 - x.2 = y.2 - x.2 + j₂ := by
          rw [Prod.snd_add]
          ring
        rw [sw, sw, w1, w2]
        omega
      have hlow : s - h ≤ h * torusDist x y ∧ s - h ≤ h * torusDist x (y + e) := by
        have h1 : ¬(h * torusDist x y ≤ s ∧ h * torusDist x (y + e) ≤ s) := fun hb =>
          h0 (by rw [hχ1 y hb.1, hχ1 (y + e) hb.2])
        have c1 : (torusDist x (y + e) : ℝ) ≤ torusDist x y + 1 := by exact_mod_cast hnear.1
        have c2 : (torusDist x y : ℝ) ≤ torusDist x (y + e) + 1 := by exact_mod_cast hnear.2
        have d1 := mul_le_mul_of_nonneg_left c1 hh.le
        have d2 := mul_le_mul_of_nonneg_left c2 hh.le
        rcases not_and_or.1 h1 with h2 | h2
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      have hup : torusDist x y ≤ M := by
        have h1 : ¬(s + s ≤ h * torusDist x y ∧ s + s ≤ h * torusDist x (y + e)) := fun hb =>
          h0 (by rw [hχ0 y hb.1, hχ0 (y + e) hb.2])
        have c2 : (torusDist x y : ℝ) ≤ torusDist x (y + e) + 1 := by exact_mod_cast hnear.2
        have d2 := mul_le_mul_of_nonneg_left c2 hh.le
        have h3 : h * torusDist x y ≤ 2 * s + h := by
          rcases not_and_or.1 h1 with h2 | h2
          · linarith
          · linarith
        rw [hM]
        refine Nat.le_floor ?_
        have e1 : 2 * s / h + 1 = (2 * s + h) / h := by field_simp
        rw [e1, le_div_iff₀ hh, mul_comm]
        exact h3
      rw [ite_eq_left hup]
      have h1 : (χ (y + e) - χ y) ^ 2 ≤ (Cc * (h / s)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hχd y e he).1 2
      have h2 : (g y * star (g (y + e))).re ≤ (2 * C₁ * s) ^ 2 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_star, sq]
        exact mul_le_mul (hfar y hlow.1) (hfar (y + e) hlow.2) (norm_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    have hMh : (M : ℝ) ≤ 2 * s / h + 1 := hM ▸ Nat.floor_le (by positivity)
    have hcount : ((Finset.univ.filter fun y : Site l => torusDist x y ≤ M).card : ℝ) ≤
        (5 * s / h) ^ 2 := by
      have h1 : ((Finset.univ.filter fun y : Site l => torusDist x y ≤ M).card : ℝ) ≤
          (2 * M + 1) * (2 * M + 1) := by exact_mod_cast freeDiff_ball x M
      have h2 : (4 : ℝ) ≤ s / h := by
        rw [le_div_iff₀ hh]
        linarith
      have h3 : (2 * M + 1 : ℝ) ≤ 5 * s / h := by
        have e1 : 2 * s / h = 2 * (s / h) := by ring
        have e2 : 5 * s / h = 5 * (s / h) := by ring
        rw [e1] at hMh
        rw [e2]
        linarith
      rw [sq]
      exact h1.trans (mul_le_mul h3 h3 (by positivity) (by positivity))
    have hE := freeDiff_energy h g φ
    rw [hfirst, Complex.zero_re, zero_add] at hE
    rw [hE]
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (y : Site l) _ =>
      add_le_add (hbond y (1, 0) (Or.inl rfl)) (hbond y (0, 1) (Or.inr rfl))
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcount
      (by positivity : (0 : ℝ) ≤ (Cc * (h / s)) ^ 2 * (2 * C₁ * s) ^ 2)
    have e1 : (5 * s / h) ^ 2 * ((Cc * (h / s)) ^ 2 * (2 * C₁ * s) ^ 2) =
        100 * (Cc * C₁) ^ 2 * d := by
      rw [← hs2]
      field_simp
      ring
    have e2 : C₂ ^ 2 * d = 225 * (Cc * C₁) ^ 2 * d := by
      rw [hC₂]
      ring
    have h3 : 0 ≤ (Cc * C₁) ^ 2 * d := by positivity
    rw [e1] at h2
    rw [e2]
    linarith
  refine ⟨fun y => (χ y : ℂ) * g y, fun y => (φ y : ℂ) * g y,
    fun y => ((hsplit y).trans (hg' y)).symm, fun y hy => ?_, ?_, ?_⟩
  · dsimp only
    rw [hχ0 y (by linarith), Complex.ofReal_zero, zero_mul]
  · have hg1 : h1Sq h g ≤ 4 * (C₀ * u) := by
      have h1 := freeDiff_h1_sub h (fun y => freeMass l h y x) fun y => freeMass l h y x'
      have h2 := (H₀ l u h E hs x x).2
      have h3 := (H₀ l u h E hs x x').2
      rw [hg]
      linarith
    have hf1 : h1Sq h (fun y => (χ y : ℂ) * g y) ≤ (8 * C₀ + 2 * C₂ ^ 2) * u := by
      have e : (fun y => (χ y : ℂ) * g y) = fun y => g y - (φ y : ℂ) * g y := by
        funext y
        rw [eq_sub_iff_add_eq, hsplit]
      rw [e]
      refine (freeDiff_h1_sub h g _).trans ?_
      have h1 : d ≤ 1 := by linarith
      have h2 : C₂ ^ 2 * d ≤ C₂ ^ 2 * u :=
        mul_le_mul_of_nonneg_left (h1.trans hs.size) (sq_nonneg _)
      linarith
    refine (Real.sqrt_le_sqrt hf1).trans ?_
    rw [Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt u ≤ u := Real.sqrt_le_iff.2 ⟨hu, by nlinarith [hs.size]⟩
    exact mul_le_mul (by linarith) h1 (Real.sqrt_nonneg _) (by linarith)
  · have h1 : h1Sq h (fun y => (φ y : ℂ) * g y) ≤ (C₂ * s) ^ 2 := by
      rw [mul_pow, hs2]
      exact hf2
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_sq (mul_nonneg hC₂0 hs0.le)]
    exact mul_le_mul_of_nonneg_right (by linarith) hs0.le

end AndersonEdge
