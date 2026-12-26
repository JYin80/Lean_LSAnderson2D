module

public import AndersonEdge.Form.Gauss
public import AndersonEdge.Tube.Defs

/-!
# The truncated multipliers

The supremum `B₁` in the proof of Lemma 32 [tube:elim]: its Gaussian tail and its change under an
increment of the array.

A value of a truncated multiplier is a linear form of the array with variance at most a constant
times `4^j`. For the tail, the square of side `n` is covered by at most `4^(j+1)` blocks of side
`n / 2^j`, and a value on a block is bounded by the means over the block of the multiplier and of
its first and mixed differences.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

section

variable {n : ℕ} [NeZero n]

/-! ### Weighted trigonometric sums of the multiplier -/

/-- The multiplier is a linear function of the array, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_xi_sum (V : Site n → ℝ) (p : Site n) :
    tubeXi V p = ∑ y, (V y : ℂ) * tubeXi (Pi.single y 1) p := by
  have h : ∀ y : Site n, tubeXi (Pi.single y 1 : Site n → ℝ) p =
      ((n : ℂ) ^ 2)⁻¹ * (star (Anderson2D.Fourier.phase n p y) * -(n : ℂ)) := by
    intro y
    rw [tubeXi, gridHat, Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · simp
  simp only [h]
  rw [tubeXi, gridHat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  ring

/-- A weighted trigonometric sum of the multiplier is a linear form of the array, proof of
Lemma 32 [tube:elim]. -/
private theorem trunc_linear (w : Site n → ℂ) (V : Site n → ℝ) (z : Site n) :
    ∑ p, w p * tubeXi V p * Anderson2D.Fourier.phase n p z =
      ∑ y, (V y : ℂ) *
        ∑ p, w p * tubeXi (Pi.single y 1) p * Anderson2D.Fourier.phase n p z := by
  simp only [trunc_xi_sum V, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Cauchy–Schwarz and Parseval for a weighted trigonometric sum of the multiplier, proof of
Lemma 32 [tube:elim]. -/
private theorem trunc_norm_le (w : Site n → ℂ) (V : Site n → ℝ) (z : Site n) :
    ‖∑ p, w p * tubeXi V p * Anderson2D.Fourier.phase n p z‖ ≤
      Real.sqrt (∑ p, ‖w p‖ ^ 2) * Real.sqrt (∑ x, V x ^ 2) := by
  have h : ∀ p, ‖w p * tubeXi V p * Anderson2D.Fourier.phase n p z‖ =
      ‖w p‖ * ‖tubeXi V p‖ := by
    intro p
    have h1 : ‖Anderson2D.Fourier.phase n p z‖ = 1 := by simp [Anderson2D.Fourier.phase]
    rw [norm_mul, norm_mul, h1, mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp only [h]
  rw [← tubeXi_parseval V]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The number of cyclic frequencies with `|p|_∞ ≤ R`, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_card (R : ℕ) :
    (Finset.univ.filter fun p : Site n => lattice_shell p ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  have h : (Finset.univ.filter fun p : Site n => lattice_shell p ≤ R).card ≤
      (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1.valMinAbs, p.2.valMinAbs)) (fun p hp => ?_)
      fun p _ q _ h => ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      unfold lattice_shell at h1
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      omega
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (ZMod.injective_valMinAbs h.1) (ZMod.injective_valMinAbs h.2)
  have h2 : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rwa [Finset.card_product, Int.card_Icc, h2, ← sq] at h

/-- The `ℓ²` norm of a weight carried by `|p|_∞ ≤ 8 · 2^j` and bounded by `B`, proof of Lemma 32
[tube:elim]. -/
private theorem trunc_sqrt_le (w : Site n → ℂ) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ p, ‖w p‖ ≤ if lattice_shell p ≤ 8 * 2 ^ j then B else 0) :
    Real.sqrt (∑ p, ‖w p‖ ^ 2) ≤ 17 * 2 ^ j * B := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ p, ‖w p‖ ^ 2 ≤ if lattice_shell p ≤ 8 * 2 ^ j then B ^ 2 else 0 := by
    intro p
    have h2 := hw p
    split_ifs at h2 ⊢
    · gcongr
    · have h3 : ‖w p‖ = 0 := le_antisymm h2 (norm_nonneg _)
      rw [h3]
      norm_num
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h4 : ((Finset.univ.filter fun p : Site n => lattice_shell p ≤ 8 * 2 ^ j).card : ℝ) ≤
      (((2 * (8 * 2 ^ j) + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast trunc_card (8 * 2 ^ j)
  refine h4.trans ?_
  push_cast
  have h5 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

/-! ### Moments -/

/-- Moments of a real linear form of the array bounded by `K` times the norm of the array, proof of
Lemma 32 [tube:elim]. -/
private theorem trunc_form (b : Site n → ℝ) {K r : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hb : ∀ V : Site n → ℝ, |∑ y, b y * V y| ≤ K * Real.sqrt (∑ y, V y ^ 2)) :
    eLpNorm (fun V : Site n → ℝ => ∑ y, b y * V y) (ENNReal.ofReal r) (noiseLaw n) ≤
      ENNReal.ofReal (2 * Real.sqrt r * K) := by
  have h1 : Real.sqrt (∑ y, b y ^ 2) ≤ K := by
    have h2 := (le_abs_self _).trans (hb b)
    simp only [← sq] at h2
    have h3 := Real.sq_sqrt (Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => sq_nonneg (b y))
    rcases (Real.sqrt_nonneg (∑ y, b y ^ 2)).eq_or_lt with h4 | h4
    · rw [← h4]
      exact hK
    · refine le_of_mul_le_mul_right ?_ h4
      rw [← sq, h3]
      exact h2
  have hlaw : noiseLaw n = Anderson2D.Grid.stdGauss (Site n) := by
    unfold noiseLaw Anderson2D.Grid.stdGauss
    rfl
  rw [hlaw]
  refine (gaussLinear_eLpNorm_le b hr).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-- Moments of a weighted trigonometric sum of the multiplier at one site, proof of Lemma 32
[tube:elim]. -/
private theorem trunc_moment (w : Site n → ℂ) (z : Site n) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun V => ‖∑ p, w p * tubeXi V p * Anderson2D.Fourier.phase n p z‖)
        (ENNReal.ofReal r) (noiseLaw n) ≤
      ENNReal.ofReal (4 * Real.sqrt r * Real.sqrt (∑ p, ‖w p‖ ^ 2)) := by
  obtain ⟨a, ha⟩ : ∃ a : Site n → ℂ, ∀ V : Site n → ℝ,
      ∑ p, w p * tubeXi V p * Anderson2D.Fourier.phase n p z = ∑ y, (V y : ℂ) * a y :=
    ⟨_, fun V => trunc_linear w V z⟩
  have hbound : ∀ V : Site n → ℝ, ‖∑ y, (V y : ℂ) * a y‖ ≤
      Real.sqrt (∑ p, ‖w p‖ ^ 2) * Real.sqrt (∑ x, V x ^ 2) := by
    intro V
    rw [← ha V]
    exact trunc_norm_le w V z
  have hre : ∀ V : Site n → ℝ, (∑ y, (V y : ℂ) * a y).re = ∑ y, (a y).re * V y := by
    intro V
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul, mul_comm]
  have him : ∀ V : Site n → ℝ, (∑ y, (V y : ℂ) * a y).im = ∑ y, (a y).im * V y := by
    intro V
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.im_ofReal_mul, mul_comm]
  have h1 := trunc_form (fun y => (a y).re) (Real.sqrt_nonneg (∑ p, ‖w p‖ ^ 2)) hr fun V => by
    rw [← hre V]
    exact (Complex.abs_re_le_norm _).trans (hbound V)
  have h2 := trunc_form (fun y => (a y).im) (Real.sqrt_nonneg (∑ p, ‖w p‖ ^ 2)) hr fun V => by
    rw [← him V]
    exact (Complex.abs_im_le_norm _).trans (hbound V)
  simp only [ha]
  have hm : AEStronglyMeasurable (fun V : Site n → ℝ => ∑ y, (V y : ℂ) * a y) (noiseLaw n) :=
    (by fun_prop : Continuous fun V : Site n → ℝ => ∑ y, (V y : ℂ) * a y).aestronglyMeasurable
  refine (eLpNorm_mono_real (g := fun V : Site n → ℝ =>
    ‖∑ y, (a y).re * V y‖ + ‖∑ y, (a y).im * V y‖) hm.norm fun V => ?_).trans ?_
  · rw [norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, ← hre V, ← him V]
    exact Complex.norm_le_abs_re_add_abs_im _
  · refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hr)).trans ?_
    rw [eLpNorm_norm _ (by fun_prop : Continuous fun V : Site n → ℝ =>
        ∑ y, (a y).re * V y).aestronglyMeasurable,
      eLpNorm_norm _ (by fun_prop : Continuous fun V : Site n → ℝ =>
        ∑ y, (a y).im * V y).aestronglyMeasurable]
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg _ (by ring)

/-! ### Differences and the bound on a block -/

/-- The character is multiplicative in the site, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_phase_add (p x y : Site n) :
    Anderson2D.Fourier.phase n p (x + y) =
      Anderson2D.Fourier.phase n p x * Anderson2D.Fourier.phase n p y := by
  simp only [Anderson2D.Fourier.phase, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

/-- A difference of a weighted trigonometric sum is the sum with another weight, proof of Lemma 32
[tube:elim]. -/
private theorem trunc_diff (w : Site n → ℂ) (V : Site n → ℝ) (m : ℕ) (z u : Site n) :
    (m : ℂ) * ((∑ p, w p * tubeXi V p * Anderson2D.Fourier.phase n p (z + u)) -
        ∑ p, w p * tubeXi V p * Anderson2D.Fourier.phase n p z) =
      ∑ p, ((m : ℂ) * (Anderson2D.Fourier.phase n p u - 1) * w p) * tubeXi V p *
        Anderson2D.Fourier.phase n p z := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [trunc_phase_add]
  ring

/-- The factor of a difference, scaled by the side `m` of a block, on the frequencies
`|k| ≤ 8 · 2^j`, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_factor {j m : ℕ} (hm : m * 2 ^ j ≤ n) (a : ZMod n)
    (ha : a.valMinAbs.natAbs ≤ 8 * 2 ^ j) :
    ‖(m : ℂ) * (ZMod.stdAddChar a - 1)‖ ≤ 16 * Real.pi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 : (ZMod.stdAddChar a : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * a.valMinAbs / n : ℝ) : ℂ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs a]
    rw [ZMod.stdAddChar_coe]
    refine congrArg _ ?_
    push_cast
    ring
  have h2 : ‖(ZMod.stdAddChar a : ℂ) - 1‖ ≤ 2 * Real.pi * (8 * 2 ^ j) / n := by
    rw [h1]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    have h3 : |(a.valMinAbs : ℝ)| ≤ 8 * 2 ^ j := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast ha
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos hn]
    gcongr
  have h4 : (m : ℝ) * 2 ^ j ≤ n := by exact_mod_cast hm
  rw [norm_mul, Complex.norm_natCast]
  calc (m : ℝ) * ‖(ZMod.stdAddChar a : ℂ) - 1‖
      ≤ m * (2 * Real.pi * (8 * 2 ^ j) / n) := by gcongr
    _ = 16 * Real.pi * (m * 2 ^ j) / n := by ring
    _ ≤ 16 * Real.pi * n / n := by gcongr
    _ = 16 * Real.pi := by field_simp

/-- A value on an interval of length `m` against the means of the function and of its difference,
proof of Lemma 32 [tube:elim]. -/
private theorem trunc_interval (f : ℕ → ℂ) {m i₀ : ℕ} (h : i₀ < m) :
    (m : ℝ) * ‖f i₀‖ ≤ ∑ i ∈ Finset.range m, (‖f i‖ + ‖(m : ℂ) * (f (i + 1) - f i)‖) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ l ∈ Finset.range m, ‖f (l + 1) - f l‖ := ⟨_, rfl⟩
  have h1 : ∀ a b, a ≤ b → b < m → dist (f a) (f b) ≤ D := by
    intro a b hab hb
    refine (dist_le_Ico_sum_dist f hab).trans ?_
    simp only [dist_eq_norm', hD]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => norm_nonneg _
    have := (Finset.mem_Ico.1 hl).2
    exact Finset.mem_range.2 (by omega)
  have h2 : ∀ i < m, ‖f i₀‖ ≤ ‖f i‖ + D := by
    intro i hi
    have h3 : dist (f i₀) (f i) ≤ D := by
      rcases le_total i₀ i with h4 | h4
      · exact h1 _ _ h4 hi
      · rw [dist_comm]
        exact h1 _ _ h4 h
    rw [dist_eq_norm] at h3
    have := norm_sub_norm_le (f i₀) (f i)
    linarith
  have h5 := Finset.sum_le_sum (s := Finset.range m) fun i hi => h2 i (Finset.mem_range.1 hi)
  rw [Finset.sum_add_distrib] at h5 ⊢
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
  refine h5.trans (le_of_eq ?_)
  simp only [norm_mul, Complex.norm_natCast, ← Finset.mul_sum, hD]

/-- A value on a square of side `m` against the means of the function and of its first and mixed
differences, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_square (h : ℕ → ℕ → ℂ) {m i₀ k₀ : ℕ} (hi : i₀ < m) (hk : k₀ < m) :
    (m : ℝ) ^ 2 * ‖h i₀ k₀‖ ≤ ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m,
      (‖h i k‖ + ‖(m : ℂ) * (h (i + 1) k - h i k)‖ + ‖(m : ℂ) * (h i (k + 1) - h i k)‖ +
        ‖(m : ℂ) * ((m : ℂ) * (h (i + 1) (k + 1) - h i (k + 1)) -
          (m : ℂ) * (h (i + 1) k - h i k))‖) := by
  have h1 := mul_le_mul_of_nonneg_left (trunc_interval (fun i => h i k₀) hi)
    (Nat.cast_nonneg (α := ℝ) m)
  rw [← mul_assoc, ← sq, Finset.mul_sum] at h1
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  have h2 := trunc_interval (fun k => h i k) hk
  have h3 := trunc_interval (fun k => (m : ℂ) * (h (i + 1) k - h i k)) hk
  rw [mul_add]
  refine (add_le_add h2 h3).trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The truncated multiplier as a weighted trigonometric sum, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_eq (j : ℕ) (V : Site n → ℝ) (x : Site n) :
    tubeTrunc j V x = ‖∑ p, (if lattice_shell p ≤ 8 * 2 ^ j then (1 : ℂ) else 0) * tubeXi V p *
      Anderson2D.Fourier.phase n p x‖ := by
  unfold tubeTrunc
  refine congrArg norm (Finset.sum_congr rfl fun p _ => ?_)
  split_ifs <;> simp

/-- On a block of side `m ≤ n / 2^j` the truncated multiplier is bounded by one function of the
array whose moment of order `r` is at most a constant times `√r 2^j`, proof of Lemma 32
[tube:elim]. -/
private theorem trunc_block {j m : ℕ} (hm : m * 2 ^ j ≤ n) (a : Site n) {r : ℝ} (hr : 1 ≤ r) :
    ∃ F : (Site n → ℝ) → ℝ,
      (∀ V, ∀ i₀ < m, ∀ k₀ < m,
        (m : ℝ) ^ 2 * tubeTrunc j V (a + ((i₀ : ZMod n), (k₀ : ZMod n))) ≤ F V) ∧
      eLpNorm F (ENNReal.ofReal r) (noiseLaw n) ≤
        ENNReal.ofReal ((m : ℝ) ^ 2 * (272 * (16 * Real.pi) ^ 2 * Real.sqrt r * 2 ^ j)) := by
  let w : Site n → ℂ := fun p => if lattice_shell p ≤ 8 * 2 ^ j then 1 else 0
  let d : Site n → (Site n → ℂ) → Site n → ℂ := fun u v p =>
    (m : ℂ) * (Anderson2D.Fourier.phase n p u - 1) * v p
  let W : Fin 4 → Site n → ℂ := ![w, d (1, 0) w, d (0, 1) w, d (0, 1) (d (1, 0) w)]
  let G : (Site n → ℂ) → (Site n → ℝ) → Site n → ℂ := fun v V z =>
    ∑ p, v p * tubeXi V p * Anderson2D.Fourier.phase n p z
  refine ⟨fun V => ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ e : Fin 4,
    ‖G (W e) V (a + ((i : ZMod n), (k : ZMod n)))‖, fun V i₀ hi k₀ hk => ?_, ?_⟩
  · have s1 : ∀ (i k : ℕ) (v : Site n → ℂ),
        (m : ℂ) * (G v V (a + (((i + 1 : ℕ) : ZMod n), (k : ZMod n))) -
          G v V (a + ((i : ZMod n), (k : ZMod n)))) =
          G (d (1, 0) v) V (a + ((i : ZMod n), (k : ZMod n))) := by
      intro i k v
      have e : a + (((i + 1 : ℕ) : ZMod n), (k : ZMod n)) =
          a + ((i : ZMod n), (k : ZMod n)) + (1, 0) := by
        rw [add_assoc]
        refine congrArg (a + ·) ?_
        rw [Prod.mk_add_mk, add_zero, Nat.cast_add_one]
      rw [e]
      exact trunc_diff v V m _ (1, 0)
    have s2 : ∀ (i k : ℕ) (v : Site n → ℂ),
        (m : ℂ) * (G v V (a + ((i : ZMod n), ((k + 1 : ℕ) : ZMod n))) -
          G v V (a + ((i : ZMod n), (k : ZMod n)))) =
          G (d (0, 1) v) V (a + ((i : ZMod n), (k : ZMod n))) := by
      intro i k v
      have e : a + ((i : ZMod n), ((k + 1 : ℕ) : ZMod n)) =
          a + ((i : ZMod n), (k : ZMod n)) + (0, 1) := by
        rw [add_assoc]
        refine congrArg (a + ·) ?_
        rw [Prod.mk_add_mk, add_zero, Nat.cast_add_one]
      rw [e]
      exact trunc_diff v V m _ (0, 1)
    have h := trunc_square (fun i k => G w V (a + ((i : ZMod n), (k : ZMod n)))) hi hk
    simp only [s1, s2] at h
    have hT : tubeTrunc j V (a + ((i₀ : ZMod n), (k₀ : ZMod n))) =
        ‖G w V (a + ((i₀ : ZMod n), (k₀ : ZMod n)))‖ := trunc_eq j V _
    rw [hT]
    refine h.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_four]
    simp only [W, Matrix.cons_val]
  · have hW : ∀ (e : Fin 4) (p : Site n),
        ‖W e p‖ ≤ if lattice_shell p ≤ 8 * 2 ^ j then (16 * Real.pi) ^ 2 else 0 := by
      intro e p
      have hD : (1 : ℝ) ≤ 16 * Real.pi := by linarith [Real.pi_gt_three]
      by_cases hp : lattice_shell p ≤ 8 * 2 ^ j
      · have hw : w p = 1 := ite_eq_left hp
        have h1 : ‖(m : ℂ) * (Anderson2D.Fourier.phase n p (1, 0) - 1)‖ ≤ 16 * Real.pi := by
          have e1 : Anderson2D.Fourier.phase n p (1, 0) = ZMod.stdAddChar p.1 := by
            simp [Anderson2D.Fourier.phase]
          rw [e1]
          exact trunc_factor hm _ ((le_max_left _ _).trans hp)
        have h2 : ‖(m : ℂ) * (Anderson2D.Fourier.phase n p (0, 1) - 1)‖ ≤ 16 * Real.pi := by
          have e2 : Anderson2D.Fourier.phase n p (0, 1) = ZMod.stdAddChar p.2 := by
            simp [Anderson2D.Fourier.phase]
          rw [e2]
          exact trunc_factor hm _ ((le_max_right _ _).trans hp)
        rw [ite_eq_left hp]
        have hD2 : 16 * Real.pi ≤ (16 * Real.pi) ^ 2 := le_self_pow₀ hD two_ne_zero
        fin_cases e
        · change ‖w p‖ ≤ _
          rw [hw, norm_one]
          exact hD.trans hD2
        · change ‖(m : ℂ) * (Anderson2D.Fourier.phase n p (1, 0) - 1) * w p‖ ≤ _
          rw [hw, mul_one]
          exact h1.trans hD2
        · change ‖(m : ℂ) * (Anderson2D.Fourier.phase n p (0, 1) - 1) * w p‖ ≤ _
          rw [hw, mul_one]
          exact h2.trans hD2
        · change ‖(m : ℂ) * (Anderson2D.Fourier.phase n p (0, 1) - 1) *
            ((m : ℂ) * (Anderson2D.Fourier.phase n p (1, 0) - 1) * w p)‖ ≤ _
          rw [hw, mul_one, norm_mul, sq]
          exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      · have hw : w p = 0 := ite_eq_right hp
        have h0 : W e p = 0 := by
          fin_cases e
          · change w p = 0
            exact hw
          · change (m : ℂ) * (Anderson2D.Fourier.phase n p (1, 0) - 1) * w p = 0
            rw [hw, mul_zero]
          · change (m : ℂ) * (Anderson2D.Fourier.phase n p (0, 1) - 1) * w p = 0
            rw [hw, mul_zero]
          · change (m : ℂ) * (Anderson2D.Fourier.phase n p (0, 1) - 1) *
              ((m : ℂ) * (Anderson2D.Fourier.phase n p (1, 0) - 1) * w p) = 0
            rw [hw, mul_zero, mul_zero]
        rw [h0, norm_zero, ite_eq_right hp]
    have h1 : ∀ (e : Fin 4) (z : Site n),
        eLpNorm (fun V => ‖G (W e) V z‖) (ENNReal.ofReal r) (noiseLaw n) ≤
          ENNReal.ofReal (68 * (16 * Real.pi) ^ 2 * Real.sqrt r * 2 ^ j) := by
      intro e z
      refine (trunc_moment (W e) z hr).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 := trunc_sqrt_le (W e) j (B := (16 * Real.pi) ^ 2) (by positivity) (hW e)
      calc 4 * Real.sqrt r * Real.sqrt (∑ p, ‖W e p‖ ^ 2)
          ≤ 4 * Real.sqrt r * (17 * 2 ^ j * (16 * Real.pi) ^ 2) := by gcongr
        _ = 68 * (16 * Real.pi) ^ 2 * Real.sqrt r * 2 ^ j := by ring
    have h3 : (fun V => ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ e : Fin 4,
          ‖G (W e) V (a + ((i : ZMod n), (k : ZMod n)))‖) =
        ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ e : Fin 4,
          fun V => ‖G (W e) V (a + ((i : ZMod n), (k : ZMod n)))‖ := by
      funext V
      simp only [Finset.sum_apply]
    have hr1 : (1 : ENNReal) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
    rw [h3]
    calc _ ≤ ∑ _i ∈ Finset.range m, ∑ _k ∈ Finset.range m, ∑ _e : Fin 4,
          ENNReal.ofReal (68 * (16 * Real.pi) ^ 2 * Real.sqrt r * 2 ^ j) := by
          refine (eLpNorm_sum_le hr1).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (eLpNorm_sum_le hr1).trans (Finset.sum_le_sum fun k _ => ?_)
          exact (eLpNorm_sum_le hr1).trans (Finset.sum_le_sum fun e _ => h1 e _)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_nsmul]
          refine congrArg _ ?_
          simp only [nsmul_eq_mul]
          push_cast
          ring

/-! ### The tail on one block -/

/-- Markov's inequality at the order `s²` for a function whose moment of that order is at most
`M s`, proof of Lemma 32 [tube:elim]. -/
private theorem trunc_markov {F : (Site n → ℝ) → ℝ} {M s : ℝ} (hM : 0 < M) (hs : 1 ≤ s)
    (hF : eLpNorm F (ENNReal.ofReal (s ^ 2)) (noiseLaw n) ≤ ENNReal.ofReal (M * s)) :
    noiseLaw n {V | Real.exp 1 * (M * s) ≤ F V} ≤ ENNReal.ofReal (Real.exp (-s ^ 2)) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hMs : 0 < M * s := mul_pos hM (by linarith)
  have h := mul_meas_ge_le_pow_eLpNorm' (noiseLaw n) (p := ENNReal.ofReal (s ^ 2)) (f := F)
    (ENNReal.ofReal_pos.2 hs2).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal (Real.exp 1 * (M * s)))
  rw [ENNReal.toReal_ofReal hs2.le, ENNReal.ofReal_mul (Real.exp_pos 1).le,
    ENNReal.mul_rpow_of_nonneg _ _ hs2.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos 1),
    Real.exp_one_rpow] at h
  have hX0 : ENNReal.ofReal (M * s) ^ (s ^ 2) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hMs) ENNReal.ofReal_ne_top).ne'
  have hXt : ENNReal.ofReal (M * s) ^ (s ^ 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs2.le ENNReal.ofReal_ne_top
  have h1 := h.trans (ENNReal.rpow_le_rpow hF hs2.le)
  rw [mul_comm (ENNReal.ofReal (Real.exp (s ^ 2))), mul_assoc] at h1
  have h2 : ENNReal.ofReal (Real.exp (s ^ 2)) * noiseLaw n
      {V | ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (M * s) ≤ ‖F V‖ₑ} ≤ 1 :=
    (ENNReal.mul_le_mul_iff_right hX0 hXt).1 (h1.trans_eq (mul_one _).symm)
  rw [mul_comm, ← ENNReal.le_inv_iff_mul_le,
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg] at h2
  refine (measure_mono fun V hV => ?_).trans h2
  have hV' : Real.exp 1 * (M * s) ≤ F V := hV
  change ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (M * s) ≤ ‖F V‖ₑ
  rw [← ENNReal.ofReal_mul (Real.exp_pos 1).le, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hV'.trans (le_abs_self _))

/-- The blocks of side `n / 2^j`, at most `2^(j+1)` in each direction, cover the circle, proof of
Lemma 32 [tube:elim]. -/
private theorem trunc_cover {j : ℕ} (hj : j ≤ Nat.log 2 n) (x : ZMod n) :
    ∃ i < 2 ^ (j + 1), ∃ i₀ < n / 2 ^ j,
      x = ((i * (n / 2 ^ j) : ℕ) : ZMod n) + (i₀ : ZMod n) := by
  have hn : 2 ^ j ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 (NeZero.ne n))
  have hm1 : 0 < n / 2 ^ j := Nat.div_pos hn (by positivity)
  have h1 : n < 2 ^ (j + 1) * (n / 2 ^ j) := by
    have h2 := Nat.lt_mul_div_succ n (show 0 < 2 ^ j by positivity)
    have h3 : 2 ^ j * (n / 2 ^ j + 1) ≤ 2 ^ j * (2 * (n / 2 ^ j)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ, mul_assoc]
    omega
  refine ⟨x.val / (n / 2 ^ j), (Nat.div_lt_iff_lt_mul hm1).2 ((ZMod.val_lt x).trans h1),
    x.val % (n / 2 ^ j), Nat.mod_lt _ hm1, ?_⟩
  rw [← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]

/-- The tail of the truncated multiplier of scale `j` on one block of side `n / 2^j`, proof of
Lemma 32 [tube:elim]. -/
private theorem trunc_block_tail {j : ℕ} (hj : j ≤ Nat.log 2 n) (a : Site n) {t s : ℝ}
    (hs : 1 ≤ s) (ht : t * (1 + j) = Real.exp 1 * (272 * (16 * Real.pi) ^ 2) * s) :
    noiseLaw n {V | ∃ i₀ < n / 2 ^ j, ∃ k₀ < n / 2 ^ j,
        t * ((1 + j) * 2 ^ j) < tubeTrunc j V (a + ((i₀ : ZMod n), (k₀ : ZMod n)))} ≤
      ENNReal.ofReal (Real.exp (-s ^ 2)) := by
  have hn : 2 ^ j ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) hj).trans (Nat.pow_log_le_self 2 (NeZero.ne n))
  have hm1 : 0 < n / 2 ^ j := Nat.div_pos hn (by positivity)
  obtain ⟨F, hF, hL⟩ := trunc_block (Nat.div_mul_le_self n (2 ^ j)) a (r := s ^ 2)
    (one_le_pow₀ hs)
  have hmR : (0 : ℝ) < ((n / 2 ^ j : ℕ) : ℝ) := Nat.cast_pos.2 hm1
  have hM : (0 : ℝ) < ((n / 2 ^ j : ℕ) : ℝ) ^ 2 * (272 * (16 * Real.pi) ^ 2 * 2 ^ j) := by
    positivity
  have hL' : eLpNorm F (ENNReal.ofReal (s ^ 2)) (noiseLaw n) ≤ ENNReal.ofReal
      (((n / 2 ^ j : ℕ) : ℝ) ^ 2 * (272 * (16 * Real.pi) ^ 2 * 2 ^ j) * s) := by
    refine hL.trans (le_of_eq (congrArg _ ?_))
    rw [Real.sqrt_sq (by linarith)]
    ring
  refine (measure_mono fun V hV => ?_).trans (trunc_markov hM hs hL')
  obtain ⟨i₀, hi, k₀, hk, hlt⟩ := hV
  change _ ≤ F V
  refine le_trans ?_ (hF V i₀ hi k₀ hk)
  have e : Real.exp 1 * (((n / 2 ^ j : ℕ) : ℝ) ^ 2 * (272 * (16 * Real.pi) ^ 2 * 2 ^ j) * s) =
      ((n / 2 ^ j : ℕ) : ℝ) ^ 2 * (t * ((1 + j) * 2 ^ j)) := by
    linear_combination -(((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 2 ^ j) * ht
  rw [e]
  exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)

end

/-- `P(B₁ > t) ≤ C e^{-c t²}`, proof of Lemma 32 [tube:elim]. -/
theorem tubeSupOne_tail : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℝ), 0 ≤ t →
    noiseLaw n {V | t < tubeSupOne V} ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ 2)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp 1 * (272 * (16 * Real.pi) ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    positivity
  refine ⟨(E ^ 2)⁻¹ / 2, Real.exp 2, by positivity, Real.exp_pos _, fun n _ t ht => ?_⟩
  have hexp : -((E ^ 2)⁻¹ / 2) * t ^ 2 = -((t / E) ^ 2 / 2) := by
    rw [div_pow]
    ring
  rw [hexp, ← Real.exp_add]
  by_cases h2 : t < 2 * E
  · have : IsProbabilityMeasure (noiseLaw n) := by
      unfold noiseLaw
      infer_instance
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have h3 : t / E ≤ 2 := by
      rw [div_le_iff₀ hE0]
      linarith
    have h4 : 0 ≤ t / E := by positivity
    nlinarith
  rw [not_lt] at h2
  have ht2 : 2 ≤ t / E := by
    rw [le_div_iff₀ hE0]
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (t / E) ^ 2 := ⟨_, rfl⟩
  have hy4 : 4 ≤ y := by
    rw [hy]
    nlinarith
  rw [← hy]
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 4 * Real.exp (-y) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by
    rw [hz]
    positivity
  have he4 : 16 ≤ Real.exp 4 := by
    have h1 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by
      gcongr
      linarith [Real.exp_one_gt_d9]
    rw [Real.exp_one_pow] at h1
    norm_num at h1
    exact h1
  have hz2 : z ≤ 1 / 2 := by
    have h1 : Real.exp (-y) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-4) ≤ 16⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) he4
    linarith
  -- the blocks of each scale
  have hsub : {V : Site n → ℝ | t < tubeSupOne V} ⊆ ⋃ j ∈ Finset.range (Nat.log 2 n + 1),
      ⋃ q ∈ Finset.range (2 ^ (j + 1)) ×ˢ Finset.range (2 ^ (j + 1)),
        {V | ∃ i₀ < n / 2 ^ j, ∃ k₀ < n / 2 ^ j, t * ((1 + j) * 2 ^ j) < tubeTrunc j V
          ((((q.1 * (n / 2 ^ j) : ℕ) : ZMod n), ((q.2 * (n / 2 ^ j) : ℕ) : ZMod n)) +
            ((i₀ : ZMod n), (k₀ : ZMod n)))} := by
    intro V hV
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show t < ⨆ i : Fin (Nat.log 2 n + 1) × Site n,
      tubeTrunc i.1 V i.2 / ((1 + (i.1 : ℝ)) * 2 ^ (i.1 : ℕ)) from hV)
    obtain ⟨⟨j, hj⟩, x⟩ := i
    have hjn : j ≤ Nat.log 2 n := by omega
    rw [lt_div_iff₀ (by positivity)] at hi
    obtain ⟨a, ha, i₀, hi₀, h1⟩ := trunc_cover hjn x.1
    obtain ⟨b, hb, k₀, hk₀, h3⟩ := trunc_cover hjn x.2
    simp only [Set.mem_iUnion]
    refine ⟨j, Finset.mem_range.2 hj, (a, b),
      Finset.mem_product.2 ⟨Finset.mem_range.2 ha, Finset.mem_range.2 hb⟩, i₀, hi₀, k₀, hk₀, ?_⟩
    have hx : x = ((((a * (n / 2 ^ j) : ℕ) : ZMod n), ((b * (n / 2 ^ j) : ℕ) : ZMod n)) +
        ((i₀ : ZMod n), (k₀ : ZMod n))) := Prod.ext h1 h3
    rw [hx] at hi
    exact hi
  have hscale : ∀ j ∈ Finset.range (Nat.log 2 n + 1),
      noiseLaw n (⋃ q ∈ Finset.range (2 ^ (j + 1)) ×ˢ Finset.range (2 ^ (j + 1)),
        {V | ∃ i₀ < n / 2 ^ j, ∃ k₀ < n / 2 ^ j, t * ((1 + j) * 2 ^ j) < tubeTrunc j V
          ((((q.1 * (n / 2 ^ j) : ℕ) : ZMod n), ((q.2 * (n / 2 ^ j) : ℕ) : ZMod n)) +
            ((i₀ : ZMod n), (k₀ : ZMod n)))}) ≤ ENNReal.ofReal (z ^ (j + 1)) := by
    intro j hj
    have hjn : j ≤ Nat.log 2 n := by
      have := Finset.mem_range.1 hj
      omega
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hs1 : 1 ≤ t / E * (1 + j) := by nlinarith
    have hs : t * (1 + j) =
        Real.exp 1 * (272 * (16 * Real.pi) ^ 2) * (t / E * (1 + j)) := by
      rw [← hE]
      field_simp
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun q _ => trunc_block_tail hjn _ hs1 hs).trans ?_)
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((Finset.range (2 ^ (j + 1)) ×ˢ Finset.range (2 ^ (j + 1))).card : ℕ) : ℝ) =
        4 ^ (j + 1) := by
      rw [Finset.card_product, Finset.card_range, ← mul_pow]
      norm_num
    have h1 : Real.exp (-(t / E * (1 + j)) ^ 2) ≤ Real.exp (-y) ^ (j + 1) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      rw [mul_pow, ← hy]
      push_cast
      have h3 : 0 ≤ y * ((j : ℝ) * (1 + j)) := mul_nonneg (by linarith) (by positivity)
      linarith
    rw [hcard, hz, mul_pow (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 ^ (j + 1))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hscale).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => pow_nonneg hz0 _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ j ∈ Finset.range (Nat.log 2 n + 1), z ^ (j + 1) ≤ z * 2 := by
    simp only [pow_succ', ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hz0
    exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hz0 hz2 j).trans
      (sum_geometric_two_le _)
  refine h1.trans ?_
  have h3 : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]
    exact congrArg _ (by ring)
  have h4 : 8 * Real.exp (-(y / 2)) ≤ Real.exp 2 := by
    have h5 : Real.exp (-(y / 2)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h6 : 8 * Real.exp (-2) ≤ Real.exp 2 := by
      have h7 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← h7]
      linarith
    linarith
  rw [hz, h3, Real.exp_add]
  have h8 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(y / 2))).le
  linarith

/-- An increment of the array of norm at most one changes `B₁` by at most a constant, proof of
Lemma 32 [tube:elim]. -/
theorem tubeSupOne_shift : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (V δ : Site n → ℝ),
    ∑ x, δ x ^ 2 ≤ 1 → tubeSupOne (fun x => V x + δ x) ≤ tubeSupOne V + C := by
  refine ⟨17, by norm_num, fun n _ V δ hδ => ?_⟩
  refine ciSup_le fun i => ?_
  have h1 : tubeTrunc i.1 V i.2 / ((1 + (i.1 : ℝ)) * 2 ^ (i.1 : ℕ)) ≤ tubeSupOne V :=
    le_ciSup (f := fun i : Fin (Nat.log 2 n + 1) × Site n =>
      tubeTrunc i.1 V i.2 / ((1 + (i.1 : ℝ)) * 2 ^ (i.1 : ℕ))) (Set.finite_range _).bddAbove i
  obtain ⟨⟨j, hj⟩, x⟩ := i
  dsimp only at h1 ⊢
  have hd : (0 : ℝ) < (1 + (j : ℝ)) * 2 ^ j := by positivity
  have hxi : ∀ p, tubeXi (fun x => V x + δ x) p = tubeXi V p + tubeXi δ p := by
    intro p
    rw [trunc_xi_sum (fun x => V x + δ x), trunc_xi_sum V, trunc_xi_sum δ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  have h2 : tubeTrunc j (fun x => V x + δ x) x ≤ tubeTrunc j V x + tubeTrunc j δ x := by
    simp only [trunc_eq]
    refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hxi]
    ring
  have h3 : tubeTrunc j δ x ≤ 17 * 2 ^ j := by
    rw [trunc_eq]
    refine (trunc_norm_le _ δ x).trans ?_
    have h4 := trunc_sqrt_le (fun p : Site n => if lattice_shell p ≤ 8 * 2 ^ j then (1 : ℂ) else 0)
      j zero_le_one fun p => by split_ifs <;> simp
    have h5 : Real.sqrt (∑ x, δ x ^ 2) ≤ 1 := Real.sqrt_le_one.2 hδ
    refine (mul_le_mul h4 h5 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    ring
  have h6 : (17 : ℝ) * 2 ^ j ≤ 17 * ((1 + j) * 2 ^ j) := by
    have : (0 : ℝ) ≤ j * 2 ^ j := by positivity
    linarith
  rw [div_le_iff₀ hd] at h1 ⊢
  linarith

/-- Parseval on the truncated multiplier: its coefficients have norm at most `B₁ (1 + j) 2^j`,
proof of Lemma 32 [tube:elim]. -/
theorem tubeSupOne_sq (n : ℕ) [NeZero n] (V : Site n → ℝ) {j : ℕ} (hj : j ≤ Nat.log 2 n) :
    (∑ p : Site n, if lattice_shell p ≤ 8 * 2 ^ j then ‖tubeXi V p‖ ^ 2 else 0) ≤
      (tubeSupOne V * ((1 + j) * 2 ^ j)) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : Site n → ℂ,
      ∀ p, c p = if lattice_shell p ≤ 8 * 2 ^ j then tubeXi V p else 0 := ⟨_, fun _ => rfl⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hT : ∀ x, tubeTrunc j V x ≤ tubeSupOne V * ((1 + j) * 2 ^ j) := by
    intro x
    have hd : (0 : ℝ) < (1 + (j : ℝ)) * 2 ^ j := by positivity
    have h1 : tubeTrunc j V x / ((1 + (j : ℝ)) * 2 ^ j) ≤ tubeSupOne V :=
      le_ciSup (f := fun i : Fin (Nat.log 2 n + 1) × Site n =>
        tubeTrunc i.1 V i.2 / ((1 + (i.1 : ℝ)) * 2 ^ (i.1 : ℕ))) (Set.finite_range _).bddAbove
        (⟨j, by omega⟩, x)
    rwa [div_le_iff₀ hd] at h1
  have hinv : ∀ x, ‖tubeInv c x‖ = (n : ℝ)⁻¹ * tubeTrunc j V x := by
    intro x
    rw [tubeInv, norm_mul, norm_inv, Complex.norm_natCast, tubeTrunc]
    simp only [hc]
  have hpar : ∑ p, ‖c p‖ ^ 2 = ∑ x, ‖tubeInv c x‖ ^ 2 := by
    have h := (tubeHat_inv (tubeInv c)).2.2
    rwa [(tubeHat_inv c).2.1] at h
  have h1 : ∀ p, (if lattice_shell p ≤ 8 * 2 ^ j then ‖tubeXi V p‖ ^ 2 else 0) = ‖c p‖ ^ 2 := by
    intro p
    rw [hc]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun p _ => h1 p, hpar]
  calc ∑ x, ‖tubeInv c x‖ ^ 2
      ≤ ∑ _x : Site n, ((n : ℝ)⁻¹ * (tubeSupOne V * ((1 + j) * 2 ^ j))) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hinv]
        have h0 : 0 ≤ tubeTrunc j V x := norm_nonneg _
        gcongr
        exact hT x
    _ = (tubeSupOne V * ((1 + j) * 2 ^ j)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        field_simp

end AndersonEdge
