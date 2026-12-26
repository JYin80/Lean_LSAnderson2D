module

public import AndersonEdge.Form.LocalForm
public import AndersonEdge.Form.Sobolev
public import AndersonEdge.Support.Band

/-!
# The local form on a periodic grid with a scalar offset

A deterministic estimate, §71.2 [ss:support:2]: if the field is small in `C^{3/4}` and the square of
its gradient minus a number `E` is a sum of products that are small in the pairing with
`e^{2Y} |w|²`, then the form of `K_h - (c_h - E)` in the gauge is close to the free form. The
estimate passes to the squares of the plane.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace AndersonEdge

variable {N : ℕ} [NeZero N]

/-- (71.3) [disp:support:3] on the periodic grid of scaled side `N h`, with offset `b`; the norms
are the normalized norms of the grid. -/
def GridForm (h ε b : ℝ) (V : Site N → ℝ) : Prop :=
  ∃ Y : Site N → ℝ, (∀ x, |Y x| ≤ ε) ∧ ∀ w : Site N → ℂ,
    |(((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (Y x) : ℂ) * w x) *
        (meshK h 0 V).mulVec (fun y => (Real.exp (Y y) : ℂ) * w y) x).re -
      b * (((N : ℝ) ^ 2)⁻¹ * ∑ x, Real.exp (2 * Y x) * ‖w x‖ ^ 2) -
        ((N * h) ^ 2)⁻¹ * gridEnergy w| ≤
      ε * (((N * h) ^ 2)⁻¹ * gridEnergy w + gridMass w)

/-! ### The pairing with `|w|²` -/

omit [NeZero N] in
/-- The Hölder norm of a real function read in `ℂ` is its Hölder norm, §3.2 [ext:2.2]. -/
private lemma grid_holder_ofReal (f : Site N → ℝ) :
    holderNorm (3 / 4) (fun x => ((f x : ℝ) : ℂ)) = holderNorm (3 / 4) f := by
  unfold holderNorm holderSemi
  simp only [← Complex.ofReal_sub, Complex.norm_real]

/-- The pairing of a product with `|w|²`, by the duality of `H^{1/4}` and `H^{-1/4}` of
(8.10) [disp:proxy:10]. -/
theorem pair_small : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (g f : Site N → ℝ) (w : Site N → ℂ),
    |((N : ℝ) ^ 2)⁻¹ * ∑ x, g x * f x * ‖w x‖ ^ 2| ≤ C * holderNorm (3 / 4) g *
      Real.sqrt (sobSq (-(1 / 4)) fun x => ((f x : ℝ) : ℂ)) * (gridEnergy w + gridMass w) := by
  obtain ⟨C, hC, H⟩ := sobSq_mul_le
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun N _ g f w => ?_⟩
  have hg0 : 0 ≤ holderNorm (3 / 4) g :=
    (norm_nonneg _).trans (holderNorm_bounds (by norm_num) g 0 0).1
  have s0 : 0 ≤ sobSq 1 w := by
    unfold sobSq freqSq
    positivity
  have s1 : sobSq (3 / 4) w ≤ sobSq 1 w := by
    unfold sobSq
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num)
    unfold freqSq
    nlinarith [sq_nonneg (k.1.valMinAbs : ℝ), sq_nonneg (k.2.valMinAbs : ℝ)]
  have s34 : 0 ≤ sobSq (3 / 4) w := by
    unfold sobSq freqSq
    positivity
  have h1 := H N (fun x => ((g x : ℝ) : ℂ)) w w
  rw [grid_holder_ofReal] at h1
  have h2 : Real.sqrt (sobSq (1 / 4) fun x => ((g x : ℝ) : ℂ) * star (w x) * w x) ≤
      Real.sqrt C * holderNorm (3 / 4) g * sobSq 1 w := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, sq (sobSq 1 w), mul_assoc]
    gcongr
  have h3 := sobSq_duality (1 / 4) (fun x => ((f x : ℝ) : ℂ))
    fun x => ((g x : ℝ) : ℂ) * star (w x) * w x
  have e : ((((N : ℝ) ^ 2)⁻¹ * ∑ x, g x * f x * ‖w x‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ) ^ 2)⁻¹ *
      ∑ x, star (((f x : ℝ) : ℂ)) * (((g x : ℝ) : ℂ) * star (w x) * w x) := by
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [mul_assoc _ (star (w x)), Complex.star_def, Complex.conj_mul', Complex.conj_ofReal]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  refine h3.trans ?_
  calc _ ≤ Real.sqrt (sobSq (-(1 / 4)) fun x => ((f x : ℝ) : ℂ)) *
        (Real.sqrt C * holderNorm (3 / 4) g * (gridEnergy w + gridMass w)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith [sobSq_one_le w]) (by positivity)
    _ = _ := by ring

/-! ### The constant one -/

/-- The Fourier coefficients of a constant, §3.1 [ext:2.1]. -/
private lemma grid_hat_const (c : ℝ) (k : Site N) :
    gridHat (fun _ => (c : ℂ)) k = if k = 0 then (c : ℂ) else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold gridHat
  rw [← Finset.sum_mul, ← star_sum, Anderson2D.Fourier.phase_sum]
  split_ifs
  · rw [star_pow, star_natCast, inv_mul_cancel_left₀ (pow_ne_zero 2 hN)]
  · simp

omit [NeZero N] in
/-- The Hölder norm of a constant, §3.2 [ext:2.2]. -/
private lemma grid_holder_const (c : ℝ) : holderNorm (3 / 4) (fun _ : Site N => c) = |c| := by
  unfold holderNorm holderSemi
  simp

/-- The constant one in the two norms of the pairing. -/
theorem one_norms : holderNorm (3 / 4) (fun _ : Site N => (1 : ℝ)) ≤ 1 ∧
    sobSq (-(1 / 4)) (fun _ : Site N => ((1 : ℝ) : ℂ)) ≤ 1 := by
  refine ⟨by rw [grid_holder_const, abs_one], ?_⟩
  unfold sobSq
  simp only [grid_hat_const]
  rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
  simp [freqSq]

/-! ### The form in the gauge -/

/-- The exponential of a number of size at most `2 η ≤ 2`, §71.2 [ss:support:2]. -/
private lemma grid_exp {t η : ℝ} (hη : η ≤ 1) (ht : |t| ≤ 2 * η) :
    |Real.exp t - 1| ≤ 16 * η ∧ Real.exp t ≤ 8 := by
  have hη0 : 0 ≤ η := by linarith [abs_nonneg t]
  have e2 : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have h8 : Real.exp |t| ≤ 8 := (Real.exp_le_exp.2 (by linarith)).trans e2
  refine ⟨?_, (Real.exp_le_exp.2 (le_abs_self t)).trans h8⟩
  have h : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
    have a1 := Real.add_one_le_exp t
    have a2 := Real.add_one_le_exp (-t)
    have hp := Real.exp_pos t
    have hinv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add]
      simp
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.one_le_exp h0])]
      nlinarith
    · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h0])]
      nlinarith [Real.add_one_le_exp (-t)]
  calc _ ≤ |t| * Real.exp |t| := h
    _ ≤ 2 * η * 8 := mul_le_mul ht h8 (Real.exp_pos _).le (by linarith)
    _ = _ := by ring

/-- A bounded potential costs its bound times the mass, §71.2 [ss:support:2]. -/
private lemma grid_weighted_le {c : ℝ} (f : Site N → ℝ) (hf : ∀ x, |f x| ≤ c) (w : Site N → ℂ) :
    |((N : ℝ) ^ 2)⁻¹ * ∑ x, f x * ‖w x‖ ^ 2| ≤ c * gridMass w := by
  rw [abs_mul, abs_of_nonneg (by positivity), gridMass, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)) (by positivity)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w x‖)]
  exact mul_le_mul_of_nonneg_right (hf x) (sq_nonneg _)

/-- (8.3) [disp:proxy:3] minus the scalar `c_h - E` and the free form, when `Q / r² - E` is the sum
of the products `g_j f_j`. -/
private lemma grid_identity {h E : ℝ} (hh : 0 < h) (V : Site N → ℝ) {ι : Type*} [Fintype ι]
    (g f : ι → Site N → ℝ)
    (hgf : ∀ x, ((N * h) ^ 2)⁻¹ * gridQuad (massField (N * h) V) x - E = ∑ j, g j x * f j x)
    (Y : Site N → ℝ) (hY : Y = massField (N * h) V) (w : Site N → ℂ) :
    (((N : ℂ) ^ 2)⁻¹ * ∑ x, star ((Real.exp (Y x) : ℂ) * w x) *
        (meshK h 0 V).mulVec (fun y => (Real.exp (Y y) : ℂ) * w y) x).re -
      (edgeShift h - E) * (((N : ℝ) ^ 2)⁻¹ * ∑ x, Real.exp (2 * Y x) * ‖w x‖ ^ 2) -
        ((N * h) ^ 2)⁻¹ * gridEnergy w =
    ((N * h) ^ 2)⁻¹ *
        (∑ x, ((Real.exp (Y x + Y (x + (1, 0))) - 1) * ‖w (x + (1, 0)) - w x‖ ^ 2 +
          (Real.exp (Y x + Y (x + (0, 1))) - 1) * ‖w (x + (0, 1)) - w x‖ ^ 2)) -
      ((N : ℝ) ^ 2)⁻¹ * (∑ x, (Real.exp (2 * Y x) * Y x) * ‖w x‖ ^ 2) -
      ((N : ℝ) ^ 2)⁻¹ *
        (∑ x, (Real.exp (2 * Y x) * (((N * h) ^ 2)⁻¹ * gridRem Y x)) * ‖w x‖ ^ 2) -
      (∑ j, ((N : ℝ) ^ 2)⁻¹ * ∑ x, (Real.exp (2 * Y x) * g j x) * f j x * ‖w x‖ ^ 2) := by
  have h0 := congrArg Complex.re (meshForm_eq hh 0 V w w)
  unfold meshForm at h0
  rw [← hY] at h0
  rw [h0, Complex.add_re, Complex.re_ofReal_mul]
  have e1 : (gaugeEnergy Y w w).re = ∑ x, (Real.exp (Y x + Y (x + (1, 0))) *
      ‖w (x + (1, 0)) - w x‖ ^ 2 + Real.exp (Y x + Y (x + (0, 1))) *
        ‖w (x + (0, 1)) - w x‖ ^ 2) := by
    unfold gaugeEnergy
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_re]
  have e2 : (((N : ℂ) ^ 2)⁻¹ * ∑ x, ((Real.exp (2 * Y x) * (meshOffset N h - 0 - Y x -
      meshZ (N * h) V x - meshRem (N * h) V x) : ℝ) : ℂ) * (star (w x) * w x)).re =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, Real.exp (2 * Y x) * (edgeShift h - E - Y x -
        ((N * h) ^ 2)⁻¹ * gridRem Y x - ∑ j, g j x * f j x) * ‖w x‖ ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← hgf x]
    unfold meshOffset meshZ meshRem
    rw [← hY]
    ring
  rw [e1, e2]
  have e3 : ∑ j, ((N : ℝ) ^ 2)⁻¹ * ∑ x, (Real.exp (2 * Y x) * g j x) * f j x * ‖w x‖ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ x, Real.exp (2 * Y x) * (∑ j, g j x * f j x) * ‖w x‖ ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e3]
  have f1 : ∑ x, (Real.exp (Y x + Y (x + (1, 0))) * ‖w (x + (1, 0)) - w x‖ ^ 2 +
      Real.exp (Y x + Y (x + (0, 1))) * ‖w (x + (0, 1)) - w x‖ ^ 2) =
      (∑ x, ((Real.exp (Y x + Y (x + (1, 0))) - 1) * ‖w (x + (1, 0)) - w x‖ ^ 2 +
        (Real.exp (Y x + Y (x + (0, 1))) - 1) * ‖w (x + (0, 1)) - w x‖ ^ 2)) +
          gridEnergy w := by
    unfold gridEnergy
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have f2 : ∑ x, Real.exp (2 * Y x) * (edgeShift h - E - Y x - ((N * h) ^ 2)⁻¹ * gridRem Y x -
      ∑ j, g j x * f j x) * ‖w x‖ ^ 2 =
        (edgeShift h - E) * (∑ x, Real.exp (2 * Y x) * ‖w x‖ ^ 2) -
        (∑ x, Real.exp (2 * Y x) * Y x * ‖w x‖ ^ 2) -
        (∑ x, Real.exp (2 * Y x) * (((N * h) ^ 2)⁻¹ * gridRem Y x) * ‖w x‖ ^ 2) -
        (∑ x, Real.exp (2 * Y x) * (∑ j, g j x * f j x) * ‖w x‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [f1, f2]
  ring

/-- The form in the gauge, from (8.3) [disp:proxy:3] with the scalar subtracted,
§71.2 [ss:support:2]. -/
theorem gridForm_of_small : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (h E η : ℝ) (V : Site N → ℝ),
    0 < h → 1 ≤ N * h → 0 ≤ η → η ≤ 1 → (N : ℝ) ^ (-(1 / 4) : ℝ) ≤ η →
    holderNorm (3 / 4) (massField (N * h) V) ≤ η →
    ∀ (ι : Type) [Fintype ι] (g f : ι → Site N → ℝ),
      (∀ x, ((N * h) ^ 2)⁻¹ * gridQuad (massField (N * h) V) x - E = ∑ j, g j x * f j x) →
      ∑ j, holderNorm (3 / 4) (g j) *
        Real.sqrt (sobSq (-(1 / 4)) fun x => ((f j x : ℝ) : ℂ)) ≤ η →
      GridForm h (C * (N * h) ^ 2 * η) (edgeShift h - E) V := by
  obtain ⟨C, hC, H1⟩ := pair_small
  refine ⟨72 + 24 * C, by linarith, fun N _ h E η V hh hr hη hη1 hNη hY ι _ g f hgf hsum => ?_⟩
  set r : ℝ := N * h with hrd
  set Y := massField r V with hYd
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hb := fun x => holderNorm_bounds (α := 3 / 4) (by norm_num) Y x x
  have Yb : ∀ x, |Y x| ≤ η := fun x => (hb x).1.trans hY
  have Ys : holderSemi (3 / 4) Y ≤ η := (hb 0).2.2.2.trans hY
  have Ys0 : 0 ≤ holderSemi (3 / 4) Y := (hb 0).2.2.1
  have Yg : gridSup Y ≤ η := ciSup_le Yb
  have ex : ∀ x, |Real.exp (2 * Y x) - 1| ≤ 16 * η ∧ Real.exp (2 * Y x) ≤ 8 := fun x =>
    grid_exp hη1 (by
      rw [abs_mul, abs_two]
      linarith [Yb x])
  have hsup : Real.exp (2 * gridSup Y) ≤ 8 := by
    have g0 : 0 ≤ gridSup Y := Real.iSup_nonneg fun x => abs_nonneg _
    exact (grid_exp hη1 (by
      rw [abs_of_nonneg (by linarith)]
      linarith)).2
  refine ⟨Y, fun x => (Yb x).trans ?_, fun w => ?_⟩
  · have : 1 ≤ (72 + 24 * C) * r ^ 2 := by nlinarith
    exact le_mul_of_one_le_left hη this
  have E0 : 0 ≤ gridEnergy w := by
    unfold gridEnergy
    positivity
  have M0 : 0 ≤ gridMass w := by
    unfold gridMass
    positivity
  have key := grid_identity hh V g f hgf Y hYd w
  rw [← hrd] at key
  rw [key]
  -- the four bounds
  have b1 : |(r ^ 2)⁻¹ * ∑ x, ((Real.exp (Y x + Y (x + (1, 0))) - 1) * ‖w (x + (1, 0)) - w x‖ ^ 2 +
        (Real.exp (Y x + Y (x + (0, 1))) - 1) * ‖w (x + (0, 1)) - w x‖ ^ 2)| ≤
      16 * η * ((r ^ 2)⁻¹ * gridEnergy w) := by
    rw [abs_mul, abs_of_nonneg (by positivity), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold gridEnergy
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have t : ∀ y, |Real.exp (Y x + Y y) - 1| ≤ 16 * η := fun y =>
      (grid_exp hη1 ((abs_add_le _ _).trans (by linarith [Yb x, Yb y]))).1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖_‖), abs_of_nonneg (sq_nonneg ‖_‖), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (t _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (t _) (sq_nonneg _))
  have b2 := grid_weighted_le (c := 8 * η) (fun x => Real.exp (2 * Y x) * Y x) (fun x => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (ex x).2 (Yb x) (abs_nonneg _) (by norm_num)) w
  have b3 := grid_weighted_le (c := 8 * (8 * η))
    (fun x => Real.exp (2 * Y x) * ((r ^ 2)⁻¹ * gridRem Y x)) (fun x => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (ex x).2 ?_ (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hr2)).trans
      ((gridRem_le_sup Y x).trans ?_)
    have p3 : holderSemi (3 / 4) Y ^ 3 ≤ 1 := pow_le_one₀ Ys0 (Ys.trans hη1)
    calc _ ≤ 8 * 1 * η := by gcongr
      _ = _ := by ring) w
  have b4 : |∑ j, ((N : ℝ) ^ 2)⁻¹ * ∑ x, (Real.exp (2 * Y x) * g j x) * f j x * ‖w x‖ ^ 2| ≤
      24 * C * η * (gridEnergy w + gridMass w) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hexp : holderNorm (3 / 4) (fun x => Real.exp (2 * Y x)) ≤ 24 := by
      rw [← grid_holder_ofReal]
      refine (holderNorm_exp_le_sup Y).trans ?_
      have s1 := Ys.trans hη1
      calc Real.exp (2 * gridSup Y) * (1 + 2 * holderSemi (3 / 4) Y) ≤ 8 * (1 + 2 * 1) := by
            gcongr
        _ = 24 := by norm_num
    have t : ∀ j ∈ Finset.univ, |((N : ℝ) ^ 2)⁻¹ * ∑ x, (Real.exp (2 * Y x) * g j x) * f j x *
        ‖w x‖ ^ 2| ≤ holderNorm (3 / 4) (g j) * Real.sqrt (sobSq (-(1 / 4)) fun x =>
          ((f j x : ℝ) : ℂ)) * (24 * C * (gridEnergy w + gridMass w)) := fun j _ => by
      refine (H1 N (fun x => Real.exp (2 * Y x) * g j x) (f j) w).trans ?_
      have hg0 : 0 ≤ holderNorm (3 / 4) (g j) :=
        (norm_nonneg _).trans (holderNorm_bounds (by norm_num) (g j) 0 0).1
      have := (holderNorm_mul_le (fun x => Real.exp (2 * Y x)) (g j)).trans
        (mul_le_mul_of_nonneg_right hexp hg0)
      calc _ ≤ C * (24 * holderNorm (3 / 4) (g j)) * Real.sqrt (sobSq (-(1 / 4)) fun x =>
            ((f j x : ℝ) : ℂ)) * (gridEnergy w + gridMass w) := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum t).trans ?_
    rw [← Finset.sum_mul]
    calc _ ≤ η * (24 * C * (gridEnergy w + gridMass w)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by ring
  have e0 : gridEnergy w = r ^ 2 * ((r ^ 2)⁻¹ * gridEnergy w) := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  set e := (r ^ 2)⁻¹ * gridEnergy w with he
  have he0 : 0 ≤ e := by positivity
  rw [e0] at b4
  have q1 := abs_le.1 b1
  have q2 := abs_le.1 b2
  have q3 := abs_le.1 b3
  have q4 := abs_le.1 b4
  have m1 : 24 * C * η * (r ^ 2 * e + gridMass w) ≤ 24 * C * η * (r ^ 2 * (e + gridMass w)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  have m2 : 16 * η * e + 8 * η * gridMass w + 8 * (8 * η) * gridMass w ≤
      72 * η * (r ^ 2 * (e + gridMass w)) := by
    have : e + gridMass w ≤ r ^ 2 * (e + gridMass w) := le_mul_of_one_le_left (by positivity) hr2
    nlinarith [mul_nonneg hη he0, mul_nonneg hη M0, mul_le_mul_of_nonneg_left this hη]
  have m3 : (72 + 24 * C) * r ^ 2 * η * (e + gridMass w) =
      72 * η * (r ^ 2 * (e + gridMass w)) + 24 * C * η * (r ^ 2 * (e + gridMass w)) := by ring
  rw [m3]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The periodic grid around a square of the plane -/

/-- The site of the plane carried by a grid site is read back, §3.1 [ext:2.1]. -/
private lemma grid_site_place (a : Plane) (y : Site N) : auxSite N a (compare_place a y) = y := by
  refine Prod.ext ?_ ?_ <;> simp [auxSite, compare_place] <;> ring

/-- The grid site of a point of the plane, read back in the plane, §3.1 [ext:2.1]. -/
private lemma grid_place_site (a x : Plane) :
    compare_place a (auxSite N a x) =
      (a.1 - 1 + (x.1 - a.1 + 1) % N, a.2 - 1 + (x.2 - a.2 + 1) % N) := by
  simp only [compare_place, auxSite, ZMod.val_intCast]

/-- A step of the plane is a step of the periodic grid, §3.1 [ext:2.1]. -/
private lemma grid_site_step (a : Plane) (y : Site N) :
    auxSite N a (compare_place a y + (1, 0)) = y + (1, 0) ∧
      auxSite N a (compare_place a y - (1, 0)) = y - (1, 0) ∧
      auxSite N a (compare_place a y + (0, 1)) = y + (0, 1) ∧
      auxSite N a (compare_place a y - (0, 1)) = y - (0, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [auxSite, compare_place] <;> ring

/-- Two representatives of one class agree when one lies in `[1, m]` and the other is at most one
step outside the period, §3.1 [ext:2.1]. -/
private lemma grid_mod {n b c p : ℤ} {m : ℕ} (hm : (m : ℤ) + 2 ≤ n) (h1 : b - 2 ≤ p)
    (h2 : p ≤ b - 1 + n) (hc : c = b - 1 + (p - b + 1) % n)
    (h : (b ≤ p ∧ p < b + m) ∨ (b ≤ c ∧ c < b + m)) : c = p := by
  have hn : 0 < n := by omega
  have e1 := Int.emod_nonneg (p - b + 1) hn.ne'
  have e2 := Int.emod_lt_of_pos (p - b + 1) hn
  have hd : n ∣ p - c := by
    have h3 := Int.dvd_self_sub_emod (x := p - b + 1) (m := n)
    have h4 : p - b + 1 - (p - b + 1) % n = p - c := by
      rw [hc]
      ring
    rwa [h4] at h3
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The points of a square of the plane, §3 [ext:2]. -/
private lemma grid_mem_square {a x : Plane} {m : ℕ} :
    x ∈ square a m ↔ (a.1 ≤ x.1 ∧ x.1 < a.1 + m) ∧ (a.2 ≤ x.2 ∧ x.2 < a.2 + m) := by
  simp [square]

/-- A function supported in the square of side `m ≤ N - 2` is read on the periodic grid at every
site at most one step outside the period, §3.1 [ext:2.1]. -/
private lemma grid_eval {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) {x : Plane} (h1 : a.1 - 2 ≤ x.1 ∧ x.1 ≤ a.1 - 1 + N)
    (h2 : a.2 - 2 ≤ x.2 ∧ x.2 ≤ a.2 - 1 + N) : v x = v (compare_place a (auxSite N a x)) := by
  have hm' : (m : ℤ) + 2 ≤ N := by exact_mod_cast hm
  rw [grid_place_site]
  set z : Plane := (a.1 - 1 + (x.1 - a.1 + 1) % N, a.2 - 1 + (x.2 - a.2 + 1) % N) with hz
  by_cases hx : x ∈ square a m
  · rw [grid_mem_square] at hx
    have e : z = x := Prod.ext (grid_mod hm' h1.1 h1.2 rfl (Or.inl hx.1))
      (grid_mod hm' h2.1 h2.2 rfl (Or.inl hx.2))
    rw [e]
  · by_cases hz' : z ∈ square a m
    · rw [grid_mem_square] at hz'
      have e : z = x := Prod.ext (grid_mod hm' h1.1 h1.2 rfl (Or.inr hz'.1))
        (grid_mod hm' h2.1 h2.2 rfl (Or.inr hz'.2))
      rw [e]
    · rw [hv x hx, hv z hz']

/-- The four neighbours of a site, read on the periodic grid, §3.1 [ext:2.1]. -/
private lemma grid_eval_step {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) (y : Site N) :
    v (compare_place a y + (1, 0)) = v (compare_place a (y + (1, 0))) ∧
      v (compare_place a y - (1, 0)) = v (compare_place a (y - (1, 0))) ∧
      v (compare_place a y + (0, 1)) = v (compare_place a (y + (0, 1))) ∧
      v (compare_place a y - (0, 1)) = v (compare_place a (y - (0, 1))) := by
  have h1 : (y.1.val : ℤ) < N := by exact_mod_cast ZMod.val_lt y.1
  have h2 : (y.2.val : ℤ) < N := by exact_mod_cast ZMod.val_lt y.2
  obtain ⟨s1, s2, s3, s4⟩ := grid_site_step a y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← s1]
    refine grid_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_add, Prod.snd_add] <;> omega
  · rw [← s2]
    refine grid_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_sub, Prod.snd_sub] <;> omega
  · rw [← s3]
    refine grid_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_add, Prod.snd_add] <;> omega
  · rw [← s4]
    refine grid_eval hm hv ?_ ?_ <;>
      simp only [compare_place, Prod.fst_sub, Prod.snd_sub] <;> omega

/-- A plane sum is a sum over the periodic grid if the summand vanishes outside the square and its
left and lower layer, §3.1 [ext:2.1]. -/
private lemma grid_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {a : Plane} {m : ℕ}
    (hm : m + 2 ≤ N) {F : Plane → E}
    (hF : ∀ x, x ∉ square a m → x + (1, 0) ∉ square a m → x + (0, 1) ∉ square a m → F x = 0) :
    ∑' x, F x = ∑ y : Site N, F (compare_place a y) := by
  have hm' : (m : ℤ) + 2 ≤ N := by exact_mod_cast hm
  have hinj : Function.Injective (compare_place a : Site N → Plane) :=
    Function.LeftInverse.injective (grid_site_place a)
  rw [← tsum_fintype (L := .unconditional _)]
  refine (hinj.tsum_eq fun x hx => ?_).symm
  have hbox : (a.1 - 1 ≤ x.1 ∧ x.1 < a.1 + m) ∧ (a.2 - 1 ≤ x.2 ∧ x.2 < a.2 + m) := by
    by_contra h
    refine hx (hF x ?_ ?_ ?_) <;> rw [grid_mem_square]
    · omega
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
  refine ⟨auxSite N a x, ?_⟩
  rw [grid_place_site, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)]
  exact Prod.ext (by ring) (by ring)

/-- The sum of the four neighbours is the action of the adjacency matrix, §3.1 [ext:2.1]. -/
private lemma grid_hopping (u : Site N → ℂ) (y : Site N) :
    (hopping N).mulVec u y =
      u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)) := by
  simp only [Matrix.mulVec, dotProduct, hopping, Matrix.of_apply, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The action of the periodic operator `H`, §3.1 [ext:2.1]. -/
private lemma grid_hamiltonian (M : ℝ) (V : Site N → ℝ) (u : Site N → ℂ) (y : Site N) :
    (hamiltonian M V).mulVec u y =
      u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)) +
        ((V y / Real.sqrt M : ℝ) : ℂ) * u y := by
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, grid_hopping]

/-- The action of `K_h` of §8.1 [ss:proxy:1] at `u = 0`. -/
private lemma grid_meshK (h : ℝ) (V : Site N → ℝ) (u : Site N → ℂ) (y : Site N) :
    (meshK h 0 V).mulVec u y = (((h ^ 2)⁻¹ : ℝ) : ℂ) * ((shiftedEdge h : ℂ) * u y -
      (u (y + (1, 0)) + u (y - (1, 0)) + u (y + (0, 1)) + u (y - (0, 1)) +
        ((h * V y : ℝ) : ℂ) * u y)) := by
  unfold meshK torusK torusH
  rw [Matrix.smul_mulVec, Pi.smul_apply, Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec,
    Pi.smul_apply, Matrix.one_mulVec, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec,
    Pi.smul_apply, Matrix.mulVec_diagonal, grid_hopping]
  simp only [smul_eq_mul, mul_zero, sub_zero, Complex.ofReal_one, one_mul]

/-- The form of `K_h` on functions supported in the square is the form of the periodic operator,
§3.1 [ext:2.1]. -/
private lemma grid_localForm (lam h : ℝ) (ω : Plane → ℝ) {a : Plane} {m : ℕ} (hm : m + 2 ≤ N)
    {u : Plane → ℂ} (hu : ∀ x ∉ square a m, u x = 0) :
    localForm lam h ω u = (h ^ 2)⁻¹ * (∑ y : Site N, star (u (compare_place a y)) *
      ((shiftedEdge lam : ℂ) * u (compare_place a y) -
        (hamiltonian (invDisorder lam) (auxNoise N a ω)).mulVec
          (fun z => u (compare_place a z)) y)).re := by
  rw [localForm, grid_tsum (a := a) hm fun x h1 _ _ => by simp [hu x h1]]
  refine congrArg (fun s : ℂ => (h ^ 2)⁻¹ * s.re) (Finset.sum_congr rfl fun y _ => ?_)
  obtain ⟨s1, s2, s3, s4⟩ := grid_eval_step hm hu y
  have e : planeApply (invDisorder lam) ω u (compare_place a y) =
      (hamiltonian (invDisorder lam) (auxNoise N a ω)).mulVec
        (fun z => u (compare_place a z)) y := by
    rw [grid_hamiltonian, planeApply, s1, s2, s3, s4]
    simp only [auxNoise, compare_place]
  rw [e]

/-- The form of `K_h` at the field `ω + h b` is the form of the periodic operator at `ω` minus `b`
times the mass, §71.2 [ss:support:2]. -/
private lemma grid_localForm_shift {h b : ℝ} (hh : 0 < h) (ω : Plane → ℝ) {a : Plane} {m : ℕ}
    (hm : m + 2 ≤ N) {u : Plane → ℂ} (hu : ∀ x ∉ square a m, u x = 0) :
    localForm h h (fun x => ω x + h * b) u =
      (∑ y : Site N, star (u (compare_place a y)) *
        (meshK h 0 (auxNoise N a ω)).mulVec (fun z => u (compare_place a z)) y).re -
        b * ∑ y : Site N, ‖u (compare_place a y)‖ ^ 2 := by
  have hs : Real.sqrt (invDisorder h) = h⁻¹ := by
    rw [invDisorder, Real.sqrt_inv, Real.sqrt_sq hh.le]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have key : ∀ y : Site N, (((h ^ 2)⁻¹ : ℝ) : ℂ) * (star (u (compare_place a y)) *
      ((shiftedEdge h : ℂ) * u (compare_place a y) -
        (hamiltonian (invDisorder h) (auxNoise N a fun x => ω x + h * b)).mulVec
          (fun z => u (compare_place a z)) y)) =
      star (u (compare_place a y)) *
        (meshK h 0 (auxNoise N a ω)).mulVec (fun z => u (compare_place a z)) y -
        ((b * ‖u (compare_place a y)‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have hV : auxNoise N a (fun x => ω x + h * b) y = auxNoise N a ω y + h * b := by
      simp only [auxNoise]
    have hn : ((b * ‖u (compare_place a y)‖ ^ 2 : ℝ) : ℂ) =
        (b : ℂ) * (star (u (compare_place a y)) * u (compare_place a y)) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      ring
    rw [grid_hamiltonian, grid_meshK, hs, hV, hn]
    push_cast
    field_simp
    ring
  rw [grid_localForm h h _ hm hu, ← Complex.re_ofReal_mul, Finset.mul_sum,
    Finset.sum_congr rfl fun y _ => key y, Finset.sum_sub_distrib, Complex.sub_re,
    ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum]

/-- The squared norm in counting measure of a function supported in the square, §3 [ext:2]. -/
private lemma grid_mass_square {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) : mass v = ∑ y : Site N, ‖v (compare_place a y)‖ ^ 2 := by
  exact grid_tsum (a := a) hm (F := fun x => ‖v x‖ ^ 2) fun x hx _ _ => by simp [hv x hx]

/-- The kinetic energy of a function supported in the square, (3.1) [gauge:units]. -/
private lemma grid_kinetic_square (h : ℝ) {a : Plane} {m : ℕ} (hm : m + 2 ≤ N) {v : Plane → ℂ}
    (hv : ∀ x ∉ square a m, v x = 0) :
    kinetic h v = (h ^ 2)⁻¹ * gridEnergy fun y : Site N => v (compare_place a y) := by
  have e := grid_tsum (a := a) hm
    (F := fun x => ‖v (x + (1, 0)) - v x‖ ^ 2 + ‖v (x + (0, 1)) - v x‖ ^ 2)
    fun x h1 h2 h3 => by
      simp only [hv x h1, hv _ h2, hv _ h3, sub_zero, norm_zero]
      norm_num
  unfold kinetic gridEnergy
  rw [e]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  obtain ⟨s1, -, s3, -⟩ := grid_eval_step hm hv y
  simp only [s1, s3]

set_option linter.unusedVariables false in
/-- Restriction to tests supported in a square of the plane, §71.2 [ss:support:2]: the offset enters
as a constant added to the field. -/
theorem formClose_of_grid {h ε b : ℝ} (hh : 0 < h) (hN : 1 ≤ N * h) {a : Plane} {m : ℕ}
    (hm : m + 2 ≤ N) {ω : Plane → ℝ} (H : GridForm h ε b (auxNoise N a ω)) :
    FormClose h h ε (square a m) fun x => ω x + h * b := by
  obtain ⟨Y, hY, Hw⟩ := H
  refine ⟨fun x => Y (auxSite N a x), fun x _ => hY _, fun v hv => ?_⟩
  set w : Site N → ℂ := fun y => v (compare_place a y) with hw
  set u := gaugeMul (fun x => Y (auxSite N a x)) v with hu
  have hu0 : ∀ x ∉ square a m, u x = 0 := fun x hx => by simp [hu, gaugeMul, hv x hx]
  have huw : (fun y => u (compare_place a y)) = fun y => (Real.exp (Y y) : ℂ) * w y := by
    funext y
    simp only [hu, hw, gaugeMul, grid_site_place]
  have huy : ∀ y, u (compare_place a y) = (Real.exp (Y y) : ℂ) * w y := fun y => congrFun huw y
  have hnorm : ∀ y, ‖u (compare_place a y)‖ ^ 2 = Real.exp (2 * Y y) * ‖w y‖ ^ 2 := fun y => by
    rw [huy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      two_mul, Real.exp_add, sq (Real.exp (Y y))]
  have HL := grid_localForm_shift (b := b) hh ω hm hu0
  rw [huw] at HL
  simp only [hnorm] at HL
  simp only [huy] at HL
  have Hk := grid_kinetic_square h hm hv
  have Hm := grid_mass_square hm hv
  rw [HL, Hk, Hm]
  have key := Hw w
  have hK : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    positivity
  have eK : (((N : ℝ) * h) ^ 2)⁻¹ = ((N : ℝ) ^ 2)⁻¹ * (h ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, eK, gridMass] at key
  set S := (∑ y : Site N, star ((Real.exp (Y y) : ℂ) * w y) *
    (meshK h 0 (auxNoise N a ω)).mulVec (fun z => (Real.exp (Y z) : ℂ) * w z) y).re with hS
  set P := ∑ y : Site N, Real.exp (2 * Y y) * ‖w y‖ ^ 2 with hP
  set M := ∑ y : Site N, ‖w y‖ ^ 2 with hM
  set e := (h ^ 2)⁻¹ * gridEnergy w with he
  have lhs : ((N : ℝ) ^ 2)⁻¹ * S - b * (((N : ℝ) ^ 2)⁻¹ * P) -
      ((N : ℝ) ^ 2)⁻¹ * (h ^ 2)⁻¹ * gridEnergy w = ((N : ℝ) ^ 2)⁻¹ * (S - b * P - e) := by
    rw [he]
    ring
  have rhs : ε * (((N : ℝ) ^ 2)⁻¹ * (h ^ 2)⁻¹ * gridEnergy w + ((N : ℝ) ^ 2)⁻¹ * M) =
      ((N : ℝ) ^ 2)⁻¹ * (ε * (e + M)) := by
    rw [he]
    ring
  rw [lhs, rhs, abs_mul, abs_of_pos (inv_pos.2 hK)] at key
  exact le_of_mul_le_mul_left key (inv_pos.2 hK)

end AndersonEdge
