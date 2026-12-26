module

public import AndersonEdge.Chart.Norms
public import Anderson2D.Fourier.Torus

/-!
# The exact Fourier blocks of §26.3

The Fourier transform in the center of a pair at a fixed difference, the blocks (26.8) [eq:P8] of
the sum and difference operators, the block form (26.9) [eq:P9] of the norms, and the transfer of
a smooth coefficient of the center between frequencies.
-/

@[expose] public section

open Anderson2D.Fourier

noncomputable section

namespace AndersonEdge.Chart

/-- The Euclidean length in `ℝ × ℝ`. -/
def lenR (a : ℝ × ℝ) : ℝ := Real.sqrt (a.1 ^ 2 + a.2 ^ 2)

section Pair

variable {N : ℕ} [NeZero N]

/-- The representative of a frequency with coordinates of least absolute value. -/
def lift (κ : Site N) : Plane := (κ.1.valMinAbs, κ.2.valMinAbs)

/-- The scaled frequency `k / K = π κ / (N δ)` for `k = 2 π κ`, §26.3 [sub:lattice-3]. -/
def scaledFreq (δ : ℝ) (κ : Site N) : ℝ × ℝ :=
  (Real.pi * (lift κ).1 / (N * δ), Real.pi * (lift κ).2 / (N * δ))

/-- The half-grid phase `exp (i k · h n / 2)`, §26.3 [sub:lattice-3]. -/
def halfPhase (κ : Site N) (n : Plane) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (((lift κ).1 * n.1 + (lift κ).2 * n.2 : ℤ) : ℂ) / N)

/-- The block `W_k(δ n) = h² Σ_x exp (-i k · (x - h n / 2)) w(x, x - h n)`,
§26.3 [sub:lattice-3]. -/
def block (w : Site N → Plane → ℂ) (κ : Site N) (n : Plane) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ x, star (phase N κ x) * halfPhase κ n * w x n

/-- The sum operator `B = -2 K⁻² (Δ_x + Δ_y)`, §26.2 [sub:lattice-2]. -/
def opB (δ : ℝ) (w : Site N → Plane → ℂ) (x : Site N) (n : Plane) : ℂ :=
  ((1 / (2 * δ ^ 2) : ℝ) : ℂ) * ∑ i, (2 * w x n - w (x + toSite (unitStep i)) (n + unitStep i) -
    w x (n - unitStep i))

/-- The difference operator `C = -K⁻² (Δ_x - Δ_y)`, §26.2 [sub:lattice-2]. -/
def opC (δ : ℝ) (w : Site N → Plane → ℂ) (x : Site N) (n : Plane) : ℂ :=
  ((1 / (4 * δ ^ 2) : ℝ) : ℂ) * ∑ i, (w x (n - unitStep i) -
    w (x + toSite (unitStep i)) (n + unitStep i))

/-- The scaled forward differences `K⁻¹ ∇_x` and `K⁻¹ ∇_y` in the four unit directions, and the
identity, §26.2 [sub:lattice-2]. -/
def pairStep (δ : ℝ) : Option (Fin 4 × Bool) → (Site N → Plane → ℂ) → Site N → Plane → ℂ
  | none, w => w
  | some (i, false), w => fun x n =>
      ((1 / (2 * δ) : ℝ) : ℂ) * (w (x + toSite (unitStep i)) (n + unitStep i) - w x n)
  | some (i, true), w => fun x n => ((1 / (2 * δ) : ℝ) : ℂ) * (w x (n - unitStep i) - w x n)

/-- The center `z = x - h n / 2` of a pair, up to integers. -/
def pairMid (x : Site N) (n : Plane) : ℝ × ℝ :=
  ((x.1.val - (n.1 : ℝ) / 2) / N, (x.2.val - (n.2 : ℝ) / 2) / N)

end Pair

/-- A Fourier series on the unit torus. -/
def coefFn (c : Plane → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑' p : Plane, c p * Complex.exp (2 * Real.pi * Complex.I * ((p.1 * z.1 + p.2 * z.2 : ℝ) : ℂ))

/-- Fourier coefficients of a function with twenty derivatives of size `Γ`. -/
def CoefLe (Γ : ℝ) (c : Plane → ℂ) : Prop := ∀ p, ‖c p‖ * (1 + lenZ p) ^ 20 ≤ Γ

/-- The commutator term `𝓒 w` of (26.6) [eq:P6]: smooth coefficients of the center times the
identity and the scaled differences. -/
def pairComm {N : ℕ} [NeZero N] (δ : ℝ) (c : Option (Fin 4 × Bool) → Plane → ℂ)
    (w : Site N → Plane → ℂ) (x : Site N) (n : Plane) : ℂ :=
  ∑ t, coefFn (c t) (pairMid x n) * pairStep δ t w x n

/-- The block `B_k` of (26.8) [eq:P8] at the scaled frequency `a = k / K`; here
`h k_j / 2 = δ a_j`. -/
def blkB (δ : ℝ) (a : ℝ × ℝ) (f : Plane → ℂ) (n : Plane) : ℂ :=
  ((1 / δ ^ 2 : ℝ) : ℂ) * (Real.cos (δ * a.1) * (2 * f n - f (n + (1, 0)) - f (n - (1, 0))) +
    Real.cos (δ * a.2) * (2 * f n - f (n + (0, 1)) - f (n - (0, 1))) +
    2 * ((1 - Real.cos (δ * a.1)) + (1 - Real.cos (δ * a.2)) : ℝ) * f n)

/-- The block `C_k` of (26.8) [eq:P8] at the scaled frequency `a = k / K`. -/
def blkC (δ : ℝ) (a : ℝ × ℝ) (f : Plane → ℂ) (n : Plane) : ℂ :=
  -Complex.I * ((1 / (2 * δ ^ 2) : ℝ) : ℂ) *
    (Real.sin (δ * a.1) * (f (n + (1, 0)) - f (n - (1, 0))) +
      Real.sin (δ * a.2) * (f (n + (0, 1)) - f (n - (0, 1))))

/-- The frequencies with `|k| / K ≥ r`. -/
def upSet (N : ℕ) [NeZero N] (δ r : ℝ) : Finset (Site N) :=
  Finset.univ.filter fun κ => r ≤ lenR (scaledFreq δ κ)

/-! ### Characters and shifts -/

section Characters

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private lemma blocks_halfPhase_add (κ : Site N) (n m : Plane) :
    halfPhase κ (n + m) = halfPhase κ n * halfPhase κ m := by
  simp only [halfPhase, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

omit [NeZero N] in
private lemma blocks_halfPhase_zero (κ : Site N) : halfPhase κ 0 = 1 := by simp [halfPhase]

omit [NeZero N] in
private lemma blocks_halfPhase_exp (κ : Site N) (n : Plane) :
    halfPhase κ n = Complex.exp
      (((Real.pi * (((lift κ).1 * n.1 + (lift κ).2 * n.2 : ℤ) : ℝ) / N : ℝ) : ℂ) *
        Complex.I) := by
  unfold halfPhase
  congr 1
  push_cast
  ring

omit [NeZero N] in
private lemma blocks_norm_halfPhase (κ : Site N) (n : Plane) : ‖halfPhase κ n‖ = 1 := by
  rw [blocks_halfPhase_exp, Complex.norm_exp_ofReal_mul_I]

omit [NeZero N] in
private lemma blocks_halfPhase_star (κ : Site N) (n : Plane) :
    halfPhase κ n * star (halfPhase κ n) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', blocks_norm_halfPhase]
  simp

private lemma blocks_phase_toSite (κ : Site N) (e : Plane) :
    phase N κ (toSite e) = halfPhase κ e * halfPhase κ e := by
  have h1 : κ.1 * ((e.1 : ℤ) : ZMod N) = (((lift κ).1 * e.1 : ℤ) : ZMod N) := by
    simp [lift, ZMod.coe_valMinAbs]
  have h2 : κ.2 * ((e.2 : ℤ) : ZMod N) = (((lift κ).2 * e.2 : ℤ) : ZMod N) := by
    simp [lift, ZMod.coe_valMinAbs]
  simp only [phase, toSite]
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, halfPhase, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma blocks_star_phase (κ x : Site N) : star (phase N κ x) = phase N κ (-x) := by
  simp only [phase, star_mul', Complex.star_def, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

private lemma blocks_phase_add (κ x y : Site N) :
    phase N κ (x + y) = phase N κ x * phase N κ y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private lemma blocks_star_phase_sub (κ μ x : Site N) :
    star (phase N (κ - μ) x) = star (phase N κ x) * phase N μ x := by
  have h : ∀ a b : ZMod N, (ZMod.stdAddChar (-(a - b)) : ℂ) =
      ZMod.stdAddChar (-a) * ZMod.stdAddChar b := fun a b => by
    rw [← AddChar.map_add_eq_mul, neg_sub, sub_eq_neg_add]
  rw [blocks_star_phase, blocks_star_phase]
  simp only [phase, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, mul_neg, sub_mul, h]
  ring

private lemma blocks_sum_shift (κ s : Site N) (F : Site N → ℂ) :
    ∑ x, star (phase N κ x) * F (x + s) = phase N κ s * ∑ x, star (phase N κ x) * F x := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc]
  congr 1
  rw [blocks_star_phase, blocks_star_phase, ← blocks_phase_add]
  congr 1
  rw [neg_add_rev, add_neg_cancel_left]

private lemma blocks_block_mul (a : Plane → ℂ) (F : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    block (fun x m => a m * F x m) κ n = a n * block F κ n := by
  simp only [block, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma blocks_block_const (a : ℂ) (F : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    block (fun x m => a * F x m) κ n = a * block F κ n :=
  blocks_block_mul (fun _ => a) F κ n

private lemma blocks_block_sub (F G : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    block (fun x m => F x m - G x m) κ n = block F κ n - block G κ n := by
  simp only [block, mul_sub, Finset.sum_sub_distrib]

private lemma blocks_block_sum {ι : Type*} (u : Finset ι) (F : ι → Site N → Plane → ℂ)
    (κ : Site N) (n : Plane) :
    block (fun x m => ∑ i ∈ u, F i x m) κ n = ∑ i ∈ u, block (F i) κ n := by
  simp only [block, Finset.mul_sum]
  exact Finset.sum_comm

private lemma blocks_block_fwd (w : Site N → Plane → ℂ) (κ : Site N) (n e : Plane) :
    block (fun x m => w (x + toSite e) (m + e)) κ n = halfPhase κ e * block w κ (n + e) := by
  have h := blocks_sum_shift κ (toSite e) fun y => w y (n + e)
  have l : ∑ x, star (phase N κ x) * halfPhase κ n * w (x + toSite e) (n + e) =
      halfPhase κ n * ∑ x, star (phase N κ x) * w (x + toSite e) (n + e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have r : ∑ x, star (phase N κ x) * halfPhase κ (n + e) * w x (n + e) =
      halfPhase κ (n + e) * ∑ x, star (phase N κ x) * w x (n + e) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [block]
  rw [l, r, h, blocks_phase_toSite, blocks_halfPhase_add]
  ring

private lemma blocks_block_bwd (w : Site N → Plane → ℂ) (κ : Site N) (n e : Plane) :
    block (fun x m => w x (m - e)) κ n = halfPhase κ e * block w κ (n - e) := by
  have h : halfPhase κ n = halfPhase κ (n - e) * halfPhase κ e := by
    rw [← blocks_halfPhase_add, sub_add_cancel]
  simp only [block, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private lemma blocks_mesh {δ : ℝ} (hδ : δ ≠ 0) (κ : Site N) :
    δ * (scaledFreq δ κ).1 = Real.pi * (lift κ).1 / N ∧
      δ * (scaledFreq δ κ).2 = Real.pi * (lift κ).2 / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  constructor <;> simp only [scaledFreq] <;> field_simp

end Characters

/-! ### The blocks of the operators -/

/-- The exact blocks (26.8) [eq:P8]. -/
theorem block_op {N : ℕ} [NeZero N] {δ : ℝ} (hδ : δ ≠ 0) (w : Site N → Plane → ℂ) (κ : Site N) :
    block (opB δ w) κ = blkB δ (scaledFreq δ κ) (block w κ) ∧
      block (opC δ w) κ = blkC δ (scaledFreq δ κ) (block w κ) := by
  obtain ⟨h1, h2⟩ := blocks_mesh hδ κ
  set θ₁ : ℝ := Real.pi * (lift κ).1 / N with hθ₁
  set θ₂ : ℝ := Real.pi * (lift κ).2 / N with hθ₂
  have hp : ∀ e : Plane, halfPhase κ e =
      Complex.exp (((θ₁ * e.1 + θ₂ * e.2 : ℝ) : ℂ) * Complex.I) := fun e => by
    rw [blocks_halfPhase_exp]
    congr 3
    push_cast [hθ₁, hθ₂]
    ring
  have e1 : halfPhase κ (1, 0) = Complex.cos θ₁ + Complex.sin θ₁ * Complex.I := by
    rw [hp, Complex.exp_mul_I]
    simp
  have e2 : halfPhase κ (-(1, 0)) = Complex.cos θ₁ - Complex.sin θ₁ * Complex.I := by
    rw [hp, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  have e3 : halfPhase κ (0, 1) = Complex.cos θ₂ + Complex.sin θ₂ * Complex.I := by
    rw [hp, Complex.exp_mul_I]
    simp
  have e4 : halfPhase κ (-(0, 1)) = Complex.cos θ₂ - Complex.sin θ₂ * Complex.I := by
    rw [hp, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  have u0 : unitStep 0 = (1, 0) := rfl
  have u1 : unitStep 1 = -(1, 0) := rfl
  have u2 : unitStep 2 = (0, 1) := rfl
  have u3 : unitStep 3 = -(0, 1) := rfl
  have hB : ∀ n, block (opB δ w) κ n = ((1 / (2 * δ ^ 2) : ℝ) : ℂ) * ∑ i, (2 * block w κ n -
      halfPhase κ (unitStep i) * block w κ (n + unitStep i) -
      halfPhase κ (unitStep i) * block w κ (n - unitStep i)) := by
    intro n
    unfold opB
    rw [blocks_block_const, blocks_block_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [blocks_block_sub, blocks_block_sub, blocks_block_const, blocks_block_fwd,
      blocks_block_bwd]
  have hC : ∀ n, block (opC δ w) κ n = ((1 / (4 * δ ^ 2) : ℝ) : ℂ) * ∑ i,
      (halfPhase κ (unitStep i) * block w κ (n - unitStep i) -
        halfPhase κ (unitStep i) * block w κ (n + unitStep i)) := by
    intro n
    unfold opC
    rw [blocks_block_const, blocks_block_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [blocks_block_sub, blocks_block_fwd, blocks_block_bwd]
  constructor <;> funext n
  · rw [hB, blkB, h1, h2, Fin.sum_univ_four, u0, u1, u2, u3]
    simp only [← sub_eq_add_neg, sub_neg_eq_add]
    rw [e1, e2, e3, e4]
    push_cast
    ring
  · rw [hC, blkC, h1, h2, Fin.sum_univ_four, u0, u1, u2, u3]
    simp only [← sub_eq_add_neg, sub_neg_eq_add]
    rw [e1, e2, e3, e4]
    push_cast
    ring

/-- The blocks of a symmetric function of a pair are even, §26.3 [sub:lattice-3]. -/
theorem block_even {N : ℕ} [NeZero N] {w : Site N → Plane → ℂ}
    (hw : ∀ x n, w x n = w (x - toSite n) (-n)) (κ : Site N) (n : Plane) :
    block w κ (-n) = block w κ n := by
  have h1 : ∀ x, w x (-n) = w (x + toSite n) n := fun x => by
    have h : x - toSite (-n) = x + toSite n := by
      have : (toSite (-n) : Site N) = -toSite n := by simp [toSite]
      rw [this, sub_neg_eq_add]
    rw [hw x (-n), neg_neg, h]
  have h2 : halfPhase κ (-n) * halfPhase κ n = 1 := by
    rw [← blocks_halfPhase_add, neg_add_cancel, blocks_halfPhase_zero]
  have l : ∑ x, star (phase N κ x) * halfPhase κ (-n) * w x (-n) =
      halfPhase κ (-n) * ∑ x, star (phase N κ x) * w (x + toSite n) n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [h1]; ring
  have r : ∑ x, star (phase N κ x) * halfPhase κ n * w x n =
      halfPhase κ n * ∑ x, star (phase N κ x) * w x n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [block]
  rw [l, r, blocks_sum_shift κ (toSite n) fun y => w y n, blocks_phase_toSite]
  linear_combination
    (((N : ℂ) ^ 2)⁻¹ * halfPhase κ n * ∑ x, star (phase N κ x) * w x n) * h2

/-- Parseval in the center at a fixed difference, §26.3 [sub:lattice-3]. -/
theorem block_parseval {N : ℕ} [NeZero N] (w : Site N → Plane → ℂ) (n : Plane) :
    ∑ κ, ‖block w κ n‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ∑ x, ‖w x n‖ ^ 2 := by
  have h : ∀ κ, ‖block w κ n‖ = ‖((N : ℂ) ^ 2)⁻¹ * ∑ x, phase N x (0 - κ) * w x n‖ := by
    intro κ
    have hp : ∀ x, phase N x (0 - κ) = star (phase N κ x) := fun x => by
      rw [blocks_star_phase]
      simp only [phase, zero_sub, Prod.fst_neg, Prod.snd_neg, mul_neg, mul_comm]
    have : block w κ n =
        halfPhase κ n * (((N : ℂ) ^ 2)⁻¹ * ∑ x, phase N x (0 - κ) * w x n) := by
      simp only [block, hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, norm_mul, blocks_norm_halfPhase, one_mul]
  simp only [h]
  exact sum_norm_sq_fourier (fun x => w x n) 0

/-! ### Weights and norms -/

private lemma blocks_wgt_pos (δ : ℝ) (n : Plane) : 0 < wgt δ n := Real.exp_pos _

private lemma blocks_norm_wgt (δ : ℝ) (s : ℤ) (n : Plane) (z : ℂ) :
    ‖((wgt δ n ^ s : ℝ) : ℂ) * z‖ = wgt δ n ^ s * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (blocks_wgt_pos δ n).le _)]

private lemma blocks_sq_summable {α : Type*} {F : α → ℂ} (hF : F.support.Finite) :
    Summable fun a => ‖F a‖ ^ 2 :=
  summable_of_hasFiniteSupport (hF.subset fun a ha h => ha (by simp [h]))

private lemma blocks_sub_summable {α : Type*} {F G : α → ℂ} (hF : Summable fun a => ‖F a‖ ^ 2)
    (hG : Summable fun a => ‖G a‖ ^ 2) : Summable fun a => ‖F a - G a‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun a => sq_nonneg _) (fun a => ?_)
    ((hF.mul_left 2).add (hG.mul_left 2))
  have h1 := norm_sub_le (F a) (G a)
  nlinarith [sq_nonneg (‖F a‖ - ‖G a‖), norm_nonneg (F a - G a)]

private lemma blocks_mul_summable {α : Type*} {F : α → ℂ} (hF : Summable fun a => ‖F a‖ ^ 2)
    {h : ℂ} (hh : ‖h‖ = 1) : Summable fun a => ‖h * F a‖ ^ 2 := by
  simpa only [norm_mul, hh, one_mul] using hF

/-- The first norm of a function on the grid, in terms of the weighted function. -/
private lemma blocks_h1_eq (δ : ℝ) (s : ℤ) (α : ℝ) (f F : Plane → ℂ)
    (hF : ∀ n, F n = ((wgt δ n ^ s : ℝ) : ℂ) * f n) (hs : Summable fun n => ‖F n‖ ^ 2) :
    h1Sq δ s α f = (1 + α ^ 2) * (δ ^ 2 * ∑' n, ‖F n‖ ^ 2) +
      ∑ j, ∑' n, ‖F (n + fwd j) - F n‖ ^ 2 := by
  have hn : ∀ n, wgt δ n ^ s * ‖f n‖ = ‖F n‖ := fun n => by rw [hF, blocks_norm_wgt]
  simp only [h1Sq, l2Sq, hn, ← hF]
  rw [Summable.tsum_finsetSum]
  exact fun j _ => blocks_sub_summable (hs.comp_injective (Equiv.addRight (fwd j)).injective) hs

private lemma blocks_h1_nonneg (δ : ℝ) (s : ℤ) (α : ℝ) (f : Plane → ℂ) : 0 ≤ h1Sq δ s α f := by
  unfold h1Sq l2Sq
  exact add_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)))
    (tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma blocks_h1_smul (δ : ℝ) (s : ℤ) (α : ℝ) (c : ℂ) (f : Plane → ℂ) :
    h1Sq δ s α (c • f) = ‖c‖ ^ 2 * h1Sq δ s α f := by
  have h1 : ∀ n, (wgt δ n ^ s * ‖(c • f) n‖) ^ 2 = ‖c‖ ^ 2 * (wgt δ n ^ s * ‖f n‖) ^ 2 :=
    fun n => by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      ring
  have h2 : ∀ n, ∑ j, ‖(wgt δ (n + fwd j) ^ s : ℝ) * (c • f) (n + fwd j) -
        (wgt δ n ^ s : ℝ) * (c • f) n‖ ^ 2 =
      ‖c‖ ^ 2 * ∑ j, ‖(wgt δ (n + fwd j) ^ s : ℝ) * f (n + fwd j) -
        (wgt δ n ^ s : ℝ) * f n‖ ^ 2 := fun n => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_pow, ← norm_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring_nf
  unfold h1Sq l2Sq
  rw [tsum_congr h1, tsum_congr h2, tsum_mul_left, tsum_mul_left]
  ring

/-! ### The norms block by block -/

/-- The four shifts of one direction, at a phase `cos θ + i sin θ`. -/
private lemma blocks_pair_identity (a b : ℂ) (θ : ℝ) (h : ℂ)
    (hh : h = Complex.cos θ + Complex.sin θ * Complex.I) :
    ‖h * a - b‖ ^ 2 + ‖h * b - a‖ ^ 2 =
      (1 + Real.cos θ) * ‖a - b‖ ^ 2 + (1 - Real.cos θ) * ‖a + b‖ ^ 2 := by
  have e : h = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [hh, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre : h.re = Real.cos θ := by
    rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have him : h.im = Real.sin θ := by
    rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hre, him]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The three bounds for one direction, `|θ| ≤ π / 2`. -/
private lemma blocks_pair_bounds (a b : ℂ) (θ : ℝ) (hθ : |θ| ≤ Real.pi / 2) (h : ℂ)
    (hh : h = Complex.cos θ + Complex.sin θ * Complex.I) :
    ‖h * a - b‖ ^ 2 + ‖h * b - a‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + θ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
      ‖a - b‖ ^ 2 ≤ ‖h * a - b‖ ^ 2 + ‖h * b - a‖ ^ 2 ∧
      (1 - Real.cos θ) * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ≤
        ‖h * a - b‖ ^ 2 + ‖h * b - a‖ ^ 2 := by
  rw [blocks_pair_identity a b θ h hh]
  have hc0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨(abs_le.1 hθ).1, (abs_le.1 hθ).2⟩
  have hc1 := Real.cos_le_one θ
  have hc2 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  have hd := sq_nonneg ‖a - b‖
  have hs := sq_nonneg ‖a + b‖
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (1 + Real.cos θ) * ‖a - b‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    have h2 : (1 - Real.cos θ) * ‖a + b‖ ^ 2 ≤ θ ^ 2 / 2 * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
      mul_le_mul (by linarith) (by linarith) hs (by positivity)
    linarith
  · have h1 : ‖a - b‖ ^ 2 ≤ (1 + Real.cos θ) * ‖a - b‖ ^ 2 :=
      le_mul_of_one_le_left hd (by linarith)
    have h2 : 0 ≤ (1 - Real.cos θ) * ‖a + b‖ ^ 2 := mul_nonneg (by linarith) hs
    linarith
  · have h1 : (1 - Real.cos θ) * ‖a - b‖ ^ 2 ≤ (1 + Real.cos θ) * ‖a - b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    rw [← hpar, mul_add]
    linarith

/-- The two norms of one block: the sum over the two directions. -/
private lemma blocks_mode (δ α : ℝ) (G : Plane → ℂ) (hG : Summable fun n => ‖G n‖ ^ 2)
    (θ : Fin 2 → ℝ) (hθ : ∀ j, |θ j| ≤ Real.pi / 2) (hα : α ^ 2 * δ ^ 2 = ∑ j, θ j ^ 2)
    (h : Fin 2 → ℂ) (hh : ∀ j, h j = Complex.cos (θ j) + Complex.sin (θ j) * Complex.I) :
    δ ^ 2 * (∑' n, ‖G n‖ ^ 2) + 1 / 4 * (∑ j, ∑' n, (‖h j * G (n + fwd j) - G n‖ ^ 2 +
          ‖h j * G n - G (n + fwd j)‖ ^ 2)) ≤
        (1 + α ^ 2) * (δ ^ 2 * ∑' n, ‖G n‖ ^ 2) + ∑ j, ∑' n, ‖G (n + fwd j) - G n‖ ^ 2 ∧
      (1 + α ^ 2) * (δ ^ 2 * ∑' n, ‖G n‖ ^ 2) + ∑ j, ∑' n, ‖G (n + fwd j) - G n‖ ^ 2 ≤
        (Real.pi ^ 2 / 2 + 4) * (δ ^ 2 * (∑' n, ‖G n‖ ^ 2) +
          1 / 4 * (∑ j, ∑' n, (‖h j * G (n + fwd j) - G n‖ ^ 2 +
            ‖h j * G n - G (n + fwd j)‖ ^ 2))) := by
  set L := ∑' n, ‖G n‖ ^ 2 with hL
  set E : Fin 2 → ℝ := fun j => ∑' n, ‖G (n + fwd j) - G n‖ ^ 2 with hE
  set Q : Fin 2 → ℝ := fun j => ∑' n, (‖h j * G (n + fwd j) - G n‖ ^ 2 +
    ‖h j * G n - G (n + fwd j)‖ ^ 2) with hQ
  have hL0 : 0 ≤ L := tsum_nonneg fun _ => sq_nonneg _
  have hj : ∀ j, Q j ≤ 2 * E j + 2 * (θ j ^ 2 * L) ∧ E j ≤ Q j ∧
      θ j ^ 2 * L ≤ Real.pi ^ 2 / 8 * Q j := by
    intro j
    have hs : Summable fun n => ‖G (n + fwd j)‖ ^ 2 :=
      hG.comp_injective (Equiv.addRight (fwd j)).injective
    have hsL : ∑' n, ‖G (n + fwd j)‖ ^ 2 = L :=
      (Equiv.addRight (fwd j)).tsum_eq fun n => ‖G n‖ ^ 2
    have sD : Summable fun n => ‖G (n + fwd j) - G n‖ ^ 2 := blocks_sub_summable hs hG
    have hu : ‖h j‖ = 1 := by
      rw [hh, ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
    have sQ : Summable fun n => ‖h j * G (n + fwd j) - G n‖ ^ 2 +
        ‖h j * G n - G (n + fwd j)‖ ^ 2 :=
      (blocks_sub_summable (blocks_mul_summable hs hu) hG).add
        (blocks_sub_summable (blocks_mul_summable hG hu) hs)
    have b := fun n => blocks_pair_bounds (G (n + fwd j)) (G n) (θ j) (hθ j) (h j) (hh j)
    have sS := hs.add hG
    have hsum : ∑' n, (‖G (n + fwd j)‖ ^ 2 + ‖G n‖ ^ 2) = L + L := by
      rw [hs.tsum_add hG, hsL]
    refine ⟨?_, ?_, ?_⟩
    · have := Summable.tsum_le_tsum (fun n => (b n).1) sQ
        ((sD.mul_left 2).add (sS.mul_left (θ j ^ 2)))
      rw [(sD.mul_left 2).tsum_add (sS.mul_left _), tsum_mul_left, tsum_mul_left, hsum] at this
      simp only [hQ, hE]
      linarith
    · exact Summable.tsum_le_tsum (fun n => (b n).2.1) sD sQ
    · have h1 := Summable.tsum_le_tsum (fun n => (b n).2.2)
        ((sS.mul_left 2).mul_left (1 - Real.cos (θ j))) sQ
      rw [tsum_mul_left, tsum_mul_left, hsum] at h1
      have h2 : θ j ^ 2 ≤ Real.pi ^ 2 / 2 * (1 - Real.cos (θ j)) := by
        have h3 := Real.cos_le_one_sub_mul_cos_sq (x := θ j)
          ((hθ j).trans (by linarith [Real.pi_pos]))
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
        have h5 : Real.pi ^ 2 / 2 * (1 - 2 / Real.pi ^ 2 * θ j ^ 2) =
            Real.pi ^ 2 / 2 - θ j ^ 2 := by
          field_simp
        linarith
      have h6 := mul_le_mul_of_nonneg_right h2 hL0
      have h7 := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 8)
      simp only [hQ]
      linarith
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => tsum_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE0 : ∀ j, 0 ≤ E j := fun j => tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨a1, a2, a3⟩ := hj 0
  obtain ⟨b1, b2, b3⟩ := hj 1
  have hδL : 0 ≤ δ ^ 2 * L := mul_nonneg (sq_nonneg _) hL0
  have hαL : α ^ 2 * (δ ^ 2 * L) = θ 0 ^ 2 * L + θ 1 ^ 2 * L := by
    rw [← mul_assoc, hα, Fin.sum_univ_two, add_mul]
  have hpi : 0 ≤ Real.pi ^ 2 * (δ ^ 2 * L) := mul_nonneg (sq_nonneg _) hδL
  have h0 := hQ0 0
  have h1 := hQ0 1
  have h2 := hE0 0
  have h3 := hE0 1
  have h4 : 0 ≤ θ 0 ^ 2 * L := mul_nonneg (sq_nonneg _) hL0
  have h5 : 0 ≤ θ 1 ^ 2 * L := mul_nonneg (sq_nonneg _) hL0
  simp only [Fin.sum_univ_two, add_mul, one_mul]
  change δ ^ 2 * L + 1 / 4 * (Q 0 + Q 1) ≤ δ ^ 2 * L + α ^ 2 * (δ ^ 2 * L) + (E 0 + E 1) ∧
    δ ^ 2 * L + α ^ 2 * (δ ^ 2 * L) + (E 0 + E 1) ≤
      Real.pi ^ 2 / 2 * (δ ^ 2 * L + 1 / 4 * (Q 0 + Q 1)) + 4 * (δ ^ 2 * L + 1 / 4 * (Q 0 + Q 1))
  rw [hαL]
  constructor
  · linarith
  · linarith

/-- The first norm of a function of a pair as a sum over the frequencies. -/
private lemma blocks_pairH1 {N : ℕ} [NeZero N] (δ : ℝ) (s : ℤ) (w : Site N → Plane → ℂ)
    (hw : ∀ x, Summable fun n => (wgt δ n ^ s * ‖w x n‖) ^ 2)
    (G : Site N → Plane → ℂ) (hG : ∀ κ n, G κ n = ((wgt δ n ^ s : ℝ) : ℂ) * block w κ n) :
    (∀ κ, Summable fun n => ‖G κ n‖ ^ 2) ∧
      pairH1Sq δ s w = ∑ κ, (δ ^ 2 * (∑' n, ‖G κ n‖ ^ 2) +
        1 / 4 * ∑ j, ∑' n, (‖halfPhase κ (fwd j) * G κ (n + fwd j) - G κ n‖ ^ 2 +
          ‖halfPhase κ (fwd j) * G κ n - G κ (n + fwd j)‖ ^ 2)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set g : Site N → Plane → ℂ := fun x n => ((wgt δ n ^ s : ℝ) : ℂ) * w x n with hg
  have hgn : ∀ x n, wgt δ n ^ s * ‖w x n‖ = ‖g x n‖ := fun x n => by
    simp only [hg, blocks_norm_wgt]
  have hgG : ∀ κ n, block g κ n = G κ n := fun κ n => by
    rw [hG]
    exact blocks_block_mul (fun m => ((wgt δ m ^ s : ℝ) : ℂ)) w κ n
  have par : ∀ (F : Site N → Plane → ℂ) (n : Plane),
      ∑ x, ‖F x n‖ ^ 2 = (N : ℝ) ^ 2 * ∑ κ, ‖block F κ n‖ ^ 2 := fun F n => by
    rw [block_parseval, mul_inv_cancel_left₀ (pow_ne_zero 2 hN0.ne')]
  have sg : ∀ x, Summable fun n => ‖g x n‖ ^ 2 := fun x => by simpa only [hgn] using hw x
  have sG : ∀ κ, Summable fun n => ‖G κ n‖ ^ 2 := by
    intro κ
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((summable_sum (s := Finset.univ) fun x _ => sg x).mul_left ((N : ℝ) ^ 2)⁻¹)
    rw [← block_parseval g n, ← hgG]
    exact Finset.single_le_sum (f := fun κ => ‖block g κ n‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ κ)
  refine ⟨sG, ?_⟩
  have sG1 : ∀ κ (j : Fin 2), Summable fun n => ‖G κ (n + fwd j)‖ ^ 2 := fun κ j =>
    (sG κ).comp_injective (Equiv.addRight (fwd j)).injective
  set A : Fin 2 → Site N → Plane → ℂ := fun j κ n =>
    halfPhase κ (fwd j) * G κ (n + fwd j) - G κ n with hA
  set B : Fin 2 → Site N → Plane → ℂ := fun j κ n =>
    halfPhase κ (fwd j) * G κ (n - fwd j) - G κ n with hB
  have sA : ∀ j κ, Summable fun n => ‖A j κ n‖ ^ 2 := fun j κ =>
    blocks_sub_summable (blocks_mul_summable (sG1 κ j) (blocks_norm_halfPhase _ _)) (sG κ)
  have sB : ∀ j κ, Summable fun n => ‖B j κ n‖ ^ 2 := fun j κ =>
    blocks_sub_summable (blocks_mul_summable (F := fun n => G κ (n - fwd j))
      ((sG κ).comp_injective (Equiv.subRight (fwd j)).injective) (blocks_norm_halfPhase _ _))
      (sG κ)
  set D₁ : Fin 2 → Site N → Plane → ℂ := fun j x n =>
    g (x + toSite (fwd j)) (n + fwd j) - g x n with hD₁
  set D₂ : Fin 2 → Site N → Plane → ℂ := fun j x n => g x (n - fwd j) - g x n with hD₂
  have b1 : ∀ j κ n, block (D₁ j) κ n = A j κ n := fun j κ n => by
    simp only [hD₁, hA, blocks_block_sub, blocks_block_fwd, hgG]
  have b2 : ∀ j κ n, block (D₂ j) κ n = B j κ n := fun j κ n => by
    simp only [hD₂, hB, blocks_block_sub, blocks_block_bwd, hgG]
  have sD₁ : ∀ j x, Summable fun n => ‖D₁ j x n‖ ^ 2 := fun j x =>
    blocks_sub_summable ((sg (x + toSite (fwd j))).comp_injective
      (Equiv.addRight (fwd j)).injective) (sg x)
  have sD₂ : ∀ j x, Summable fun n => ‖D₂ j x n‖ ^ 2 := fun j x =>
    blocks_sub_summable ((sg x).comp_injective (Equiv.subRight (fwd j)).injective) (sg x)
  have h0 : ∑ x, ∑' n, ‖g x n‖ ^ 2 = (N : ℝ) ^ 2 * ∑ κ, ∑' n, ‖G κ n‖ ^ 2 := by
    rw [← Summable.tsum_finsetSum fun x _ => sg x, ← Summable.tsum_finsetSum fun κ _ => sG κ,
      ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [par g n, hgG]
  have s3 : ∀ x (j : Fin 2), Summable fun n => ‖D₁ j x n‖ ^ 2 + ‖D₂ j x n‖ ^ 2 := fun x j =>
    (sD₁ j x).add (sD₂ j x)
  have s4 : ∀ κ (j : Fin 2), Summable fun n => ‖A j κ n‖ ^ 2 + ‖B j κ n‖ ^ 2 := fun κ j =>
    (sA j κ).add (sB j κ)
  have h1 : ∑ x, ∑' n, ∑ j, (‖D₁ j x n‖ ^ 2 + ‖D₂ j x n‖ ^ 2) =
      (N : ℝ) ^ 2 * ∑ κ, ∑' n, ∑ j, (‖A j κ n‖ ^ 2 + ‖B j κ n‖ ^ 2) := by
    rw [← Summable.tsum_finsetSum fun x _ => summable_sum fun j _ => s3 x j,
      ← Summable.tsum_finsetSum fun κ _ => summable_sum fun j _ => s4 κ j, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have e : ∀ j, ∑ x, (‖D₁ j x n‖ ^ 2 + ‖D₂ j x n‖ ^ 2) =
        (N : ℝ) ^ 2 * ∑ κ, (‖A j κ n‖ ^ 2 + ‖B j κ n‖ ^ 2) := fun j => by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, par (D₁ j) n, par (D₂ j) n]
      simp only [b1, b2]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, Finset.sum_comm]
  have hBA : ∀ j κ, ∑' n, ‖B j κ n‖ ^ 2 =
      ∑' n, ‖halfPhase κ (fwd j) * G κ n - G κ (n + fwd j)‖ ^ 2 := fun j κ => by
    rw [← (Equiv.addRight (fwd j)).tsum_eq fun n => ‖B j κ n‖ ^ 2]
    simp only [hB, Equiv.coe_addRight, add_sub_cancel_right]
  have h2 : ∀ κ, ∑' n, ∑ j, (‖A j κ n‖ ^ 2 + ‖B j κ n‖ ^ 2) =
      ∑ j, ∑' n, (‖halfPhase κ (fwd j) * G κ (n + fwd j) - G κ n‖ ^ 2 +
        ‖halfPhase κ (fwd j) * G κ n - G κ (n + fwd j)‖ ^ 2) := fun κ => by
    rw [Summable.tsum_finsetSum fun j _ => s4 κ j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have sC : Summable fun n => ‖halfPhase κ (fwd j) * G κ n - G κ (n + fwd j)‖ ^ 2 :=
      blocks_sub_summable (blocks_mul_summable (sG κ) (blocks_norm_halfPhase _ _)) (sG1 κ j)
    rw [(sA j κ).tsum_add (sB j κ), hBA, (show Summable fun n =>
      ‖halfPhase κ (fwd j) * G κ (n + fwd j) - G κ n‖ ^ 2 from sA j κ).tsum_add sC]
  change (δ / N) ^ 2 * (∑ x, ∑' n, (wgt δ n ^ s * ‖w x n‖) ^ 2) +
    (1 / (2 * (N : ℝ))) ^ 2 * ∑ x, ∑' n, ∑ j, (‖D₁ j x n‖ ^ 2 + ‖D₂ j x n‖ ^ 2) = _
  simp only [hgn]
  rw [h0, h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_congr rfl fun κ _ => h2 κ]
  congr 1
  · field_simp
  · field_simp
    ring

/-- The first norm of a pair function and the sum of those of its blocks. -/
private lemma blocks_pair_le {N : ℕ} [NeZero N] (δ : ℝ) (s : ℤ) (hδ : 0 < δ)
    (w : Site N → Plane → ℂ) (hw : ∀ x, Summable fun n => (wgt δ n ^ s * ‖w x n‖) ^ 2) :
    pairH1Sq δ s w ≤ ∑ κ, h1Sq δ s (lenR (scaledFreq δ κ)) (block w κ) ∧
      ∑ κ, h1Sq δ s (lenR (scaledFreq δ κ)) (block w κ) ≤
        (Real.pi ^ 2 / 2 + 4) * pairH1Sq δ s w := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set G : Site N → Plane → ℂ := fun κ n => ((wgt δ n ^ s : ℝ) : ℂ) * block w κ n with hG
  obtain ⟨sG, heq⟩ := blocks_pairH1 δ s w hw G fun _ _ => rfl
  have key : ∀ κ : Site N,
      δ ^ 2 * (∑' n, ‖G κ n‖ ^ 2) +
          1 / 4 * (∑ j, ∑' n, (‖halfPhase κ (fwd j) * G κ (n + fwd j) - G κ n‖ ^ 2 +
            ‖halfPhase κ (fwd j) * G κ n - G κ (n + fwd j)‖ ^ 2)) ≤
        h1Sq δ s (lenR (scaledFreq δ κ)) (block w κ) ∧
      h1Sq δ s (lenR (scaledFreq δ κ)) (block w κ) ≤
        (Real.pi ^ 2 / 2 + 4) * (δ ^ 2 * (∑' n, ‖G κ n‖ ^ 2) +
          1 / 4 * (∑ j, ∑' n, (‖halfPhase κ (fwd j) * G κ (n + fwd j) - G κ n‖ ^ 2 +
            ‖halfPhase κ (fwd j) * G κ n - G κ (n + fwd j)‖ ^ 2))) := by
    intro κ
    rw [blocks_h1_eq δ s _ (block w κ) (G κ) (fun _ => rfl) (sG κ)]
    set θ : Fin 2 → ℝ := ![Real.pi * (lift κ).1 / N, Real.pi * (lift κ).2 / N] with hθ
    have hbound : ∀ a : ZMod N, |Real.pi * a.valMinAbs / N| ≤ Real.pi / 2 := fun a => by
      have h1 := ZMod.natAbs_valMinAbs_le a
      have h2 : 2 * a.valMinAbs.natAbs ≤ N := by omega
      have h3 : 2 * |(a.valMinAbs : ℝ)| ≤ N := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast h2
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast,
        div_le_div_iff₀ hN0 two_pos]
      nlinarith [Real.pi_pos]
    refine blocks_mode δ _ (G κ) (sG κ) θ (fun j => ?_) ?_
      (fun j => halfPhase κ (fwd j)) (fun j => ?_)
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact hbound κ.1
      · exact hbound κ.2
    · obtain ⟨m1, m2⟩ := blocks_mesh hδ.ne' κ
      have hsq : lenR (scaledFreq δ κ) ^ 2 =
          (scaledFreq δ κ).1 ^ 2 + (scaledFreq δ κ).2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [hsq, Fin.sum_univ_two]
      simp only [hθ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← m1, ← m2]
      ring
    · rw [blocks_halfPhase_exp, Complex.exp_mul_I]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [hθ, fwd]
      · simp [hθ, fwd]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact Finset.sum_le_sum fun κ _ => (key κ).1
  · rw [heq, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ _ => (key κ).2

/-- The first norm of a pair function in its blocks, before (26.9) [eq:P9]. -/
theorem block_h1 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ) (s : ℤ), 0 < δ →
    ∀ w : Site N → Plane → ℂ, (∀ x, Summable fun n => (wgt δ n ^ s * ‖w x n‖) ^ 2) →
    c * pairH1Sq δ s w ≤ ∑ κ, h1Sq δ s (lenR (scaledFreq δ κ)) (block w κ) ∧
      ∑ κ, h1Sq δ s (lenR (scaledFreq δ κ)) (block w κ) ≤ C * pairH1Sq δ s w := by
  refine ⟨1, Real.pi ^ 2 / 2 + 4, one_pos, by positivity, ?_⟩
  intro N _ δ s hδ w hw
  rw [one_mul]
  exact blocks_pair_le δ s hδ w hw

/-! ### The dual norm -/

/-- The pairing of `g` with blocks `φ` is bounded through the sum of blocks. -/
private lemma blocks_dual_key {N : ℕ} [NeZero N] (δ t : ℝ) (s : ℤ) (hδ : 0 < δ)
    (g : Site N → Plane → ℂ) (hg : PairDualLe δ s g t) (φ : Site N → Plane → ℂ)
    (hφ : ∀ κ, (φ κ).support.Finite) :
    ‖∑ κ, (δ : ℂ) ^ 2 * ∑' n, star (block g κ n) * φ κ n‖ ≤
      t * Real.sqrt (∑ κ, h1Sq δ (-s) (lenR (scaledFreq δ κ)) (φ κ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set f : Site N → Plane → ℂ := fun x n =>
    ∑ μ : Site N, phase N μ x * star (halfPhase μ n) * φ μ n with hf
  set T : Finset Plane := Finset.univ.biUnion fun μ => (hφ μ).toFinset with hT
  have h0 : ∀ μ : Site N, ∀ n ∉ T, φ μ n = 0 := by
    intro μ n hn
    by_contra h
    exact hn (Finset.mem_biUnion.2 ⟨μ, Finset.mem_univ _, (hφ μ).mem_toFinset.2 h⟩)
  have hfT : ∀ x, ∀ n ∉ T, f x n = 0 := fun x n hn => by
    simp only [hf, h0 _ n hn, mul_zero, Finset.sum_const_zero]
  have hffin : ∀ x, (f x).support.Finite := fun x =>
    T.finite_toSet.subset fun n hn => by
      by_contra h
      exact hn (hfT x n h)
  have hblock : ∀ κ, block f κ = φ κ := by
    intro κ
    funext n
    have h1 : ∀ μ : Site N, block (fun x m => phase N μ x * star (halfPhase μ m) * φ μ m) κ n =
        if μ = κ then φ μ n else 0 := by
      intro μ
      have h2 : ∑ x, star (phase N κ x) * halfPhase κ n *
            (phase N μ x * star (halfPhase μ n) * φ μ n) =
          halfPhase κ n * star (halfPhase μ n) * φ μ n * star (∑ x, phase N (κ - μ) x) := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [blocks_star_phase_sub]
        ring
      unfold block
      rw [h2, phase_sum]
      by_cases h : μ = κ
      · subst h
        have h3 := blocks_halfPhase_star μ n
        rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, h3, one_mul, star_pow, star_natCast,
          mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hN0), mul_one]
      · have h' : κ - μ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
        rw [ite_eq_right h', ite_eq_right h, star_zero, mul_zero, mul_zero]
    calc block f κ n = ∑ μ, block (fun x m => phase N μ x * star (halfPhase μ m) * φ μ m) κ n :=
          blocks_block_sum _ _ κ n
      _ = φ κ n := by
          rw [Finset.sum_congr rfl fun μ _ => h1 μ]
          simp
  have hsum : ∀ n, ∑ x, star (g x n) * f x n =
      (N : ℂ) ^ 2 * ∑ μ, star (block g μ n) * φ μ n := by
    intro n
    have h1 : ∀ μ, (N : ℂ) ^ 2 * (star (block g μ n) * φ μ n) =
        ∑ x, star (g x n) * (phase N μ x * star (halfPhase μ n) * φ μ n) := by
      intro μ
      have h2 : star (block g μ n) = ((N : ℂ) ^ 2)⁻¹ *
          ∑ x, phase N μ x * star (halfPhase μ n) * star (g x n) := by
        unfold block
        rw [star_mul', star_sum, star_inv₀, star_pow, star_natCast]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', star_mul', star_star]
      rw [h2, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hN0), one_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
  have hpair : ((δ / N : ℝ) : ℂ) ^ 2 * ∑ x, ∑' n, star (g x n) * f x n =
      ∑ κ, (δ : ℂ) ^ 2 * ∑' n, star (block g κ n) * φ κ n := by
    have l : ∑ x, ∑' n, star (g x n) * f x n = ∑ n ∈ T, ∑ x, star (g x n) * f x n := by
      rw [Finset.sum_comm (s := T)]
      exact Finset.sum_congr rfl fun x _ => tsum_eq_sum fun n hn => by rw [hfT x n hn, mul_zero]
    have r : ∀ κ, ∑' n, star (block g κ n) * φ κ n = ∑ n ∈ T, star (block g κ n) * φ κ n :=
      fun κ => tsum_eq_sum fun n hn => by rw [h0 κ n hn, mul_zero]
    have e : ((δ / N : ℝ) : ℂ) ^ 2 * (N : ℂ) ^ 2 = (δ : ℂ) ^ 2 := by
      push_cast
      field_simp
    rw [l, Finset.sum_congr rfl fun n _ => hsum n, ← Finset.mul_sum, ← mul_assoc, e,
      Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ => by rw [r]
  have hsf : ∀ x, Summable fun n => (wgt δ n ^ (-s) * ‖f x n‖) ^ 2 := fun x =>
    summable_of_hasFiniteSupport ((hffin x).subset fun n hn h => hn (by simp [h]))
  have h1 := (blocks_pair_le δ (-s) hδ f hsf).1
  simp only [hblock] at h1
  have h2 := hg.2 f hffin
  rw [hpair] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hg.1)

/-- A bound for a sum of pairings with one test for each index splits into one bound for each
index, with square summable constants. -/
private lemma blocks_split {ι : Type*} [Fintype ι] (Λ : ι → (Plane → ℂ) → ℂ)
    (Q : ι → (Plane → ℂ) → ℝ) (hΛ : ∀ i (c : ℂ) φ, Λ i (c • φ) = c * Λ i φ)
    (hQ : ∀ i (c : ℂ) φ, Q i (c • φ) = ‖c‖ ^ 2 * Q i φ) (hQ0 : ∀ i φ, 0 ≤ Q i φ) (t : ℝ)
    (ht : 0 ≤ t) (key : ∀ φ : ι → Plane → ℂ, (∀ i, (φ i).support.Finite) →
      ‖∑ i, Λ i (φ i)‖ ≤ t * Real.sqrt (∑ i, Q i (φ i))) :
    ∃ τ : ι → ℝ, (∀ i, 0 ≤ τ i ∧ ∀ f : Plane → ℂ, f.support.Finite →
      ‖Λ i f‖ ≤ τ i * Real.sqrt (Q i f)) ∧ ∑ i, τ i ^ 2 ≤ t ^ 2 := by
  classical
  have hfin0 : (0 : Plane → ℂ).support.Finite := by simp
  have Λ0 : ∀ i, Λ i 0 = 0 := fun i => by simpa using hΛ i 0 0
  have Q0 : ∀ i, Q i 0 = 0 := fun i => by simpa using hQ i 0 0
  have one : ∀ i (f : Plane → ℂ), f.support.Finite → ‖Λ i f‖ ≤ t * Real.sqrt (Q i f) := by
    intro i f hf
    have h := key (Pi.single i f) fun j => by
      by_cases hj : j = i
      · subst hj
        rwa [Pi.single_eq_same]
      · rwa [Pi.single_eq_of_ne hj]
    have e1 : ∑ j, Λ j ((Pi.single i f : ι → Plane → ℂ) j) = Λ i f := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Λ0])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    have e2 : ∑ j, Q j ((Pi.single i f : ι → Plane → ℂ) j) = Q i f := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Q0])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    rwa [e1, e2] at h
  set R : ι → Set ℝ := fun i =>
    {r | ∃ φ : Plane → ℂ, φ.support.Finite ∧ r = ‖Λ i φ‖ / Real.sqrt (Q i φ)} with hR
  have hmem : ∀ i, (0 : ℝ) ∈ R i := fun i => ⟨0, hfin0, by rw [Λ0, norm_zero, zero_div]⟩
  have hbdd : ∀ i, BddAbove (R i) := by
    refine fun i => ⟨t, ?_⟩
    rintro r ⟨φ, hφ, rfl⟩
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (Q i φ)) with h | h
    · rw [← h, div_zero]
      exact ht
    · rw [div_le_iff₀ h]
      exact one i φ hφ
  set τ : ι → ℝ := fun i => sSup (R i) with hτ
  have τ0 : ∀ i, 0 ≤ τ i := fun i => le_csSup (hbdd i) (hmem i)
  refine ⟨τ, fun i => ⟨τ0 i, fun f hf => ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le (Real.sqrt_nonneg (Q i f)) with h | h
    · have := one i f hf
      rw [← h, mul_zero] at this ⊢
      exact this
    · rw [← div_le_iff₀ h]
      exact le_csSup (hbdd i) ⟨f, hf, rfl⟩
  have main : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ^ 2 * ∑ i, τ i ^ 2 ≤ t ^ 2 := by
    intro r hr
    have hex : ∀ i, ∃ ψ : Plane → ℂ, ψ.support.Finite ∧ Q i ψ = (r * τ i) ^ 2 ∧
        ∃ p : ℝ, Λ i ψ = p ∧ (r * τ i) ^ 2 ≤ p := by
      intro i
      rcases eq_or_lt_of_le (τ0 i) with h | h
      · refine ⟨0, hfin0, ?_, 0, ?_, ?_⟩
        · rw [Q0, ← h, mul_zero, zero_pow two_ne_zero]
        · rw [Λ0, Complex.ofReal_zero]
        · rw [← h, mul_zero, zero_pow two_ne_zero]
      have hrτ : 0 < r * τ i := mul_pos hr.1 h
      have hlt : r * τ i < sSup (R i) := by
        have := mul_lt_mul_of_pos_right hr.2 h
        rwa [one_mul] at this
      obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ := exists_lt_of_lt_csSup ⟨0, hmem i⟩ hlt
      set q := Real.sqrt (Q i φ) with hq
      have hq0 : 0 < q := by
        refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
        rw [← h, div_zero] at ha
        linarith
      have hΛ0 : 0 < ‖Λ i φ‖ := by
        have := (lt_div_iff₀ hq0).1 ha
        exact lt_of_le_of_lt (mul_nonneg hrτ.le hq0.le) this
      set c : ℂ := ((r * τ i / q : ℝ) : ℂ) * (star (Λ i φ) / (‖Λ i φ‖ : ℂ)) with hc
      have hcn : ‖c‖ = r * τ i / q := by
        rw [hc, norm_mul, norm_div, norm_star, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hrτ.le hq0.le), Real.norm_of_nonneg hΛ0.le,
          div_self hΛ0.ne', mul_one]
      refine ⟨c • φ, hφ.subset (Function.support_const_smul_subset c φ), ?_,
        r * τ i * (‖Λ i φ‖ / q), ?_, ?_⟩
      · have hq2 : Q i φ = q ^ 2 := (Real.sq_sqrt (hQ0 i φ)).symm
        rw [hQ, hcn, hq2]
        field_simp
      · have hne : (‖Λ i φ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΛ0.ne'
        have hcc : star (Λ i φ) * Λ i φ = (‖Λ i φ‖ : ℂ) ^ 2 := Complex.conj_mul' _
        have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
        rw [hΛ, hc, mul_assoc, div_mul_eq_mul_div, hcc]
        push_cast
        field_simp
      · rw [sq]
        exact mul_le_mul_of_nonneg_left ha.le hrτ.le
    choose ψ hψ hQψ p hΛψ hp using hex
    have h := key ψ hψ
    rw [Finset.sum_congr rfl fun i _ => hΛψ i, Finset.sum_congr rfl fun i _ => hQψ i,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at h
    set S := ∑ i, (r * τ i) ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSp : S ≤ t * Real.sqrt S :=
      (Finset.sum_le_sum fun i _ => hp i).trans ((le_abs_self _).trans h)
    have e : r ^ 2 * ∑ i, τ i ^ 2 = S := by
      rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_pow _ _ _).symm
    rw [e]
    rcases eq_or_lt_of_le hS0 with h0 | h0
    · rw [← h0]
      exact sq_nonneg _
    have hr0 : 0 < Real.sqrt S := Real.sqrt_pos.2 h0
    have h2 : Real.sqrt S ≤ t := by
      refine le_of_mul_le_mul_right ?_ hr0
      rwa [Real.mul_self_sqrt hS0]
    have h3 := pow_le_pow_left₀ hr0.le h2 2
    rwa [Real.sq_sqrt hS0] at h3
  have htend : Filter.Tendsto (fun r : ℝ => r ^ 2 * ∑ i, τ i ^ 2) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑ i, τ i ^ 2)) := by
    have h : Continuous fun r : ℝ => r ^ 2 * ∑ i, τ i ^ 2 := by fun_prop
    have := h.tendsto 1
    rw [one_pow, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) main)

/-- The dual norm of a pair function in its blocks, before (26.9) [eq:P9]. -/
theorem block_dual : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ t : ℝ) (s : ℤ), 0 < δ →
    ∀ g : Site N → Plane → ℂ, (∀ x, Summable fun n => (wgt δ n ^ s * ‖g x n‖) ^ 2) →
    PairDualLe δ s g t →
    ∃ τ : Site N → ℝ, (∀ κ, DualLe δ s (lenR (scaledFreq δ κ)) (block g κ) (τ κ)) ∧
      ∑ κ, τ κ ^ 2 ≤ C * t ^ 2 := by
  refine ⟨1, one_pos, fun N _ δ t s hδ g _ hg => ?_⟩
  obtain ⟨τ, hτ, hsum⟩ := blocks_split
    (fun κ φ => (δ : ℂ) ^ 2 * ∑' n, star (block g κ n) * φ n)
    (fun κ φ => h1Sq δ (-s) (lenR (scaledFreq δ κ)) φ)
    (fun κ c φ => by
      have h : ∀ n, star (block g κ n) * (c • φ) n = c * (star (block g κ n) * φ n) := fun n => by
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [tsum_congr h, tsum_mul_left]
      ring)
    (fun κ c φ => blocks_h1_smul δ (-s) _ c φ) (fun κ φ => blocks_h1_nonneg δ (-s) _ φ) t hg.1
    (fun φ hφ => blocks_dual_key δ t s hδ g hg φ hφ)
  exact ⟨τ, fun κ => ⟨(hτ κ).1, (hτ κ).2⟩, by rwa [one_mul]⟩

/-! ### The commutator -/

/-- The character of the center, split into a character of `x` and a half-grid phase. -/
private lemma blocks_char {N : ℕ} [NeZero N] (p : Plane) (x : Site N) (n : Plane) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((p.1 * (pairMid x n).1 + p.2 * (pairMid x n).2 : ℝ) : ℂ)) =
      phase N (toSite p) x *
        Complex.exp (-(Real.pi * Complex.I * ((p.1 * n.1 + p.2 * n.2 : ℤ) : ℂ) / N)) := by
  have h1 : ((p.1 : ℤ) : ZMod N) * x.1 = ((p.1 * (x.1.val : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h2 : ((p.2 : ℤ) : ZMod N) * x.2 = ((p.2 * (x.2.val : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [phase, toSite]
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [pairMid]
  push_cast
  ring

/-- A coefficient of the center shifts the frequency of the blocks. -/
private lemma blocks_coef_le {N : ℕ} [NeZero N] (c : Plane → ℂ) (hc : Summable fun p => ‖c p‖)
    (D : Site N → Plane → ℂ) (κ : Site N) (n : Plane) :
    ‖block (fun x m => coefFn c (pairMid x m) * D x m) κ n‖ ≤
      ∑' p, ‖c p‖ * ‖block D (κ - toSite p) n‖ := by
  set ε : Plane → ℂ := fun p =>
    Complex.exp (-(Real.pi * Complex.I * ((p.1 * n.1 + p.2 * n.2 : ℤ) : ℂ) / N)) with hε
  have hεn : ∀ p, ‖ε p‖ = 1 := fun p => by
    have : ε p = Complex.exp (((-(Real.pi * ((p.1 * n.1 + p.2 * n.2 : ℤ) : ℝ) / N) : ℝ) : ℂ) *
        Complex.I) := by
      simp only [hε]
      congr 1
      push_cast
      ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hcoef : ∀ x, coefFn c (pairMid x n) = ∑' p, c p * (phase N (toSite p) x * ε p) :=
    fun x => tsum_congr fun p => by rw [blocks_char]
  have hphase : ∀ (μ x : Site N), ‖phase N μ x‖ = 1 := fun μ x => by
    simp only [phase, norm_mul, AddChar.norm_apply, mul_one]
  have hs : ∀ x : Site N, Summable fun p => c p * (phase N (toSite p) x * ε p) := fun x =>
    Summable.of_norm (hc.congr fun p => by rw [norm_mul, norm_mul, hphase, hεn, one_mul, mul_one])
  set F : Plane → Site N → ℂ := fun p x => ((N : ℂ) ^ 2)⁻¹ *
    (star (phase N κ x) * halfPhase κ n * (c p * (phase N (toSite p) x * ε p) * D x n)) with hF
  have hsF : ∀ x, Summable fun p => F p x := fun x =>
    (((hs x).mul_right (D x n)).mul_left _).mul_left _
  have h1 : block (fun x m => coefFn c (pairMid x m) * D x m) κ n = ∑' p, ∑ x, F p x := by
    rw [Summable.tsum_finsetSum fun x _ => hsF x]
    unfold block
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hF]
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_right, ← hcoef]
  have h2 : ∀ p, ∑ x, F p x = c p * (ε p * halfPhase κ n * star (halfPhase (κ - toSite p) n)) *
      block D (κ - toSite p) n := by
    intro p
    unfold block
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 := blocks_halfPhase_star (κ - toSite p) n
    rw [blocks_star_phase_sub]
    simp only [hF]
    linear_combination (-(((N : ℂ) ^ 2)⁻¹ * (star (phase N κ x) * halfPhase κ n *
      (c p * (phase N (toSite p) x * ε p) * D x n)))) * h3
  have h4 : ∀ p, ‖∑ x, F p x‖ = ‖c p‖ * ‖block D (κ - toSite p) n‖ := fun p => by
    rw [h2]
    simp only [norm_mul, norm_star, hεn, blocks_norm_halfPhase, mul_one]
  have h5 : Summable fun p => ‖∑ x, F p x‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (hc.mul_right (∑ μ : Site N, ‖block D μ n‖))
    rw [h4]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun μ => ‖block D μ n‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ _)) (norm_nonneg _)
  rw [h1]
  refine (norm_tsum_le_tsum_norm h5).trans (le_of_eq (tsum_congr h4))

private lemma blocks_lenZ_norm (n : Plane) : lenZ n = ‖(⟨n.1, n.2⟩ : ℂ)‖ := by
  rw [lenZ, Complex.norm_def, Complex.normSq_apply, sq, sq]

/-- The weight changes by at most `2 δ` in ratio over one unit step. -/
private lemma blocks_wgt_ratio {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (n v : Plane)
    (hv : lenZ v = 1) : |wgt δ n / wgt δ (n + v) - 1| ≤ 2 * δ := by
  have h1 : |lenZ (n + v) - lenZ n| ≤ 1 := by
    have h := abs_norm_sub_norm_le (⟨(n + v).1, (n + v).2⟩ : ℂ) ⟨n.1, n.2⟩
    have e : (⟨(n + v).1, (n + v).2⟩ : ℂ) - ⟨n.1, n.2⟩ = ⟨v.1, v.2⟩ := by
      apply Complex.ext <;> simp
    rw [e, ← blocks_lenZ_norm, ← blocks_lenZ_norm, ← blocks_lenZ_norm, hv] at h
    exact h
  have h2 : ∀ a b : ℝ, |Real.sqrt (1 + a ^ 2) - Real.sqrt (1 + b ^ 2)| ≤ |a - b| := by
    intro a b
    have hn : ∀ x : ℝ, ‖(⟨1, x⟩ : ℂ)‖ = Real.sqrt (1 + x ^ 2) := fun x => by
      rw [Complex.norm_def, Complex.normSq_apply, sq]
      norm_num
    have h := abs_norm_sub_norm_le (⟨1, a⟩ : ℂ) ⟨1, b⟩
    have e : (⟨1, a⟩ : ℂ) - ⟨1, b⟩ = ((a - b : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rwa [e, hn, hn, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h
  set d := Real.sqrt (1 + (δ * lenZ (n + v)) ^ 2) - Real.sqrt (1 + (δ * lenZ n) ^ 2) with hd
  have h3 : |d| ≤ δ := by
    refine (h2 _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
    exact mul_le_of_le_one_right hδ h1
  have h4 : wgt δ n / wgt δ (n + v) = Real.exp d := by
    rw [wgt, wgt, ← Real.exp_sub, hd]
    congr 1
    ring
  rw [h4]
  exact (Real.abs_exp_sub_one_le (h3.trans hδ1)).trans (by linarith)

/-- A scaled difference of a block, with a phase near one, in the weighted second norm. -/
private lemma blocks_shift_le {δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (W : Plane → ℂ) (hW : W.support.Finite) (v : Plane) (j : Fin 2)
    (hv : v = fwd j ∨ v = -fwd j) (h : ℂ) (hh : ‖h‖ = 1) (hh1 : ‖h - 1‖ ≤ δ * α) :
    l2Sq δ 1 (fun n => ((1 / (2 * δ) : ℝ) : ℂ) * (h * W (n + v) - W n)) ≤
      3 * h1Sq δ 1 α W := by
  set G : Plane → ℂ := fun n => ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * W n with hG
  have hGfin : G.support.Finite := hW.subset fun n hn h0 => hn (by simp [hG, h0])
  have sG : Summable fun n => ‖G n‖ ^ 2 := blocks_sq_summable hGfin
  have sGv : Summable fun n => ‖G (n + v)‖ ^ 2 :=
    sG.comp_injective (Equiv.addRight v).injective
  have sD : Summable fun n => ‖G (n + v) - G n‖ ^ 2 := blocks_sub_summable sGv sG
  have hv1 : lenZ v = 1 := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rcases hv with rfl | rfl <;> simp [lenZ, fwd]
    · rcases hv with rfl | rfl <;> simp [lenZ, fwd]
  set L := ∑' n, ‖G n‖ ^ 2 with hL
  set E := ∑ j, ∑' n, ‖G (n + fwd j) - G n‖ ^ 2 with hE
  have hDE : ∑' n, ‖G (n + v) - G n‖ ^ 2 ≤ E := by
    have h1 : ∑' n, ‖G (n + v) - G n‖ ^ 2 = ∑' n, ‖G (n + fwd j) - G n‖ ^ 2 := by
      rcases hv with rfl | rfl
      · rfl
      · rw [← (Equiv.addRight (fwd j)).tsum_eq fun n => ‖G (n + -fwd j) - G n‖ ^ 2]
        refine tsum_congr fun n => ?_
        rw [Equiv.coe_addRight, add_neg_cancel_right, norm_sub_rev]
    rw [h1]
    exact Finset.single_le_sum (f := fun j => ∑' n, ‖G (n + fwd j) - G n‖ ^ 2)
      (fun _ _ => tsum_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
  have hpt : ∀ n, wgt δ n ^ (1 : ℤ) *
        ‖((1 / (2 * δ) : ℝ) : ℂ) * (h * W (n + v) - W n)‖ ≤
      1 / (2 * δ) * ‖G (n + v) - G n‖ + α / 2 * ‖G n‖ + ‖G (n + v)‖ := by
    intro n
    have hw0 : (wgt δ (n + v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (blocks_wgt_pos _ _).ne'
    set r : ℝ := wgt δ n / wgt δ (n + v) - 1 with hr
    have hdec : ((wgt δ n ^ (1 : ℤ) : ℝ) : ℂ) * (h * W (n + v) - W n) =
        h * (G (n + v) - G n) + (h - 1) * G n + h * (r : ℂ) * G (n + v) := by
      simp only [hG, hr, zpow_one, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
      field_simp
      ring
    have hr2 : |r| ≤ 2 * δ := blocks_wgt_ratio hδ.le hδ1 n v hv1
    have hnorm : wgt δ n ^ (1 : ℤ) * ‖h * W (n + v) - W n‖ ≤
        ‖G (n + v) - G n‖ + δ * α * ‖G n‖ + 2 * δ * ‖G (n + v)‖ := by
      rw [← blocks_norm_wgt, hdec]
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [norm_mul, hh, one_mul]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)
      · rw [norm_mul, norm_mul, hh, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hr2 (norm_nonneg _)
    have hk : (0 : ℝ) ≤ 1 / (2 * δ) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hnorm hk).trans (le_of_eq ?_)
    field_simp
  have hsq : ∀ n, (wgt δ n ^ (1 : ℤ) *
        ‖((1 / (2 * δ) : ℝ) : ℂ) * (h * W (n + v) - W n)‖) ^ 2 ≤
      3 / (4 * δ ^ 2) * ‖G (n + v) - G n‖ ^ 2 + 3 * α ^ 2 / 4 * ‖G n‖ ^ 2 +
        3 * ‖G (n + v)‖ ^ 2 := by
    intro n
    have h0 : 0 ≤ wgt δ n ^ (1 : ℤ) *
        ‖((1 / (2 * δ) : ℝ) : ℂ) * (h * W (n + v) - W n)‖ :=
      mul_nonneg (zpow_nonneg (blocks_wgt_pos _ _).le _) (norm_nonneg _)
    refine (pow_le_pow_left₀ h0 (hpt n) 2).trans ?_
    have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    refine (h3 _ _ _).trans (le_of_eq ?_)
    ring
  have sR := ((sD.mul_left (3 / (4 * δ ^ 2))).add (sG.mul_left (3 * α ^ 2 / 4))).add
    (sGv.mul_left 3)
  have sL := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq sR
  have hsum := Summable.tsum_le_tsum hsq sL sR
  have hLv : ∑' n, ‖G (n + v)‖ ^ 2 = L := (Equiv.addRight v).tsum_eq fun n => ‖G n‖ ^ 2
  rw [((sD.mul_left _).add (sG.mul_left _)).tsum_add (sGv.mul_left 3),
    (sD.mul_left _).tsum_add (sG.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    hLv] at hsum
  rw [blocks_h1_eq δ 1 α W G (fun _ => rfl) sG, l2Sq]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg δ)).trans ?_
  have e : δ ^ 2 * (3 / (4 * δ ^ 2) * (∑' n, ‖G (n + v) - G n‖ ^ 2) + 3 * α ^ 2 / 4 * L +
        3 * L) =
      3 / 4 * (∑' n, ‖G (n + v) - G n‖ ^ 2) + 3 / 4 * (α ^ 2 * (δ ^ 2 * L)) +
        3 * (δ ^ 2 * L) := by
    field_simp
  rw [e]
  have hL0 : 0 ≤ δ ^ 2 * L := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have h1 : 0 ≤ α ^ 2 * (δ ^ 2 * L) := mul_nonneg (sq_nonneg _) hL0
  have h2 : 0 ≤ ∑' n, ‖G (n + v) - G n‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  change _ ≤ 3 * ((1 + α ^ 2) * (δ ^ 2 * L) + E)
  linarith

/-- The blocks of the identity and of the scaled differences. -/
private lemma blocks_step {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (w : Site N → Plane → ℂ) (hw : ∀ x, (w x).support.Finite) (κ : Site N)
    (t : Option (Fin 4 × Bool)) :
    (block (pairStep δ t w) κ).support.Finite ∧
      l2Sq δ 1 (block (pairStep δ t w) κ) ≤
        3 * h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) ∧
      (block w κ = 0 → block (pairStep δ t w) κ = 0) := by
  set W := block w κ with hWdef
  set α := lenR (scaledFreq δ κ) with hα
  have hW : W.support.Finite := by
    refine (Set.finite_iUnion fun x => hw x).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_iUnion, not_exists, Function.mem_support, not_not] at h
    exact hn (by simp [hWdef, block, h])
  have hsh : ∀ v : Plane, (fun n => W (n + v)).support.Finite := fun v =>
    hW.preimage (add_left_injective v).injOn
  have hfin : ∀ (a h : ℂ) (v : Plane), (fun n => a * (h * W (n + v) - W n)).support.Finite := by
    intro a h v
    refine ((hsh v).union hW).subset fun n hn => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hn (by simp [hc.1, hc.2])
  have hstep : ∀ i : Fin 4, ∃ j : Fin 2, unitStep i = fwd j ∨ unitStep i = -fwd j := by
    intro i
    fin_cases i
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨1, Or.inr rfl⟩
  have hphase : ∀ i : Fin 4, ‖halfPhase κ (unitStep i) - 1‖ ≤ δ * α := by
    intro i
    obtain ⟨m1, m2⟩ := blocks_mesh hδ.ne' κ
    have hb : ∀ a b : ℝ, |δ * a| ≤ δ * Real.sqrt (a ^ 2 + b ^ 2) ∧
        |δ * b| ≤ δ * Real.sqrt (a ^ 2 + b ^ 2) := by
      intro a b
      rw [abs_mul, abs_mul, abs_of_pos hδ, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact ⟨mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) hδ.le,
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))) hδ.le⟩
    have h1 := (hb (scaledFreq δ κ).1 (scaledFreq δ κ).2).1
    have h2 := (hb (scaledFreq δ κ).1 (scaledFreq δ κ).2).2
    change _ ≤ δ * α at h1 h2
    have hx : |Real.pi * (((lift κ).1 * (unitStep i).1 + (lift κ).2 * (unitStep i).2 : ℤ) : ℝ) /
        N| ≤ δ * α := by
      have u0 : unitStep 0 = (1, 0) := rfl
      have u1 : unitStep 1 = (-1, 0) := rfl
      have u2 : unitStep 2 = (0, 1) := rfl
      have u3 : unitStep 3 = (0, -1) := rfl
      rw [m1] at h1
      rw [m2] at h2
      fin_cases i <;> simp only [Fin.reduceFinMk, u0, u1, u2, u3, mul_one, mul_zero, add_zero,
        zero_add, mul_neg, Int.cast_neg, neg_div, abs_neg] <;> assumption
    rw [blocks_halfPhase_exp, mul_comm]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans hx
  have hnone : l2Sq δ 1 W ≤ 3 * h1Sq δ 1 α W := by
    have h1 : l2Sq δ 1 W ≤ h1Sq δ 1 α W := by
      have h0 : 0 ≤ l2Sq δ 1 W := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
      unfold h1Sq
      refine le_trans ?_ (le_add_of_nonneg_right
        (tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact le_mul_of_one_le_left h0 (by nlinarith [sq_nonneg α])
    linarith [blocks_h1_nonneg δ 1 α W]
  rcases t with - | ⟨i, b⟩
  · exact ⟨hW, hnone, id⟩
  obtain ⟨j, hj⟩ := hstep i
  have main : ∀ v : Plane, (v = fwd j ∨ v = -fwd j) →
      (∀ n, block (pairStep δ (some (i, b)) w) κ n =
        ((1 / (2 * δ) : ℝ) : ℂ) * (halfPhase κ (unitStep i) * W (n + v) - W n)) →
      (block (pairStep δ (some (i, b)) w) κ).support.Finite ∧
        l2Sq δ 1 (block (pairStep δ (some (i, b)) w) κ) ≤ 3 * h1Sq δ 1 α W ∧
        (W = 0 → block (pairStep δ (some (i, b)) w) κ = 0) := by
    intro v hv he
    have he' : block (pairStep δ (some (i, b)) w) κ =
        fun n => ((1 / (2 * δ) : ℝ) : ℂ) * (halfPhase κ (unitStep i) * W (n + v) - W n) :=
      funext he
    rw [he']
    refine ⟨hfin _ _ _, blocks_shift_le hδ hδ1 W hW v j hv _ (blocks_norm_halfPhase _ _)
      (hphase i), fun h0 => ?_⟩
    funext n
    simp [h0]
  cases b
  · refine main (unitStep i) hj fun n => ?_
    simp only [pairStep, blocks_block_const, blocks_block_sub, blocks_block_fwd, ← hWdef]
  · refine main (-unitStep i) ?_ fun n => ?_
    · rcases hj with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, neg_neg])
    · simp only [pairStep, blocks_block_const, blocks_block_sub, blocks_block_bwd, ← hWdef,
        ← sub_eq_add_neg]

/-! ### The tail of the coefficients -/

/-- The sum over a square of a function of the max norm, shell by shell. -/
private lemma blocks_box (φ : ℕ → ℝ) (R : ℕ) :
    ∑ m ∈ Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R, φ (max m.1.natAbs m.2.natAbs) =
      φ 0 + ∑ r ∈ Finset.range R, 8 * ((r : ℝ) + 1) * φ (r + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hsub : Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R ⊆
        Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) ×ˢ
          Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) :=
      Finset.product_subset_product (Finset.Icc_subset_Icc (by omega) (by omega))
        (Finset.Icc_subset_Icc (by omega) (by omega))
    have hval : ∀ m ∈ (Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) ×ˢ
          Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ)) \
        (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R),
        φ (max m.1.natAbs m.2.natAbs) = φ (R + 1) := by
      intro m hm
      simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc] at hm
      congr 1
      omega
    have hcard : ((Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ) ×ˢ
          Finset.Icc (-((R + 1 : ℕ) : ℤ)) (R + 1 : ℕ)) \
        (Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R)).card = 8 * (R + 1) := by
      rw [Finset.card_sdiff_of_subset hsub]
      simp only [Finset.card_product, Int.card_Icc]
      rw [show (((R + 1 : ℕ) : ℤ) + 1 - -((R + 1 : ℕ) : ℤ)).toNat = 2 * R + 3 by omega,
        show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [← Finset.sum_sdiff hsub, ih, Finset.sum_congr rfl hval, Finset.sum_const, hcard,
      Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring

/-- The telescoping bound for the reciprocal nineteenth powers. -/
private lemma blocks_power_tail (m k : ℕ) :
    (∑ r ∈ Finset.Ico m (m + k), (((r : ℝ) + 1) ^ 19)⁻¹ ≤
      2 * ((((m : ℝ) + 1) ^ 18)⁻¹ - ((((m + k : ℕ) : ℝ) + 1) ^ 18)⁻¹)) ∧
      ∀ r : ℕ, (r : ℝ) + 1 ≠ 0 := by
  refine ⟨?_, fun r => by positivity⟩
  have step : ∀ x : ℝ, 1 ≤ x → (x ^ 19)⁻¹ ≤ 2 * ((x ^ 18)⁻¹ - ((x + 1) ^ 18)⁻¹) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    set q := x / (x + 1) with hq
    have hq0 : 0 ≤ q := div_nonneg hx0.le (by linarith)
    have hq1 : q ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h1 : q ^ 18 ≤ q := pow_le_of_le_one hq0 hq1 (by norm_num)
    have h2 : 1 ≤ 2 * x * (1 - q) := by
      have : 2 * x * (1 - q) = 2 * x / (x + 1) := by
        rw [hq]
        field_simp
        ring
      rw [this, le_div_iff₀ (by linarith)]
      linarith
    have h3 : 1 ≤ 2 * x * (1 - q ^ 18) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have e : 2 * ((x ^ 18)⁻¹ - ((x + 1) ^ 18)⁻¹) = (x ^ 19)⁻¹ * (2 * x * (1 - q ^ 18)) := by
      rw [hq, div_pow]
      field_simp
    rw [e]
    exact le_mul_of_one_le_right (by positivity) h3
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m k)]
    have h := step (((m + k : ℕ) : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have e : (((m + k + 1 : ℕ) : ℝ) + 1) = (((m + k : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
    rw [e]
    linarith

/-- The tail of `Σ_p (1 + |p|)^(-20)` over the lattice points with `|p| ≥ g`. -/
private lemma blocks_tail (g : ℝ) (hg : 0 ≤ g) (u : Finset Plane) :
    ∑ p ∈ u, (if g ≤ lenZ p then ((1 + lenZ p) ^ 20)⁻¹ else 0) ≤
      9 * 2 ^ 19 / (1 + g) ^ 18 := by
  set φ : ℕ → ℝ := fun m => if g ≤ 2 * (m : ℝ) then (((m : ℝ) + 1) ^ 20)⁻¹ else 0 with hφ
  have hφ0 : ∀ m, 0 ≤ φ m := fun m => by
    simp only [hφ]
    split_ifs <;> positivity
  have h1 : ∀ p : Plane, (if g ≤ lenZ p then ((1 + lenZ p) ^ 20)⁻¹ else 0) ≤
      φ (max p.1.natAbs p.2.natAbs) := by
    intro p
    set m := max p.1.natAbs p.2.natAbs with hm
    have hm1 : (m : ℝ) ≤ lenZ p := by
      have h : ∀ a b : ℤ, ((a.natAbs : ℕ) : ℝ) ≤ Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
        intro a b
        rw [Nat.cast_natAbs, Int.cast_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      rcases max_choice p.1.natAbs p.2.natAbs with e | e <;> rw [hm, e]
      · exact h p.1 p.2
      · rw [lenZ, add_comm]
        exact h p.2 p.1
    have hm2 : lenZ p ≤ 2 * (m : ℝ) := by
      have h : ∀ a : ℤ, a.natAbs ≤ m → (a : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        intro a ha
        have h' : |(a : ℝ)| ≤ (m : ℝ) := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast ha
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h' 2
      have h3 := h p.1 (le_max_left _ _)
      have h4 := h p.2 (le_max_right _ _)
      rw [lenZ, Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (m : ℝ)]
    split_ifs with h
    · simp only [hφ, ite_eq_left (h.trans hm2)]
      have : (m : ℝ) + 1 ≤ 1 + lenZ p := by linarith
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) this 20)
    · exact hφ0 m
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ p ∈ u, p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R := by
    refine ⟨u.sup fun p => max p.1.natAbs p.2.natAbs, fun p hp => ?_⟩
    exact max_le_iff.1 (Finset.le_sup (f := fun p : Plane => max p.1.natAbs p.2.natAbs) hp)
  have hsub : u ⊆ Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R := by
    intro p hp
    have := hR p hp
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  set ψ : ℕ → ℝ := fun m => ((m : ℝ) + 1) * φ m with hψ
  have h2 : φ 0 + ∑ r ∈ Finset.range R, 8 * ((r : ℝ) + 1) * φ (r + 1) ≤
      9 * ∑ m ∈ Finset.range (R + 1), ψ m := by
    rw [Finset.sum_range_succ', mul_add, add_comm (9 * _), Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun r _ => ?_)
    · simp only [hψ, Nat.cast_zero, zero_add, one_mul]
      linarith [hφ0 0]
    · have h3 := hφ0 (r + 1)
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      simp only [hψ]
      push_cast
      nlinarith [mul_nonneg h4 h3]
  set m₀ := ⌈g / 2⌉₊ with hm₀
  have h3 : ∑ m ∈ Finset.range (R + 1), ψ m ≤
      ∑ r ∈ Finset.Ico m₀ (m₀ + (R + 1)), (((r : ℝ) + 1) ^ 19)⁻¹ := by
    have h4 : ∀ m, ψ m = if g ≤ 2 * (m : ℝ) then (((m : ℝ) + 1) ^ 19)⁻¹ else 0 := by
      intro m
      simp only [hψ, hφ]
      split_ifs
      · have : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [pow_succ _ 19, mul_inv, mul_comm (((m : ℝ) + 1) ^ 19)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ this, one_mul]
      · rw [mul_zero]
    simp only [h4]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => by positivity
    rw [Finset.mem_filter, Finset.mem_range] at hm
    have h5 : m₀ ≤ m := Nat.ceil_le.2 (by linarith [hm.2])
    rw [Finset.mem_Ico]
    omega
  have h6 : (((m₀ : ℝ) + 1) ^ 18)⁻¹ ≤ 2 ^ 18 / (1 + g) ^ 18 := by
    have h7 : g / 2 ≤ m₀ := Nat.le_ceil _
    have h8 : (1 + g) / 2 ≤ (m₀ : ℝ) + 1 := by linarith
    have h9 := inv_anti₀ (pow_pos (by linarith : (0 : ℝ) < (1 + g) / 2) 18)
      (pow_le_pow_left₀ (by linarith) h8 18)
    rwa [div_pow, inv_div] at h9
  have h10 := (blocks_power_tail m₀ (R + 1)).1
  have h11 : (0 : ℝ) ≤ ((((m₀ + (R + 1) : ℕ) : ℝ) + 1) ^ 18)⁻¹ := by positivity
  have e : 9 * 2 ^ 19 / (1 + g) ^ 18 = 9 * (2 * (2 ^ 18 / (1 + g) ^ 18)) := by ring
  calc ∑ p ∈ u, (if g ≤ lenZ p then ((1 + lenZ p) ^ 20)⁻¹ else 0)
      ≤ ∑ p ∈ u, φ (max p.1.natAbs p.2.natAbs) := Finset.sum_le_sum fun p _ => h1 p
    _ ≤ ∑ p ∈ Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R,
          φ (max p.1.natAbs p.2.natAbs) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hφ0 _
    _ = φ 0 + ∑ r ∈ Finset.range R, 8 * ((r : ℝ) + 1) * φ (r + 1) := blocks_box φ R
    _ ≤ 9 * ∑ m ∈ Finset.range (R + 1), ψ m := h2
    _ ≤ 9 * (2 * (2 ^ 18 / (1 + g) ^ 18)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        linarith
    _ = 9 * 2 ^ 19 / (1 + g) ^ 18 := e.symm

private lemma blocks_weight_summable :
    Summable fun p : Plane => ((1 + lenZ p) ^ 20)⁻¹ := by
  have h0 : ∀ p : Plane, 0 ≤ lenZ p := fun p => Real.sqrt_nonneg _
  refine summable_of_sum_le (c := 9 * 2 ^ 19 / (1 + 0) ^ 18)
    (fun p => by have := h0 p; simp only [Pi.zero_apply]; positivity) fun u => ?_
  have h := blocks_tail 0 le_rfl u
  simpa only [h0, ite_true] using h

/-- A weighted sum over the integer frequencies, grouped by the class on the torus. -/
private lemma blocks_group {N : ℕ} [NeZero N] (a : Plane → ℝ) (ha0 : ∀ p, 0 ≤ a p)
    (ha : Summable a) (F : Site N → ℝ) :
    ∑' p, a p * F (toSite p) =
      ∑ m : Site N, (∑' p, if (toSite p : Site N) = m then a p else 0) * F m := by
  have hs : ∀ m : Site N, Summable fun p => if (toSite p : Site N) = m then a p else 0 :=
    fun m => by
      refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) ha
      · split_ifs
        exacts [ha0 p, le_rfl]
      · split_ifs
        exacts [le_rfl, ha0 p]
  have h : ∀ p, a p * F (toSite p) =
      ∑ m : Site N, (if (toSite p : Site N) = m then a p else 0) * F m := fun p => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [tsum_congr h, Summable.tsum_finsetSum fun m _ => (hs m).mul_right (F m)]
  exact Finset.sum_congr rfl fun m _ => tsum_mul_right

private lemma blocks_lenZ_lift {N : ℕ} [NeZero N] (p : Plane) :
    lenZ (lift (toSite p : Site N)) ≤ lenZ p := by
  have h : ∀ a : ℤ, ((a : ZMod N).valMinAbs : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
    intro a
    have h1 := ZMod.natAbs_min_of_le_div_two N (a : ZMod N).valMinAbs a
      (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
    have h2 : |((a : ZMod N).valMinAbs : ℝ)| ≤ |(a : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_natAbs]
      exact_mod_cast h1
    rw [← sq_abs, ← sq_abs (a : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  exact Real.sqrt_le_sqrt (add_le_add (h p.1) (h p.2))

/-- Transfer of the commutator between two sets of frequencies at distance at least `g`: the
convolution of §26.3 [sub:lattice-3], with the folding of frequencies. At `g = 0` this is the
bound of the commutator itself. -/
theorem block_comm_gap : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (δ Γ g : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ g →
    ∀ (c : Option (Fin 4 × Bool) → Plane → ℂ), (∀ t, CoefLe Γ (c t)) →
    ∀ S S' : Finset (Site N), (∀ κ ∈ S, ∀ κ' ∈ S', g ≤ lenZ (lift (κ - κ'))) →
    ∀ w : Site N → Plane → ℂ, (∀ x, (w x).support.Finite) → (∀ κ ∉ S', block w κ = 0) →
    ∑ κ ∈ S, l2Sq δ 1 (block (pairComm δ c w) κ) ≤
      (C * Γ / (1 + g) ^ 18) ^ 2 * ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) := by
  refine ⟨16 * (9 * 2 ^ 19), by norm_num, ?_⟩
  intro N _ δ Γ g hδ hδ1 hg0 c hc S S' hgap w hw hS'
  have h0 : ∀ p : Plane, 0 ≤ lenZ p := fun p => Real.sqrt_nonneg _
  have hw0 : ∀ p : Plane, (0 : ℝ) < (1 + lenZ p) ^ 20 := fun p =>
    pow_pos (by linarith [h0 p]) 20
  have hΓ : 0 ≤ Γ := le_trans (mul_nonneg (norm_nonneg _) (hw0 0).le) (hc none 0)
  set K : ℝ := 9 * 2 ^ 19 / (1 + g) ^ 18 with hK
  set H : ℝ := ∑ κ, h1Sq δ 1 (lenR (scaledFreq δ κ)) (block w κ) with hH
  set V : Option (Fin 4 × Bool) → Site N → Plane → ℂ := fun t κ => block (pairStep δ t w) κ
    with hV
  have hstep := fun t κ => blocks_step hδ hδ1 w hw κ t
  have hcb : ∀ t p, ‖c t p‖ ≤ Γ * ((1 + lenZ p) ^ 20)⁻¹ := fun t p => by
    rw [← div_eq_mul_inv, le_div_iff₀ (hw0 p)]
    exact hc t p
  have hcs : ∀ t, Summable fun p => ‖c t p‖ := fun t =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hcb t) (blocks_weight_summable.mul_left Γ)
  set a : Option (Fin 4 × Bool) → Plane → ℝ := fun t p => if g ≤ lenZ p then ‖c t p‖ else 0
    with ha
  have ha0 : ∀ t p, 0 ≤ a t p := fun t p => by
    simp only [ha]
    split_ifs
    exacts [norm_nonneg _, le_rfl]
  have has : ∀ t, Summable (a t) := fun t => by
    refine Summable.of_nonneg_of_le (ha0 t) (fun p => ?_) (hcs t)
    simp only [ha]
    split_ifs
    exacts [le_rfl, norm_nonneg _]
  have hasum : ∀ t, ∑' p, a t p ≤ Γ * K := fun t => by
    refine Real.tsum_le_of_sum_le (ha0 t) fun u => ?_
    have h1 : ∀ p, a t p ≤ Γ * (if g ≤ lenZ p then ((1 + lenZ p) ^ 20)⁻¹ else 0) := fun p => by
      simp only [ha]
      split_ifs
      exacts [hcb t p, (mul_zero Γ).ge]
    refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (blocks_tail g hg0 u) hΓ
  set A : Option (Fin 4 × Bool) × Site N → ℝ := fun q =>
    ∑' p, if (toSite p : Site N) = q.2 then a q.1 p else 0 with hA
  have hA0 : ∀ q, 0 ≤ A q := fun q => tsum_nonneg fun p => by
    split_ifs
    exacts [ha0 _ p, le_rfl]
  have hAle : ∑ q, A q ≤ 9 * (Γ * K) := by
    have h1 : ∀ t, ∑ m : Site N, A (t, m) = ∑' p, a t p := fun t => by
      have h := blocks_group (N := N) (a t) (ha0 t) (has t) fun _ => 1
      simp only [mul_one] at h
      exact h.symm
    rw [Fintype.sum_prod_type]
    simp only [h1]
    refine (Finset.sum_le_sum fun t _ => hasum t).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  set U : Site N → Option (Fin 4 × Bool) × Site N → Plane → ℝ := fun κ q n =>
    wgt δ n ^ (1 : ℤ) * ‖V q.1 (κ - q.2) n‖ with hU
  have hw1 : ∀ n, 0 ≤ wgt δ n ^ (1 : ℤ) := fun n => zpow_nonneg (blocks_wgt_pos δ n).le _
  have hU0 : ∀ κ q n, 0 ≤ U κ q n := fun κ q n => mul_nonneg (hw1 n) (norm_nonneg _)
  have sU : ∀ κ q, Summable fun n => U κ q n ^ 2 := fun κ q => by
    refine summable_of_hasFiniteSupport ((hstep q.1 (κ - q.2)).1.subset fun n hn h => hn ?_)
    simp only [hU, hV, h, norm_zero, mul_zero, zero_pow two_ne_zero]
  have hpt : ∀ κ ∈ S, ∀ n, wgt δ n ^ (1 : ℤ) * ‖block (pairComm δ c w) κ n‖ ≤
      ∑ q, A q * U κ q n := by
    intro κ hκ n
    have h1 : block (pairComm δ c w) κ n =
        ∑ t, block (fun x m => coefFn (c t) (pairMid x m) * pairStep δ t w x m) κ n :=
      blocks_block_sum Finset.univ
        (fun t x m => coefFn (c t) (pairMid x m) * pairStep δ t w x m) κ n
    have h2 : ∀ t, ‖block (fun x m => coefFn (c t) (pairMid x m) * pairStep δ t w x m) κ n‖ ≤
        ∑ m, A (t, m) * ‖V t (κ - m) n‖ := by
      intro t
      refine (blocks_coef_le (c t) (hcs t) _ κ n).trans (le_of_eq ?_)
      have h3 : ∀ p, ‖c t p‖ * ‖block (pairStep δ t w) (κ - toSite p) n‖ =
          a t p * ‖V t (κ - toSite p) n‖ := by
        intro p
        simp only [ha, hV]
        split_ifs with h
        · rfl
        have hnot : κ - toSite p ∉ S' := fun hmem => by
          have h4 := hgap κ hκ _ hmem
          rw [sub_sub_cancel] at h4
          exact h (h4.trans (blocks_lenZ_lift p))
        have h5 := (hstep t (κ - toSite p)).2.2 (hS' _ hnot)
        rw [h5, Pi.zero_apply, norm_zero, mul_zero, mul_zero]
      rw [tsum_congr h3]
      exact blocks_group (a t) (ha0 t) (has t) fun m => ‖V t (κ - m) n‖
    have h6 : ‖block (pairComm δ c w) κ n‖ ≤ ∑ q : Option (Fin 4 × Bool) × Site N,
        A q * ‖V q.1 (κ - q.2) n‖ := by
      rw [h1, Fintype.sum_prod_type]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => h2 t)
    refine (mul_le_mul_of_nonneg_left h6 (hw1 n)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by simp only [hU]; ring
  have hsq : ∀ κ ∈ S, l2Sq δ 1 (block (pairComm δ c w) κ) ≤
      (∑ q, A q) * ∑ q, A q * l2Sq δ 1 (V q.1 (κ - q.2)) := by
    intro κ hκ
    have h1 : ∀ n, (wgt δ n ^ (1 : ℤ) * ‖block (pairComm δ c w) κ n‖) ^ 2 ≤
        (∑ q, A q) * ∑ q, A q * U κ q n ^ 2 := by
      intro n
      refine (pow_le_pow_left₀ (mul_nonneg (hw1 n) (norm_nonneg _)) (hpt κ hκ n) 2).trans ?_
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun q _ => hA0 q)
        (fun q _ => mul_nonneg (hA0 q) (sq_nonneg _)) fun q _ => le_of_eq ?_
      ring
    have sR : Summable fun n => (∑ q, A q) * ∑ q, A q * U κ q n ^ 2 :=
      (summable_sum fun q _ => (sU κ q).mul_left (A q)).mul_left _
    have sL := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h1 sR
    have h2 := Summable.tsum_le_tsum h1 sL sR
    rw [tsum_mul_left, Summable.tsum_finsetSum fun q _ => (sU κ q).mul_left (A q)] at h2
    simp only [tsum_mul_left] at h2
    refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg δ)).trans (le_of_eq ?_)
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ (δ ^ 2)]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_left_comm]
    rfl
  have hl0 : ∀ t κ, 0 ≤ l2Sq δ 1 (V t κ) := fun t κ =>
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have hshift : ∀ q : Option (Fin 4 × Bool) × Site N,
      ∑ κ ∈ S, l2Sq δ 1 (V q.1 (κ - q.2)) ≤ 3 * H := by
    intro q
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun κ _ _ => hl0 _ _).trans ?_
    have e : ∑ κ, l2Sq δ 1 (V q.1 (κ - q.2)) = ∑ κ, l2Sq δ 1 (V q.1 κ) :=
      Equiv.sum_comp (Equiv.subRight q.2) fun κ => l2Sq δ 1 (V q.1 κ)
    rw [e, hH, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ _ => (hstep q.1 κ).2.1
  have hAsum0 : 0 ≤ ∑ q, A q := Finset.sum_nonneg fun q _ => hA0 q
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => blocks_h1_nonneg _ _ _ _
  have hmain : ∑ κ ∈ S, l2Sq δ 1 (block (pairComm δ c w) κ) ≤
      (∑ q, A q) * ((∑ q, A q) * (3 * H)) := by
    refine (Finset.sum_le_sum hsq).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ hAsum0
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hshift q) (hA0 q)
  refine hmain.trans ?_
  have h1 : (∑ q, A q) * ((∑ q, A q) * (3 * H)) ≤ 9 * (Γ * K) * (9 * (Γ * K) * (3 * H)) := by
    have h2 : 0 ≤ 9 * (Γ * K) := hAsum0.trans hAle
    exact mul_le_mul hAle (mul_le_mul_of_nonneg_right hAle (by positivity))
      (mul_nonneg hAsum0 (by positivity)) h2
  have e : (16 * (9 * 2 ^ 19) * Γ / (1 + g) ^ 18) ^ 2 = 256 * (Γ * K) ^ 2 := by
    rw [hK]
    ring
  rw [e]
  have h3 := mul_nonneg (sq_nonneg (Γ * K)) hH0
  linarith

end AndersonEdge.Chart
