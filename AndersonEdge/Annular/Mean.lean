module

public import AndersonEdge.Form.Grid
public import AndersonEdge.Scale
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The massive corrector and its mean

The corrector `Y = (u + L)⁻¹ Z` of §21.3 [sub:propagate-3], the mean (21.5) [eq:W29] of the
quadratic term, and the constant `m`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge.Annular

open Anderson2D.Fourier (phase)

/-- The range of the parameters of §21.3 [sub:propagate-3] on a square of `N × N` sites: size `u`,
mesh `h`, variance factor `γ`. The energy does not occur. -/
structure AnnRange (N : ℕ) (h u γ : ℝ) : Prop where
  /-- The size is at least one. -/
  one_le_u : 1 ≤ u
  /-- The mesh is positive. -/
  h_pos : 0 < h
  /-- The mesh is at most one half. -/
  h_le : h ≤ 1 / 2
  /-- The scaled side `R = hN` is at least one. -/
  side : 1 ≤ h * N
  /-- The variance factor from below. -/
  half_le : 1 / 2 ≤ γ
  /-- The variance factor from above. -/
  le_two : γ ≤ 2

variable {N : ℕ} [NeZero N]

/-- The input `Z` of variance `γ/(uh²)` as a function of standard Gaussians `X`
(§21.1 [sub:propagate-1]). -/
def noiseZ (h u γ : ℝ) (X : Site N → ℝ) (x : Site N) : ℝ :=
  Real.sqrt γ * X x / (h * Real.sqrt u)

/-- The corrector `Y = (u + L)⁻¹ Z` of §21.3 [sub:propagate-3]. -/
def corr (h u γ : ℝ) (X : Site N → ℝ) : Site N → ℝ :=
  gridMult (fun k => ((Real.sqrt γ /
    (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) : ℝ) : ℂ)) X

/-- `Q(x) = (2h²)⁻¹ Σ_{y ∼ x} (Y y - Y x)²` of §21.3 [sub:propagate-3]. -/
def corrQ (h : ℝ) (Y : Site N → ℝ) (x : Site N) : ℝ := gridQuad Y x / (h * N) ^ 2

/-- The counterterm with mass `μ`, `Σ_k ρ(k)/(μ + ρ(k))²` with integer frequencies; at `μ = 1` it is
`c_N` of (3.4) [gauge:counter]. -/
def massCounter (N : ℕ) [NeZero N] (μ : ℝ) : ℝ :=
  ∑ k : Site N, gridSymbol k / (μ + gridSymbol k) ^ 2

/-- The mean of `Q`, first expression in (21.5) [eq:W29]. -/
def corrMean (N : ℕ) [NeZero N] (h u γ : ℝ) : ℝ := γ / u * massCounter N ((h * N) ^ 2 * u)

/-- The centred quadratic term `W = Q - E Q` of §21.3 [sub:propagate-3]. -/
def corrW (h u γ : ℝ) (X : Site N → ℝ) (x : Site N) : ℝ :=
  corrQ h (corr h u γ X) x - corrMean N h u γ

/-- The local bounds in (21.6) [eq:W30] with constant `K`: the fourth norm of the gradient and the
second norms of `V = uY` and of `Q` on unit squares. -/
def CorrLoc (K h u : ℝ) (Y : Site N → ℝ) : Prop :=
  ∀ a : Site N, h ^ 2 * ∑ x with h * torusDist a x ≤ 1,
    (((Y (x + (1, 0)) - Y x) / h) ^ 4 + ((Y (x + (0, 1)) - Y x) / h) ^ 4 +
      (u * Y x) ^ 2 + corrQ h Y x ^ 2) ≤ K

/-! ### The characters and the symbol -/

/-- The character is multiplicative in the site. -/
private lemma mean_phase_add (k x y : Site N) :
    phase N k (x + y) = phase N k x * phase N k y := by
  simp only [phase, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- Conjugation of a character reflects the site. -/
private lemma mean_phase_neg (k x : Site N) :
    phase N k (-x) = (starRingEnd ℂ) (phase N k x) := by
  simp only [phase, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg, AddChar.map_neg_eq_conj]

/-- Reflecting the frequency of a character reflects the site. -/
private lemma mean_phase_neg_freq (k x : Site N) : phase N (-k) x = phase N k (-x) := by
  simp only [phase, Prod.fst_neg, Prod.snd_neg, mul_neg, neg_mul]

/-- The squared distance of a character of `ℤ/N` from one. -/
private lemma mean_norm_sub_one (j : ZMod N) :
    ‖(ZMod.stdAddChar j : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have h : (ZMod.stdAddChar j : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * j.val / N : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have harg : 2 * Real.pi * j.val / N / 2 = Real.pi * j.val / N := by ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, harg, Real.norm_eq_abs, sq_abs]
  ring

/-- `ρ(k)` through the characters at the two unit steps, §3.1 [ext:2.1]. -/
private lemma mean_symbol_norm (k : Site N) :
    gridSymbol k = (N : ℝ) ^ 2 * (‖phase N k (1, 0) - 1‖ ^ 2 + ‖phase N k (0, 1) - 1‖ ^ 2) := by
  have h1 : phase N k (1, 0) = ZMod.stdAddChar k.1 := by
    simp [phase]
  have h2 : phase N k (0, 1) = ZMod.stdAddChar k.2 := by
    simp [phase]
  rw [h1, h2, mean_norm_sub_one, mean_norm_sub_one, gridSymbol]
  ring

/-- The distance of a character from one is even in the step. -/
private lemma mean_norm_step_neg (k e : Site N) :
    ‖phase N k (-e) - 1‖ = ‖phase N k e - 1‖ := by
  have h : (starRingEnd ℂ) (phase N k e) - 1 = (starRingEnd ℂ) (phase N k e - 1) := by
    rw [map_sub, map_one]
  rw [mean_phase_neg, h, RCLike.norm_conj]

/-- The symbol is even in the frequency. -/
private lemma mean_symbol_neg (k : Site N) : gridSymbol (-k) = gridSymbol k := by
  have h : ∀ e : Site N, ‖phase N (-k) e - 1‖ = ‖phase N k e - 1‖ := fun e => by
    rw [mean_phase_neg_freq, mean_norm_step_neg]
  rw [mean_symbol_norm, mean_symbol_norm k, h, h]

/-! ### Sums over squares of `ℤ²`, for (21.5) [eq:W29] -/

/-- The difference quotient of the arctangent on `[x, y]`, `0 ≤ x`. -/
private lemma mean_arctan {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (y - x) / (1 + y ^ 2) ≤ Real.arctan y - Real.arctan x ∧
      Real.arctan y - Real.arctan x ≤ (y - x) / (1 + x ^ 2) := by
  obtain ⟨c, ⟨hc1, hc2⟩, h⟩ := exists_hasDerivAt_eq_slope Real.arctan
    (fun t => 1 / (1 + t ^ 2)) hxy Real.continuous_arctan.continuousOn
    (fun t _ => Real.hasDerivAt_arctan t)
  have hyx : 0 < y - x := sub_pos.mpr hxy
  have h' : 1 / (1 + c ^ 2) = (Real.arctan y - Real.arctan x) / (y - x) := h
  have e : Real.arctan y - Real.arctan x = (y - x) / (1 + c ^ 2) := by
    rw [div_eq_mul_one_div (y - x), h', mul_div_cancel₀ _ hyx.ne']
  have hc0 : 0 ≤ c := hx.trans hc1.le
  have hy0 : 0 ≤ y := hx.trans hxy.le
  rw [e]
  constructor
  · exact div_le_div_of_nonneg_left hyx.le (by positivity) (by nlinarith)
  · exact div_le_div_of_nonneg_left hyx.le (by positivity) (by nlinarith)

/-- One row of a square: `Σ_{1 ≤ x ≤ n} n/(n² + x²)` is `π/4` up to `1/(2n)`. -/
private lemma mean_row {n : ℕ} (hn : 0 < n) :
    Real.pi / 4 - (2 * (n : ℝ))⁻¹ ≤
        ∑ x ∈ Finset.range n, (n : ℝ) / ((n : ℝ) ^ 2 + ((x : ℝ) + 1) ^ 2) ∧
      ∑ x ∈ Finset.range n, (n : ℝ) / ((n : ℝ) ^ 2 + ((x : ℝ) + 1) ^ 2) ≤ Real.pi / 4 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set F : ℕ → ℝ := fun x => Real.arctan ((x : ℝ) / n) with hF
  have htel : ∑ x ∈ Finset.range n, (F (x + 1) - F x) = Real.pi / 4 := by
    rw [Finset.sum_range_sub]
    simp only [hF]
    rw [div_self hn'.ne', Nat.cast_zero, zero_div, Real.arctan_one, Real.arctan_zero, sub_zero]
  have hstep : ∀ x : ℕ, (n : ℝ) / ((n : ℝ) ^ 2 + ((x : ℝ) + 1) ^ 2) ≤ F (x + 1) - F x ∧
      F (x + 1) - F x ≤ (n : ℝ) / ((n : ℝ) ^ 2 + (x : ℝ) ^ 2) := by
    intro x
    have hlt : (x : ℝ) / n < ((x : ℝ) + 1) / n := by
      gcongr
      linarith
    have h := mean_arctan (by positivity) hlt
    have e1 : (((x : ℝ) + 1) / n - (x : ℝ) / n) / (1 + (((x : ℝ) + 1) / n) ^ 2) =
        (n : ℝ) / ((n : ℝ) ^ 2 + ((x : ℝ) + 1) ^ 2) := by
      field_simp
      ring
    have e2 : (((x : ℝ) + 1) / n - (x : ℝ) / n) / (1 + ((x : ℝ) / n) ^ 2) =
        (n : ℝ) / ((n : ℝ) ^ 2 + (x : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e1, e2] at h
    simpa only [hF, Nat.cast_add, Nat.cast_one] using h
  refine ⟨?_, (Finset.sum_le_sum fun x _ => (hstep x).1).trans_eq htel⟩
  set g : ℕ → ℝ := fun x => (n : ℝ) / ((n : ℝ) ^ 2 + (x : ℝ) ^ 2) with hg
  have hup : Real.pi / 4 ≤ ∑ x ∈ Finset.range n, g x :=
    htel.symm.trans_le (Finset.sum_le_sum fun x _ => (hstep x).2)
  have hshift : (∑ x ∈ Finset.range n, g x) + g n = (∑ x ∈ Finset.range n, g (x + 1)) + g 0 :=
    (Finset.sum_range_succ g n).symm.trans (Finset.sum_range_succ' g n)
  have hg0 : g 0 = (n : ℝ)⁻¹ := by
    simp only [hg, Nat.cast_zero]
    field_simp
    ring
  have hgn : g n = (2 * (n : ℝ))⁻¹ := by
    simp only [hg]
    field_simp
    ring
  have hg1 : ∑ x ∈ Finset.range n, g (x + 1) =
      ∑ x ∈ Finset.range n, (n : ℝ) / ((n : ℝ) ^ 2 + ((x : ℝ) + 1) ^ 2) := by
    simp only [hg, Nat.cast_add, Nat.cast_one]
  have h2 : (n : ℝ)⁻¹ = 2 * (2 * (n : ℝ))⁻¹ := by
    field_simp
  rw [← hg1]
  linarith

/-- The sum over `[-(n+1), n+1]` from the sum over `[-n, n]`. -/
private lemma mean_sum_Icc (g : ℤ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), g a =
      (∑ a ∈ Finset.Icc (-(n : ℤ)) n, g a) + g (n + 1 : ℕ) + g (-((n + 1 : ℕ) : ℤ)) := by
  have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) =
      insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [e, Finset.sum_insert, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]
    omega

/-- A symmetric sum of an even function on `ℤ`. -/
private lemma mean_sum_even (g : ℤ → ℝ) (hg : ∀ a, g (-a) = g a) (n : ℕ) :
    ∑ a ∈ Finset.Icc (-(n : ℤ)) n, g a = g 0 + 2 * ∑ x ∈ Finset.range n, g (x + 1 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mean_sum_Icc, ih, hg, Finset.sum_range_succ]
    ring

/-- The sum of `|k|⁻²` over a square of `ℤ²` grows by one boundary layer (the term at the origin is
zero). -/
private lemma mean_box_succ (n : ℕ) :
    ∑ p ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ) ×ˢ
        Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ =
      (∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) + 2 / ((n : ℝ) + 1) ^ 2 +
        8 * ∑ x ∈ Finset.range (n + 1), (((n : ℝ) + 1) ^ 2 + ((x : ℝ) + 1) ^ 2)⁻¹ := by
  set f : ℤ → ℤ → ℝ := fun a b => ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)⁻¹ with hf
  set m : ℤ := ((n + 1 : ℕ) : ℤ) with hm
  set g : ℤ → ℝ := fun a => f m a with hg
  have hsymm : ∀ a b, f a b = f b a := fun a b => by simp only [hf, add_comm]
  have hneg1 : ∀ a b, f (-a) b = f a b := fun a b => by
    simp only [hf, Int.cast_neg, neg_sq]
  have hneg2 : ∀ a b, f a (-b) = f a b := fun a b => by
    simp only [hf, Int.cast_neg, neg_sq]
  have hgeven : ∀ a, g (-a) = g a := fun a => hneg2 m a
  have hsum : ∑ p ∈ Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m, f p.1 p.2 =
      (∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, f p.1 p.2) +
        4 * (∑ a ∈ Finset.Icc (-(n : ℤ)) n, g a) + 4 * g m := by
    have hin : ∀ a, ∑ b ∈ Finset.Icc (-m) m, f a b =
        (∑ b ∈ Finset.Icc (-(n : ℤ)) n, f a b) + f a m + f a (-m) :=
      fun a => mean_sum_Icc (f a) n
    have hedge : ∀ a, f a m = g a := fun a => hsymm a m
    have h1 : ∑ a ∈ Finset.Icc (-(n : ℤ)) n, ∑ b ∈ Finset.Icc (-m) m, f a b =
        (∑ a ∈ Finset.Icc (-(n : ℤ)) n, ∑ b ∈ Finset.Icc (-(n : ℤ)) n, f a b) +
          2 * ∑ a ∈ Finset.Icc (-(n : ℤ)) n, g a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hin, hneg2, hedge]
      ring
    have h2 : ∑ b ∈ Finset.Icc (-m) m, f m b =
        (∑ a ∈ Finset.Icc (-(n : ℤ)) n, g a) + 2 * g m := by
      have h := mean_sum_Icc g n
      rw [← hm] at h
      rw [h, hgeven]
      ring
    have h3 : ∑ b ∈ Finset.Icc (-m) m, f (-m) b = ∑ b ∈ Finset.Icc (-m) m, f m b :=
      Finset.sum_congr rfl fun b _ => hneg1 m b
    have h4 : ∑ a ∈ Finset.Icc (-m) m, ∑ b ∈ Finset.Icc (-m) m, f a b =
        (∑ a ∈ Finset.Icc (-(n : ℤ)) n, ∑ b ∈ Finset.Icc (-m) m, f a b) +
          (∑ b ∈ Finset.Icc (-m) m, f m b) + ∑ b ∈ Finset.Icc (-m) m, f (-m) b :=
      mean_sum_Icc (fun a => ∑ b ∈ Finset.Icc (-m) m, f a b) n
    rw [Finset.sum_product, Finset.sum_product, h4, h1, h3, h2]
    ring
  have hS : ∀ x : ℕ, g ((x + 1 : ℕ) : ℤ) = (((n : ℝ) + 1) ^ 2 + ((x : ℝ) + 1) ^ 2)⁻¹ := by
    intro x
    simp only [hg, hf, hm, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_add,
      Int.cast_one]
  have hg0 : g 0 = (((n : ℝ) + 1) ^ 2)⁻¹ := by
    simp only [hg, hf, hm, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_zero,
      Int.cast_add, Int.cast_one, zero_pow two_ne_zero, add_zero]
  have hgm : g m = (2 * ((n : ℝ) + 1) ^ 2)⁻¹ := by
    have h := hS n
    rw [← hm] at h
    rw [h, two_mul]
  change ∑ p ∈ Finset.Icc (-m) m ×ˢ Finset.Icc (-m) m, f p.1 p.2 =
    (∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, f p.1 p.2) +
      2 / ((n : ℝ) + 1) ^ 2 +
      8 * ∑ x ∈ Finset.range (n + 1), (((n : ℝ) + 1) ^ 2 + ((x : ℝ) + 1) ^ 2)⁻¹
  have hlast : (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) ^ 2)⁻¹ = (2 * ((n : ℝ) + 1) ^ 2)⁻¹ := by
    rw [two_mul]
  rw [hsum, mean_sum_even g hgeven n, Finset.sum_range_succ, hg0, hgm, hlast]
  simp only [hS]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The boundary layer of side `n + 1` carries `2π/(n+1)` up to `2/(n+1)²`. -/
private lemma mean_box_step (n : ℕ) :
    let B : ℕ → ℝ := fun n => (∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
      ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹)
    B n + 2 * Real.pi / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1) ^ 2 ≤ B (n + 1) ∧
      B (n + 1) ≤ B n + 2 * Real.pi / ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1) ^ 2 := by
  intro B
  have h : B (n + 1) = B n + 2 / ((n : ℝ) + 1) ^ 2 +
      8 * ∑ x ∈ Finset.range (n + 1), (((n : ℝ) + 1) ^ 2 + ((x : ℝ) + 1) ^ 2)⁻¹ :=
    mean_box_succ n
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have hrow := mean_row (n := n + 1) n.succ_pos
  rw [Nat.cast_add, Nat.cast_one, ← hm] at hrow
  set S := ∑ x ∈ Finset.range (n + 1), (m ^ 2 + ((x : ℝ) + 1) ^ 2)⁻¹ with hS
  have hmS : ∑ x ∈ Finset.range (n + 1), m / (m ^ 2 + ((x : ℝ) + 1) ^ 2) = m * S := by
    rw [hS, Finset.mul_sum]
    simp only [div_eq_mul_inv]
  rw [hmS] at hrow
  have h1 : (Real.pi / 4 - (2 * m)⁻¹) / m ≤ S := by
    rw [div_le_iff₀' hm0]
    exact hrow.1
  have h2 : S ≤ (Real.pi / 4) / m := by
    rw [le_div_iff₀' hm0]
    exact hrow.2
  have e1 : (Real.pi / 4 - (2 * m)⁻¹) / m = (2 * Real.pi / m - 4 / m ^ 2) / 8 := by
    field_simp
    ring
  have e2 : (Real.pi / 4) / m = (2 * Real.pi / m) / 8 := by
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : 4 / m ^ 2 = 2 / m ^ 2 + 2 / m ^ 2 := by ring
  rw [h]
  constructor <;> linarith

/-- `Σ |k|⁻²` over the square `[-n, n]²` is `2π log n + O(1)`, the sum behind
(21.5) [eq:W29]; the only zero denominator is at the origin. -/
private lemma mean_box {n : ℕ} (hn : 1 ≤ n) :
    (∀ p : ℤ × ℤ, p ≠ 0 → (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0) ∧
    2 * Real.pi * Real.log n - 4 ≤
        ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ∧
      ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
          ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ ≤ 2 * Real.pi * Real.log n + 8 := by
  have hden : ∀ p : ℤ × ℤ, p ≠ 0 → (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≠ 0 := by
    intro p hp h
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
      Int.cast_eq_zero, Int.cast_eq_zero] at h
    exact hp (Prod.ext h.1 h.2)
  refine ⟨hden, ?_⟩
  set B : ℕ → ℝ := fun n => ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
    ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ with hB
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hB0 : B 0 = 0 := by simp [hB]
  have hB1 : B 1 = 6 := by
    have h : B 1 = B 0 + 2 / (((0 : ℕ) : ℝ) + 1) ^ 2 +
        8 * ∑ x ∈ Finset.range (0 + 1), ((((0 : ℕ) : ℝ) + 1) ^ 2 + ((x : ℝ) + 1) ^ 2)⁻¹ :=
      mean_box_succ 0
    rw [h, hB0]
    norm_num
  have key : ∀ n : ℕ, 1 ≤ n →
      2 * Real.pi * Real.log n - 4 + (2 * Real.pi + 2) / n ≤ B n ∧
        B n ≤ 2 * Real.pi * Real.log n + 8 - 2 / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [hB1, Nat.cast_one, Real.log_one, mul_zero, div_one, div_one]
      constructor <;> linarith
    | succ n hn ih =>
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : B n + 2 * Real.pi / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 1) ^ 2 ≤ B (n + 1) ∧
          B (n + 1) ≤ B n + 2 * Real.pi / ((n : ℝ) + 1) + 2 / ((n : ℝ) + 1) ^ 2 :=
        mean_box_step n
      rw [Nat.cast_add, Nat.cast_one]
      set m : ℝ := (n : ℝ) + 1 with hm
      have hm0 : 0 < m := by positivity
      have hlog1 : 1 / m ≤ Real.log m - Real.log n := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
        rw [Real.log_div hn0.ne' hm0.ne'] at h
        have e : (n : ℝ) / m - 1 = -(1 / m) := by
          rw [hm]
          field_simp
          ring
        rw [e] at h
        linarith
      have hlog2 : Real.log m - Real.log n ≤ 1 / n := by
        have h := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
        rw [Real.log_div hm0.ne' hn0.ne'] at h
        have e : m / (n : ℝ) - 1 = 1 / n := by
          rw [hm]
          field_simp
          ring
        rwa [e] at h
      have hnm : (n : ℝ) ≤ m := by linarith
      have hA : 2 * Real.pi / m ≤ 2 * Real.pi * (Real.log m - Real.log n) := by
        have h := mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        rwa [mul_one_div] at h
      have hA' : 2 * Real.pi * (Real.log m - Real.log n) ≤ 2 * Real.pi / n := by
        have h := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        rwa [mul_one_div] at h
      have hC : 2 / m ^ 2 ≤ 2 / n - 2 / m := by
        have e : 2 / (n : ℝ) - 2 / m = 2 / (n * m) := by
          rw [hm]
          field_simp
          ring
        rw [e, sq]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hnm hm0.le)
      have hD : (2 * Real.pi + 2) / n - (2 * Real.pi + 2) / m + 2 * Real.pi / m - 2 / m ^ 2 -
          2 * Real.pi / n = 2 / (n * m) - 2 / m ^ 2 := by
        rw [hm]
        field_simp
        ring
      have hE : 2 / m ^ 2 ≤ 2 / (n * m) := by
        rw [sq]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hnm hm0.le)
      constructor
      · linarith [ih.1, hs.1]
      · linarith [ih.2, hs.2]
  obtain ⟨h1, h2⟩ := key n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : 0 ≤ (2 * Real.pi + 2) / n := by positivity
  have h4 : (0 : ℝ) ≤ 2 / n := by positivity
  change 2 * Real.pi * Real.log n - 4 ≤ B n ∧ B n ≤ 2 * Real.pi * Real.log n + 8
  constructor <;> linarith

/-- The sum of `max(|a|,|b|)⁻⁴` over the part of a square outside the square of side `n₀`. -/
private lemma mean_shells {n0 : ℕ} (hn0 : 0 < n0) (M : ℕ) :
    ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
        (if n0 ≤ max p.1.natAbs p.2.natAbs then
          (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ 4)⁻¹ else 0) ≤
      16 / (n0 : ℝ) * ((n0 : ℝ)⁻¹ - ((max (M + 1) n0 : ℕ) : ℝ)⁻¹) := by
  have hn0' : (0 : ℝ) < n0 := Nat.cast_pos.mpr hn0
  have hcard : ∀ m : ℕ, (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).card =
      (2 * m + 1) * (2 * m + 1) := by
    intro m
    have h : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
      rw [Int.card_Icc]
      omega
    rw [Finset.card_product, h]
  induction M with
  | zero =>
    have hmax : max (0 + 1) n0 = n0 := by omega
    rw [hmax, sub_self, mul_zero]
    refine (Finset.sum_eq_zero fun p hp => ?_).le
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    exact ite_eq_right (by omega)
  | succ M ih =>
    have hsub : Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M ⊆
        Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) ×ˢ
          Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega
    have hshell : ∀ p ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) ×ˢ
          Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) \
        (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M),
        max p.1.natAbs p.2.natAbs = M + 1 := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc] at hp
      omega
    rw [← Finset.sum_sdiff hsub]
    rw [Finset.sum_congr rfl fun p hp => by rw [hshell p hp]]
    rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, hcard, hcard, nsmul_eq_mul]
    have hc : (2 * (M + 1) + 1) * (2 * (M + 1) + 1) - (2 * M + 1) * (2 * M + 1) =
        8 * (M + 1) := by
      have e : (2 * (M + 1) + 1) * (2 * (M + 1) + 1) = (2 * M + 1) * (2 * M + 1) + 8 * (M + 1) := by
        ring
      omega
    rw [hc]
    by_cases hcase : n0 ≤ M + 1
    · have h1 : max (M + 1) n0 = M + 1 := max_eq_left hcase
      have h2 : max (M + 1 + 1) n0 = M + 1 + 1 := max_eq_left (by omega)
      rw [h1] at ih
      rw [ite_eq_left hcase, h2]
      set t : ℝ := ((M + 1 : ℕ) : ℝ) with ht
      have ht0 : 0 < t := by positivity
      have hnt : (n0 : ℝ) ≤ t := by
        rw [ht]
        exact_mod_cast hcase
      have ht1 : (1 : ℝ) ≤ t := by
        rw [ht]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
      have e1 : ((8 * (M + 1) : ℕ) : ℝ) = 8 * t := by
        rw [ht]
        push_cast
        ring
      have e2 : ((M + 1 + 1 : ℕ) : ℝ) = t + 1 := by
        rw [ht]
        push_cast
        ring
      rw [e1, e2]
      have hkey : 8 * t * (t ^ 4)⁻¹ ≤ 16 / (n0 : ℝ) * (t⁻¹ - (t + 1)⁻¹) := by
        have e3 : 8 * t * (t ^ 4)⁻¹ = 8 / t ^ 3 := by
          field_simp
        have e4 : 16 / (n0 : ℝ) * (t⁻¹ - (t + 1)⁻¹) = 16 / (n0 * (t * (t + 1))) := by
          field_simp
          ring
        rw [e3, e4, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : (n0 : ℝ) * (t + 1) ≤ t * (2 * t) := by
          have := mul_le_mul hnt (show t + 1 ≤ 2 * t by linarith) (by positivity) ht0.le
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 8 * t)
        nlinarith [h6]
      have hdist : 16 / (n0 : ℝ) * ((n0 : ℝ)⁻¹ - (t + 1)⁻¹) =
          16 / (n0 : ℝ) * (t⁻¹ - (t + 1)⁻¹) + 16 / (n0 : ℝ) * ((n0 : ℝ)⁻¹ - t⁻¹) := by ring
      rw [hdist]
      exact add_le_add hkey ih
    · have h1 : max (M + 1) n0 = n0 := max_eq_right (by omega)
      have h2 : max (M + 1 + 1) n0 = n0 := max_eq_right (by omega)
      rw [h1, sub_self, mul_zero] at ih
      rw [ite_eq_right hcase, mul_zero, zero_add, h2, sub_self, mul_zero]
      exact ih

/-! ### Sums over the frequencies, for (21.5) [eq:W29] -/

/-- A sum of a nonnegative function over the least absolute representatives of the frequencies
lies between the sums over two squares of `ℤ²`, §3.1 [ext:2.1]. -/
private lemma mean_sandwich (F : ℤ × ℤ → ℝ) (hF : ∀ p, 0 ≤ F p) :
    ∑ p ∈ Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ) ×ˢ
          Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ), F p ≤
        ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) ∧
      ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) ≤
        ∑ p ∈ Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ) ×ˢ
          Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ), F p := by
  have hN : N ≠ 0 := NeZero.ne N
  set v : Site N → ℤ × ℤ := fun k => (k.1.valMinAbs, k.2.valMinAbs) with hv
  have hinj : Function.Injective v := by
    intro x y h
    simp only [hv, Prod.mk.injEq] at h
    exact Prod.ext (by rw [← ZMod.coe_valMinAbs x.1, h.1, ZMod.coe_valMinAbs])
      (by rw [← ZMod.coe_valMinAbs x.2, h.2, ZMod.coe_valMinAbs])
  have hsum : ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) =
      ∑ p ∈ Finset.univ.image v, F p := (Finset.sum_image hinj.injOn).symm
  have hrep : ∀ a : ℤ, a ∈ Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ) →
      (a : ZMod N).valMinAbs = a := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  have hbound : ∀ j : ZMod N, j.valMinAbs ∈ Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ) := by
    intro j
    have h := ZMod.natAbs_valMinAbs_le j
    rw [Finset.mem_Icc]
    omega
  rw [hsum]
  constructor
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF p)
    rw [Finset.mem_product] at hp
    refine Finset.mem_image.mpr ⟨((p.1 : ZMod N), (p.2 : ZMod N)), Finset.mem_univ _, ?_⟩
    simp only [hv, hrep p.1 hp.1, hrep p.2 hp.2]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF p)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hbound k.1, hbound k.2⟩

/-- An integer with square at most `s` lies within `⌊√s⌋` of zero. -/
private lemma mean_natAbs_le {a : ℤ} {s : ℝ} (h : (a : ℝ) ^ 2 ≤ s) :
    a.natAbs ≤ ⌊Real.sqrt s⌋₊ := by
  refine Nat.le_floor (Real.le_sqrt_of_sq_le ?_)
  rwa [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- At most `9μ` frequencies have `|k|² ≤ μ`, for `μ ≥ 1`. -/
private lemma mean_card {μ : ℝ} (hμ : 1 ≤ μ) :
    ((Finset.univ.filter fun k : Site N => freqSq k ≤ μ).card : ℝ) ≤ 9 * μ := by
  set F : ℤ × ℤ → ℝ := fun p => if (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ μ then 1 else 0 with hF
  have hup := (mean_sandwich (N := N) F (fun p => by simp only [hF]; split_ifs <;> norm_num)).2
  have hl : ((Finset.univ.filter fun k : Site N => freqSq k ≤ μ).card : ℝ) =
      ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact if_congr Iff.rfl rfl rfl
  set K := ⌊Real.sqrt μ⌋₊ with hK
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hμ)
  have hr : (∑ p ∈ Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ) ×ˢ
        Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ), F p) ≤ ((2 * K + 1) * (2 * K + 1) : ℕ) := by
    simp only [hF, Finset.sum_boole]
    have h : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
      rw [Int.card_Icc]
      omega
    refine Nat.cast_le.mpr ((Finset.card_le_card (t := Finset.Icc (-(K : ℤ)) K ×ˢ
      Finset.Icc (-(K : ℤ)) K) fun p hp => ?_).trans (by rw [Finset.card_product, h]))
    have hp' := (Finset.mem_filter.mp hp).2
    have h1 : p.1.natAbs ≤ K := mean_natAbs_le (by nlinarith [sq_nonneg (p.2 : ℝ)])
    have h2 : p.2.natAbs ≤ K := mean_natAbs_le (by nlinarith [sq_nonneg (p.1 : ℝ)])
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hKr : (K : ℝ) ≤ Real.sqrt μ := Nat.floor_le (Real.sqrt_nonneg _)
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have h3 : ((2 * K + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt μ := by
    push_cast
    linarith
  have h4 := mul_le_mul h3 h3 (Nat.cast_nonneg _) (by positivity)
  have h5 := Real.mul_self_sqrt (show 0 ≤ μ by linarith)
  rw [hl]
  refine (hup.trans hr).trans ?_
  rw [Nat.cast_mul]
  linear_combination h4 + 9 * h5

/-- The tail `Σ_{|k|² > μ} |k|⁻⁴` is at most `32/μ`, for the errors in (21.5) [eq:W29]. -/
private lemma mean_tail {μ : ℝ} (hμ : 1 ≤ μ) :
    ∑ k : Site N with μ < freqSq k, (freqSq k ^ 2)⁻¹ ≤ 32 / μ := by
  set F : ℤ × ℤ → ℝ := fun p =>
    if μ < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 then (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2)⁻¹ else 0
    with hF
  have hup := (mean_sandwich (N := N) F (fun p => by
    simp only [hF]; split_ifs <;> positivity)).2
  have hl : ∑ k : Site N with μ < freqSq k, (freqSq k ^ 2)⁻¹ =
      ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact if_congr Iff.rfl rfl rfl
  set n0 := ⌊Real.sqrt (μ / 2)⌋₊ + 1 with hn0
  have hn0pos : 0 < n0 := Nat.succ_pos _
  have hsq2 : μ / 2 < (n0 : ℝ) ^ 2 := by
    have h := Nat.lt_floor_add_one (Real.sqrt (μ / 2))
    have h' : Real.sqrt (μ / 2) < (n0 : ℝ) := by
      rw [hn0, Nat.cast_add, Nat.cast_one]
      exact h
    have h'' := pow_lt_pow_left₀ h' (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by linarith)] at h''
  have hpt : ∀ p : ℤ × ℤ, F p ≤ (if n0 ≤ max p.1.natAbs p.2.natAbs then
      (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ 4)⁻¹ else 0) := by
    intro p
    set j := max p.1.natAbs p.2.natAbs with hj
    have hcast : ∀ a : ℤ, ((a.natAbs : ℕ) : ℝ) ^ 2 = (a : ℝ) ^ 2 := fun a => by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have h1 : (j : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      rcases max_choice p.1.natAbs p.2.natAbs with h | h
      · rw [hj, h, hcast]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [hj, h, hcast]
        exact le_add_of_nonneg_left (sq_nonneg _)
    have h2 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 := by
      have ha : (p.1.natAbs : ℝ) ≤ j := by exact_mod_cast le_max_left _ _
      have hb : (p.2.natAbs : ℝ) ≤ j := by exact_mod_cast le_max_right _ _
      have ha' := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
      have hb' := pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
      rw [hcast] at ha' hb'
      linarith
    by_cases hμs : μ < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2
    · have hjμ : Real.sqrt (μ / 2) < j := by
        rw [Real.sqrt_lt' (by
          have : 0 < (j : ℝ) ^ 2 := by linarith
          have : (j : ℝ) ≠ 0 := by
            intro h0
            rw [h0] at this
            simp at this
          exact lt_of_le_of_ne (Nat.cast_nonneg _) this.symm)]
        linarith
      have hnj : n0 ≤ j := by
        have := (Nat.floor_lt (Real.sqrt_nonneg _)).mpr hjμ
        omega
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hn0pos.trans_le hnj
      simp only [hF]
      rw [ite_eq_left hμs, ite_eq_left hnj]
      refine inv_anti₀ (by positivity) ?_
      have h3 := pow_le_pow_left₀ (sq_nonneg (j : ℝ)) h1 2
      rwa [← pow_mul] at h3
    · simp only [hF]
      rw [ite_eq_right hμs]
      split_ifs <;> positivity
  have hsh := mean_shells hn0pos (N / 2)
  rw [hl]
  refine hup.trans ((Finset.sum_le_sum fun p _ => hpt p).trans (hsh.trans ?_))
  have hn0' : (0 : ℝ) < n0 := Nat.cast_pos.mpr hn0pos
  have h1 : 16 / (n0 : ℝ) * ((n0 : ℝ)⁻¹ - ((max (N / 2 + 1) n0 : ℕ) : ℝ)⁻¹) ≤
      16 / (n0 : ℝ) * (n0 : ℝ)⁻¹ := by
    refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (by positivity)
    positivity
  refine h1.trans ?_
  have e : 16 / (n0 : ℝ) * (n0 : ℝ)⁻¹ = 16 / (n0 : ℝ) ^ 2 := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
  linarith

/-- The sum of `|k|⁻²` over the disk `|k|² ≤ μ` of the frequencies is `π log μ + O(1)`, for
(21.5) [eq:W29]. -/
private lemma mean_disk {μ : ℝ} (hμ : 1 ≤ μ) (hN : 16 * μ < (N : ℝ) ^ 2) :
    Real.pi * Real.log μ - 20 ≤ ∑ k : Site N with freqSq k ≤ μ, (freqSq k)⁻¹ ∧
      ∑ k : Site N with freqSq k ≤ μ, (freqSq k)⁻¹ ≤ Real.pi * Real.log μ + 8 := by
  set f : ℤ × ℤ → ℝ := fun p => ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹ with hf
  set F : ℤ × ℤ → ℝ := fun p => if (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ μ then f p else 0 with hF
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    positivity
  obtain ⟨hlo, hup⟩ := mean_sandwich (N := N) F (fun p => by
    simp only [hF]; split_ifs
    exacts [hf0 p, le_rfl])
  have hl : ∑ k : Site N with freqSq k ≤ μ, (freqSq k)⁻¹ =
      ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact if_congr Iff.rfl rfl rfl
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hlogμ : 0 ≤ Real.log μ := Real.log_nonneg hμ
  have hsqrtlog : Real.log (Real.sqrt μ) = Real.log μ / 2 := Real.log_sqrt (by linarith)
  rw [hl]
  constructor
  · by_cases h2 : 2 ≤ μ
    · set J := ⌊Real.sqrt (μ / 2)⌋₊ with hJ
      have hs1 : 1 ≤ Real.sqrt (μ / 2) := Real.one_le_sqrt.mpr (by linarith)
      have hJ1 : 1 ≤ J := Nat.le_floor (by simpa using hs1)
      have hJr : (J : ℝ) ≤ Real.sqrt (μ / 2) := Nat.floor_le (Real.sqrt_nonneg _)
      have hJsq : (J : ℝ) ^ 2 ≤ μ / 2 := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg J) hJr 2
        rwa [Real.sq_sqrt (by linarith)] at h
      have hJN : J ≤ (N - 1) / 2 := by
        have h1 : ((4 * J : ℕ) : ℝ) ^ 2 < (N : ℝ) ^ 2 := by
          push_cast
          nlinarith
        have h2 : 4 * J < N := by
          have h3 := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg N) h1
          exact_mod_cast h3
        omega
      have hbox : ∑ p ∈ Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J, f p ≤
          ∑ p ∈ Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ) ×ˢ
            Finset.Icc (-((N - 1) / 2 : ℕ) : ℤ) ((N - 1) / 2 : ℕ), F p := by
        have h1 : ∑ p ∈ Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J, f p =
            ∑ p ∈ Finset.Icc (-(J : ℤ)) J ×ˢ Finset.Icc (-(J : ℤ)) J, F p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_product, Finset.mem_Icc] at hp
          have hc : ∀ a : ℤ, -(J : ℤ) ≤ a → a ≤ J → (a : ℝ) ^ 2 ≤ μ / 2 := by
            intro a ha1 ha2
            have h1 : -(J : ℝ) ≤ a := by exact_mod_cast ha1
            have h2 : (a : ℝ) ≤ J := by exact_mod_cast ha2
            have h3 : (a : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := sq_le_sq' h1 h2
            linarith
          have h1 := hc p.1 hp.1.1 hp.1.2
          have h2 := hc p.2 hp.2.1 hp.2.2
          exact (ite_eq_left (show (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ μ by linarith)).symm
        rw [h1]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_)
        · simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
          omega
        · simp only [hF]
          split_ifs
          exacts [hf0 p, le_rfl]
      have hB := (mean_box hJ1).2.1
      have hlogJ : Real.log μ / 2 - 3 / 2 ≤ Real.log J := by
        have h1 : Real.sqrt (μ / 2) ≤ 2 * J := by
          have h2 := Nat.lt_floor_add_one (Real.sqrt (μ / 2))
          rw [← hJ] at h2
          have h3 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
          linarith
        have h4 := Real.log_le_log (by linarith : 0 < Real.sqrt (μ / 2)) h1
        have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
        rw [Real.log_sqrt (by linarith), Real.log_div (by linarith) two_ne_zero,
          Real.log_mul two_ne_zero hJ0.ne'] at h4
        have h5 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
        linarith
      have h6 := mul_le_mul_of_nonneg_left hlogJ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      refine le_trans ?_ (hbox.trans hlo)
      refine le_trans ?_ hB
      nlinarith
    · have h0 : 0 ≤ ∑ k : Site N, F (k.1.valMinAbs, k.2.valMinAbs) :=
        Finset.sum_nonneg fun k _ => by
          simp only [hF]
          split_ifs
          exacts [hf0 _, le_rfl]
      have h1 : Real.log μ ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < μ by linarith)
        linarith
      have h2 := mul_le_mul hπ4 h1 hlogμ (by norm_num : (0 : ℝ) ≤ 4)
      linarith
  · set K := ⌊Real.sqrt μ⌋₊ with hK
    have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hμ)
    have hbox : ∑ p ∈ Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ) ×ˢ
          Finset.Icc (-(N / 2 : ℕ) : ℤ) (N / 2 : ℕ), F p ≤
        ∑ p ∈ Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K, f p := by
      simp only [hF]
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hf0 p)
      have hp' := (Finset.mem_filter.mp hp).2
      have h1 : p.1.natAbs ≤ K := mean_natAbs_le (by nlinarith [sq_nonneg (p.2 : ℝ)])
      have h2 : p.2.natAbs ≤ K := mean_natAbs_le (by nlinarith [sq_nonneg (p.1 : ℝ)])
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    have hB := (mean_box hK1).2.2
    have hlogK : Real.log K ≤ Real.log μ / 2 := by
      rw [← hsqrtlog]
      exact Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (Real.sqrt_nonneg _))
    have h6 := mul_le_mul_of_nonneg_left hlogK (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    refine (hup.trans (hbox.trans hB)).trans ?_
    linarith

/-- `Σ_k |k|⁻² = 2π log N + O(1)` on the grid of side `N ≥ 5`; the term `k = 0` is zero. -/
private lemma mean_full (hN : 5 ≤ N) :
    2 * Real.pi * Real.log N - 32 ≤ ∑ k : Site N, (freqSq k)⁻¹ ∧
      ∑ k : Site N, (freqSq k)⁻¹ ≤ 2 * Real.pi * Real.log N + 8 := by
  obtain ⟨hlo, hup⟩ := mean_sandwich (N := N)
    (fun p => ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)⁻¹) (fun p => by positivity)
  have hl : ∑ k : Site N, (freqSq k)⁻¹ =
      ∑ k : Site N, ((k.1.valMinAbs : ℝ) ^ 2 + (k.2.valMinAbs : ℝ) ^ 2)⁻¹ := by
    simp only [freqSq]
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM : 1 ≤ N / 2 := by omega
  have hm : 1 ≤ (N - 1) / 2 := by omega
  have h1 := (mean_box hM).2.2
  have h2 := (mean_box hm).2.1
  have hMr : (0 : ℝ) < (N / 2 : ℕ) := by exact_mod_cast hM
  have hmr : (0 : ℝ) < ((N - 1) / 2 : ℕ) := by exact_mod_cast hm
  have hlogM : Real.log (N / 2 : ℕ) ≤ Real.log N :=
    Real.log_le_log hMr (Nat.cast_le.mpr (Nat.div_le_self N 2))
  have hlogm : Real.log N ≤ 3 + Real.log ((N - 1) / 2 : ℕ) := by
    have h3 : (N : ℝ) ≤ 4 * ((N - 1) / 2 : ℕ) := by
      have : N ≤ 4 * ((N - 1) / 2) := by omega
      exact_mod_cast this
    have h4 := Real.log_le_log hNr h3
    rw [Real.log_mul four_ne_zero hmr.ne'] at h4
    have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have h6 := mul_le_mul_of_nonneg_left hlogM (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have h7 := mul_le_mul_of_nonneg_left hlogm (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [hl]
  constructor
  · refine le_trans ?_ hlo
    refine le_trans ?_ h2
    linarith
  · exact hup.trans (h1.trans (by linarith))

/-! ### The modes above the mass, for (21.5) [eq:W29] -/

/-- The expansion of the square of the sine to fourth order. -/
private lemma mean_sin_sq (y : ℝ) : y ^ 2 - y ^ 4 / 3 ≤ Real.sin y ^ 2 := by
  have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 - z ^ 4 / 3 ≤ Real.sin z ^ 2 := by
    intro z hz
    rcases le_or_gt 3 (z ^ 2) with h | h
    · nlinarith [sq_nonneg (Real.sin z), mul_le_mul_of_nonneg_right h (sq_nonneg z)]
    · have h1 : z - z ^ 3 / 6 ≤ Real.sin z := by
        rcases hz.eq_or_lt with h0 | h0
        · simp [← h0]
        · exact (Real.sin_gt_sub_cube h0).le
      have h2 : 0 ≤ z - z ^ 3 / 6 := by nlinarith
      have h3 := pow_le_pow_left₀ h2 h1 2
      nlinarith [sq_nonneg (z ^ 3)]
  rcases le_total 0 y with h | h
  · exact key y h
  · have h' := key (-y) (neg_nonneg.mpr h)
    rwa [Real.sin_neg, neg_sq, neg_sq, Even.neg_pow (by decide : Even 4)] at h'

/-- The lower bound for one coordinate of the symbol. -/
private lemma mean_coord (j : ZMod N) :
    4 * Real.pi ^ 2 * (j.valMinAbs : ℝ) ^ 2 -
        4 * Real.pi ^ 4 * (j.valMinAbs : ℝ) ^ 4 / (3 * (N : ℝ) ^ 2) ≤
      4 * (N : ℝ) ^ 2 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsin : Real.sin (Real.pi * j.val / N) ^ 2 =
      Real.sin (Real.pi * (j.valMinAbs : ℝ) / N) ^ 2 := by
    rw [ZMod.valMinAbs_def_pos]
    split_ifs
    · simp
    · have : Real.pi * (((j.val : ℤ) - (N : ℤ) : ℤ) : ℝ) / N =
          Real.pi * j.val / N - Real.pi := by
        push_cast
        field_simp
      rw [this, Real.sin_sub_pi, neg_sq]
  have h := mul_le_mul_of_nonneg_left (mean_sin_sq (Real.pi * (j.valMinAbs : ℝ) / N))
    (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2)
  rw [hsin]
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- For `|k|² > μ` the term of the sum is `(4π²|k|²)⁻¹` up to `μ/(128|k|⁴) + N⁻²`, as used for
(21.5) [eq:W29]. -/
private lemma mean_term {μ : ℝ} (hμ : 1 ≤ μ) (k : Site N) (hk : μ < freqSq k) :
    |gridSymbol k / (μ + gridSymbol k) ^ 2 - (4 * Real.pi ^ 2 * freqSq k)⁻¹| ≤
      μ / 128 * (freqSq k ^ 2)⁻¹ + ((N : ℝ) ^ 2)⁻¹ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨hlo, hup⟩ := gridSymbol_bounds k
  have hexp : 4 * Real.pi ^ 2 * freqSq k -
      4 * Real.pi ^ 4 * freqSq k ^ 2 / (3 * (N : ℝ) ^ 2) ≤ gridSymbol k := by
    have h1 := mean_coord k.1
    have h2 := mean_coord k.2
    have h4 : (k.1.valMinAbs : ℝ) ^ 4 + (k.2.valMinAbs : ℝ) ^ 4 ≤ freqSq k ^ 2 := by
      unfold freqSq
      nlinarith [mul_nonneg (sq_nonneg (k.1.valMinAbs : ℝ)) (sq_nonneg (k.2.valMinAbs : ℝ))]
    have h5 : 4 * Real.pi ^ 4 * ((k.1.valMinAbs : ℝ) ^ 4 + (k.2.valMinAbs : ℝ) ^ 4) /
        (3 * (N : ℝ) ^ 2) ≤ 4 * Real.pi ^ 4 * freqSq k ^ 2 / (3 * (N : ℝ) ^ 2) := by gcongr
    rw [mul_add, add_div] at h5
    unfold gridSymbol
    unfold freqSq at h5 ⊢
    linarith
  set t := freqSq k with htdef
  set ρ := gridSymbol k with hρdef
  have ht0 : 0 < t := by linarith
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hlo
  have hμ0 : 0 < μ := by linarith
  have hmain : ρ / (μ + ρ) ^ 2 ≤ ρ⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hρ]
    nlinarith
  have hinv : (4 * Real.pi ^ 2 * t)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hup
  have hA : ρ⁻¹ - ρ / (μ + ρ) ^ 2 ≤ μ / 128 * (t ^ 2)⁻¹ := by
    have e : ρ⁻¹ - ρ / (μ + ρ) ^ 2 = μ * (μ + 2 * ρ) / (ρ * (μ + ρ) ^ 2) := by
      field_simp
      ring
    have h1 : μ * (μ + 2 * ρ) / (ρ * (μ + ρ) ^ 2) ≤ 2 * μ / ρ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h : 0 ≤ μ * ρ * (μ ^ 2 + 2 * μ * ρ) * ρ⁻¹ := by positivity
      nlinarith [mul_pos hμ0 hρ, mul_pos (mul_pos hμ0 hρ) (mul_pos hμ0 hρ),
        mul_pos (mul_pos hμ0 hρ) (mul_pos hμ0 hμ0), mul_pos (mul_pos hμ0 hρ) (mul_pos hρ hρ)]
    have h2 : 2 * μ / ρ ^ 2 ≤ 2 * μ / (16 * t) ^ 2 := by gcongr
    have h3 : 2 * μ / (16 * t) ^ 2 = μ / 128 * (t ^ 2)⁻¹ := by
      field_simp
      ring
    rw [e]
    exact h1.trans (h2.trans_eq h3)
  have hB : ρ⁻¹ - (4 * Real.pi ^ 2 * t)⁻¹ ≤ ((N : ℝ) ^ 2)⁻¹ := by
    have hπ := Real.pi_pos
    have e : ρ⁻¹ - (4 * Real.pi ^ 2 * t)⁻¹ =
        (4 * Real.pi ^ 2 * t - ρ) / (ρ * (4 * Real.pi ^ 2 * t)) := by
      field_simp
    have h1 : (4 * Real.pi ^ 2 * t - ρ) / (ρ * (4 * Real.pi ^ 2 * t)) ≤
        (4 * Real.pi ^ 4 * t ^ 2 / (3 * (N : ℝ) ^ 2)) / (16 * t * (4 * Real.pi ^ 2 * t)) := by
      gcongr
      linarith
    have h2 : (4 * Real.pi ^ 4 * t ^ 2 / (3 * (N : ℝ) ^ 2)) / (16 * t * (4 * Real.pi ^ 2 * t)) =
        Real.pi ^ 2 / 48 * ((N : ℝ) ^ 2)⁻¹ := by
      field_simp
      ring
    have h3 : Real.pi ^ 2 / 48 ≤ 1 := by
      nlinarith [Real.pi_le_four]
    rw [e]
    refine h1.trans (h2.trans_le ?_)
    exact mul_le_of_le_one_left (by positivity) h3
  have hA0 : (0 : ℝ) ≤ μ / 128 * (t ^ 2)⁻¹ := by positivity
  have hB0 : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The logarithm of the counterterm for every mass `μ ≥ 1`, second equality in (21.5)
[eq:W29]. -/
theorem massCounter_log : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (μ : ℝ), 1 ≤ μ →
    |massCounter N μ - (2 * Real.pi)⁻¹ * Real.posLog (N / Real.sqrt μ)| ≤ C := by
  refine ⟨10, by norm_num, fun N _ μ hμ => ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have hsμ2 := Real.sq_sqrt hμ0.le
  have hπ := Real.pi_pos
  have hπ2 := Real.two_le_pi
  have hρ : ∀ k : Site N, 0 ≤ gridSymbol k := fun k => by
    unfold gridSymbol
    positivity
  have hterm : ∀ k : Site N, gridSymbol k / (μ + gridSymbol k) ^ 2 ≤ (4 * μ)⁻¹ := by
    intro k
    have h := hρ k
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (μ - gridSymbol k)]
  have hterm0 : ∀ k : Site N, 0 ≤ gridSymbol k / (μ + gridSymbol k) ^ 2 := fun k =>
    div_nonneg (hρ k) (sq_nonneg _)
  by_cases hcase : (N : ℝ) ^ 2 ≤ 16 * μ
  · have hsum : massCounter N μ ≤ 4 := by
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        Nat.cast_mul, ← sq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hsum0 : 0 ≤ massCounter N μ := Finset.sum_nonneg fun k _ => hterm0 k
    have h4 : (N : ℝ) / Real.sqrt μ ≤ 4 := by
      rw [div_le_iff₀ hsμ]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, hsμ2]
      linarith
    have hpl : Real.posLog (N / Real.sqrt μ) ≤ 3 := by
      rw [Real.posLog_eq_log_max_one (by positivity)]
      have h1 : max 1 ((N : ℝ) / Real.sqrt μ) ≤ 4 := max_le (by norm_num) h4
      have h2 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hpl0 : 0 ≤ Real.posLog (N / Real.sqrt μ) := Real.posLog_nonneg
    have hc : (2 * Real.pi)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h5 := mul_le_mul hc hpl hpl0 (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    have h6 : 0 ≤ (2 * Real.pi)⁻¹ * Real.posLog (N / Real.sqrt μ) :=
      mul_nonneg (by positivity) hpl0
    rw [abs_le]
    constructor <;> linarith
  · rw [not_le] at hcase
    have hN5 : 5 ≤ N := by
      by_contra h
      have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
      nlinarith
    have h4 : 4 < (N : ℝ) / Real.sqrt μ := by
      rw [lt_div_iff₀ hsμ]
      refine lt_of_pow_lt_pow_left₀ 2 hN.le ?_
      rw [mul_pow, hsμ2]
      linarith
    have hpl : Real.posLog (N / Real.sqrt μ) = Real.log N - Real.log μ / 2 := by
      rw [Real.posLog_eq_log (le_trans (by linarith) (le_abs_self _)),
        Real.log_div hN.ne' hsμ.ne', Real.log_sqrt hμ0.le]
    have hsplit : massCounter N μ =
        (∑ k : Site N with freqSq k ≤ μ, gridSymbol k / (μ + gridSymbol k) ^ 2) +
          ∑ k : Site N with μ < freqSq k, gridSymbol k / (μ + gridSymbol k) ^ 2 := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Site N => freqSq k ≤ μ)
        (fun k => gridSymbol k / (μ + gridSymbol k) ^ 2)
      simp only [not_le] at h
      exact h.symm
    have hlow0 : 0 ≤ ∑ k : Site N with freqSq k ≤ μ, gridSymbol k / (μ + gridSymbol k) ^ 2 :=
      Finset.sum_nonneg fun k _ => hterm0 k
    have hlow : ∑ k : Site N with freqSq k ≤ μ, gridSymbol k / (μ + gridSymbol k) ^ 2 ≤ 9 / 4 := by
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (mean_card (N := N) hμ) (by positivity)).trans_eq ?_
      field_simp
    have hhigh : |(∑ k : Site N with μ < freqSq k, gridSymbol k / (μ + gridSymbol k) ^ 2) -
        ∑ k : Site N with μ < freqSq k, (4 * Real.pi ^ 2 * freqSq k)⁻¹| ≤ 5 / 4 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k hk =>
        mean_term hμ k (Finset.mem_filter.mp hk).2).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (mean_tail (N := N) hμ)
        (show 0 ≤ μ / 128 by positivity)
      have e : μ / 128 * (32 / μ) = 1 / 4 := by
        field_simp
        ring
      have h2 : ∑ k : Site N with μ < freqSq k, ((N : ℝ) ^ 2)⁻¹ ≤ 1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
          Nat.cast_mul, ← sq, mul_inv_cancel₀ (by positivity)]
      linarith
    have hmain : ∑ k : Site N with μ < freqSq k, (4 * Real.pi ^ 2 * freqSq k)⁻¹ =
        (4 * Real.pi ^ 2)⁻¹ * ((∑ k : Site N, (freqSq k)⁻¹) -
          ∑ k : Site N with freqSq k ≤ μ, (freqSq k)⁻¹) := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Site N => freqSq k ≤ μ)
        (fun k => (freqSq k)⁻¹)
      simp only [not_le] at h
      rw [← h, add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_inv _ _
    have hS := mean_full (N := N) hN5
    have hD := mean_disk (N := N) hμ hcase
    set S := ∑ k : Site N, (freqSq k)⁻¹
    set D := ∑ k : Site N with freqSq k ≤ μ, (freqSq k)⁻¹
    have hE : |S - D - 2 * Real.pi * (Real.log N - Real.log μ / 2)| ≤ 40 := by
      rw [abs_le]
      constructor <;> linarith [hS.1, hS.2, hD.1, hD.2]
    have hmain' : |(4 * Real.pi ^ 2)⁻¹ * (S - D) -
        (2 * Real.pi)⁻¹ * (Real.log N - Real.log μ / 2)| ≤ 5 / 2 := by
      have e : (4 * Real.pi ^ 2)⁻¹ * (S - D) -
          (2 * Real.pi)⁻¹ * (Real.log N - Real.log μ / 2) =
          (4 * Real.pi ^ 2)⁻¹ * (S - D - 2 * Real.pi * (Real.log N - Real.log μ / 2)) := by
        field_simp
        ring
      have h5 : (4 * Real.pi ^ 2)⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * Real.pi ^ 2)⁻¹)]
      have h6 := mul_le_mul h5 hE (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 16⁻¹)
      linarith
    rw [hmain] at hhigh
    rw [hpl, hsplit]
    rw [abs_le] at hhigh hmain' ⊢
    constructor <;> linarith [hhigh.1, hhigh.2, hmain'.1, hmain'.2]

/-! ### The Gaussian mean, first equality in (21.5) [eq:W29] -/

/-- A linear form in the noise is square integrable. -/
private lemma mean_linear_memLp (d : Site N → ℝ) :
    MemLp (fun V => ∑ y, d y * V y) 2 (noiseLaw N) := by
  refine memLp_finsetSum _ fun y _ => MemLp.const_mul ?_ (d y)
  exact (ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)

/-- The second moment of a linear form in the noise. -/
private lemma mean_linear_sq (d : Site N → ℝ) :
    ∫ V, (∑ y, d y * V y) ^ 2 ∂noiseLaw N = ∑ y, d y ^ 2 := by
  have hX : ∀ y : Site N, MemLp (fun t : ℝ => d y * t) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    fun y => (ProbabilityTheory.memLp_id_gaussianReal 2).const_mul (d y)
  have hv := ProbabilityTheory.variance_sum_pi
    (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) hX
  have hmean : ∫ V, (∑ y, d y * V y) ∂noiseLaw N = 0 := by
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : ∫ V, V y ∂noiseLaw N = 0 :=
        (integral_comp_eval (μ := fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) (i := y)
          aestronglyMeasurable_id).trans ProbabilityTheory.integral_id_gaussianReal
      rw [integral_const_mul, h0, mul_zero]
    · intro y _
      refine Integrable.const_mul ?_ (d y)
      exact ((ProbabilityTheory.memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : Site N => ProbabilityTheory.gaussianReal 0 1) y)
        ).integrable one_le_two
  rw [← ProbabilityTheory.variance_of_integral_eq_zero
    (mean_linear_memLp d).aestronglyMeasurable.aemeasurable hmean]
  have e : (fun V : Site N → ℝ => ∑ y, d y * V y) = ∑ y, fun V : Site N → ℝ => d y * V y := by
    funext V
    rw [Finset.sum_apply]
  rw [e]
  refine hv.trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_id_gaussianReal,
    NNReal.coe_one, mul_one]

/-- A field with a real even multiplier `a` is a linear form in the noise with a real kernel. -/
private lemma mean_repr (a : Site N → ℝ) (ha : ∀ q, a (-q) = a q) :
    ∃ c : Site N → Site N → ℝ,
      (∀ (V : Site N → ℝ) (x : Site N),
        gridMult (fun q => (a q : ℂ)) V x = ∑ y, c x y * V y) ∧
      ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, (a q : ℂ) * phase N q (x - y) := by
  set w : Site N → Site N → ℂ := fun x y => (N : ℂ)⁻¹ * ∑ q, (a q : ℂ) * phase N q (x - y)
    with hw
  have hreal : ∀ x y, (starRingEnd ℂ) (w x y) = w x y := by
    intro x y
    have h1 : (starRingEnd ℂ) (w x y) =
        (N : ℂ)⁻¹ * ∑ q, (a q : ℂ) * phase N (-q) (x - y) := by
      simp only [hw, map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mean_phase_neg, ← mean_phase_neg_freq]
    rw [h1, hw]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg (Site N)) _ _ fun q => ?_
    simp only [Equiv.neg_apply, ha]
  have hre : ∀ x y, (((w x y).re : ℝ) : ℂ) = w x y := fun x y =>
    Complex.conj_eq_iff_re.mp (hreal x y)
  refine ⟨fun x y => (w x y).re, fun V x => ?_, fun x y => hre x y⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : ∑ q, (a q : ℂ) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) q * phase N q x =
      ∑ y, w x y * (V y : ℂ) := by
    have h1 : ∀ q, (a q : ℂ) * gridHat (fun y => ((N * V y : ℝ) : ℂ)) q * phase N q x =
        ∑ y, (N : ℂ)⁻¹ * ((a q : ℂ) * phase N q (x - y)) * (V y : ℂ) := by
      intro q
      simp only [gridHat, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hp : phase N q (x - y) = phase N q x * star (phase N q y) := by
        rw [sub_eq_add_neg, mean_phase_add, mean_phase_neg, starRingEnd_apply]
      rw [hp]
      push_cast
      field_simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hw, Finset.mul_sum, Finset.sum_mul]
  rw [gridMult, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.re_mul_ofReal]

/-- The squared norm of the difference of the kernel at `x + e` and at `x`, by Parseval. -/
private lemma mean_kernel_diff (a : Site N → ℝ) (c : Site N → Site N → ℝ)
    (hc : ∀ x y, (c x y : ℂ) = (N : ℂ)⁻¹ * ∑ q, (a q : ℂ) * phase N q (x - y))
    (x e : Site N) :
    ∑ y, (c (x + e) y - c x y) ^ 2 = ∑ q, a q ^ 2 * ‖phase N q e - 1‖ ^ 2 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set g : Site N → ℂ := fun q => (N : ℂ) * ((a q : ℂ) * (phase N q e - 1)) with hg
  have h1 : ∀ y, ((c (x + e) y - c x y : ℝ) : ℂ) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ q, phase N q (x - y) * g q := by
    intro y
    have hp : ∀ q : Site N, phase N q (x + e - y) = phase N q (x - y) * phase N q e := by
      intro q
      rw [← mean_phase_add]
      congr 1
      abel
    rw [Complex.ofReal_sub, hc, hc, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hp, hg]
    field_simp
  have h2 : ∀ y, (c (x + e) y - c x y) ^ 2 =
      ‖((N : ℂ) ^ 2)⁻¹ * ∑ q, phase N q (x - y) * g q‖ ^ 2 := by
    intro y
    rw [← h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 := Anderson2D.Fourier.sum_norm_sq_fourier (L := N) g x
  rw [Finset.sum_congr rfl fun y _ => h2 y, h3, Finset.mul_sum]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hg, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  field_simp

/-- First equality in (21.5) [eq:W29], at every site. -/
theorem corrQ_mean {h u γ : ℝ} (hh : 0 < h) (hu : 0 < u) (hγ : 0 ≤ γ) (x : Site N) :
    Integrable (fun X => corrQ h (corr h u γ X) x) (noiseLaw N) ∧
      ∫ X, corrQ h (corr h u γ X) x ∂noiseLaw N = corrMean N h u γ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  set a : Site N → ℝ := fun k =>
    Real.sqrt γ / (h * Real.sqrt u * N * (u + gridSymbol k / (h * N) ^ 2)) with ha
  have hY : ∀ X : Site N → ℝ, corr h u γ X = gridMult (fun k => (a k : ℂ)) X := fun X => by
    simp only [corr, ha]
  have heven : ∀ q, a (-q) = a q := fun q => by simp only [ha, mean_symbol_neg]
  obtain ⟨c, hc, hker⟩ := mean_repr a heven
  have hdiff : ∀ (e : Site N) (X : Site N → ℝ), corr h u γ X (x + e) - corr h u γ X x =
      ∑ y, (c (x + e) y - c x y) * X y := by
    intro e X
    rw [hY, hc, hc, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  have hint : ∀ e : Site N, Integrable
      (fun X => (corr h u γ X (x + e) - corr h u γ X x) ^ 2) (noiseLaw N) := by
    intro e
    simp only [hdiff]
    exact (mean_linear_memLp _).integrable_sq
  have hmom : ∀ e : Site N, ∫ X, (corr h u γ X (x + e) - corr h u γ X x) ^ 2 ∂noiseLaw N =
      ∑ q, a q ^ 2 * ‖phase N q e - 1‖ ^ 2 := by
    intro e
    simp only [hdiff]
    rw [mean_linear_sq, mean_kernel_diff a c hker]
  have hquad : ∀ X : Site N → ℝ, corrQ h (corr h u γ X) x = (2 * h ^ 2)⁻¹ *
      ((corr h u γ X (x + (1, 0)) - corr h u γ X x) ^ 2 +
        (corr h u γ X (x + -(1, 0)) - corr h u γ X x) ^ 2 +
        (corr h u γ X (x + (0, 1)) - corr h u γ X x) ^ 2 +
        (corr h u γ X (x + -(0, 1)) - corr h u γ X x) ^ 2) := by
    intro X
    simp only [corrQ, gridQuad, nbrSum, sub_eq_add_neg x]
    field_simp
  have h12 : Integrable (fun X => (corr h u γ X (x + (1, 0)) - corr h u γ X x) ^ 2 +
      (corr h u γ X (x + -(1, 0)) - corr h u γ X x) ^ 2) (noiseLaw N) :=
    (hint (1, 0)).add (hint (-(1, 0)))
  have h123 : Integrable (fun X => (corr h u γ X (x + (1, 0)) - corr h u γ X x) ^ 2 +
      (corr h u γ X (x + -(1, 0)) - corr h u γ X x) ^ 2 +
      (corr h u γ X (x + (0, 1)) - corr h u γ X x) ^ 2) (noiseLaw N) :=
    h12.add (hint (0, 1))
  have hint4 : Integrable (fun X => (corr h u γ X (x + (1, 0)) - corr h u γ X x) ^ 2 +
      (corr h u γ X (x + -(1, 0)) - corr h u γ X x) ^ 2 +
      (corr h u γ X (x + (0, 1)) - corr h u γ X x) ^ 2 +
      (corr h u γ X (x + -(0, 1)) - corr h u γ X x) ^ 2) (noiseLaw N) :=
    h123.add (hint (-(0, 1)))
  refine ⟨?_, ?_⟩
  · simp only [hquad]
    exact hint4.const_mul _
  · simp only [hquad]
    rw [integral_const_mul, integral_add h123 (hint (-(0, 1))), integral_add h12 (hint (0, 1)),
      integral_add (hint (1, 0)) (hint (-(1, 0))), hmom, hmom, hmom, hmom]
    simp only [mean_norm_step_neg]
    rw [corrMean, massCounter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hρ : 0 ≤ gridSymbol q := by
      unfold gridSymbol
      positivity
    have hsym := mean_symbol_norm q
    have ha2 : a q ^ 2 = γ / (h ^ 2 * u * (N : ℝ) ^ 2 *
        (u + gridSymbol q / (h * N) ^ 2) ^ 2) := by
      simp only [ha]
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ, Real.sq_sqrt hu.le]
    have hden : 0 < (h * N) ^ 2 * u + gridSymbol q := by
      have : 0 < (h * N) ^ 2 * u := mul_pos (by
        have : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg _) hN.symm
        positivity) hu
      linarith
    have hden' : u + gridSymbol q / (h * N) ^ 2 =
        ((h * N) ^ 2 * u + gridSymbol q) / (h * N) ^ 2 := by
      field_simp
    have hsum : ‖phase N q (1, 0) - 1‖ ^ 2 + ‖phase N q (0, 1) - 1‖ ^ 2 =
        gridSymbol q / (N : ℝ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hN), mul_comm, ← hsym]
    have hcomb : (2 * h ^ 2)⁻¹ * (a q ^ 2 * ‖phase N q (1, 0) - 1‖ ^ 2 +
          a q ^ 2 * ‖phase N q (1, 0) - 1‖ ^ 2 + a q ^ 2 * ‖phase N q (0, 1) - 1‖ ^ 2 +
          a q ^ 2 * ‖phase N q (0, 1) - 1‖ ^ 2) =
        (h ^ 2)⁻¹ * a q ^ 2 * (‖phase N q (1, 0) - 1‖ ^ 2 + ‖phase N q (0, 1) - 1‖ ^ 2) := by
      field_simp
      ring
    rw [hcomb, hsum, ha2, hden']
    field_simp

/-- (21.5) [eq:W29]. -/
theorem corrMean_log : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h u γ : ℝ), AnnRange N h u γ →
    |corrMean N h u γ - γ / (2 * Real.pi * u) * Real.posLog (1 / (h * Real.sqrt u))| ≤ C / u := by
  obtain ⟨C, hC, H⟩ := massCounter_log
  refine ⟨2 * C, by positivity, fun N _ h u γ hR => ?_⟩
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hR.one_le_u
  have hh := hR.h_pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  have hμ : 1 ≤ (h * N) ^ 2 * u :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR.side) hR.one_le_u
  have harg : (N : ℝ) / Real.sqrt ((h * N) ^ 2 * u) = 1 / (h * Real.sqrt u) := by
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    field_simp
  have h1 := H N _ hμ
  rw [harg] at h1
  have e : corrMean N h u γ - γ / (2 * Real.pi * u) * Real.posLog (1 / (h * Real.sqrt u)) =
      γ / u * (massCounter N ((h * N) ^ 2 * u) -
        (2 * Real.pi)⁻¹ * Real.posLog (1 / (h * Real.sqrt u))) := by
    rw [corrMean]
    have hπ := Real.pi_pos
    field_simp
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hγ hu0.le)]
  have h2 := mul_le_mul (div_le_div_of_nonneg_right hR.le_two hu0.le) h1 (abs_nonneg _)
    (by positivity)
  refine h2.trans_eq ?_
  ring

/-- The formula for `m` after (21.5) [eq:W29], with `l = log(1/h)/(2πu)`, including `d = 0`; at
`γ = 1` it is (45.3) [eq:P43]. -/
theorem mean_main : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (M d h u γ : ℝ), 1 ≤ M → 0 ≤ d → d ≤ 4 →
    u = edgeU M (4 - d) → h = Real.sqrt (u / M) → AnnRange N h u γ →
    0 ≤ Real.log (1 / h) / (2 * Real.pi * u) ∧ Real.log (1 / h) / (2 * Real.pi * u) ≤ 1 ∧
      |d / h ^ 2 + corrMean N h u γ -
        (1 + (γ - 1) * (Real.log (1 / h) / (2 * Real.pi * u)))| ≤
      C * (1 + Real.log u) / u := by
  obtain ⟨C, hC, H⟩ := corrMean_log
  refine ⟨C + 1, by positivity, fun N _ M d h u γ hM hd hd4 hu hh hR => ?_⟩
  have hu1 := hR.one_le_u
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hh0 := hR.h_pos
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hπ := Real.pi_pos
  have hπ2 := Real.two_le_pi
  have hγ : 0 ≤ γ := le_trans (by norm_num) hR.half_le
  have hγ2 := hR.le_two
  have huM : u = M * d + Real.log M / (4 * Real.pi) := by
    rw [hu, edgeU, abs_of_nonneg (by linarith)]
    ring
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogh : Real.log (1 / h) = (Real.log M - Real.log u) / 2 := by
    rw [one_div, Real.log_inv, hh, Real.log_sqrt (by positivity), Real.log_div hu0.ne' hM0.ne']
    ring
  have hlogh0 : 0 ≤ Real.log (1 / h) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hh0]
    linarith [hR.h_le]
  have hlogM : Real.log M ≤ 4 * Real.pi * u := by
    have h1 : Real.log M / (4 * Real.pi) ≤ u := by
      have := mul_nonneg hM0.le hd
      linarith
    rwa [div_le_iff₀' (by positivity)] at h1
  set l := Real.log (1 / h) / (2 * Real.pi * u) with hl
  have hl0 : 0 ≤ l := div_nonneg hlogh0 (by positivity)
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity), hlogh]
    linarith
  refine ⟨hl0, hl1, ?_⟩
  set w := Real.log u / (4 * Real.pi * u) with hw
  have hw0 : 0 ≤ w := div_nonneg hlogu (by positivity)
  have hdh : d / h ^ 2 = 1 - l - w := by
    have h1 : h ^ 2 = u / M := by rw [hh, Real.sq_sqrt (by positivity)]
    have h2 : d / h ^ 2 = M * d / u := by
      rw [h1]
      field_simp
    have h3 : M * d = u - Real.log M / (4 * Real.pi) := by linarith
    have h4 : Real.log M = 2 * Real.log (1 / h) + Real.log u := by
      rw [hlogh]
      ring
    rw [h2, h3, hl, hw, h4]
    field_simp
    ring
  have hE := H N h u γ hR
  have hz : Real.log (1 / (h * Real.sqrt u)) = Real.log (1 / h) - Real.log u / 2 := by
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hh0.ne' hsu.ne',
      Real.log_sqrt hu0.le]
    ring
  have hw3 : 3 * w ≤ Real.log u / u := by
    have h1 : w ≤ Real.log u / u / 4 := by
      rw [hw, div_div]
      refine div_le_div_of_nonneg_left hlogu (by positivity) ?_
      nlinarith
    have h2 : 0 ≤ Real.log u / u := div_nonneg hlogu hu0.le
    linarith
  have hgoal : (C + 1) * (1 + Real.log u) / u =
      C / u + Real.log u / u + (1 / u + C * (Real.log u / u)) := by ring
  have hrest : 0 ≤ 1 / u + C * (Real.log u / u) :=
    add_nonneg (by positivity) (mul_nonneg hC.le (div_nonneg hlogu hu0.le))
  rw [hgoal]
  rw [abs_le] at hE
  have hγw : γ * w ≤ 2 * w := mul_le_mul_of_nonneg_right hγ2 hw0
  have hγw0 : 0 ≤ γ * w := mul_nonneg hγ hw0
  by_cases hcase : h * Real.sqrt u ≤ 1
  · have hpl : Real.posLog (1 / (h * Real.sqrt u)) = Real.log (1 / (h * Real.sqrt u)) := by
      have hpos : 0 < h * Real.sqrt u := mul_pos hh0 (Real.sqrt_pos.mpr hu0)
      refine Real.posLog_eq_log (le_trans ?_ (le_abs_self _))
      rw [le_div_iff₀ hpos]
      linarith
    have hmain : γ / (2 * Real.pi * u) * Real.posLog (1 / (h * Real.sqrt u)) =
        γ * l - γ * w := by
      rw [hpl, hz, hl, hw]
      field_simp
      ring
    rw [hmain] at hE
    rw [hdh, abs_le]
    constructor <;> linarith [hE.1, hE.2]
  · rw [not_le] at hcase
    have hpos : 0 < h * Real.sqrt u := lt_trans one_pos hcase
    have hpl : Real.posLog (1 / (h * Real.sqrt u)) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (by positivity), div_le_one hpos]
      exact hcase.le
    rw [hpl, mul_zero, sub_zero] at hE
    have hlw : l < w := by
      have h1 : Real.log (1 / (h * Real.sqrt u)) < 0 := by
        refine Real.log_neg (by positivity) ?_
        rw [div_lt_one hpos]
        exact hcase
      rw [hz] at h1
      have e : w = Real.log u / 2 / (2 * Real.pi * u) := by
        rw [hw]
        field_simp
        ring
      rw [hl, e]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hγl : γ * l ≤ 2 * w :=
      (mul_le_mul_of_nonneg_right hγ2 hl0).trans (mul_le_mul_of_nonneg_left hlw.le zero_le_two)
    have hγl0 : 0 ≤ γ * l := mul_nonneg hγ hl0
    rw [hdh, abs_le]
    constructor <;> linarith [hE.1, hE.2]

end AndersonEdge.Annular

namespace AndersonEdge

/-- (21.5) [eq:W29] at full variance `γ = 1` for a distance `d` of either sign: the weight
`log(1/h)/(2πu)`, which is at most one only for `0 ≤ d`, does not occur. -/
theorem Annular.mean_main' : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (M d h u : ℝ), 1 ≤ M → d ≤ 4 →
    u = edgeU M (4 - d) → h = Real.sqrt (u / M) → AnnRange N h u 1 →
    |d / h ^ 2 + corrMean N h u 1 - 1| ≤ C * (1 + Real.log u) / u := by
  obtain ⟨C, hC, H⟩ := corrMean_log
  refine ⟨C + 1, by positivity, fun N _ M d h u hM hd4 hu hh hR => ?_⟩
  have hu1 := hR.one_le_u
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hh0 := hR.h_pos
  have hM0 : 0 < M := one_pos.trans_le hM
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hdh : d / h ^ 2 = 1 - Real.log M / (4 * Real.pi * u) := by
    have h1 : h ^ 2 = u / M := by rw [hh, Real.sq_sqrt (by positivity)]
    have h2 : M * d = u - Real.log M / (4 * Real.pi) := by
      rw [hu, edgeU, abs_of_nonneg (by linarith)]
      ring
    rw [h1, div_div_eq_mul_div, mul_comm d M, h2]
    field_simp
  have hz : Real.log (1 / (h * Real.sqrt u)) = Real.log M / 2 - Real.log u := by
    rw [one_div, Real.log_inv, Real.log_mul hh0.ne' (Real.sqrt_pos.mpr hu0).ne', hh,
      Real.log_sqrt (by positivity), Real.log_sqrt hu0.le, Real.log_div hu0.ne' hM0.ne']
    ring
  have hmain : |d / h ^ 2 + 1 / (2 * Real.pi * u) * Real.posLog (1 / (h * Real.sqrt u)) - 1| ≤
      Real.log u / u := by
    have hw : Real.log u / (2 * Real.pi * u) ≤ Real.log u / u :=
      div_le_div_of_nonneg_left hlogu hu0 (by nlinarith [Real.two_le_pi])
    refine le_trans ?_ hw
    rw [hdh, Real.posLog_apply, hz]
    rcases le_total 0 (Real.log M / 2 - Real.log u) with hc | hc
    · rw [max_eq_right hc, show 1 - Real.log M / (4 * Real.pi * u) +
        1 / (2 * Real.pi * u) * (Real.log M / 2 - Real.log u) - 1 =
          -(Real.log u / (2 * Real.pi * u)) by field_simp; ring, abs_neg,
        abs_of_nonneg (by positivity)]
    · rw [max_eq_left hc, show 1 - Real.log M / (4 * Real.pi * u) +
        1 / (2 * Real.pi * u) * 0 - 1 = -(Real.log M / 2 / (2 * Real.pi * u)) by field_simp; ring,
        abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hgoal : (C + 1) * (1 + Real.log u) / u =
      C / u + Real.log u / u + (1 / u + C * (Real.log u / u)) := by ring
  have hrest : 0 ≤ 1 / u + C * (Real.log u / u) := by positivity
  have hE := H N h u 1 hR
  rw [hgoal]
  rw [abs_le] at hE hmain ⊢
  constructor <;> linarith [hE.1, hE.2, hmain.1, hmain.2]

end AndersonEdge

namespace AndersonEdge.Annular

/-- The mesh of §21.3 [sub:propagate-3] is at most one half for `d ≤ 1/5` and `M ≥ 1`. -/
private lemma mean_mesh {M d : ℝ} (hM : 1 ≤ M) (hd' : d ≤ 1 / 5) :
    edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) ∧
      Real.sqrt (edgeU M (4 - d) / M) ≤ 1 / 2 := by
  have hu : edgeU M (4 - d) = M * d + Real.log M / (4 * Real.pi) := by
    rw [edgeU, abs_of_nonneg (by linarith)]
    ring
  refine ⟨hu, Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩⟩
  have hM0 : 0 < M := by linarith
  have he : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have h := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    linarith
  have h1 : Real.log M ≤ M / Real.exp 1 := by
    have := Real.log_le_sub_one_of_pos (x := M / Real.exp 1) (by positivity)
    rw [Real.log_div hM0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    linarith
  have h2 : Real.log M ≤ 2 * M / 5 := h1.trans (by
    refine (div_le_div_of_nonneg_left hM0.le (by norm_num) he).trans_eq ?_
    ring)
  have h3 : Real.log M / (4 * Real.pi) ≤ 2 * M / 5 / (4 * 2) :=
    div_le_div₀ (by positivity) h2 (by norm_num) (by linarith [Real.two_le_pi])
  have h4 := mul_le_mul_of_nonneg_left hd' hM0.le
  rw [hu, div_le_iff₀ hM0]
  linarith

/-- The range of `m` after (21.5) [eq:W29], and the mesh, for `d ≤ d₀` and large `u`. -/
theorem mean_range : ∃ d₀ u₀ : ℝ, 0 < d₀ ∧ 1 ≤ u₀ ∧ ∀ (N : ℕ) [NeZero N] (M d h u γ : ℝ),
    1 ≤ M → 0 ≤ d → d ≤ d₀ → u = edgeU M (4 - d) → h = Real.sqrt (u / M) → u₀ ≤ u →
    1 ≤ h * N → 1 / 2 ≤ γ → γ ≤ 2 →
    AnnRange N h u γ ∧ 1 / 3 ≤ d / h ^ 2 + corrMean N h u γ ∧ d / h ^ 2 + corrMean N h u γ ≤ 3 := by
  obtain ⟨C, hC, H⟩ := mean_main
  refine ⟨1 / 5, max 1 (324 * C ^ 2), by norm_num, le_max_left _ _,
    fun N _ M d h u γ hM hd hd' hu hh hu0 hside hγ1 hγ2 => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu0
  have huC : 324 * C ^ 2 ≤ u := (le_max_right _ _).trans hu0
  have hupos : 0 < u := lt_of_lt_of_le one_pos hu1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hR : AnnRange N h u γ := by
    have h1 := (mean_mesh hM hd').2
    rw [← hu, ← hh] at h1
    exact ⟨hu1, hh ▸ Real.sqrt_pos.mpr (div_pos hupos hM0), h1, hside, hγ1, hγ2⟩
  refine ⟨hR, ?_⟩
  obtain ⟨hl0, hl1, herr⟩ := H N M d h u γ hM hd (by linarith) hu hh hR
  set l := Real.log (1 / h) / (2 * Real.pi * u)
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
  have hsu1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu1
  have hsq := Real.mul_self_sqrt hupos.le
  have hlog : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 := Real.log_le_sub_one_of_pos hsu
    rw [Real.log_sqrt hupos.le] at h1
    linarith
  have h18 : 18 * C ≤ Real.sqrt u := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hsmall : C * (1 + Real.log u) / u ≤ 1 / 6 := by
    rw [div_le_iff₀ hupos]
    have h1 : 1 + Real.log u ≤ 3 * Real.sqrt u := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 := mul_le_mul_of_nonneg_right h18 hsu.le
    rw [hsq] at h3
    linarith
  have h4 := abs_le.mp (herr.trans hsmall)
  have h5 : -(1 / 2) ≤ (γ - 1) * l := by
    have h6 := mul_le_mul_of_nonneg_right (show -(1 / 2) ≤ γ - 1 by linarith) hl0
    linarith
  have h7 : (γ - 1) * l ≤ 1 := by
    have h8 := mul_le_mul_of_nonneg_right (show γ - 1 ≤ 1 by linarith) hl0
    linarith
  constructor <;> linarith [h4.1, h4.2]

end AndersonEdge.Annular
