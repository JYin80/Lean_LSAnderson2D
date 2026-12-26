module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The exponents of the first exit

The hypothesis (37.3) [eq:L24] with one small number, and the arithmetic of §37.2 [sub:discard-2]:
the contact of `S₀/B`, the rise of `log B`, the absolute diagonal and the Hilbert–Schmidt term with
`τ = e^{−2γB_*/3}`.
-/

@[expose] public section

noncomputable section

namespace AndersonEdge

/-- The conditions on the scale `B_*`, the length `v`, the volume `p` and the size `u` in (37.3)
[eq:L24] with one small number `ε₂`; the bound on `N₀(s) + S₀(s)` is not included. -/
structure StartRatios (ε₂ γ B v p u : ℝ) : Prop where
  /-- `B_* ≫ 1`. -/
  large : 1 / ε₂ ≤ γ * B
  /-- `v/(B_*√u) = o(1)`. -/
  length : v ≤ ε₂ * (B * √u)
  /-- `v/B_*² = o(1)`. -/
  square : v ≤ ε₂ * B ^ 2
  /-- `(1 + v)² ≤ e^{γB_*/16}`. -/
  poly : (1 + v) ^ 2 ≤ Real.exp (γ * B / 16)
  /-- `γB_* ≤ p`; true for `B_* = at` and for the lengths of a leg. -/
  size : γ * B ≤ p

/-- The ceiling `H = 100(1 + C₀)` of `S₀/B`, §37.2 [sub:discard-2]. -/
def exitH (C0 : ℝ) : ℝ := 100 * (1 + C0)

/-- If `K ≤ b y` with `b ≥ 0`, then `K e^{−y} ≤ b`. -/
private lemma numbers_mul_exp_neg_le {K b y : ℝ} (h : K ≤ b * y) (hb : 0 ≤ b) :
    K * Real.exp (-y) ≤ b := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have := Real.add_one_le_exp y
  nlinarith

/-- The integrated drift of §37.2 [sub:discard-2]: `(1 + v) · 2Ce^{−3x/4} ≤ (3/16) e^{−x/2}` when
`(1 + v)² ≤ e^{x/16}` and `x ≥ 10⁵(1 + C)`. -/
private lemma numbers_drift_le {C v x : ℝ} (hC : 0 < C)
    (hpoly : (1 + v) ^ 2 ≤ Real.exp (x / 16)) (hx : 100000 * (1 + C) ≤ x) :
    (1 + v) * (C * (2 * Real.exp (-(3 / 4 * x)))) ≤ 3 / 16 * Real.exp (-(x / 2)) := by
  have h1 : 1 + v ≤ Real.exp (x / 32) := by
    have h2 : Real.exp (x / 16) = Real.exp (x / 32) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (hpoly.trans_eq h2)
  have h3 : 2 * C * Real.exp (-(7 * x / 32)) ≤ 3 / 16 :=
    numbers_mul_exp_neg_le (by linarith) (by norm_num)
  have h4 : Real.exp (x / 32) * Real.exp (-(3 / 4 * x)) =
      Real.exp (-(7 * x / 32)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + v) * (C * (2 * Real.exp (-(3 / 4 * x))))
      ≤ Real.exp (x / 32) * (C * (2 * Real.exp (-(3 / 4 * x)))) := by gcongr
    _ = 2 * C * (Real.exp (x / 32) * Real.exp (-(3 / 4 * x))) := by ring
    _ = 2 * C * Real.exp (-(7 * x / 32)) * Real.exp (-(x / 2)) := by rw [h4]; ring
    _ ≤ _ := by gcongr

/-- The first line of (37.4) [eq:L25]: with `H = 100(1 + C₀)` the contact of `S₀/B` is excluded with
oscillation `H/200` on unit pieces, `log B` rises by at most `γB_*/8`, and the failures are
`8(1 + v)e^{−cu}` and `4e^{−cu}`. The variance of the grid is `g = 1/u`. -/
theorem first_numeric (γ C0 C : ℝ) (hγ : 0 < γ ∧ γ ≤ 1) (h0 : 0 ≤ C0) (hC : 0 < C) :
    ∃ ε₂ ε cs : ℝ, 0 < ε₂ ∧ 0 < ε ∧ 0 < cs ∧ ∀ g u v B p Ng : ℝ, 0 < g → g * u = 1 → 1 / ε ≤ u →
      0 ≤ v → u ≤ Ng → StartRatios ε₂ γ B v p u →
      C * √g * (1 + exitH C0) ^ 3 ≤ 1 ∧
      2 + 2 * (C0 + 2) + 4 * (exitH C0 / 200) < exitH C0 ∧
      (2 + 2 * v) * (2 * Real.exp (-((exitH C0 / 200) ^ 2 /
          (64 * (C * g * (exitH C0 ^ 2 + exitH C0 ^ 4))))) + 2 * Real.exp (-Ng)) ≤
        8 * (1 + v) * Real.exp (-(cs * u)) ∧
      (1 + v) * (C * √g) + γ * B / 16 ≤ γ * B / 8 ∧
      2 * Real.exp (-((γ * B / 16) ^ 2 / (64 * (C * g * exitH C0 ^ 2) * (1 + v)))) +
          2 * Real.exp (-Ng) ≤ 4 * Real.exp (-(cs * u)) ∧
      (1 + exitH C0) * (2 * Real.exp (-(γ * B)) * Real.exp (γ * B / 8)) ≤
        Real.exp (-(3 / 4 * (γ * B))) := by
  have hH : exitH C0 = 100 * (1 + C0) := rfl
  have hH100 : 100 ≤ exitH C0 := by rw [hH]; linarith
  have hval : 2 + 2 * (C0 + 2) + 4 * (exitH C0 / 200) < exitH C0 := by rw [hH]; linarith
  generalize exitH C0 = H at hH100 hval ⊢
  have hH0 : 0 < H := by linarith
  have hγ0 := hγ.1
  obtain ⟨ε₂, hε₂⟩ : ∃ e : ℝ, e = min 1 (min (γ / (32 * C))
      (min (γ ^ 2 / (32768 * C * H ^ 2)) (1 / (16 * (1 + H))))) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = min ((1 / (C * (1 + H) ^ 3)) ^ 2) ((1 / (32 * C)) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ e : ℝ, e = min 1 (1 / (2560000 * C * (1 + H ^ 2))) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by
    rw [hε₂]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by positivity) (by positivity)
  have hcs0 : 0 < cs := by rw [hcs]; exact lt_min one_pos (by positivity)
  have hε₂1 : ε₂ ≤ 1 := by rw [hε₂]; exact min_le_left _ _
  have hε₂2 : ε₂ ≤ γ / (32 * C) := by
    rw [hε₂]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₂3 : ε₂ ≤ γ ^ 2 / (32768 * C * H ^ 2) := by
    rw [hε₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₂4 : ε₂ ≤ 1 / (16 * (1 + H)) := by
    rw [hε₂]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcs1 : cs ≤ 1 := by rw [hcs]; exact min_le_left _ _
  have hcs2 : cs ≤ 1 / (2560000 * C * (1 + H ^ 2)) := by rw [hcs]; exact min_le_right _ _
  refine ⟨ε₂, ε, cs, hε₂0, hε0, hcs0, ?_⟩
  intro g u v B p Ng hg hgu hu hv hNg hS
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hgu' : g = 1 / u := by rw [eq_div_iff hu0.ne']; exact hgu
  have hgε : g ≤ ε := by
    rw [hgu', div_le_iff₀ hu0]
    rw [div_le_iff₀ hε0] at hu
    linarith
  have hsg1 : √g ≤ 1 / (C * (1 + H) ^ 3) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hgε.trans (by rw [hε]; exact min_le_left _ _)⟩
  have hsg2 : √g ≤ 1 / (32 * C) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hgε.trans (by rw [hε]; exact min_le_right _ _)⟩
  have hsgu : √g * √u = 1 := by rw [← Real.sqrt_mul hg.le, hgu, Real.sqrt_one]
  have hx : 1 / ε₂ ≤ γ * B := hS.large
  have hx0 : 0 < γ * B := lt_of_lt_of_le (by positivity) hx
  have hB0 : 0 < B := pos_of_mul_pos_right hx0 hγ0.le
  have hx1 : 1 ≤ γ * B := le_trans (by rw [le_div_iff₀ hε₂0]; linarith) hx
  have hxH : 16 * (1 + H) ≤ γ * B := by
    refine le_trans ?_ hx
    rw [le_div_iff₀ hε₂0]
    rw [le_div_iff₀ (by positivity)] at hε₂4
    linarith
  have hNgexp : Real.exp (-Ng) ≤ Real.exp (-(cs * u)) := by
    apply Real.exp_le_exp.2
    have : cs * u ≤ u := mul_le_of_le_one_left hu0.le hcs1
    linarith
  refine ⟨?_, hval, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at hsg1
    linarith
  · have hA : (H / 200) ^ 2 / (64 * (C * g * (H ^ 2 + H ^ 4))) =
        1 / (2560000 * C * (1 + H ^ 2)) * u := by
      have h1H : (0 : ℝ) < 1 + H ^ 2 := by positivity
      rw [hgu']; field_simp; ring
    have hE : Real.exp (-((H / 200) ^ 2 / (64 * (C * g * (H ^ 2 + H ^ 4))))) ≤
        Real.exp (-(cs * u)) := by
      rw [hA]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hcs2 hu0.le))
    calc _ ≤ (2 + 2 * v) * (2 * Real.exp (-(cs * u)) + 2 * Real.exp (-(cs * u))) := by
          gcongr
      _ = _ := by ring
  · have h1 : v * (C * √g) ≤ γ * B / 32 := by
      have h2 : v * √g ≤ ε₂ * B := by
        calc v * √g ≤ ε₂ * (B * √u) * √g :=
              mul_le_mul_of_nonneg_right hS.length (Real.sqrt_nonneg _)
          _ = ε₂ * B * (√g * √u) := by ring
          _ = ε₂ * B := by rw [hsgu, mul_one]
      have h3 : ε₂ * C ≤ γ / 32 := by
        rw [le_div_iff₀ (by positivity)] at hε₂2
        linarith
      calc v * (C * √g) = C * (v * √g) := by ring
        _ ≤ C * (ε₂ * B) := mul_le_mul_of_nonneg_left h2 hC.le
        _ = ε₂ * C * B := by ring
        _ ≤ γ / 32 * B := mul_le_mul_of_nonneg_right h3 hB0.le
        _ = γ * B / 32 := by ring
    have h4 : C * √g ≤ 1 / 32 := by
      rw [le_div_iff₀ (by positivity)] at hsg2
      linarith
    linarith
  · have hBx : γ * B ≤ B := mul_le_of_le_one_left hB0.le hγ.2
    have h1 : 1 ≤ ε₂ * B := by
      have := hx.trans hBx
      rw [div_le_iff₀ hε₂0] at this
      linarith
    have h2 : 1 ≤ ε₂ * B ^ 2 := by
      have : 1 ≤ B := hx1.trans hBx
      calc (1 : ℝ) ≤ ε₂ * B * B := by nlinarith
        _ = ε₂ * B ^ 2 := by ring
    have h3 : 1 + v ≤ 2 * (ε₂ * B ^ 2) := by linarith [hS.square]
    have h4 : 16384 * C * H ^ 2 * (1 + v) ≤ γ ^ 2 * B ^ 2 := by
      have h5 : ε₂ * (32768 * C * H ^ 2) ≤ γ ^ 2 := by
        rwa [le_div_iff₀ (by positivity)] at hε₂3
      calc 16384 * C * H ^ 2 * (1 + v) ≤ 16384 * C * H ^ 2 * (2 * (ε₂ * B ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ε₂ * (32768 * C * H ^ 2) * B ^ 2 := by ring
        _ ≤ γ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    have hv1 : 0 < 1 + v := by linarith
    have hE : u ≤ (γ * B / 16) ^ 2 / (64 * (C * g * H ^ 2) * (1 + v)) := by
      rw [le_div_iff₀ (by positivity)]
      have : u * (64 * (C * g * H ^ 2) * (1 + v)) = 64 * C * H ^ 2 * (1 + v) := by
        rw [hgu']; field_simp
      rw [this]
      nlinarith [h4]
    have hF : Real.exp (-((γ * B / 16) ^ 2 / (64 * (C * g * H ^ 2) * (1 + v)))) ≤
        Real.exp (-(cs * u)) :=
      Real.exp_le_exp.2 (neg_le_neg ((mul_le_of_le_one_left hu0.le hcs1).trans hE))
    linarith
  · have h1 : 2 * (1 + H) * Real.exp (-(γ * B / 8)) ≤ 1 :=
      numbers_mul_exp_neg_le (by linarith) zero_le_one
    have h2 : Real.exp (-(γ * B)) * Real.exp (γ * B / 8) =
        Real.exp (-(γ * B / 8)) * Real.exp (-(3 / 4 * (γ * B))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (1 + H) * (2 * Real.exp (-(γ * B)) * Real.exp (γ * B / 8))
        = 2 * (1 + H) * (Real.exp (-(γ * B)) * Real.exp (γ * B / 8)) := by ring
      _ = 2 * (1 + H) * Real.exp (-(γ * B / 8)) * Real.exp (-(3 / 4 * (γ * B))) := by
          rw [h2]; ring
      _ ≤ 1 * Real.exp (-(3 / 4 * (γ * B))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := one_mul _

/-- The absolute diagonal of (37.4) [eq:L25]: with `N₀ + S₀ ≤ e^{−3γB_*/4}` on the interval the
start, the integrated drift and the oscillation `e^{−γB_*/2}/8` of `Ψ` are together at most
`e^{−γB_*/2}/2`, and the failure is at most `4e^{−u}`. -/
theorem diag_numeric (γ C : ℝ) (hγ : 0 < γ ∧ γ ≤ 1) (hC : 0 < C) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ g u v B p Ng : ℝ, 0 < g → g * u = 1 → 1 ≤ u → 0 ≤ v → u ≤ Ng →
      Real.exp (p - 1) ≤ Ng → StartRatios ε₂ γ B v p u →
      2 * Real.exp (-(γ * B)) + (1 + v) * (C * (2 * Real.exp (-(3 / 4 * (γ * B))))) +
          Real.exp (-(γ * B / 2)) / 8 ≤ Real.exp (-(γ * B / 2)) / 2 ∧
      2 * Real.exp (-((Real.exp (-(γ * B / 2)) / 8) ^ 2 /
          (64 * (C * g * (2 * Real.exp (-(3 / 4 * (γ * B)))) ^ 2) * (1 + v)))) +
        2 * Real.exp (-Ng) ≤ 4 * Real.exp (-u) ∧
      Ng⁻¹ ≤ Real.exp (-(γ * B / 2)) / 8 := by
  refine ⟨1 / (100000 * (1 + C)), by positivity, ?_⟩
  intro g u v B p Ng hg hgu hu hv hNg hNp hS
  have hu0 : 0 < u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hgu' : g = 1 / u := by rw [eq_div_iff hu0.ne']; exact hgu
  have hx : 100000 * (1 + C) ≤ γ * B := by simpa only [one_div_one_div] using hS.large
  have hpoly := hS.poly
  have hsize := hS.size
  generalize γ * B = x at hx hpoly hsize ⊢
  have hx0 : 100000 ≤ x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 * Real.exp (-(x / 2)) ≤ 3 / 16 :=
      numbers_mul_exp_neg_le (by linarith) (by norm_num)
    have h2 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 2 * Real.exp (-x) ≤ 3 / 16 * Real.exp (-(x / 2)) := by
      rw [h2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h4 := numbers_drift_le hC hpoly hx
    linarith
  · have h1 : 1 + v ≤ Real.exp (x / 32) := by
      have h2 : Real.exp (x / 16) = Real.exp (x / 32) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (hpoly.trans_eq h2)
    have h3 : 16384 * C ≤ Real.exp (15 * x / 32) := by
      have := Real.add_one_le_exp (15 * x / 32)
      linarith
    have h4 : 16384 * C * (1 + v) ≤ Real.exp (x / 2) := by
      have h5 : Real.exp (15 * x / 32) * Real.exp (x / 32) = Real.exp (x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← h5]
      exact mul_le_mul h3 h1 hv1.le (Real.exp_pos _).le
    have hF : (Real.exp (-(x / 2)) / 8) ^ 2 /
        (64 * (C * g * (2 * Real.exp (-(3 / 4 * x))) ^ 2) * (1 + v)) =
        u * (Real.exp (x / 2) / (16384 * C * (1 + v))) := by
      have h6 : Real.exp (-(x / 2)) ^ 2 =
          Real.exp (x / 2) * Real.exp (-(3 / 4 * x)) ^ 2 := by
        rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h7 := (Real.exp_pos (-(3 / 4 * x))).ne'
      rw [div_pow, h6, hgu']
      generalize Real.exp (-(3 / 4 * x)) = a at h7 ⊢
      field_simp
      ring
    have h8 : u ≤ (Real.exp (-(x / 2)) / 8) ^ 2 /
        (64 * (C * g * (2 * Real.exp (-(3 / 4 * x))) ^ 2) * (1 + v)) := by
      rw [hF]
      refine le_mul_of_one_le_right hu0.le ?_
      rwa [one_le_div (by positivity)]
    have h9 := Real.exp_le_exp.2 (neg_le_neg h8)
    have h10 := Real.exp_le_exp.2 (neg_le_neg hNg)
    linarith
  · have h1 : Real.exp (x - 1) ≤ Ng := le_trans (Real.exp_le_exp.2 (by linarith)) hNp
    have h2 : Ng⁻¹ ≤ Real.exp (-(x - 1)) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h1
    have h3 : 8 * Real.exp (-(x / 2 - 1)) ≤ 1 :=
      numbers_mul_exp_neg_le (by linarith) zero_le_one
    have h4 : Real.exp (-(x - 1)) = Real.exp (-(x / 2 - 1)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(x / 2))).le
    linarith

/-- The Hilbert–Schmidt term of (37.4) [eq:L25] with `τ = e^{−2γB_*/3}`: the start `τ`, the two
parts `CN₀/√u` and `CS₀²/(uτ)` of the integrated drift and the oscillation are together at most
`e^{−γB_*/2}/2`; and `τ ≥ e^{−p}`, `e^{−γB_*} ≥ e^{−p}`. -/
theorem hs_numeric (γ C : ℝ) (hγ : 0 < γ ∧ γ ≤ 1) (hC : 0 < C) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ g u v B p : ℝ, 0 < g → g * u = 1 → 1 ≤ u → 0 ≤ v →
      StartRatios ε₂ γ B v p u →
      Real.exp (-(2 / 3 * (γ * B))) + (1 + v) * (C * √g * Real.exp (-(3 / 4 * (γ * B))) +
          C * g * Real.exp (-(3 / 4 * (γ * B))) ^ 2 / Real.exp (-(2 / 3 * (γ * B)))) +
          Real.exp (-(γ * B / 2)) / 8 ≤ Real.exp (-(γ * B / 2)) / 2 ∧
      Real.exp (-p) ≤ Real.exp (-(2 / 3 * (γ * B))) ∧ Real.exp (-p) ≤ Real.exp (-(γ * B)) := by
  refine ⟨1 / (100000 * (1 + C)), by positivity, ?_⟩
  intro g u v B p hg hgu hu hv hS
  have hv1 : 0 ≤ 1 + v := by linarith
  have hg1 : g ≤ 1 := by
    calc g = g * 1 := (mul_one _).symm
      _ ≤ g * u := mul_le_mul_of_nonneg_left hu hg.le
      _ = 1 := hgu
  have hsg : √g ≤ 1 := Real.sqrt_le_one.2 hg1
  have hx : 100000 * (1 + C) ≤ γ * B := by simpa only [one_div_one_div] using hS.large
  have hpoly := hS.poly
  have hsize := hS.size
  generalize γ * B = x at hx hpoly hsize ⊢
  have hx0 : 100000 ≤ x := by linarith
  refine ⟨?_, Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hτ : Real.exp (-(2 / 3 * x)) ≤ 1 / 8 * Real.exp (-(x / 2)) := by
    have h1 : 1 * Real.exp (-(x / 6)) ≤ 1 / 8 :=
      numbers_mul_exp_neg_le (by linarith) (by norm_num)
    have h2 : Real.exp (-(2 / 3 * x)) = Real.exp (-(x / 6)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hq : Real.exp (-(3 / 4 * x)) ^ 2 / Real.exp (-(2 / 3 * x)) ≤
      Real.exp (-(3 / 4 * x)) := by
    rw [div_le_iff₀ (Real.exp_pos _), sq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
  have h1 : C * √g * Real.exp (-(3 / 4 * x)) ≤ C * Real.exp (-(3 / 4 * x)) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hsg) (Real.exp_pos _).le
  have h2 : C * g * Real.exp (-(3 / 4 * x)) ^ 2 / Real.exp (-(2 / 3 * x)) ≤
      C * Real.exp (-(3 / 4 * x)) := by
    rw [mul_div_assoc]
    exact mul_le_mul (mul_le_of_le_one_right hC.le hg1) hq (by positivity) hC.le
  have h3 : (1 + v) * (C * √g * Real.exp (-(3 / 4 * x)) +
      C * g * Real.exp (-(3 / 4 * x)) ^ 2 / Real.exp (-(2 / 3 * x))) ≤
      (1 + v) * (C * (2 * Real.exp (-(3 / 4 * x)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hv1
  have h4 := numbers_drift_le hC hpoly hx
  linarith [Real.exp_pos (-(x / 2))]

/-- The floor `ε = e^{−(e+2)p}` of the end of the proof of (37.1) [eq:L22] for
`∑_i‖x_i‖₁² ≤ u^e`. -/
def floorE (e : ℕ) (p : ℝ) : ℝ := Real.exp (-((e + 2) * p))

/-- The total of the floors `ε‖x_i‖₁²` is at most `e^{−2p}`, whatever the number of columns, since
`u ≤ e^p`; and the floor is at least the power `(3e^{p−1})^{−(e+2)}` of the volume. -/
theorem floor_numeric (e : ℕ) (u p f : ℝ) (hu : 0 < u) (hp : u ≤ Real.exp p) (hf : f ≤ u ^ e) :
    0 < floorE e p ∧ floorE e p * f ≤ Real.exp (-(2 * p)) ∧
      (1 / (3 * Real.exp (p - 1))) ^ (e + 2) ≤ floorE e p := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · have h1 : f ≤ Real.exp (e * p) := by
      rw [Real.exp_natCast_mul]
      exact hf.trans (pow_le_pow_left₀ hu.le hp e)
    calc floorE e p * f ≤ floorE e p * Real.exp (e * p) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(2 * p)) := by
          rw [floorE, ← Real.exp_add]; congr 1; ring
  · have h1 : floorE e p = Real.exp (-p) ^ (e + 2) := by
      rw [floorE, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h2 : Real.exp p ≤ 3 * Real.exp (p - 1) := by
      have h3 : Real.exp p = Real.exp 1 * Real.exp (p - 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
    rw [h1, Real.exp_neg, ← one_div]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (Real.exp_pos _) h2) _

end AndersonEdge
