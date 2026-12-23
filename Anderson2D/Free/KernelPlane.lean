module

public import Anderson2D.Free.Chart
public import Anderson2D.Free.Plane
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pointwise bound of the plane kernel

The bound (12.3) of Lemma 4 [fr:kernel] for the free kernel on `ℤ²`, from the chart bound (12.5)
on a dyadic partition near the level set of the symbol.
-/

@[expose] public section

open scoped Real ContDiff
open Filter Topology MeasureTheory
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Free

/-! ### Smooth bumps and one-dimensional derivative bounds -/

/-- A smooth bump on the line equal to `1` on `[−r₁, r₁]` and to `0` off `(−r₂, r₂)`. -/
private theorem kernelPlane_bump (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, |s| ≤ r₁ → φ s = 1) ∧ (∀ s, r₂ ≤ |s| → φ s = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r₁, r₂, h₁, h₂⟩
  refine ⟨b, b.contDiff, fun s hs => ?_, fun s hs => ?_⟩
  · apply b.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, Real.dist_eq] using hs
  · apply b.zero_of_le_dist
    simpa [Real.dist_eq] using hs

/-- A smooth function vanishing off `(−r, r)` has its derivatives of order `≤ 8` bounded. -/
private theorem kernelPlane_bump_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (r : ℝ)
    (h0 : ∀ s, r ≤ |s| → φ s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, i ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ C := by
  have hcs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) (fun s hs => h0 s ?_)
    by_contra h
    exact hs (abs_le.mp (not_le.mp h).le)
  exact hcs.exists_bound_iteratedFDeriv hφ 8

/-- `‖D^i[X ↦ cos(c + sX)]‖ ≤ |s|^i`. -/
private theorem kernelPlane_cos_affine_le (c s : ℝ) (i : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun X => Real.cos (c + s * X)) x‖ ≤ |s| ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h1 : iteratedDeriv i (fun X => Real.cos (c + s * X)) =
      fun X => s ^ i * iteratedDeriv i (fun t => Real.cos (c + t)) (s * X) :=
    iteratedDeriv_comp_const_mul (f := fun t => Real.cos (c + t))
      (Real.contDiff_cos.comp (contDiff_const.add contDiff_id)) s
  rw [h1, iteratedDeriv_comp_const_add i Real.cos c, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one i _)

/-- `‖D^i[X ↦ a cos(c + sX)]‖ ≤ |a| |s|^i`. -/
private theorem kernelPlane_cos_scaled_le (a c s : ℝ) (i : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun X => a * Real.cos (c + s * X)) x‖ ≤ |a| * |s| ^ i := by
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := i) (a := a) (x := x)
    (f := fun X => Real.cos (c + s * X))
    ((Real.contDiff_cos.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt)
  simp only [smul_eq_mul] at h
  rw [h, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (kernelPlane_cos_affine_le c s i x) (abs_nonneg a)

/-- The composition bound `‖D^n(g ∘ h)‖ ≤ 8! C D^8` for `n ≤ 8`, when the derivatives of `g` are
at most `C` and the `i`-th derivative of `h` is at most `D^i`, `D ≥ 1`. -/
private theorem kernelPlane_comp_le {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {Cg D : ℝ} (hD1 : 1 ≤ D) (hCg : ∀ i : ℕ, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ Cg)
    (hD : ∀ i, 1 ≤ i → ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ D ^ i) :
    ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun x => g (h x)) x‖ ≤ 40320 * Cg * D ^ 8 := by
  intro n hn x
  have hC0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (by norm_num) 0)
  have key := norm_iteratedFDeriv_comp_le hg hh (n := n) (mod_cast le_top) x
    (C := Cg) (D := D) (fun i hi => hCg i (hi.trans hn) _) (fun i hi _ => hD i hi x)
  refine key.trans ?_
  have h1 : (n.factorial : ℝ) ≤ 40320 := by
    have : n.factorial ≤ (8 : ℕ).factorial := Nat.factorial_le hn
    exact_mod_cast this.trans (by decide)
  have h2 : D ^ n ≤ D ^ 8 := pow_le_pow_right₀ hD1 hn
  calc (n.factorial : ℝ) * Cg * D ^ n ≤ 40320 * Cg * D ^ 8 := by gcongr

/-! ### The dyadic cutoffs -/

/-- The dyadic profile in the proof of Lemma 4 [fr:kernel] at scale `k` of a partition of depth
`m`, as a function of `a = 2^k cos u`: `ψ(a) − ψ(2a)` for `1 < k < m`, `1 − ψ(2a)` at `k = 1`
and `ψ(a)` at `k = m`. -/
def kernelPlane_cutoff (ψ : ℝ → ℝ) (k m : ℕ) (a : ℝ) : ℝ :=
  (if k = 1 then 1 else ψ a) - (if k = m then 0 else ψ (2 * a))

/-- The rescaled cosine `2^k cos(c + 4·2^{−k}X)` on a chart of scale `2^{−k}` centred at `c` in the
proof of Lemma 4 [fr:kernel]. -/
def kernelPlane_amp (k : ℕ) (c X : ℝ) : ℝ := 2 ^ k * Real.cos (c + 4 / 2 ^ k * X)

private theorem kernelPlane_amp_contDiff (k : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ (kernelPlane_amp k c) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))

/-- The derivatives of order `i ≥ 1` of the rescaled cosine are at most `4^i`. -/
private theorem kernelPlane_amp_deriv_le (k : ℕ) (c : ℝ) (i : ℕ) (hi : 1 ≤ i) (X : ℝ) :
    ‖iteratedFDeriv ℝ i (kernelPlane_amp k c) X‖ ≤ 4 ^ i := by
  have h := kernelPlane_cos_scaled_le (2 ^ k) c (4 / 2 ^ k) i X
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [abs_of_pos hk, abs_of_pos (by positivity)] at h
  refine h.trans (le_of_eq_of_le (b := 4 ^ i * (2 ^ k) ^ (1 - (i : ℤ))) ?_ ?_)
  · rw [div_pow, zpow_sub₀ hk.ne', zpow_one, zpow_natCast]
    field_simp
  · exact mul_le_of_le_one_right (by positivity)
      (zpow_le_one_of_nonpos₀ (one_le_pow₀ (by norm_num)) (by omega))

/-- The derivatives of order `i ≥ 1` of twice the rescaled cosine are at most `8^i`. -/
private theorem kernelPlane_amp_two_deriv_le (k : ℕ) (c : ℝ) (i : ℕ) (hi : 1 ≤ i) (X : ℝ) :
    ‖iteratedFDeriv ℝ i (fun X => 2 * kernelPlane_amp k c X) X‖ ≤ 8 ^ i := by
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := i) (a := (2 : ℝ)) (x := X)
    (f := kernelPlane_amp k c) ((kernelPlane_amp_contDiff k c).of_le (mod_cast le_top)).contDiffAt
  simp only [smul_eq_mul] at h
  rw [h, norm_smul, Real.norm_eq_abs, abs_two]
  calc 2 * ‖iteratedFDeriv ℝ i (kernelPlane_amp k c) X‖ ≤ 2 * 4 ^ i := by
        gcongr; exact kernelPlane_amp_deriv_le k c i hi X
    _ ≤ 8 ^ i := by
        rw [show (8 : ℝ) ^ i = 2 ^ i * 4 ^ i by rw [← mul_pow]; norm_num]
        gcongr
        exact le_self_pow₀ (by norm_num) (by omega)

/-- The rescaled cutoff `X ↦ ρ(2^k cos(c + 4·2^{−k}X)) θ(X)` of a chart is smooth with
derivatives of order `≤ 8` bounded independently of the scale, the depth and the centre. -/
private theorem kernelPlane_cut_bound {ψ θ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ)
    {Cψ Cθ : ℝ} (hCψ : ∀ i : ℕ, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i ψ y‖ ≤ Cψ)
    (hCθ : ∀ i : ℕ, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i θ y‖ ≤ Cθ) (k m : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ (fun X => kernelPlane_cutoff ψ k m (kernelPlane_amp k c X) * θ X) ∧
      ∀ i : ℕ, i ≤ 8 → ∀ X, ‖iteratedFDeriv ℝ i
        (fun X => kernelPlane_cutoff ψ k m (kernelPlane_amp k c X) * θ X) X‖ ≤
        256 * (1 + 2 * (40320 * Cψ * 8 ^ 8)) * Cθ := by
  have hA := kernelPlane_amp_contDiff k c
  have hA2 : ContDiff ℝ ∞ (fun X => 2 * kernelPlane_amp k c X) := contDiff_const.mul hA
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0 (by norm_num) 0)
  have hCθ0 : 0 ≤ Cθ := (norm_nonneg _).trans (hCθ 0 (by norm_num) 0)
  have hψA := kernelPlane_comp_le hψ hA (D := 8) (by norm_num) hCψ
    (fun i hi x => (kernelPlane_amp_deriv_le k c i hi x).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) i))
  have hψA2 := kernelPlane_comp_le hψ hA2 (D := 8) (by norm_num) hCψ
    (fun i hi x => kernelPlane_amp_two_deriv_le k c i hi x)
  set q₁ : ℝ → ℝ := fun X => if k = 1 then 1 else ψ (kernelPlane_amp k c X) with hq₁
  set q₂ : ℝ → ℝ := fun X => if k = m then 0 else ψ (2 * kernelPlane_amp k c X) with hq₂
  have hq₁c : ContDiff ℝ ∞ q₁ := by
    simp only [hq₁]; split_ifs
    · exact contDiff_const
    · exact hψ.comp hA
  have hq₂c : ContDiff ℝ ∞ q₂ := by
    simp only [hq₂]; split_ifs
    · exact contDiff_const
    · exact hψ.comp hA2
  have hq₁b : ∀ i : ℕ, i ≤ 8 → ∀ X, ‖iteratedFDeriv ℝ i q₁ X‖ ≤ 1 + 40320 * Cψ * 8 ^ 8 := by
    intro i hi X
    simp only [hq₁]; split_ifs
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [norm_iteratedFDeriv_zero]; simp; positivity
      · rw [iteratedFDeriv_const_of_ne hpos.ne']; simp; positivity
    · exact (hψA i hi X).trans (le_add_of_nonneg_left zero_le_one)
  have hq₂b : ∀ i : ℕ, i ≤ 8 → ∀ X, ‖iteratedFDeriv ℝ i q₂ X‖ ≤ 40320 * Cψ * 8 ^ 8 := by
    intro i hi X
    simp only [hq₂]; split_ifs
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [norm_iteratedFDeriv_zero]; simp; positivity
      · rw [iteratedFDeriv_const_of_ne hpos.ne']; simp; positivity
    · exact hψA2 i hi X
  have hfun : (fun X => kernelPlane_cutoff ψ k m (kernelPlane_amp k c X) * θ X) =
      fun X => (q₁ X - q₂ X) * θ X := by
    funext X; simp only [kernelPlane_cutoff, hq₁, hq₂]
  have hρc : ContDiff ℝ ∞ (fun X => q₁ X - q₂ X) := hq₁c.sub hq₂c
  rw [hfun]
  refine ⟨hρc.mul hθ, fun i hi X => ?_⟩
  have hρb : ∀ j : ℕ, j ≤ 8 → ‖iteratedFDeriv ℝ j (fun X => q₁ X - q₂ X) X‖ ≤
      1 + 2 * (40320 * Cψ * 8 ^ 8) := by
    intro j hj
    rw [show (fun X => q₁ X - q₂ X) = q₁ - q₂ from rfl,
      iteratedFDeriv_sub_apply (hq₁c.of_le (mod_cast le_top)).contDiffAt
      (hq₂c.of_le (mod_cast le_top)).contDiffAt]
    refine (norm_sub_le _ _).trans ?_
    linarith [hq₁b j hj X, hq₂b j hj X]
  refine (norm_iteratedFDeriv_mul_le hρc hθ X (n := i) (mod_cast le_top)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j
          (fun X => q₁ X - q₂ X) X‖ * ‖iteratedFDeriv ℝ (i - j) θ X‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ((1 + 2 * (40320 * Cψ * 8 ^ 8)) * Cθ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_assoc]
        gcongr
        · exact hρb j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi)
        · exact hCθ (i - j) (by omega) X
    _ = 2 ^ i * ((1 + 2 * (40320 * Cψ * 8 ^ 8)) * Cθ) := by
        rw [← Finset.sum_mul]; norm_cast; rw [Nat.sum_range_choose]
    _ ≤ 256 * ((1 + 2 * (40320 * Cψ * 8 ^ 8)) * Cθ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ i ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hi
          _ = 256 := by norm_num
    _ = 256 * (1 + 2 * (40320 * Cψ * 8 ^ 8)) * Cθ := by ring

/-! ### Rescaling a periodic integral onto two charts -/

/-- `∫ g = s ∫ g(c + sX) dX` for `s > 0`. -/
private theorem kernelPlane_integral_rescale (g : ℝ → ℂ) (c s : ℝ) (hs : 0 < s) :
    ∫ x, g x = (s : ℂ) * ∫ X, g (c + s * X) := by
  have h1 := Measure.integral_comp_mul_left (fun y => g (c + y)) s
  have h2 := integral_add_left_eq_self (μ := (volume : Measure ℝ)) g c
  rw [h1, h2, abs_of_pos (inv_pos.mpr hs), Complex.real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_mul]

/-- One period of a periodic integrand `P·K`, with `P` supported where two translated bumps
`θ((x − c₁)/s)`, `θ((x − c₂)/s)` add up to one on the window `[a, a + 2π]` and vanish off it,
splits into the two rescaled integrals over the line. -/
private theorem kernelPlane_window {θ : ℝ → ℝ} (hθ : Continuous θ) {P : ℝ → ℝ} {K : ℝ → ℂ}
    (hP : Continuous P) (hK : Continuous K) (hPp : ∀ x, P (x + 2 * π) = P x)
    (hKp : ∀ x, K (x + 2 * π) = K x) {a c₁ c₂ s : ℝ} (hs : 0 < s)
    (h1 : ∀ x, P x ≠ 0 → x ∈ Set.Icc a (a + 2 * π) → θ ((x - c₁) / s) + θ ((x - c₂) / s) = 1)
    (h2 : ∀ x, P x ≠ 0 → x ∉ Set.Ioo a (a + 2 * π) →
      θ ((x - c₁) / s) = 0 ∧ θ ((x - c₂) / s) = 0) :
    ∫ x in (0 : ℝ)..2 * π, (P x : ℂ) * K x =
      (s : ℂ) * (∫ X, ((P (c₁ + s * X) * θ X : ℝ) : ℂ) * K (c₁ + s * X)) +
      (s : ℂ) * ∫ X, ((P (c₂ + s * X) * θ X : ℝ) : ℂ) * K (c₂ + s * X) := by
  set G : ℝ → ℝ → ℂ := fun c x => ((P x * θ ((x - c) / s) : ℝ) : ℂ) * K x with hG
  have hGc : ∀ c, Continuous (G c) := fun c =>
    (Complex.continuous_ofReal.comp (hP.mul (hθ.comp ((continuous_id.sub continuous_const).div_const
      _)))).mul hK
  have hper : Function.Periodic (fun x => (P x : ℂ) * K x) (2 * π) := fun x => by
    simp only [hPp, hKp]
  have hπ : 0 < 2 * π := by positivity
  have step1 : ∫ x in (0 : ℝ)..2 * π, (P x : ℂ) * K x =
      ∫ x in a..a + 2 * π, (P x : ℂ) * K x := by
    have := hper.intervalIntegral_add_eq 0 a
    rwa [zero_add] at this
  have step2 : ∫ x in a..a + 2 * π, (P x : ℂ) * K x =
      ∫ x in a..a + 2 * π, (G c₁ x + G c₂ x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only [hG]
    by_cases hPx : P x = 0
    · simp [hPx]
    · have := h1 x hPx hx
      push_cast
      rw [← add_mul, ← mul_add, ← Complex.ofReal_add, this]
      simp
  have step4 : ∀ c, (∀ x, P x ≠ 0 → x ∉ Set.Ioo a (a + 2 * π) → θ ((x - c) / s) = 0) →
      ∫ x in a..a + 2 * π, G c x =
        (s : ℂ) * ∫ X, ((P (c + s * X) * θ X : ℝ) : ℂ) * K (c + s * X) := by
    intro c hc
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
      kernelPlane_integral_rescale (G c) c s hs]
    · congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
      simp only [hG]
      rw [show (c + s * X - c) / s = X by field_simp; ring]
    · simp only [hG]
      by_cases hPx : P x = 0
      · simp [hPx]
      · rw [hc x hPx (fun h => hx (Set.Ioo_subset_Ioc_self h))]
        simp
  rw [step1, step2, intervalIntegral.integral_add ((hGc c₁).intervalIntegrable _ _)
    ((hGc c₂).intervalIntegrable _ _), step4 c₁ (fun x hx h => (h2 x hx h).1),
    step4 c₂ (fun x hx h => (h2 x hx h).2)]

/-- A continuous function on the plane vanishing off the square `[−1, 1]²` is integrable. -/
private theorem kernelPlane_integrable_sq {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (h0 : ∀ p : ℝ × ℝ, (1 ≤ |p.1| ∨ 1 ≤ |p.2|) → F p = 0) : Integrable F := by
  refine hF.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    fun p hp => h0 p ?_)
  by_contra h
  push Not at h
  exact hp ⟨abs_le.mp h.1.le, abs_le.mp h.2.le⟩

/-- A two-dimensional piece `∫∫ P(u) Q(v) E(u, v)` over one period, with `P` and `Q` supported on
two charts each, is bounded by `4 s s'` times a common bound of the four rescaled chart
integrals over the plane. -/
private theorem kernelPlane_piece_le {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθ0 : ∀ X, 9 / 10 ≤ |X| → θ X = 0) {P Q : ℝ → ℝ} {E : ℝ → ℝ → ℂ} (hP : Continuous P)
    (hQ : Continuous Q) (hE : Continuous fun p : ℝ × ℝ => E p.1 p.2)
    (hPp : ∀ x, P (x + 2 * π) = P x) (hQp : ∀ x, Q (x + 2 * π) = Q x)
    (hEu : ∀ u v, E (u + 2 * π) v = E u v) (hEv : ∀ u v, E u (v + 2 * π) = E u v)
    {a c₁ c₂ s : ℝ} (hs : 0 < s)
    (h1 : ∀ x, P x ≠ 0 → x ∈ Set.Icc a (a + 2 * π) → θ ((x - c₁) / s) + θ ((x - c₂) / s) = 1)
    (h2 : ∀ x, P x ≠ 0 → x ∉ Set.Ioo a (a + 2 * π) →
      θ ((x - c₁) / s) = 0 ∧ θ ((x - c₂) / s) = 0)
    {a' c₁' c₂' s' : ℝ} (hs' : 0 < s')
    (h1' : ∀ x, Q x ≠ 0 → x ∈ Set.Icc a' (a' + 2 * π) →
      θ ((x - c₁') / s') + θ ((x - c₂') / s') = 1)
    (h2' : ∀ x, Q x ≠ 0 → x ∉ Set.Ioo a' (a' + 2 * π) →
      θ ((x - c₁') / s') = 0 ∧ θ ((x - c₂') / s') = 0)
    {B : ℝ} (hB : ∀ c c', (c = c₁ ∨ c = c₂) → (c' = c₁' ∨ c' = c₂') →
      ‖∫ p : ℝ × ℝ, ((P (c + s * p.1) * θ p.1 * (Q (c' + s' * p.2) * θ p.2) : ℝ) : ℂ) *
        E (c + s * p.1) (c' + s' * p.2)‖ ≤ B) :
    ‖∫ u in (0 : ℝ)..2 * π, (P u : ℂ) * ∫ v in (0 : ℝ)..2 * π, (Q v : ℂ) * E u v‖ ≤
      4 * (s * s') * B := by
  set K : ℝ → ℂ := fun u => ∫ v in (0 : ℝ)..2 * π, (Q v : ℂ) * E u v with hK
  have hKc : Continuous K := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => (Q v : ℂ) * E u v) ?_ 0 (2 * π)
    exact (Complex.continuous_ofReal.comp (hQ.comp continuous_snd)).mul hE
  have hKp : ∀ x, K (x + 2 * π) = K x := fun x => by simp only [hK, hEu]
  have hEuc : ∀ u, Continuous (E u) := fun u => hE.comp (Continuous.prodMk_right u)
  -- the inner window, for every `u`
  have hinner : ∀ u, K u =
      (s' : ℂ) * (∫ Z, ((Q (c₁' + s' * Z) * θ Z : ℝ) : ℂ) * E u (c₁' + s' * Z)) +
      (s' : ℂ) * ∫ Z, ((Q (c₂' + s' * Z) * θ Z : ℝ) : ℂ) * E u (c₂' + s' * Z) := fun u =>
    kernelPlane_window hθ hQ (hEuc u) hQp (fun v => hEv u v) hs' h1' h2'
  -- the integrand on the plane for centres `c`, `c'`
  set F : ℝ → ℝ → ℝ × ℝ → ℂ := fun c c' p =>
    ((P (c + s * p.1) * θ p.1 * (Q (c' + s' * p.2) * θ p.2) : ℝ) : ℂ) *
      E (c + s * p.1) (c' + s' * p.2) with hF
  have hFi : ∀ c c', Integrable (F c c') := by
    intro c c'
    refine kernelPlane_integrable_sq ?_ fun p hp => ?_
    · have hEc : Continuous fun p : ℝ × ℝ => E (c + s * p.1) (c' + s' * p.2) :=
        hE.comp ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk
          (continuous_const.add (continuous_const.mul continuous_snd)))
      exact (Complex.continuous_ofReal.comp (((hP.comp (continuous_const.add
        (continuous_const.mul continuous_fst))).mul (hθ.comp continuous_fst)).mul
        ((hQ.comp (continuous_const.add (continuous_const.mul continuous_snd))).mul
        (hθ.comp continuous_snd)))).mul hEc
    · simp only [hF]
      rcases hp with hp | hp
      · rw [hθ0 _ (by linarith)]; simp
      · rw [hθ0 p.2 (by linarith)]; simp
  -- each rescaled outer integral, written over the plane
  have hrow : ∀ c c', (∫ X, ((P (c + s * X) * θ X : ℝ) : ℂ) *
      ((s' : ℂ) * ∫ Z, ((Q (c' + s' * Z) * θ Z : ℝ) : ℂ) * E (c + s * X) (c' + s' * Z))) =
      (s' : ℂ) * ∫ p : ℝ × ℝ, F c c' p := by
    intro c c'
    have hp : ∫ p : ℝ × ℝ, F c c' p = ∫ X, ∫ Z, F c c' (X, Z) := by
      rw [Measure.volume_eq_prod, integral_prod _ (hFi c c')]
    rw [hp, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    calc ((P (c + s * X) * θ X : ℝ) : ℂ) *
          ((s' : ℂ) * ∫ Z, ((Q (c' + s' * Z) * θ Z : ℝ) : ℂ) * E (c + s * X) (c' + s' * Z))
        = ∫ Z, ((P (c + s * X) * θ X : ℝ) : ℂ) *
          ((s' : ℂ) * (((Q (c' + s' * Z) * θ Z : ℝ) : ℂ) * E (c + s * X) (c' + s' * Z))) := by
          rw [integral_const_mul, integral_const_mul]
      _ = ∫ Z, (s' : ℂ) * F c c' (X, Z) := by
          congr 1; funext Z; simp only [hF]; push_cast; ring
      _ = (s' : ℂ) * ∫ Z, F c c' (X, Z) := integral_const_mul _ _
  have hrowi : ∀ c c', Integrable (fun X => ((P (c + s * X) * θ X : ℝ) : ℂ) *
      ((s' : ℂ) * ∫ Z, ((Q (c' + s' * Z) * θ Z : ℝ) : ℂ) * E (c + s * X) (c' + s' * Z))) := by
    intro c c'
    have := ((hFi c c').const_mul (s' : ℂ))
    rw [Measure.volume_eq_prod] at this
    refine (this.integral_prod_left).congr (Filter.Eventually.of_forall fun X => ?_)
    calc ∫ Z, (s' : ℂ) * F c c' (X, Z)
        = ∫ Z, ((P (c + s * X) * θ X : ℝ) : ℂ) *
          ((s' : ℂ) * (((Q (c' + s' * Z) * θ Z : ℝ) : ℂ) * E (c + s * X) (c' + s' * Z))) := by
          congr 1; funext Z; simp only [hF]; push_cast; ring
      _ = ((P (c + s * X) * θ X : ℝ) : ℂ) *
          ((s' : ℂ) * ∫ Z, ((Q (c' + s' * Z) * θ Z : ℝ) : ℂ) * E (c + s * X) (c' + s' * Z)) := by
          rw [integral_const_mul, integral_const_mul]
  have hcol : ∀ c, (∫ X, ((P (c + s * X) * θ X : ℝ) : ℂ) * K (c + s * X)) =
      (s' : ℂ) * (∫ p, F c c₁' p) + (s' : ℂ) * ∫ p, F c c₂' p := by
    intro c
    simp only [hinner, mul_add]
    rw [integral_add (hrowi c c₁') (hrowi c c₂'), hrow, hrow]
  have hs0 : (0 : ℝ) ≤ s := hs.le
  have hs0' : (0 : ℝ) ≤ s' := hs'.le
  have hBc : ∀ c c', (c = c₁ ∨ c = c₂) → (c' = c₁' ∨ c' = c₂') → ‖∫ p, F c c' p‖ ≤ B := hB
  rw [kernelPlane_window hθ hP hKc hPp hKp hs h1 h2, hcol, hcol]
  have e1 := hBc c₁ c₁' (Or.inl rfl) (Or.inl rfl)
  have e2 := hBc c₁ c₂' (Or.inl rfl) (Or.inr rfl)
  have e3 := hBc c₂ c₁' (Or.inr rfl) (Or.inl rfl)
  have e4 := hBc c₂ c₂' (Or.inr rfl) (Or.inr rfl)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have t1 := norm_add_le ((s' : ℂ) * ∫ p, F c₁ c₁' p) ((s' : ℂ) * ∫ p, F c₁ c₂' p)
  have t2 := norm_add_le ((s' : ℂ) * ∫ p, F c₂ c₁' p) ((s' : ℂ) * ∫ p, F c₂ c₂' p)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs'] at t1 t2
  nlinarith [mul_le_mul_of_nonneg_left t1 hs0, mul_le_mul_of_nonneg_left t2 hs0,
    mul_le_mul_of_nonneg_left e1 hs0', mul_le_mul_of_nonneg_left e2 hs0',
    mul_le_mul_of_nonneg_left e3 hs0', mul_le_mul_of_nonneg_left e4 hs0', mul_pos hs hs']

/-! ### The two charts of a dyadic cutoff -/

/-- Jordan's inequality `(2/π)|t| ≤ |sin t|` for `|t| ≤ π/2`. -/
private theorem kernelPlane_jordan (t : ℝ) (ht : |t| ≤ π / 2) : 2 / π * |t| ≤ |Real.sin t| := by
  refine (Real.mul_le_sin (abs_nonneg t) ht).trans ?_
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]; exact le_abs_self _
  · rw [abs_of_neg h, Real.sin_neg]; exact neg_le_abs _

/-- The charts of a cutoff at scale `2^{−k}`, `k ≥ 2`, supported where `|cos x| < 2·2^{−k}`: the
bumps centred at `π/2` and `3π/2` of width `4·2^{−k}` add up to one on `[0, 2π]` and vanish
off `(0, 2π)`. -/
private theorem kernelPlane_window_small {θ : ℝ → ℝ} (hθ1 : ∀ X, |X| ≤ 4 / 5 → θ X = 1)
    (hθ0 : ∀ X, 9 / 10 ≤ |X| → θ X = 0) (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx : |(2 : ℝ) ^ k * Real.cos x| < 2) :
    (x ∈ Set.Icc 0 (0 + 2 * π) →
      θ ((x - π / 2) / (4 / 2 ^ k)) + θ ((x - 3 * π / 2) / (4 / 2 ^ k)) = 1) ∧
    (x ∉ Set.Ioo 0 (0 + 2 * π) →
      θ ((x - π / 2) / (4 / 2 ^ k)) = 0 ∧ θ ((x - 3 * π / 2) / (4 / 2 ^ k)) = 0) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have h2k : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  set s : ℝ := 4 / 2 ^ k with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact h2k
  have hcos : |Real.cos x| < s / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at hx
    rw [hs, lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]
    nlinarith
  -- far from a centre the bump vanishes
  have hfar : ∀ c : ℝ, π / 2 ≤ |x - c| → θ ((x - c) / s) = 0 := by
    intro c hc
    apply hθ0
    rw [abs_div, abs_of_pos hs0, le_div_iff₀ hs0]
    nlinarith
  -- near a centre where the cosine is small the bump is one
  have hnear : ∀ c : ℝ, |x - c| ≤ π / 2 → 2 / π * |x - c| ≤ |Real.cos x| →
      θ ((x - c) / s) = 1 := by
    intro c hc hj
    apply hθ1
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    have : |x - c| ≤ π / 2 * |Real.cos x| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hj
      linarith
    nlinarith [abs_nonneg (Real.cos x)]
  constructor
  · intro hmem
    rw [zero_add] at hmem
    rcases le_total x π with hxπ | hxπ
    · have hc1 : |x - π / 2| ≤ π / 2 := abs_le.mpr ⟨by linarith [hmem.1], by linarith⟩
      have hj : 2 / π * |x - π / 2| ≤ |Real.cos x| := by
        have := kernelPlane_jordan (π / 2 - x) (by rwa [abs_sub_comm])
        rwa [Real.sin_pi_div_two_sub, abs_sub_comm] at this
      rw [hnear _ hc1 hj, hfar _ (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)]
      norm_num
    · have hc1 : |x - 3 * π / 2| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith [hmem.2]⟩
      have hj : 2 / π * |x - 3 * π / 2| ≤ |Real.cos x| := by
        have := kernelPlane_jordan (x - 3 * π / 2) hc1
        rwa [show x - 3 * π / 2 = (x + π / 2) - 2 * π by ring, Real.sin_sub_two_pi,
          Real.sin_add_pi_div_two, ← show x - 3 * π / 2 = (x + π / 2) - 2 * π by ring] at this
      rw [hnear _ hc1 hj, hfar _ (by rw [abs_of_nonneg (by linarith)]; linarith)]
      norm_num
  · intro hmem
    rw [zero_add, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hmem
    rcases hmem with h | h
    · exact ⟨hfar _ (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith),
        hfar _ (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)⟩
    · exact ⟨hfar _ (by rw [abs_of_nonneg (by linarith)]; linarith),
        hfar _ (by rw [abs_of_nonneg (by linarith)]; linarith)⟩

/-- The charts of the cutoff at scale `1/2`, supported where `|cos x| > 1/4`: the bumps centred
at `0` and `π` of width `2` add up to one on `[−π/2, 3π/2]` and vanish off `(−π/2, 3π/2)`. -/
private theorem kernelPlane_window_big {θ : ℝ → ℝ} (hθ1 : ∀ X, |X| ≤ 4 / 5 → θ X = 1)
    (hθ0 : ∀ X, 9 / 10 ≤ |X| → θ X = 0) (x : ℝ) (hx : 1 / 4 < |Real.cos x|) :
    (x ∈ Set.Icc (-(π / 2)) (-(π / 2) + 2 * π) →
      θ ((x - 0) / (4 / 2 ^ 1)) + θ ((x - π) / (4 / 2 ^ 1)) = 1) ∧
    (x ∉ Set.Ioo (-(π / 2)) (-(π / 2) + 2 * π) →
      θ ((x - 0) / (4 / 2 ^ 1)) = 0 ∧ θ ((x - π) / (4 / 2 ^ 1)) = 0) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hz : ∀ p : ℝ, Real.cos p = 0 → 1 / 4 < |x - p| := fun p hp =>
    hx.trans_le (by simpa [hp] using Real.abs_cos_sub_cos_le x p)
  have ha := hz (-(π / 2)) (by rw [Real.cos_neg, Real.cos_pi_div_two])
  have hb := hz (π / 2) Real.cos_pi_div_two
  have hc := hz (3 * π / 2) (by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
  have e : (4 : ℝ) / 2 ^ 1 = 2 := by norm_num
  rw [e]
  have hone : ∀ y : ℝ, |y| ≤ 8 / 5 → θ (y / 2) = 1 := fun y hy => hθ1 _ (by
    rw [abs_div, abs_two]; linarith)
  have hzero : ∀ y : ℝ, 9 / 5 ≤ |y| → θ (y / 2) = 0 := fun y hy => hθ0 _ (by
    rw [abs_div, abs_two]; linarith)
  constructor
  · intro hmem
    rcases lt_or_gt_of_ne (show x ≠ π / 2 by intro h; rw [h, sub_self, abs_zero] at hb; linarith)
      with h | h
    · rw [abs_of_neg (by linarith : x - π / 2 < 0)] at hb
      rw [abs_of_nonneg (by linarith [hmem.1] : 0 ≤ x - -(π / 2))] at ha
      rw [hone _ (abs_le.mpr ⟨by linarith, by linarith⟩),
        hzero _ (by rw [abs_of_neg (by linarith)]; linarith)]
      norm_num
    · rw [abs_of_pos (by linarith : 0 < x - π / 2)] at hb
      rw [abs_of_nonpos (by linarith [hmem.2] : x - 3 * π / 2 ≤ 0)] at hc
      rw [hzero _ (by rw [abs_of_pos (by linarith)]; linarith),
        hone _ (abs_le.mpr ⟨by linarith, by linarith⟩)]
      norm_num
  · intro hmem
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hmem
    rcases hmem with h | h
    · rw [abs_of_nonpos (by linarith : x - -(π / 2) ≤ 0)] at ha
      exact ⟨hzero _ (by rw [abs_of_neg (by linarith)]; linarith),
        hzero _ (by rw [abs_of_neg (by linarith)]; linarith)⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - 3 * π / 2)] at hc
      exact ⟨hzero _ (by rw [abs_of_pos (by linarith)]; linarith),
        hzero _ (by rw [abs_of_pos (by linarith)]; linarith)⟩

/-! ### The dyadic partition and its supports -/

/-- Telescoping: `Σ_{1 ≤ k ≤ m} (Q k − Q (k+1)) = Q 1 − Q (m+1)`. -/
private theorem kernelPlane_telescope (Q : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (Q k - Q (k + 1)) = Q 1 - Q (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- The dyadic profiles of depth `m ≥ 1` sum to one: `Σ_{1 ≤ k ≤ m} ρ_{k,m}(2^k σ) = 1`. -/
private theorem kernelPlane_atom_sum (ψ : ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m) (σ : ℝ) :
    ∑ k ∈ Finset.Icc 1 m, kernelPlane_cutoff ψ k m (2 ^ k * σ) = 1 := by
  set Q : ℕ → ℝ := fun k => if k = 1 then 1 else ψ (2 ^ k * σ) with hQ
  have hterm : ∀ k ∈ Finset.Icc 1 m, kernelPlane_cutoff ψ k m (2 ^ k * σ) =
      (Q k - Q (k + 1)) + (if k = m then Q (m + 1) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hQ1 : Q (k + 1) = ψ (2 * (2 ^ k * σ)) := by
      simp only [hQ, show k + 1 ≠ 1 by omega, ↓reduceIte, pow_succ]
      ring_nf
    simp only [kernelPlane_cutoff]
    by_cases hkm : k = m
    · subst hkm; simp [hQ]
    · rw [ite_eq_right hkm, ite_eq_right hkm, ← hQ1]
      simp only [hQ]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, kernelPlane_telescope,
    Finset.sum_ite_eq' (Finset.Icc 1 m) m (fun _ => Q (m + 1)),
    ite_eq_left (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)]
  simp [hQ]

/-- On the support of a profile with `k ≠ 1`, `|a| < 2`. -/
private theorem kernelPlane_atom_lt_two {ψ : ℝ → ℝ} (hψ0 : ∀ s, 2 ≤ |s| → ψ s = 0) {k m : ℕ}
    (hk : k ≠ 1) {a : ℝ} (ha : kernelPlane_cutoff ψ k m a ≠ 0) : |a| < 2 := by
  by_contra h
  push Not at h
  apply ha
  simp only [kernelPlane_cutoff, hk, ↓reduceIte, hψ0 a h,
    hψ0 (2 * a) (by rw [abs_mul, abs_two]; linarith)]
  simp

/-- On the support of a profile with `k ≠ m`, `|a| > 1/2`. -/
private theorem kernelPlane_atom_gt_half {ψ : ℝ → ℝ} (hψ1 : ∀ s, |s| ≤ 1 → ψ s = 1) {k m : ℕ}
    (hkm : k ≠ m) {a : ℝ} (ha : kernelPlane_cutoff ψ k m a ≠ 0) : 1 / 2 < |a| := by
  by_contra h
  push Not at h
  apply ha
  simp only [kernelPlane_cutoff, hkm, ↓reduceIte, hψ1 (2 * a) (by rw [abs_mul, abs_two]; linarith)]
  split_ifs
  · simp
  · rw [hψ1 a (by linarith)]; simp

/-! ### Products of one-dimensional functions on the plane -/

/-- Composing with a coordinate projection does not increase the iterated derivatives. -/
private theorem kernelPlane_comp_proj_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (i : ℕ) (P : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun Q : ℝ × ℝ => φ (L Q)) P‖ ≤ ‖iteratedFDeriv ℝ i φ (L P)‖ := by
  have h := L.iteratedFDeriv_comp_right hφ P (i := i) (mod_cast le_top)
  rw [show (fun Q : ℝ × ℝ => φ (L Q)) = φ ∘ L from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)

/-- The iterated derivatives of `(X, Z) ↦ φ₁(X) φ₂(Z)` of order `i ≤ 8` at a point `(X, Z)` are
at most `2^8 B₁ B₂` when those of `φ₁` at `X` and of `φ₂` at `Z` are at most `B₁` and `B₂`. -/
private theorem kernelPlane_prod_le {φ₁ φ₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ φ₁)
    (h₂ : ContDiff ℝ ∞ φ₂) {B₁ B₂ : ℝ} (P : ℝ × ℝ)
    (hb₁ : ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i φ₁ P.1‖ ≤ B₁)
    (hb₂ : ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i φ₂ P.2‖ ≤ B₂) :
    ∀ i : ℕ, i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun Q : ℝ × ℝ => φ₁ Q.1 * φ₂ Q.2) P‖ ≤ 256 * (B₁ * B₂) := by
  intro i hi
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans (hb₁ 0 (by norm_num))
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans (hb₂ 0 (by norm_num))
  have hc₁ : ContDiff ℝ ∞ (fun Q : ℝ × ℝ => φ₁ Q.1) := h₁.comp contDiff_fst
  have hc₂ : ContDiff ℝ ∞ (fun Q : ℝ × ℝ => φ₂ Q.2) := h₂.comp contDiff_snd
  refine (norm_iteratedFDeriv_mul_le hc₁ hc₂ P (n := i) (mod_cast le_top)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun Q : ℝ × ℝ => φ₁ Q.1) P‖ *
        ‖iteratedFDeriv ℝ (i - j) (fun Q : ℝ × ℝ => φ₂ Q.2) P‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (B₁ * B₂) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc]
        gcongr
        · exact (kernelPlane_comp_proj_le h₁ (ContinuousLinearMap.fst ℝ ℝ ℝ)
            (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) j P).trans (hb₁ j (hj'.trans hi))
        · exact (kernelPlane_comp_proj_le h₂ (ContinuousLinearMap.snd ℝ ℝ ℝ)
            (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (i - j) P).trans (hb₂ (i - j) (by omega))
    _ = 2 ^ i * (B₁ * B₂) := by
        rw [← Finset.sum_mul]; norm_cast; rw [Nat.sum_range_choose]
    _ ≤ 256 * (B₁ * B₂) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ i ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hi
          _ = 256 := by norm_num

/-! ### The rescaled symbol and its level curvature -/

/-- On the unit square the rescaled cosine of a chart is at most `4`, for the chart at scale
`1/2` and for the charts centred at a zero of the cosine. -/
private theorem kernelPlane_amp_le (k : ℕ) (c : ℝ) (hc : k = 1 ∨ Real.cos c = 0) (X : ℝ)
    (hX : |X| ≤ 1) : |kernelPlane_amp k c X| ≤ 4 := by
  simp only [kernelPlane_amp]
  rcases hc with hk | hc
  · subst hk
    rw [abs_mul]
    have := Real.abs_cos_le_one (c + 4 / 2 ^ 1 * X)
    norm_num at this ⊢
    linarith
  · rw [Real.cos_add, hc, zero_mul, zero_sub, abs_mul, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    have h1 := Real.abs_sin_le_one c
    have h2 : |Real.sin (4 / 2 ^ k * X)| ≤ 4 / 2 ^ k * |X| := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / 2 ^ k)]
    calc 2 ^ k * (|Real.sin c| * |Real.sin (4 / 2 ^ k * X)|) ≤ 2 ^ k * (1 * (4 / 2 ^ k * |X|)) := by
          gcongr
      _ = 4 * |X| := by field_simp
      _ ≤ 4 := by linarith

/-- The derivatives of order `≤ 8` of `X ↦ a·kernelPlane_amp k c X` on the unit square are at most
`|a|·4^8`. -/
private theorem kernelPlane_amp_all_le (k : ℕ) (c : ℝ) (hc : k = 1 ∨ Real.cos c = 0) (a : ℝ)
    (X : ℝ) (hX : |X| ≤ 1) :
    ∀ i : ℕ, i ≤ 8 → ‖iteratedFDeriv ℝ i (fun X => a * kernelPlane_amp k c X) X‖ ≤ |a| * 4 ^ 8 := by
  intro i hi
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := i) (a := a) (x := X)
    (f := kernelPlane_amp k c) ((kernelPlane_amp_contDiff k c).of_le (mod_cast le_top)).contDiffAt
  simp only [smul_eq_mul] at h
  rw [h, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (kernelPlane_amp_le k c hc X hX).trans (by norm_num)
  · exact (kernelPlane_amp_deriv_le k c i hpos X).trans (pow_le_pow_right₀ (by norm_num) hi)

/-- The derivative of `(X, Z) ↦ g₁(X) g₂(Z)` in the direction `w`. -/
private theorem kernelPlane_fderiv_prod {g₁ g₂ : ℝ → ℝ} (h₁ : Differentiable ℝ g₁)
    (h₂ : Differentiable ℝ g₂) (Q w : ℝ × ℝ) :
    fderiv ℝ (fun Q : ℝ × ℝ => g₁ Q.1 * g₂ Q.2) Q w =
      deriv g₁ Q.1 * w.1 * g₂ Q.2 + g₁ Q.1 * (deriv g₂ Q.2 * w.2) := by
  have d₁ : HasFDerivAt (fun Q : ℝ × ℝ => g₁ Q.1)
      (deriv g₁ Q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) Q :=
    (h₁ Q.1).hasDerivAt.comp_hasFDerivAt Q (hasFDerivAt_fst)
  have d₂ : HasFDerivAt (fun Q : ℝ × ℝ => g₂ Q.2)
      (deriv g₂ Q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) Q :=
    (h₂ Q.2).hasDerivAt.comp_hasFDerivAt Q (hasFDerivAt_snd)
  have hm : HasFDerivAt (fun Q : ℝ × ℝ => g₁ Q.1 * g₂ Q.2)
      (g₁ Q.1 • (deriv g₂ Q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        g₂ Q.2 • (deriv g₁ Q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) Q := d₁.mul d₂
  rw [hm.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The level curvature of `(X, Z) ↦ g₁(X) g₂(Z)`:
`g₁''g₂(g₁g₂')² − 2g₁'g₂'(g₁'g₂)(g₁g₂') + g₁g₂''(g₁'g₂)²`. -/
private theorem kernelPlane_levelCurvature_prod {g₁ g₂ : ℝ → ℝ} (h₁ : Differentiable ℝ g₁)
    (h₂ : Differentiable ℝ g₂) (h₁' : Differentiable ℝ (deriv g₁))
    (h₂' : Differentiable ℝ (deriv g₂)) (P : ℝ × ℝ) :
    levelCurvature (fun Q : ℝ × ℝ => g₁ Q.1 * g₂ Q.2) P =
      deriv (deriv g₁) P.1 * g₂ P.2 * (g₁ P.1 * deriv g₂ P.2) ^ 2 -
      2 * (deriv g₁ P.1 * deriv g₂ P.2) * (deriv g₁ P.1 * g₂ P.2) * (g₁ P.1 * deriv g₂ P.2) +
      g₁ P.1 * deriv (deriv g₂) P.2 * (deriv g₁ P.1 * g₂ P.2) ^ 2 := by
  have e10 : (fun Q : ℝ × ℝ => fderiv ℝ (fun Q : ℝ × ℝ => g₁ Q.1 * g₂ Q.2) Q (1, 0)) =
      fun Q => deriv g₁ Q.1 * g₂ Q.2 := by
    funext Q; rw [kernelPlane_fderiv_prod h₁ h₂]; ring
  have e01 : (fun Q : ℝ × ℝ => fderiv ℝ (fun Q : ℝ × ℝ => g₁ Q.1 * g₂ Q.2) Q (0, 1)) =
      fun Q => g₁ Q.1 * deriv g₂ Q.2 := by
    funext Q; rw [kernelPlane_fderiv_prod h₁ h₂]; ring
  unfold levelCurvature
  simp only []
  rw [e10, e01]
  simp only [kernelPlane_fderiv_prod h₁ h₂, kernelPlane_fderiv_prod h₁' h₂,
    kernelPlane_fderiv_prod h₁ h₂']
  ring

/-- `d/dX [a cos(c + sX)] = −a s sin(c + sX)`. -/
private theorem kernelPlane_deriv_cos (a c s : ℝ) :
    deriv (fun X => a * Real.cos (c + s * X)) = fun X => -(a * s) * Real.sin (c + s * X) := by
  funext X
  have h : HasDerivAt (fun X => c + s * X) s X := by
    simpa using ((hasDerivAt_id X).const_mul s).const_add c
  rw [((h.cos).const_mul a).deriv]
  ring

/-- `d/dX [b sin(c + sX)] = b s cos(c + sX)`. -/
private theorem kernelPlane_deriv_sin (b c s : ℝ) :
    deriv (fun X => b * Real.sin (c + s * X)) = fun X => b * s * Real.cos (c + s * X) := by
  funext X
  have h : HasDerivAt (fun X => c + s * X) s X := by
    simpa using ((hasDerivAt_id X).const_mul s).const_add c
  rw [((h.sin).const_mul b).deriv]
  ring

/-- The level curvature of `f(X, Z) = a cos(c + sX) · a' cos(c' + s'Z)` is
`−(a s a' s')² f (sin²(c + sX) + sin²(c' + s'Z))`: the identity of the proof of
Lemma 4 [fr:kernel] after rescaling. -/
private theorem kernelPlane_levelCurvature_cos (a c s a' c' s' : ℝ) (P : ℝ × ℝ) :
    levelCurvature
        (fun Q : ℝ × ℝ => a * Real.cos (c + s * Q.1) * (a' * Real.cos (c' + s' * Q.2))) P =
      -(a * s * a' * s') ^ 2 * (a * Real.cos (c + s * P.1) * (a' * Real.cos (c' + s' * P.2))) *
        (Real.sin (c + s * P.1) ^ 2 + Real.sin (c' + s' * P.2) ^ 2) := by
  have hd : ∀ a c s : ℝ, Differentiable ℝ (fun X => a * Real.cos (c + s * X)) := fun a c s =>
    (Real.differentiable_cos.comp ((differentiable_const c).add
      ((differentiable_const s).mul differentiable_id))).const_mul a
  have hd' : ∀ b c s : ℝ, Differentiable ℝ (fun X => b * Real.sin (c + s * X)) := fun b c s =>
    (Real.differentiable_sin.comp ((differentiable_const c).add
      ((differentiable_const s).mul differentiable_id))).const_mul b
  have h1 := kernelPlane_levelCurvature_prod (hd a c s) (hd a' c' s')
    (by rw [kernelPlane_deriv_cos]; exact hd' _ c s)
    (by rw [kernelPlane_deriv_cos]; exact hd' _ c' s') P
  simp only [kernelPlane_deriv_cos, kernelPlane_deriv_sin] at h1
  rw [h1]
  have e1 := Real.sin_sq_add_cos_sq (c + s * P.1)
  have e2 := Real.sin_sq_add_cos_sq (c' + s' * P.2)
  linear_combination (-(a ^ 3 * a' ^ 3 * s ^ 2 * s' ^ 2) * Real.cos (c + s * P.1) *
    Real.cos (c' + s' * P.2)) * (Real.sin (c' + s' * P.2) ^ 2 * e1 +
      Real.sin (c + s * P.1) ^ 2 * e2)

/-! ### The resolvent factor on a chart -/

/-- `x ↦ (x − w)⁻¹` on the line, `Im w > 0`, is smooth with derivatives of order `i ≤ 2` at most
`2‖x − w‖^{−(i+1)}`. -/
private theorem kernelPlane_inv_bound (w : ℂ) (hw : 0 < w.im) :
    ContDiff ℝ ∞ (fun x : ℝ => ((x : ℂ) - w)⁻¹) ∧ ∀ x : ℝ, ∀ i : ℕ, i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun x : ℝ => ((x : ℂ) - w)⁻¹) x‖ ≤ 2 * ‖(x : ℂ) - w‖⁻¹ ^ (i + 1) := by
  have hne : ∀ x : ℝ, (x : ℂ) - w ≠ 0 := fun x h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ) - w) :=
    Complex.ofRealCLM.contDiff.sub contDiff_const
  refine ⟨hc.inv hne, fun x i hi => ?_⟩
  have hd1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ) - w) 1 x := fun x => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const w
  have hD : deriv (fun x : ℝ => ((x : ℂ) - w)⁻¹) =
      fun x : ℝ => -1 / (((x : ℂ) - w) * ((x : ℂ) - w)) := by
    funext x
    have h : HasDerivAt (fun x : ℝ => ((x : ℂ) - w)⁻¹) (-1 / ((x : ℂ) - w) ^ 2) x :=
      (hd1 x).inv (hne x)
    rw [h.deriv, sq]
  have hD2 : deriv (fun x : ℝ => -1 / (((x : ℂ) - w) * ((x : ℂ) - w))) =
      fun x : ℝ => 2 * ((x : ℂ) - w) / ((((x : ℂ) - w) * ((x : ℂ) - w)) ^ 2) := by
    funext x
    have h2 : HasDerivAt (fun y : ℝ => ((y : ℂ) - w) * ((y : ℂ) - w))
        (1 * ((x : ℂ) - w) + ((x : ℂ) - w) * 1) x := (hd1 x).mul (hd1 x)
    have h3 : HasDerivAt (fun y : ℝ => -1 * (((y : ℂ) - w) * ((y : ℂ) - w))⁻¹)
        (-1 * (-(1 * ((x : ℂ) - w) + ((x : ℂ) - w) * 1) / (((x : ℂ) - w) * ((x : ℂ) - w)) ^ 2))
        x := (h2.inv (mul_ne_zero (hne x) (hne x))).const_mul (-1 : ℂ)
    have e : (fun x : ℝ => -1 / (((x : ℂ) - w) * ((x : ℂ) - w))) =
        fun y : ℝ => -1 * (((y : ℂ) - w) * ((y : ℂ) - w))⁻¹ := by
      funext y; ring
    rw [e, h3.deriv]
    ring
  have hn : 0 < ‖(x : ℂ) - w‖ := norm_pos_iff.mpr (hne x)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases i
  · rw [iteratedDeriv_zero, norm_inv, pow_one]
    linarith [inv_pos.mpr hn]
  · rw [iteratedDeriv_one, hD]
    simp only [norm_div, norm_neg, norm_one, norm_mul]
    rw [inv_pow, one_div, ← sq]
    linarith [inv_pos.mpr (pow_pos hn 2)]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hD, hD2]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    rw [inv_pow]
    field_simp
    ring_nf
    exact le_refl _

/-- The bound `C(1 + D)^{−2}` of the Fourier transform of `χ/(f − w)` on the square when `χ`
vanishes off `(−9/10, 9/10)²`, `χ` and `f` have derivatives of order `≤ 2` at most `B` on the
square, and `|f − w| ≥ c₀` on the support of `χ`: the integration by parts for the outer annuli
and for `𝓡 < 8` in the proof of Lemma 4 [fr:kernel]. -/
private theorem kernelPlane_smooth_chart (B c₀ : ℝ) (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (χ f : ℝ × ℝ → ℝ) (w : ℂ), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ f → 0 < w.im →
    (∀ P : ℝ × ℝ, (9 / 10 ≤ |P.1| ∨ 9 / 10 ≤ |P.2|) → χ P = 0) →
    (∀ i : ℕ, i ≤ 2 → ∀ P : ℝ × ℝ, |P.1| ≤ 1 → |P.2| ≤ 1 →
      ‖iteratedFDeriv ℝ i χ P‖ ≤ B ∧ ‖iteratedFDeriv ℝ i f P‖ ≤ B) →
    (∀ P, χ P ≠ 0 → c₀ ≤ ‖(f P : ℂ) - w‖) →
    ∀ ξ ζ : ℝ, ‖∫ P : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * P.1 + ζ * P.2 : ℝ) : ℂ)) *
        (χ P : ℂ) / ((f P : ℂ) - w)‖ ≤ C * (1 + max |ξ| |ζ|) ^ (-(2 : ℝ)) := by
  set D : ℝ := max 1 B with hD
  set CH : ℝ := 2 * (c₀⁻¹ + c₀⁻¹ ^ 2 + c₀⁻¹ ^ 3) with hCH
  set B' : ℝ := 4 * max B 0 * (2 * CH * D ^ 2) + 1 with hB'
  obtain ⟨C, hC, hCb⟩ := chart_fourier_smooth_le 2 B'
  refine ⟨C, hC, fun χ f w hχ hf hw h0 hb hsep ξ ζ => ?_⟩
  obtain ⟨hHc, hHb⟩ := kernelPlane_inv_bound w hw
  set H : ℝ → ℂ := fun x : ℝ => ((x : ℂ) - w)⁻¹ with hH
  set g : ℝ × ℝ → ℂ := fun P => (χ P : ℂ) * H (f P) with hg
  have hχc : ContDiff ℝ ∞ (fun P => (χ P : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hHf : ContDiff ℝ ∞ (fun P => H (f P)) := hHc.comp hf
  have hgc : ContDiff ℝ ∞ g := hχc.mul hHf
  have hD1 : 1 ≤ D := le_max_left _ _
  have hBD : B ≤ D := le_max_right _ _
  have hCH0 : 0 ≤ CH := by positivity
  -- the closed square of the support of `χ`
  have hsupp : tsupport χ ⊆ {P : ℝ × ℝ | |P.1| ≤ 9 / 10 ∧ |P.2| ≤ 9 / 10} := by
    refine closure_minimal (fun P hP => ?_) ?_
    · by_contra h
      simp only [Set.mem_ofPred_eq, not_and_or, not_le] at h
      exact hP (h0 P (h.imp le_of_lt le_of_lt))
    · exact (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  have hsep' : tsupport χ ⊆ {P : ℝ × ℝ | c₀ ≤ ‖(f P : ℂ) - w‖} := by
    refine closure_minimal (fun P hP => hsep P hP) ?_
    exact isClosed_le continuous_const
      ((Complex.continuous_ofReal.comp hf.continuous).sub continuous_const).norm
  have hbound : ∀ k : ℕ, k ≤ 2 → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ k g P‖ ≤ B' := by
    intro k hk P
    by_cases hP : P ∈ tsupport χ
    · obtain ⟨hP1, hP2⟩ := hsupp hP
      have hPw : c₀ ≤ ‖(f P : ℂ) - w‖ := hsep' hP
      have hPn : 0 < ‖(f P : ℂ) - w‖ := hc₀.trans_le hPw
      have hHP : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i H (f P)‖ ≤ CH := by
        intro i hi
        refine (hHb (f P) i hi).trans ?_
        have hinv : ‖(f P : ℂ) - w‖⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hPw
        have h0' : 0 ≤ ‖(f P : ℂ) - w‖⁻¹ := inv_nonneg.mpr hPn.le
        have hc0' : 0 ≤ c₀⁻¹ := inv_nonneg.mpr hc₀.le
        interval_cases i
        · simp only [zero_add, pow_one, hCH]; nlinarith [pow_nonneg hc0' 2, pow_nonneg hc0' 3]
        · simp only [hCH]
          nlinarith [pow_le_pow_left₀ h0' hinv 2, pow_nonneg hc0' 3]
        · simp only [hCH]
          nlinarith [pow_le_pow_left₀ h0' hinv 3, pow_nonneg hc0' 2]
      have hcomp : ∀ m : ℕ, m ≤ 2 → ‖iteratedFDeriv ℝ m (fun P => H (f P)) P‖ ≤ 2 * CH * D ^ 2 := by
        intro m hm
        have := norm_iteratedFDeriv_comp_le hHc hf (n := m) (mod_cast le_top) P (C := CH) (D := D)
          (fun i hi => hHP i (hi.trans hm)) (fun i hi1 hi2 => ((hb i (hi2.trans hm) P
            (by linarith) (by linarith)).2.trans hBD).trans (le_self_pow₀ hD1 (by omega)))
        refine this.trans ?_
        have hf' : (m.factorial : ℝ) ≤ 2 := by
          have : m.factorial ≤ (2 : ℕ).factorial := Nat.factorial_le hm
          exact_mod_cast this
        have hDm : D ^ m ≤ D ^ 2 := pow_le_pow_right₀ hD1 hm
        gcongr
      refine (norm_iteratedFDeriv_mul_le hχc hHf P (n := k) (mod_cast le_top)).trans ?_
      calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun P => (χ P : ℂ)) P‖ *
            ‖iteratedFDeriv ℝ (k - i) (fun P => H (f P)) P‖
          ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (max B 0 * (2 * CH * D ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [mul_assoc]
            gcongr
            · have e := LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
                (hχ.contDiffAt (x := P)) (i := i) (mod_cast le_top)
              rw [show (fun P => (χ P : ℂ)) = Complex.ofRealLI ∘ χ from rfl, e]
              exact ((hb i (hi'.trans hk) P (by linarith) (by linarith)).1).trans
                (le_max_left _ _)
            · exact hcomp (k - i) (by omega)
        _ = 2 ^ k * (max B 0 * (2 * CH * D ^ 2)) := by
            rw [← Finset.sum_mul]; norm_cast; rw [Nat.sum_range_choose]
        _ ≤ B' := by
            have h2k : (2 : ℝ) ^ k ≤ 4 := by
              calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
                _ = 4 := by norm_num
            have : 0 ≤ max B 0 * (2 * CH * D ^ 2) := by positivity
            rw [hB']
            nlinarith
    · have hgs : P ∉ tsupport g := fun h => hP (closure_mono (fun Q hQ => by
        simp only [Function.mem_support, hg] at hQ ⊢
        intro hχQ; exact hQ (by simp [hχQ])) h)
      have : iteratedFDeriv ℝ k g P = 0 := by
        by_contra hne
        exact hgs (support_iteratedFDeriv_subset k hne)
      rw [this, norm_zero, hB']
      positivity
  have hsq : ∀ P : ℝ × ℝ, P ∉ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) → g P = 0 := by
    intro P hP
    have : 9 / 10 ≤ |P.1| ∨ 9 / 10 ≤ |P.2| := by
      by_contra h
      simp only [not_or, not_le] at h
      exact hP ⟨⟨by linarith [(abs_lt.mp h.1).1], by linarith [(abs_lt.mp h.2).1]⟩,
        ⟨by linarith [(abs_lt.mp h.1).2], by linarith [(abs_lt.mp h.2).2]⟩⟩
    simp [hg, h0 P this]
  have key := hCb g (hgc.of_le (by simp)) hsq hbound ξ ζ
  convert key using 3
  funext P
  simp only [hg, hH, div_eq_mul_inv, mul_assoc]

/-! ### Dyadic sums -/

/-- A sum over the even indices of a nonnegative sequence is at most the full sum. -/
private theorem kernelPlane_sum_even_le (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) (W : ℕ) :
    ∑ w ∈ Finset.range W, g (2 * w) ≤ ∑ u ∈ Finset.range (2 * W), g u := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, show 2 * (W + 1) = 2 * W + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    linarith [hg (2 * W + 1)]

/-- Geometric sums with a linear weight: for `0 ≤ κ < 1`,
`Σ_{w < W} κ^{2w}(L + 2w + 1) ≤ T(L + 1)` and `Σ_{w < W} κ^{2w}(2w + 1 − m)₊ ≤ T κ^m`. -/
private theorem kernelPlane_geom (κ : ℝ) (h0 : 0 ≤ κ) (h1 : κ < 1) : ∃ T : ℝ, 0 ≤ T ∧
    (∀ L W : ℕ, ∑ w ∈ Finset.range W, (κ ^ 2) ^ w * ((L + 2 * w + 1 : ℕ) : ℝ) ≤
      T * ((L : ℝ) + 1)) ∧
    (∀ m W : ℕ, ∑ w ∈ Finset.range W, (κ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ) ≤ T * κ ^ m) := by
  have hρ : ‖κ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; nlinarith
  have hκ : ‖κ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hs1 : Summable (fun w : ℕ => (2 * (w : ℝ) + 1) * (κ ^ 2) ^ w) := by
    have a := (summable_pow_mul_geometric_of_norm_lt_one 1 hρ).mul_left 2
    have b := summable_geometric_of_norm_lt_one hρ
    convert a.add b using 1
    funext w; simp only [pow_one]; ring
  have hs2 : Summable (fun v : ℕ => ((v : ℝ) + 1) * κ ^ v) := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1 hκ
    have b := summable_geometric_of_norm_lt_one hκ
    convert a.add b using 1
    funext w; simp only [pow_one]; ring
  set T₁ := ∑' w : ℕ, (2 * (w : ℝ) + 1) * (κ ^ 2) ^ w
  set T₂ := ∑' v : ℕ, ((v : ℝ) + 1) * κ ^ v
  have hT₁ : 0 ≤ T₁ := tsum_nonneg fun w => by positivity
  have hT₂ : 0 ≤ T₂ := tsum_nonneg fun v => by positivity
  refine ⟨T₁ + T₂, by positivity, fun L W => ?_, fun m W => ?_⟩
  · calc ∑ w ∈ Finset.range W, (κ ^ 2) ^ w * ((L + 2 * w + 1 : ℕ) : ℝ)
        ≤ ∑ w ∈ Finset.range W, ((L : ℝ) + 1) * ((2 * (w : ℝ) + 1) * (κ ^ 2) ^ w) := by
          refine Finset.sum_le_sum fun w _ => ?_
          push_cast
          have : (0 : ℝ) ≤ (κ ^ 2) ^ w := by positivity
          have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
          nlinarith [mul_nonneg hL hw, mul_nonneg (mul_nonneg hL hw) this]
      _ = ((L : ℝ) + 1) * ∑ w ∈ Finset.range W, (2 * (w : ℝ) + 1) * (κ ^ 2) ^ w := by
          rw [Finset.mul_sum]
      _ ≤ ((L : ℝ) + 1) * T₁ := by
          gcongr
          exact hs1.sum_le_tsum _ (fun w _ => by positivity)
      _ ≤ (T₁ + T₂) * ((L : ℝ) + 1) := by nlinarith
  · set g : ℕ → ℝ := fun u => κ ^ u * ((u + 1 - m : ℕ) : ℝ) with hg
    have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
    calc ∑ w ∈ Finset.range W, (κ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ)
        = ∑ w ∈ Finset.range W, g (2 * w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [hg, ← pow_mul, mul_comm 2 w]
      _ ≤ ∑ u ∈ Finset.range (2 * W), g u := kernelPlane_sum_even_le g hg0 W
      _ ≤ ∑ u ∈ Finset.range (m + 2 * W), g u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun u _ _ => hg0 u)
      _ = (∑ u ∈ Finset.range m, g u) + ∑ v ∈ Finset.range (2 * W), g (m + v) :=
          Finset.sum_range_add g m (2 * W)
      _ = κ ^ m * ∑ v ∈ Finset.range (2 * W), ((v : ℝ) + 1) * κ ^ v := by
          rw [Finset.sum_eq_zero (fun u hu => by
            simp only [hg, Finset.mem_range] at hu ⊢
            rw [show u + 1 - m = 0 by omega]; simp), zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [hg, show m + v + 1 - m = v + 1 by omega, pow_add]
          push_cast; ring
      _ ≤ κ ^ m * T₂ := by
          gcongr
          exact hs2.sum_le_tsum _ (fun v _ => by positivity)
      _ ≤ (T₁ + T₂) * κ ^ m := by nlinarith [pow_nonneg h0 m]

/-- The number of points `(k, l)` of the triangle `k + l ≤ K` at which
`max(a − k, b − l) = w ≥ 1` is at most `2(K + 2w + 1 − a − b)₊`. -/
private theorem kernelPlane_fiber_card (K a b w : ℕ) (hw : 1 ≤ w) :
    (((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => p.1 + p.2 ≤ K)).filter
      (fun p => max (a - p.1) (b - p.2) = w)).card ≤ 2 * (K + 2 * w + 1 - (a + b)) := by
  set T := (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => p.1 + p.2 ≤ K)
  have hside : ∀ (f : ℕ × ℕ → ℕ) (g : ℕ × ℕ → ℕ) (a b : ℕ),
      (∀ p q : ℕ × ℕ, f p = f q → g p = g q → p = q) → (∀ p, f p + g p = p.1 + p.2) →
      (T.filter (fun p => a - f p = w ∧ b - g p ≤ w)).card ≤ K + 2 * w + 1 - (a + b) := by
    intro f g a b hinj hsum
    rcases (T.filter (fun p => a - f p = w ∧ b - g p ≤ w)).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
    · rw [h]; simp
    · simp only [Finset.mem_filter, T, Finset.mem_product, Finset.mem_range] at hp₀
      have e₀ := hsum p₀
      calc _ ≤ (Finset.Icc (b - w) (K + w - a)).card := by
            refine Finset.card_le_card_of_injOn g (fun p hp => ?_) (fun p hp q hq hpq => ?_)
            · rw [Finset.mem_coe, Finset.mem_filter] at hp
              simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
              have e := hsum p
              refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩) <;> omega
            · rw [Finset.mem_coe, Finset.mem_filter] at hp hq
              exact hinj p q (by omega) hpq
        _ ≤ K + 2 * w + 1 - (a + b) := by rw [Nat.card_Icc]; omega
  calc _ ≤ (T.filter (fun p => a - p.1 = w ∧ b - p.2 ≤ w) ∪
        T.filter (fun p => b - p.2 = w ∧ a - p.1 ≤ w)).card := by
        refine Finset.card_le_card fun p hp => ?_
        rw [Finset.mem_filter] at hp
        rcases le_total (a - p.1) (b - p.2) with h | h
        · rw [max_eq_right h] at hp
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp.1, hp.2, by omega⟩))
        · rw [max_eq_left h] at hp
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp.1, hp.2, by omega⟩))
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (K + 2 * w + 1 - (a + b)) + (K + 2 * w + 1 - (b + a)) := by
        gcongr
        · exact hside Prod.fst Prod.snd a b (fun p q h1 h2 => Prod.ext h1 h2) (fun p => rfl)
        · exact hside Prod.snd Prod.fst b a (fun p q h1 h2 => Prod.ext h2 h1)
            (fun p => Nat.add_comm _ _)
    _ = 2 * (K + 2 * w + 1 - (a + b)) := by rw [Nat.add_comm b a]; ring

/-- The number of points `(k, l)` of the triangle `k + l ≤ K` with `k ≥ a`, `l ≥ b` is at most
`(K + 1 − a − b)₊²`. -/
private theorem kernelPlane_fiber_card_zero (K a b : ℕ) :
    (((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => p.1 + p.2 ≤ K)).filter
      (fun p => max (a - p.1) (b - p.2) = 0)).card ≤ (K + 1 - (a + b)) ^ 2 := by
  by_cases hK : a + b ≤ K
  swap
  · rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    omega
  calc _ ≤ (Finset.Icc a (K - b) ×ˢ Finset.Icc b (K - a)).card := by
        refine Finset.card_le_card fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
    _ ≤ (K + 1 - (a + b)) ^ 2 := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, sq,
          show K - b + 1 - a = K + 1 - (a + b) by omega,
          show K - a + 1 - b = K + 1 - (a + b) by omega]

/-- A sum over the triangle `k + l ≤ K` of a weight of `max(a − k, b − l)`, sorted by the value
`w` of the maximum. -/
private theorem kernelPlane_tri_sum (G : ℕ → ℝ) (hG : ∀ w, 0 ≤ G w) (K a b : ℕ) :
    ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => p.1 + p.2 ≤ K),
        G (max (a - p.1) (b - p.2)) ≤
      G 0 * ((K + 1 - (a + b) : ℕ) : ℝ) ^ 2 +
        2 * ∑ w ∈ Finset.range (a + b + 1), G w * ((K + 2 * w + 1 - (a + b) : ℕ) : ℝ) := by
  set T := (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => p.1 + p.2 ≤ K)
  have hmaps : ∀ p ∈ T, max (a - p.1) (b - p.2) ∈ Finset.range (a + b + 1) := fun p _ => by
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps G]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun w => G w * _)]
  have h0 := kernelPlane_fiber_card_zero K a b
  have hw : ∀ w ∈ Finset.range (a + b),
      ((T.filter (fun p => max (a - p.1) (b - p.2) = w + 1)).card : ℝ) * G (w + 1) ≤
        2 * (G (w + 1) * ((K + 2 * (w + 1) + 1 - (a + b) : ℕ) : ℝ)) := by
    intro w _
    have := kernelPlane_fiber_card K a b (w + 1) (by omega)
    have h' : ((T.filter (fun p => max (a - p.1) (b - p.2) = w + 1)).card : ℝ) ≤
        2 * ((K + 2 * (w + 1) + 1 - (a + b) : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith [hG (w + 1)]
  have h0' : ((T.filter (fun p => max (a - p.1) (b - p.2) = 0)).card : ℝ) ≤
      ((K + 1 - (a + b) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h0
  have hsum := Finset.sum_le_sum hw
  rw [← Finset.mul_sum] at hsum
  have hlast : 0 ≤ G 0 * ((K + 2 * 0 + 1 - (a + b) : ℕ) : ℝ) :=
    mul_nonneg (hG 0) (Nat.cast_nonneg _)
  nlinarith [hG 0]

/-- The weight `2^{−2w} + 4·2^{−w/2}(1 + 2^w/(64𝓡))^{−2}` of a dyadic piece of the partition in the
proof of Lemma 4 [fr:kernel] at dyadic distance `w` from the frequency `(j, n)`: the bound (12.5)
[fr:chart] and the smooth bound of the outer pieces after rescaling. -/
def kernelPlane_weight (R : ℝ) (w : ℕ) : ℝ :=
  ((2 : ℝ) ^ w) ^ (-(2 : ℝ)) +
    4 * ((2 : ℝ) ^ w) ^ (-(1 / 2 : ℝ)) * (1 + (2 : ℝ) ^ w / (64 * R)) ^ (-(2 : ℝ))

private theorem kernelPlane_pow_kappa (β : ℝ) (w : ℕ) :
    (((2 : ℝ) ^ (-β)) ^ 2) ^ w = ((2 : ℝ) ^ w) ^ (-(2 * β)) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-β)) 2, ← Real.rpow_mul (by norm_num),
    Real.rpow_pow_comm (by norm_num)]
  congr 1
  push_cast; ring

private theorem kernelPlane_weight_nonneg (R : ℝ) (hR : 1 ≤ R) (w : ℕ) :
    0 ≤ kernelPlane_weight R w := by
  unfold kernelPlane_weight
  have : 0 < R := by linarith
  positivity

/-- `kernelPlane_weight R w ≤ 5·2^{−w/2}`. -/
private theorem kernelPlane_weight_le_one (R : ℝ) (hR : 1 ≤ R) (w : ℕ) :
    kernelPlane_weight R w ≤ 5 * ((((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) ^ w) := by
  rw [kernelPlane_pow_kappa, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num]
  unfold kernelPlane_weight
  have hx : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := by linarith
  have h1 : ((2 : ℝ) ^ w) ^ (-(2 : ℝ)) ≤ ((2 : ℝ) ^ w) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 : (1 + (2 : ℝ) ^ w / (64 * R)) ^ (-(2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by
      have : 0 ≤ (2 : ℝ) ^ w / (64 * R) := by positivity
      linarith) (by norm_num)
  have h3 : 0 ≤ ((2 : ℝ) ^ w) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- `kernelPlane_weight R w ≤ 2^{−2w} + 16384 R² 2^{−5w/2}`. -/
private theorem kernelPlane_weight_le_two (R : ℝ) (hR : 1 ≤ R) (w : ℕ) :
    kernelPlane_weight R w ≤ (((2 : ℝ) ^ (-(1 : ℝ))) ^ 2) ^ w +
      16384 * R ^ 2 * (((2 : ℝ) ^ (-(5 / 4 : ℝ))) ^ 2) ^ w := by
  rw [kernelPlane_pow_kappa, kernelPlane_pow_kappa, show 2 * (1 : ℝ) = 2 by norm_num,
    show 2 * (5 / 4 : ℝ) = 5 / 2 by norm_num]
  unfold kernelPlane_weight
  set x : ℝ := 2 ^ w with hxdef
  have hx : (1 : ℝ) ≤ x := one_le_pow₀ (by norm_num)
  have hx0 : 0 < x := by linarith
  have hR0 : 0 < R := by linarith
  have h64 : 0 < 64 * R := by positivity
  have h1 : (1 + x / (64 * R)) ^ (-(2 : ℝ)) ≤ (x / (64 * R)) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (x / (64 * R)) ^ (-(2 : ℝ)) = 4096 * R ^ 2 * x ^ (-(2 : ℝ)) := by
    rw [Real.div_rpow hx0.le h64.le, Real.rpow_neg h64.le, Real.rpow_two]
    field_simp
    ring
  have h3 : x ^ (-(1 / 2 : ℝ)) * x ^ (-(2 : ℝ)) = x ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h4 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
  calc x ^ (-(2 : ℝ)) + 4 * x ^ (-(1 / 2 : ℝ)) * (1 + x / (64 * R)) ^ (-(2 : ℝ))
      ≤ x ^ (-(2 : ℝ)) + 4 * x ^ (-(1 / 2 : ℝ)) * (4096 * R ^ 2 * x ^ (-(2 : ℝ))) := by
        rw [← h2]; gcongr
    _ = x ^ (-(2 : ℝ)) + 16384 * R ^ 2 * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(2 : ℝ))) := by ring
    _ = x ^ (-(2 : ℝ)) + 16384 * R ^ 2 * x ^ (-(5 / 2 : ℝ)) := by rw [h3]

/-- `X^{−β} ≤ 16^β q^{−β}` when `q < 16 X`. -/
private theorem kernelPlane_rpow_div (q X β : ℝ) (hq : 0 < q) (hX : q < 16 * X) (hβ : 0 ≤ β) :
    X ^ (-β) ≤ 16 ^ β * q ^ (-β) := by
  have h16 : 0 < q / 16 := by positivity
  calc X ^ (-β) ≤ (q / 16) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos h16 (by linarith) (by linarith)
    _ = 16 ^ β * q ^ (-β) := by
        rw [Real.div_rpow hq.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
        field_simp

private theorem kernelPlane_profile_nonneg (R t : ℝ) (hR : 1 ≤ R) (ht : 0 < t) :
    0 ≤ kernelProfile R t := by
  unfold kernelProfile
  split_ifs
  · positivity
  · have : 0 < R * t := mul_pos (by linarith) ht
    positivity
  · positivity

/-- The sorted dyadic sum is bounded by the profile `Π(𝓡, t)` of (12.3) [fr:point], when
`q = 𝓡 t` satisfies `2·2^{a+b} < q 2^K < 16·2^{a+b}`. -/
private theorem kernelPlane_sum_profile : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (R t : ℝ) (K a b : ℕ),
    1 ≤ R → 0 < t → 2 * (2 : ℝ) ^ (a + b) < R * t * 2 ^ K → R * t * 2 ^ K < 16 * 2 ^ (a + b) →
    kernelPlane_weight R 0 * ((K + 1 - (a + b) : ℕ) : ℝ) ^ 2 +
      2 * ∑ w ∈ Finset.range (a + b + 1),
        kernelPlane_weight R w * ((K + 2 * w + 1 - (a + b) : ℕ) : ℝ) ≤
      Cs * kernelProfile R t := by
  set κ₁ : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  set κ₂ : ℝ := (2 : ℝ) ^ (-(1 : ℝ))
  set κ₃ : ℝ := (2 : ℝ) ^ (-(5 / 4 : ℝ))
  have hκ : ∀ β : ℝ, 0 < β → 0 ≤ (2 : ℝ) ^ (-β) ∧ (2 : ℝ) ^ (-β) < 1 := fun β hβ =>
    ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩
  obtain ⟨T₁, hT₁, hA₁, hB₁⟩ := kernelPlane_geom κ₁ (hκ _ (by norm_num)).1 (hκ _ (by norm_num)).2
  obtain ⟨T₂, hT₂, -, hB₂⟩ := kernelPlane_geom κ₂ (hκ _ (by norm_num)).1 (hκ _ (by norm_num)).2
  obtain ⟨T₃, hT₃, -, hB₃⟩ := kernelPlane_geom κ₃ (hκ _ (by norm_num)).1 (hκ _ (by norm_num)).2
  refine ⟨256 * (5 + 10 * T₁) + 160 * T₁ + 32 * T₂ + 8388608 * T₃ + 1, by positivity,
    fun R t K a b hR ht hlo hhi => ?_⟩
  set q := R * t with hq
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := mul_pos hR0 ht
  have hP0 := kernelPlane_profile_nonneg R t hR ht
  set G := kernelPlane_weight R
  have hG0 : ∀ w, 0 ≤ G w := kernelPlane_weight_nonneg R hR
  have hG1 := kernelPlane_weight_le_one R hR
  have hGz : G 0 ≤ 5 := by simpa using hG1 0
  have h2ab : (0 : ℝ) < 2 ^ (a + b) := by positivity
  by_cases hK : a + b ≤ K
  · -- the frequency lies inside the dyadic range
    set L := K - (a + b) with hL
    have e1 : K + 1 - (a + b) = L + 1 := by omega
    have e2 : ∀ w, K + 2 * w + 1 - (a + b) = L + 2 * w + 1 := fun w => by omega
    have hsum : ∑ w ∈ Finset.range (a + b + 1), G w * ((K + 2 * w + 1 - (a + b) : ℕ) : ℝ) ≤
        5 * (T₁ * ((L : ℝ) + 1)) := by
      calc _ ≤ ∑ w ∈ Finset.range (a + b + 1), 5 * ((κ₁ ^ 2) ^ w * ((L + 2 * w + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [e2, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hG1 w) (Nat.cast_nonneg _)
        _ = 5 * ∑ w ∈ Finset.range (a + b + 1), (κ₁ ^ 2) ^ w * ((L + 2 * w + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 5 * (T₁ * ((L : ℝ) + 1)) := by gcongr; exact hA₁ L _
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have htot : G 0 * ((K + 1 - (a + b) : ℕ) : ℝ) ^ 2 +
        2 * ∑ w ∈ Finset.range (a + b + 1), G w * ((K + 2 * w + 1 - (a + b) : ℕ) : ℝ) ≤
        (5 + 10 * T₁) * ((L : ℝ) + 1) ^ 2 := by
      rw [e1]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right hGz (sq_nonneg ((L : ℝ) + 1)), mul_nonneg hT₁ hL0]
    have h2K : (2 : ℝ) ^ K = 2 ^ L * 2 ^ (a + b) := by rw [← pow_add]; congr 1; omega
    have hqL : q * 2 ^ L < 16 := by
      rw [h2K] at hhi
      nlinarith
    refine htot.trans ?_
    by_cases hq1 : q ≤ 1
    · -- logarithmic range
      have hPe : kernelProfile R t = (1 + Real.log (1 / q)) ^ 2 := by
        unfold kernelProfile; rw [ite_eq_left hq1]
      have hℓ : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
      have hlog : (L : ℝ) * Real.log 2 < 4 * Real.log 2 + Real.log (1 / q) := by
        have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ L < 16 / q by
          rw [lt_div_iff₀ hq0]; linarith)
        rw [Real.log_pow, Real.log_div (by norm_num) hq0.ne',
          show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
        rw [one_div, Real.log_inv]
        push_cast at h
        linarith
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hLb : (L : ℝ) + 1 ≤ 5 * (1 + Real.log (1 / q)) := by
        by_contra h
        push Not at h
        nlinarith
      rw [hPe]
      have : ((L : ℝ) + 1) ^ 2 ≤ 25 * (1 + Real.log (1 / q)) ^ 2 := by nlinarith
      nlinarith
    · -- the frequency at the dyadic range boundary: a bounded number of pieces
      push Not at hq1
      have hL3 : L ≤ 3 := by
        by_contra h
        push Not at h
        have : (16 : ℝ) ≤ 2 ^ L := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) h
        nlinarith
      have hq16 : q < 16 := by
        have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
        nlinarith
      have hP16 : 1 / 16 ≤ kernelProfile R t := by
        unfold kernelProfile
        rw [ite_eq_right (by rw [← hq]; linarith)]
        split_ifs with htR
        · rw [Real.rpow_neg hq0.le, one_div]
          have : q ^ (1 / 4 : ℝ) ≤ 16 := by
            calc q ^ (1 / 4 : ℝ) ≤ q ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hq1.le (by norm_num)
              _ ≤ 16 := by rw [Real.rpow_one]; linarith
          exact inv_anti₀ (by positivity) this
        · have hsq : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
          have htq : t ≤ q := by rw [hq]; nlinarith
          rw [le_div_iff₀ ht]
          nlinarith
      have hL' : ((L : ℝ) + 1) ^ 2 ≤ 16 := by
        have : (L : ℝ) ≤ 3 := by exact_mod_cast hL3
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hL' (by positivity : (0 : ℝ) ≤ 5 + 10 * T₁)]
  · -- the frequency lies beyond the dyadic range
    push Not at hK
    set m := a + b - K with hm
    have e1 : K + 1 - (a + b) = 0 := by omega
    have e2 : ∀ w, K + 2 * w + 1 - (a + b) = 2 * w + 1 - m := fun w => by omega
    have h2K : (2 : ℝ) ^ (a + b) = 2 ^ m * 2 ^ K := by rw [← pow_add]; congr 1; omega
    have h2K0 : (0 : ℝ) < 2 ^ K := by positivity
    have hqm : q < 16 * (2 : ℝ) ^ m := by
      rw [h2K] at hhi
      nlinarith
    have hqm' : 2 * (2 : ℝ) ^ m < q := by
      rw [h2K] at hlo
      nlinarith
    have hm1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hq1 : ¬ q ≤ 1 := by intro h; linarith
    rw [e1]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    simp only [e2]
    have hpow : ∀ β : ℝ, ((2 : ℝ) ^ (-β)) ^ m = ((2 : ℝ) ^ m) ^ (-β) := fun β =>
      Real.rpow_pow_comm (by norm_num) _ _
    by_cases htR : t ≤ R
    · have hPe : kernelProfile R t = q ^ (-(1 / 4 : ℝ)) := by
        unfold kernelProfile; rw [ite_eq_right hq1, ite_eq_left htR]
      have hsum : ∑ w ∈ Finset.range (a + b + 1), G w * ((2 * w + 1 - m : ℕ) : ℝ) ≤
          5 * (T₁ * κ₁ ^ m) := by
        calc _ ≤ ∑ w ∈ Finset.range (a + b + 1),
              5 * ((κ₁ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hG1 w) (Nat.cast_nonneg _)
          _ = 5 * ∑ w ∈ Finset.range (a + b + 1), (κ₁ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ 5 * (T₁ * κ₁ ^ m) := by gcongr; exact hB₁ m _
      have hk1 : κ₁ ^ m ≤ 16 * q ^ (-(1 / 4 : ℝ)) := by
        rw [hpow]
        refine (kernelPlane_rpow_div q _ _ hq0 hqm (by norm_num)).trans ?_
        gcongr
        calc (16 : ℝ) ^ (1 / 4 : ℝ) ≤ 16 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 16 := Real.rpow_one 16
      rw [hPe] at hP0 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hk1 hT₁]
    · push Not at htR
      have hPe : kernelProfile R t = Real.sqrt R / t := by
        unfold kernelProfile; rw [ite_eq_right hq1, ite_eq_right (not_le.mpr htR)]
      have hG2 : ∀ w, G w ≤ (κ₂ ^ 2) ^ w + 16384 * R ^ 2 * (κ₃ ^ 2) ^ w :=
        kernelPlane_weight_le_two R hR
      have hsum : ∑ w ∈ Finset.range (a + b + 1), G w * ((2 * w + 1 - m : ℕ) : ℝ) ≤
          T₂ * κ₂ ^ m + 16384 * R ^ 2 * (T₃ * κ₃ ^ m) := by
        calc _ ≤ ∑ w ∈ Finset.range (a + b + 1), ((κ₂ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ) +
              16384 * R ^ 2 * ((κ₃ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun w _ => ?_
              have := mul_le_mul_of_nonneg_right (hG2 w)
                (Nat.cast_nonneg (α := ℝ) (2 * w + 1 - m))
              linarith
          _ = (∑ w ∈ Finset.range (a + b + 1), (κ₂ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ)) +
              16384 * R ^ 2 * ∑ w ∈ Finset.range (a + b + 1),
                (κ₃ ^ 2) ^ w * ((2 * w + 1 - m : ℕ) : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ T₂ * κ₂ ^ m + 16384 * R ^ 2 * (T₃ * κ₃ ^ m) := by
              gcongr
              · exact hB₂ m _
              · exact hB₃ m _
      have hsq : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
      have hqP : q ^ (-(1 : ℝ)) ≤ Real.sqrt R / t := by
        rw [Real.rpow_neg_one, le_div_iff₀ ht]
        have e : q⁻¹ * t = R⁻¹ := by rw [hq]; field_simp
        rw [e]
        calc R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
          _ ≤ Real.sqrt R := hsq
      have hk2 : κ₂ ^ m ≤ 16 * (Real.sqrt R / t) := by
        rw [hpow]
        refine (kernelPlane_rpow_div q _ _ hq0 hqm (by norm_num)).trans ?_
        rw [Real.rpow_one]
        gcongr
      have hR4 : R ^ 2 * q ^ (-(5 / 4 : ℝ)) ≤ Real.sqrt R / t := by
        have hRr : R ^ 2 * q ^ (-(5 / 4 : ℝ)) =
            Real.sqrt R / t * ((R / t) ^ (1 / 4 : ℝ)) := by
          have e1 : q ^ (-(5 / 4 : ℝ)) = R ^ (-(5 / 4 : ℝ)) * t ^ (-(5 / 4 : ℝ)) := by
            rw [hq, Real.mul_rpow hR0.le ht.le]
          have e2 : (R / t) ^ (1 / 4 : ℝ) = R ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
            rw [Real.div_rpow hR0.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
          have e4 : R ^ 2 = R ^ (2 : ℝ) := by norm_cast
          rw [e1, e2, div_eq_mul_inv (Real.sqrt R) t, Real.sqrt_eq_rpow, ← Real.rpow_neg_one t, e4]
          have l1 : R ^ (2 : ℝ) * (R ^ (-(5 / 4 : ℝ)) * t ^ (-(5 / 4 : ℝ))) =
              R ^ ((2 : ℝ) + -(5 / 4)) * t ^ (-(5 / 4 : ℝ)) := by
            rw [Real.rpow_add hR0]; ring
          have l2 : R ^ (1 / 2 : ℝ) * t ^ (-1 : ℝ) * (R ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) =
              R ^ ((1 / 2 : ℝ) + 1 / 4) * t ^ ((-1 : ℝ) + -(1 / 4)) := by
            rw [Real.rpow_add hR0, Real.rpow_add ht]; ring
          rw [l1, l2]
          norm_num
        rw [hRr]
        have h1 : (R / t) ^ (1 / 4 : ℝ) ≤ 1 :=
          Real.rpow_le_one (by positivity) (by rw [div_le_one ht]; exact htR.le) (by norm_num)
        have h2 : 0 ≤ Real.sqrt R / t := by positivity
        nlinarith
      have hk3 : R ^ 2 * κ₃ ^ m ≤ 256 * (Real.sqrt R / t) := by
        rw [hpow]
        have := kernelPlane_rpow_div q _ _ hq0 hqm (by norm_num : (0 : ℝ) ≤ 5 / 4)
        have h16 : (16 : ℝ) ^ (5 / 4 : ℝ) ≤ 256 := by
          calc (16 : ℝ) ^ (5 / 4 : ℝ) ≤ 16 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 256 := by norm_num
        calc R ^ 2 * ((2 : ℝ) ^ m) ^ (-(5 / 4 : ℝ))
            ≤ R ^ 2 * (16 ^ (5 / 4 : ℝ) * q ^ (-(5 / 4 : ℝ))) := by gcongr
          _ ≤ R ^ 2 * (256 * q ^ (-(5 / 4 : ℝ))) := by gcongr
          _ = 256 * (R ^ 2 * q ^ (-(5 / 4 : ℝ))) := by ring
          _ ≤ 256 * (Real.sqrt R / t) := by gcongr
      rw [hPe] at hP0 ⊢
      have hk3' : 16384 * R ^ 2 * (T₃ * κ₃ ^ m) ≤ 16384 * T₃ * (256 * (Real.sqrt R / t)) := by
        have := mul_le_mul_of_nonneg_left hk3 (by positivity : (0 : ℝ) ≤ 16384 * T₃)
        linarith
      have hk2' := mul_le_mul_of_nonneg_left hk2 hT₂
      have hT₁P := mul_nonneg hT₁ hP0
      set P := Real.sqrt R / t
      calc 2 * ∑ w ∈ Finset.range (a + b + 1), G w * ((2 * w + 1 - m : ℕ) : ℝ)
          ≤ 2 * (T₂ * κ₂ ^ m + 16384 * R ^ 2 * (T₃ * κ₃ ^ m)) := by linarith
        _ ≤ 2 * (T₂ * (16 * P) + 16384 * T₃ * (256 * P)) := by linarith
        _ ≤ (256 * (5 + 10 * T₁) + 160 * T₁ + 32 * T₂ + 8388608 * T₃ + 1) * P := by
          nlinarith

/-! ### One rescaled chart -/

/-- On a chart `u = c + sX`, `v = c' + s'Z` with `4 cos u cos v = b F(X) G(Z)`, the chart
integral of `e^{i(uj + vn)}(4 cos u cos v − z)⁻¹` is `b⁻¹` times a Fourier integral of
`χ/(FG − z/b)` in norm. -/
private theorem kernelPlane_chart_eq (j n : ℝ) (z : ℂ) {b : ℝ} (hb : 0 < b) (c s c' s' : ℝ)
    (φ₁ φ₂ F G : ℝ → ℝ)
    (hFG : ∀ X Z, 4 * Real.cos (c + s * X) * Real.cos (c' + s' * Z) = b * (F X * G Z)) :
    ‖∫ p : ℝ × ℝ, ((φ₁ p.1 * φ₂ p.2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (((c + s * p.1) * j + (c' + s' * p.2) * n : ℝ) : ℂ)) *
        (((4 * Real.cos (c + s * p.1) * Real.cos (c' + s' * p.2) : ℝ) : ℂ) - z)⁻¹)‖ =
    b⁻¹ * ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((s * j * p.1 + s' * n * p.2 : ℝ) : ℂ)) *
      ((φ₁ p.1 * φ₂ p.2 : ℝ) : ℂ) / (((F p.1 * G p.2 : ℝ) : ℂ) - z / b)‖ := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hpt : ∀ p : ℝ × ℝ, ((φ₁ p.1 * φ₂ p.2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (((c + s * p.1) * j + (c' + s' * p.2) * n : ℝ) : ℂ)) *
        (((4 * Real.cos (c + s * p.1) * Real.cos (c' + s' * p.2) : ℝ) : ℂ) - z)⁻¹) =
      (Complex.exp (Complex.I * ((c * j + c' * n : ℝ) : ℂ)) * (b : ℂ)⁻¹) *
        (Complex.exp (Complex.I * ((s * j * p.1 + s' * n * p.2 : ℝ) : ℂ)) *
          ((φ₁ p.1 * φ₂ p.2 : ℝ) : ℂ) / (((F p.1 * G p.2 : ℝ) : ℂ) - z / b)) := by
    intro p
    have e1 : Complex.exp (Complex.I * (((c + s * p.1) * j + (c' + s' * p.2) * n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((c * j + c' * n : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((s * j * p.1 + s' * n * p.2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : (((4 * Real.cos (c + s * p.1) * Real.cos (c' + s' * p.2) : ℝ) : ℂ) - z) =
        (b : ℂ) * (((F p.1 * G p.2 : ℝ) : ℂ) - z / b) := by
      rw [hFG]; push_cast; field_simp
    rw [e1, e2, mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hb, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The bound `(1 + D)^{−2} + (1 + D)^{−1/2}(1 + D/(64𝓡))^{−2}` is at most the weight at `w` when
`2^w ≤ 1 + D`. -/
private theorem kernelPlane_H_le_weight (R D : ℝ) (hR : 1 ≤ R) (hD : 0 ≤ D) (w : ℕ)
    (hw : (2 : ℝ) ^ w ≤ 1 + D) :
    (1 + D) ^ (-(2 : ℝ)) + (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / (64 * R)) ^ (-(2 : ℝ)) ≤
      kernelPlane_weight R w := by
  unfold kernelPlane_weight
  have hx : (0 : ℝ) < 2 ^ w := by positivity
  have hR0 : 0 < R := by linarith
  have h1 : (1 + D) ^ (-(2 : ℝ)) ≤ ((2 : ℝ) ^ w) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx hw (by norm_num)
  have h2 : (1 + D) ^ (-(1 / 2 : ℝ)) ≤ ((2 : ℝ) ^ w) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx hw (by norm_num)
  have h3 : (1 + D / (64 * R)) ^ (-(2 : ℝ)) ≤ 4 * (1 + (2 : ℝ) ^ w / (64 * R)) ^ (-(2 : ℝ)) := by
    have hlow : (1 + (2 : ℝ) ^ w / (64 * R)) / 2 ≤ 1 + D / (64 * R) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) ^ w / (64 * R) ≤ (1 + D) / (64 * R) :=
        div_le_div_of_nonneg_right hw (by positivity)
      have e : (1 + D) / (64 * R) = 1 / (64 * R) + D / (64 * R) := by ring
      have h64 : 1 / (64 * R) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ D / (64 * R) := by positivity
      linarith
    calc (1 + D / (64 * R)) ^ (-(2 : ℝ))
        ≤ ((1 + (2 : ℝ) ^ w / (64 * R)) / 2) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
      _ = 4 * (1 + (2 : ℝ) ^ w / (64 * R)) ^ (-(2 : ℝ)) := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two]
          field_simp
          norm_num
  have h4 : 0 ≤ (1 + D / (64 * R)) ^ (-(2 : ℝ)) := by positivity
  have h5 : 0 ≤ ((2 : ℝ) ^ w) ^ (-(1 / 2 : ℝ)) := by positivity
  calc (1 + D) ^ (-(2 : ℝ)) + (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / (64 * R)) ^ (-(2 : ℝ))
      ≤ ((2 : ℝ) ^ w) ^ (-(2 : ℝ)) + ((2 : ℝ) ^ w) ^ (-(1 / 2 : ℝ)) *
          (4 * (1 + (2 : ℝ) ^ w / (64 * R)) ^ (-(2 : ℝ))) := by
        gcongr
    _ = _ := by ring

/-- On a chart centred at `π/2` or `3π/2` of scale `2^{−k}`, `k ≥ 2`, `sin²(c + 4·2^{−k}X) ≥ 1/4`
on `|X| ≤ 1`. -/
private theorem kernelPlane_sin_sq (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : c = π / 2 ∨ c = 3 * π / 2)
    (X : ℝ) (hX : |X| ≤ 1) : 1 / 4 ≤ Real.sin (c + 4 / 2 ^ k * X) ^ 2 := by
  set t := 4 / 2 ^ k * X with htdef
  have h2k : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have ht : |t| ≤ 1 := by
    rw [htdef, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / 2 ^ k)]
    have : 4 / (2 : ℝ) ^ k ≤ 1 := by rw [div_le_one (by positivity)]; exact h2k
    nlinarith [abs_nonneg X]
  have hsq : Real.sin (c + t) ^ 2 = Real.cos t ^ 2 := by
    rcases hc with h | h
    · rw [h, show π / 2 + t = t + π / 2 by ring, Real.sin_add_pi_div_two]
    · rw [h, show 3 * π / 2 + t = (t + π / 2) + π by ring, Real.sin_add_pi,
        Real.sin_add_pi_div_two, neg_sq]
  rw [hsq]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  nlinarith

/-- The Fourier integral of one rescaled chart of a piece is bounded by
`C((1 + D)^{−2} + (1 + D)^{−1/2}(1 + D/(64𝓡))^{−2})`, `D = max(|ξ|, |ζ|)`: by integration by parts
away from the level set (outer pieces, or `𝓡 < 8`) and by the chart bound (12.5) [fr:chart] near
it, as in the proof of Lemma 4 [fr:kernel]. -/
private theorem kernelPlane_chart_core {ψ θ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ)
    (hψ1 : ∀ s, |s| ≤ 1 → ψ s = 1) (hθ0 : ∀ X, 9 / 10 ≤ |X| → θ X = 0) {Cψ Cθ : ℝ}
    (hCψ : ∀ i : ℕ, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i ψ y‖ ≤ Cψ)
    (hCθ : ∀ i : ℕ, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i θ y‖ ≤ Cθ) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (k l m₁ m₂ : ℕ) (c c' : ℝ) (z : ℂ) (ξ ζ : ℝ),
      ((k = 1 ∧ (c = 0 ∨ c = π)) ∨ (2 ≤ k ∧ (c = π / 2 ∨ c = 3 * π / 2))) →
      ((l = 1 ∧ (c' = 0 ∨ c' = π)) ∨ (2 ≤ l ∧ (c' = π / 2 ∨ c' = 3 * π / 2))) →
      0 < z.im →
      ((k ≠ m₁ ∧ l ≠ m₂ ∧ 64 * (|z.re| + z.im) ≤ ((2 : ℝ) ^ k * 2 ^ l)⁻¹) ∨
        ((|z.re| + z.im) / 4 ≤ ((2 : ℝ) ^ k * 2 ^ l)⁻¹ ∧
          ((2 : ℝ) ^ k * 2 ^ l)⁻¹ < 64 * (|z.re| + z.im) ∧ (2 ≤ k ∨ 2 ≤ l))) →
      ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * p.1 + ζ * p.2 : ℝ) : ℂ)) *
        ((kernelPlane_cutoff ψ k m₁ (kernelPlane_amp k c p.1) * θ p.1 *
          (kernelPlane_cutoff ψ l m₂ (kernelPlane_amp l c' p.2) * θ p.2) : ℝ) : ℂ) /
        (((2 * kernelPlane_amp k c p.1 * (2 * kernelPlane_amp l c' p.2) : ℝ) : ℂ) -
          z / ((((2 : ℝ) ^ k * 2 ^ l)⁻¹ : ℝ) : ℂ))‖ ≤
      Cm * ((1 + max |ξ| |ζ|) ^ (-(2 : ℝ)) + (1 + max |ξ| |ζ|) ^ (-(1 / 2 : ℝ)) *
        (1 + max |ξ| |ζ| / (64 * kernelRatio z)) ^ (-(2 : ℝ))) := by
  set Bφ : ℝ := 256 * (1 + 2 * (40320 * Cψ * 8 ^ 8)) * Cθ
  set B : ℝ := max (256 * (Bφ * Bφ)) (256 * ((|(2 : ℝ)| * 4 ^ 8) * (|(2 : ℝ)| * 4 ^ 8)))
  obtain ⟨C₁, hC₁, hCh₁⟩ := chart_fourier_le B 7 (7 / 1024) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hCh₂⟩ := kernelPlane_smooth_chart B (1 / 512) (by norm_num)
  refine ⟨C₁ + C₂, by positivity, fun k l m₁ m₂ c c' z ξ ζ hc hc' hz hcase => ?_⟩
  set r : ℝ := |z.re| + z.im with hr
  set η : ℝ := z.im with hη
  set b : ℝ := ((2 : ℝ) ^ k * 2 ^ l)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have hr0 : 0 < r := by positivity
  set φ₁ : ℝ → ℝ := fun X => kernelPlane_cutoff ψ k m₁ (kernelPlane_amp k c X) * θ X with hφ₁
  set φ₂ : ℝ → ℝ := fun X => kernelPlane_cutoff ψ l m₂ (kernelPlane_amp l c' X) * θ X with hφ₂
  set χ : ℝ × ℝ → ℝ := fun P => φ₁ P.1 * φ₂ P.2 with hχ
  set g₁ : ℝ → ℝ := fun X => 2 * kernelPlane_amp k c X with hg₁
  set g₂ : ℝ → ℝ := fun X => 2 * kernelPlane_amp l c' X with hg₂
  set f : ℝ × ℝ → ℝ := fun P => g₁ P.1 * g₂ P.2 with hf
  obtain ⟨hφ₁c, hφ₁b⟩ := kernelPlane_cut_bound hψ hθ hCψ hCθ k m₁ c
  obtain ⟨hφ₂c, hφ₂b⟩ := kernelPlane_cut_bound hψ hθ hCψ hCθ l m₂ c'
  have hg₁c : ContDiff ℝ ∞ g₁ := contDiff_const.mul (kernelPlane_amp_contDiff k c)
  have hg₂c : ContDiff ℝ ∞ g₂ := contDiff_const.mul (kernelPlane_amp_contDiff l c')
  have hχc : ContDiff ℝ ∞ χ := (hφ₁c.comp contDiff_fst).mul (hφ₂c.comp contDiff_snd)
  have hfc : ContDiff ℝ ∞ f := (hg₁c.comp contDiff_fst).mul (hg₂c.comp contDiff_snd)
  have hck : k = 1 ∨ Real.cos c = 0 := by
    rcases hc with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact Or.inl h
    · right; rw [h, Real.cos_pi_div_two]
    · right; rw [h, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
  have hcl : l = 1 ∨ Real.cos c' = 0 := by
    rcases hc' with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact Or.inl h
    · right; rw [h, Real.cos_pi_div_two]
    · right; rw [h, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
        neg_zero]
  have hχb : ∀ i : ℕ, i ≤ 8 → ∀ P : ℝ × ℝ, ‖iteratedFDeriv ℝ i χ P‖ ≤ B := fun i hi P =>
    (kernelPlane_prod_le hφ₁c hφ₂c P (fun i hi => hφ₁b i hi P.1) (fun i hi => hφ₂b i hi P.2)
      i hi).trans (le_max_left _ _)
  have hfb : ∀ i : ℕ, i ≤ 8 → ∀ P : ℝ × ℝ, |P.1| ≤ 1 → |P.2| ≤ 1 → ‖iteratedFDeriv ℝ i f P‖ ≤ B :=
    fun i hi P h1 h2 => (kernelPlane_prod_le hg₁c hg₂c P
      (kernelPlane_amp_all_le k c hck 2 P.1 h1) (kernelPlane_amp_all_le l c' hcl 2 P.2 h2)
      i hi).trans (le_max_right _ _)
  have hχ0 : ∀ P : ℝ × ℝ, (9 / 10 ≤ |P.1| ∨ 9 / 10 ≤ |P.2|) → χ P = 0 := by
    intro P hP
    simp only [hχ, hφ₁, hφ₂]
    rcases hP with h | h
    · rw [hθ0 _ h]; ring
    · rw [hθ0 _ h]; ring
  have hsq : ∀ P : ℝ × ℝ, P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1) ↔ |P.1| ≤ 1 ∧ |P.2| ≤ 1 := by
    intro P
    rw [Set.mem_Icc, Prod.le_def, Prod.le_def, abs_le, abs_le]
    constructor
    · rintro ⟨⟨a1, a2⟩, b1, b2⟩; exact ⟨⟨a1, b1⟩, a2, b2⟩
    · rintro ⟨⟨a1, b1⟩, a2, b2⟩; exact ⟨⟨a1, a2⟩, b1, b2⟩
  set D : ℝ := max |ξ| |ζ| with hD
  have hD0 : 0 ≤ D := le_max_of_le_left (abs_nonneg ξ)
  have hH1 : 0 ≤ (1 + D) ^ (-(2 : ℝ)) := by positivity
  have hH2 : 0 ≤ (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / (64 * kernelRatio z)) ^ (-(2 : ℝ)) := by
    have : 0 ≤ kernelRatio z := by unfold kernelRatio; positivity
    positivity
  have hwim : 0 < (z / ((b : ℝ) : ℂ)).im := by
    rw [Complex.div_ofReal_im]; positivity
  -- the smooth bound, once `‖f − z/b‖ ≥ 1/512` on the support of `χ`
  have hsmooth : (∀ P, χ P ≠ 0 → 1 / 512 ≤ ‖(f P : ℂ) - z / ((b : ℝ) : ℂ)‖) →
      ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((ξ * p.1 + ζ * p.2 : ℝ) : ℂ)) * (χ p : ℂ) /
        ((f p : ℂ) - z / ((b : ℝ) : ℂ))‖ ≤ (C₁ + C₂) * ((1 + D) ^ (-(2 : ℝ)) +
          (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / (64 * kernelRatio z)) ^ (-(2 : ℝ))) := by
    intro hsep
    refine (hCh₂ χ f _ hχc hfc hwim hχ0 (fun i hi P h1 h2 => ⟨hχb i (by omega) P,
      hfb i (by omega) P h1 h2⟩) hsep ξ ζ).trans ?_
    nlinarith
  rcases hcase with ⟨hk, hl, hfar⟩ | ⟨hlo, hhi, hsmall⟩
  · -- an outer piece: `|f| > 1` on the support and `|z/b| ≤ 1/64`
    refine hsmooth fun P hP => ?_
    have h1 : φ₁ P.1 ≠ 0 := fun h => hP (by simp only [hχ, h, zero_mul])
    have h2 : φ₂ P.2 ≠ 0 := fun h => hP (by simp only [hχ, h, mul_zero])
    have a1 := kernelPlane_atom_gt_half hψ1 hk (left_ne_zero_of_mul h1)
    have a2 := kernelPlane_atom_gt_half hψ1 hl (left_ne_zero_of_mul h2)
    have hfP : 1 < |f P| := by
      simp only [hf, hg₁, hg₂, abs_mul, abs_two]
      nlinarith [abs_nonneg (kernelPlane_amp k c P.1), abs_nonneg (kernelPlane_amp l c' P.2)]
    have hzb : ‖z / ((b : ℝ) : ℂ)‖ ≤ 1 / 64 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0,
        div_le_iff₀ hb0]
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hz] at this
      linarith
    have := norm_sub_norm_le ((f P : ℂ)) (z / ((b : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · have hR1 : 1 ≤ kernelRatio z := by
      unfold kernelRatio
      rw [le_div_iff₀ hz]; linarith [abs_nonneg z.re]
    have hRe : kernelRatio z = r / η := rfl
    by_cases hR8 : 8 ≤ kernelRatio z
    · -- a central piece near the level set: the chart bound (12.5) [fr:chart]
      set lev : ℝ := z.re / b with hlev
      set R' : ℝ := b / η with hR'
      have hηr : 8 * η ≤ r := by
        rw [hRe, le_div_iff₀ hz] at hR8; linarith
      have hR'1 : 1 ≤ R' := by
        rw [hR', le_div_iff₀ hz]; linarith
      have hR'64 : R' ≤ 64 * kernelRatio z := by
        rw [hR', hRe, div_le_iff₀ hz]; field_simp; linarith
      have hzlev : ((lev : ℝ) : ℂ) + Complex.I / ((R' : ℝ) : ℂ) = z / ((b : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hlev, Complex.div_ofReal_re]
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, zero_add]
          rw [Complex.I_im, hR']
          field_simp
          rfl
      have hlevb : 7 / 512 < |lev| := by
        rw [hlev, abs_div, abs_of_pos hb0, lt_div_iff₀ hb0]
        have : 7 / 8 * r ≤ |z.re| := by rw [hr] at hηr ⊢; linarith
        nlinarith
      have hcurv : ∀ P ∈ Set.Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1), |f P - lev| ≤ 7 / 1024 →
          7 ≤ |levelCurvature f P| := by
        intro P hP hfl
        rw [hsq] at hP
        have hfeq : f = fun Q : ℝ × ℝ => (2 * 2 ^ k) * Real.cos (c + 4 / 2 ^ k * Q.1) *
            ((2 * 2 ^ l) * Real.cos (c' + 4 / 2 ^ l * Q.2)) := by
          funext Q; simp only [hf, hg₁, hg₂, kernelPlane_amp]; ring
        have hfP : 7 / 1024 ≤ |f P| := by
          have := abs_sub_abs_le_abs_sub lev (f P)
          rw [abs_sub_comm] at this
          linarith
        have hsin : 1 / 4 ≤ Real.sin (c + 4 / 2 ^ k * P.1) ^ 2 +
            Real.sin (c' + 4 / 2 ^ l * P.2) ^ 2 := by
          rcases hsmall with h | h
          · have hc2 : c = π / 2 ∨ c = 3 * π / 2 := by
              rcases hc with ⟨h1, -⟩ | ⟨-, hc⟩
              · omega
              · exact hc
            have := kernelPlane_sin_sq k h c hc2 P.1 hP.1
            nlinarith [sq_nonneg (Real.sin (c' + 4 / 2 ^ l * P.2))]
          · have hc2 : c' = π / 2 ∨ c' = 3 * π / 2 := by
              rcases hc' with ⟨h1, -⟩ | ⟨-, hc⟩
              · omega
              · exact hc
            have := kernelPlane_sin_sq l h c' hc2 P.2 hP.2
            nlinarith [sq_nonneg (Real.sin (c + 4 / 2 ^ k * P.1))]
        have hlc := kernelPlane_levelCurvature_cos (2 * 2 ^ k) c (4 / 2 ^ k) (2 * 2 ^ l) c'
          (4 / 2 ^ l) P
        have e64 : 2 * (2 : ℝ) ^ k * (4 / 2 ^ k) * (2 * 2 ^ l) * (4 / 2 ^ l) = 64 := by
          field_simp; norm_num
        rw [e64] at hlc
        have hfP' : f P = (2 * 2 ^ k) * Real.cos (c + 4 / 2 ^ k * P.1) *
            ((2 * 2 ^ l) * Real.cos (c' + 4 / 2 ^ l * P.2)) := by rw [hfeq]
        rw [hfeq, hlc, ← hfP', abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 ^ 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sin (c + 4 / 2 ^ k * P.1) ^ 2 +
            Real.sin (c' + 4 / 2 ^ l * P.2) ^ 2)]
        nlinarith [abs_nonneg (f P)]
      have key := hCh₁ f χ (hfc.of_le (by simp)) (hχc.of_le (by simp))
        (fun P hP => hχ0 P (by
          rw [hsq] at hP
          rcases not_and_or.mp hP with h | h
          · left; linarith
          · right; linarith))
        (fun i hi P hP => by
          rw [hsq] at hP
          exact ⟨hfb i hi P hP.1 hP.2, hχb i hi P⟩) lev R' hR'1 hcurv ξ ζ
      have e : ∀ P : ℝ × ℝ, (f P : ℂ) - (lev : ℂ) - Complex.I / (R' : ℂ) =
          (f P : ℂ) - z / ((b : ℝ) : ℂ) := fun P => by rw [sub_sub, hzlev]
      simp only [e] at key
      refine key.trans ?_
      have hmono : (1 + D / R') ^ (-(2 : ℝ)) ≤ (1 + D / (64 * kernelRatio z)) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by gcongr) (by norm_num)
      have h0 : 0 ≤ (1 + D) ^ (-(1 / 2 : ℝ)) := by positivity
      calc C₁ * (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / R') ^ (-(2 : ℝ))
          ≤ C₁ * (1 + D) ^ (-(1 / 2 : ℝ)) * (1 + D / (64 * kernelRatio z)) ^ (-(2 : ℝ)) := by
            gcongr
        _ ≤ _ := by nlinarith
    · -- a central piece with `𝓡 < 8`: `Im(z/b) > 1/512`
      push Not at hR8
      refine hsmooth fun P _ => ?_
      have him : (z / ((b : ℝ) : ℂ)).im = η / b := Complex.div_ofReal_im z b
      have h1 : 1 / 512 < η / b := by
        rw [lt_div_iff₀ hb0]
        have : r < 8 * η := by rw [hRe, div_lt_iff₀ hz] at hR8; linarith
        linarith
      calc (1 / 512 : ℝ) ≤ |((f P : ℂ) - z / ((b : ℝ) : ℂ)).im| := by
            rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, him,
              abs_of_pos (by positivity)]
            exact h1.le
        _ ≤ ‖(f P : ℂ) - z / ((b : ℝ) : ℂ)‖ := Complex.abs_im_le_norm _

/-! ### One piece of the dyadic partition -/

/-- `2^{(a − k)₊} ≤ 1 + |4·2^{−k} j|` for `a = ⌊log₂(1 + |j|)⌋`. -/
private theorem kernelPlane_pow_le (j : ℤ) (k : ℕ) :
    (2 : ℝ) ^ (Nat.log 2 (j.natAbs + 1) - k) ≤ 1 + |4 / 2 ^ k * (j : ℝ)| := by
  set a := Nat.log 2 (j.natAbs + 1)
  have ha : 2 ^ a ≤ j.natAbs + 1 := Nat.pow_log_le_self 2 (by omega)
  have ha' : (2 : ℝ) ^ a ≤ |(j : ℝ)| + 1 := by
    have : ((2 ^ a : ℕ) : ℝ) ≤ ((j.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast ha
    push_cast at this
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / 2 ^ k)]
  by_cases hak : a ≤ k
  · rw [Nat.sub_eq_zero_of_le hak, pow_zero]
    have : 0 ≤ 4 / (2 : ℝ) ^ k * |(j : ℝ)| := by positivity
    linarith
  · push Not at hak
    rw [pow_sub₀ _ (by norm_num) hak.le, ← div_eq_mul_inv, div_le_iff₀ hk]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (1 + 4 / 2 ^ k * |(j : ℝ)|) * 2 ^ k = 2 ^ k + 4 * |(j : ℝ)| := by field_simp
    rw [this]
    nlinarith [abs_nonneg (j : ℝ)]

/-- The two charts of the profile `ρ_{k,m}(2^k cos x)`: centred at `0, π` for `k = 1` and at
`π/2, 3π/2` for `k ≥ 2`, with a window of length `2π` on which their bumps add up to one. -/
private theorem kernelPlane_window_data {ψ θ : ℝ → ℝ} (hψ1 : ∀ s, |s| ≤ 1 → ψ s = 1)
    (hψ0 : ∀ s, 2 ≤ |s| → ψ s = 0) (hθ1 : ∀ X, |X| ≤ 4 / 5 → θ X = 1)
    (hθ0 : ∀ X, 9 / 10 ≤ |X| → θ X = 0) (k m : ℕ) (hk : 1 ≤ k) (hm : k = 1 → m ≠ 1) :
    ∃ a c₁ c₂ : ℝ,
      ((k = 1 ∧ (c₁ = 0 ∨ c₁ = π)) ∨ (2 ≤ k ∧ (c₁ = π / 2 ∨ c₁ = 3 * π / 2))) ∧
      ((k = 1 ∧ (c₂ = 0 ∨ c₂ = π)) ∨ (2 ≤ k ∧ (c₂ = π / 2 ∨ c₂ = 3 * π / 2))) ∧
      (∀ x, kernelPlane_cutoff ψ k m (2 ^ k * Real.cos x) ≠ 0 → x ∈ Set.Icc a (a + 2 * π) →
        θ ((x - c₁) / (4 / 2 ^ k)) + θ ((x - c₂) / (4 / 2 ^ k)) = 1) ∧
      (∀ x, kernelPlane_cutoff ψ k m (2 ^ k * Real.cos x) ≠ 0 → x ∉ Set.Ioo a (a + 2 * π) →
        θ ((x - c₁) / (4 / 2 ^ k)) = 0 ∧ θ ((x - c₂) / (4 / 2 ^ k)) = 0) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨-(π / 2), 0, π, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩,
      fun x hx => ?_, fun x hx => ?_⟩
    · have h2 := kernelPlane_atom_gt_half hψ1 (Ne.symm (hm rfl)) hx
      exact (kernelPlane_window_big hθ1 hθ0 x (by
        rw [abs_mul, pow_one, abs_two] at h2; linarith)).1
    · have h2 := kernelPlane_atom_gt_half hψ1 (Ne.symm (hm rfl)) hx
      exact (kernelPlane_window_big hθ1 hθ0 x (by
        rw [abs_mul, pow_one, abs_two] at h2; linarith)).2
  · refine ⟨0, π / 2, 3 * π / 2, Or.inr ⟨h, Or.inl rfl⟩, Or.inr ⟨h, Or.inr rfl⟩,
      fun x hx => ?_, fun x hx => ?_⟩
    · exact (kernelPlane_window_small hθ1 hθ0 k h x
        (kernelPlane_atom_lt_two hψ0 (by omega) hx)).1
    · exact (kernelPlane_window_small hθ1 hθ0 k h x
        (kernelPlane_atom_lt_two hψ0 (by omega) hx)).2

private theorem kernelPlane_atom_continuous {ψ : ℝ → ℝ} (hψ : Continuous ψ) (k m : ℕ) :
    Continuous (kernelPlane_cutoff ψ k m) := by
  unfold kernelPlane_cutoff
  split_ifs <;> fun_prop

private theorem kernelPlane_ratio_ge_one (z : ℂ) (hz : 0 < z.im) : 1 ≤ kernelRatio z := by
  unfold kernelRatio
  rw [le_div_iff₀ hz]; linarith [abs_nonneg z.re]

/-- One piece `∫∫ ρ_{k,M}(2^k cos u) ρ_{l,m}(2^l cos v) e^{i(uj + vn)}(4 cos u cos v − z)⁻¹` of the
dyadic partition in the proof of Lemma 4 [fr:kernel], with `2^{−M} ≥ |α| + η > 2^{−M−1}` and
`m = max(2, M − k)`, is at most `C` times the weight at `max(a − k, b − l)`,
`a = ⌊log₂(1 + |j|)⌋`, `b = ⌊log₂(1 + |n|)⌋`. -/
private theorem kernelPlane_piece_bound {ψ θ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hθ : ContDiff ℝ ∞ θ) (hψ1 : ∀ s, |s| ≤ 1 → ψ s = 1) (hψ0 : ∀ s, 2 ≤ |s| → ψ s = 0)
    (hθ1 : ∀ X, |X| ≤ 4 / 5 → θ X = 1) (hθ0 : ∀ X, 9 / 10 ≤ |X| → θ X = 0) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (z : ℂ) (j n : ℤ) (M k l : ℕ), 0 < z.im →
      (∀ u v : ℝ, ((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z ≠ 0) → 8 ≤ M →
      (|z.re| + z.im) * 2 ^ M ≤ 1 → 1 < 2 * (|z.re| + z.im) * 2 ^ M →
      1 ≤ k → k ≤ M → 1 ≤ l → l ≤ max 2 (M - k) →
      ‖∫ u in (0 : ℝ)..2 * π, ((kernelPlane_cutoff ψ k M (2 ^ k * Real.cos u) : ℝ) : ℂ) *
        ∫ v in (0 : ℝ)..2 * π,
          ((kernelPlane_cutoff ψ l (max 2 (M - k)) (2 ^ l * Real.cos v) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((u * (j : ℝ) + v * (n : ℝ) : ℝ) : ℂ)) *
              (((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z)⁻¹)‖ ≤
        Cp * kernelPlane_weight (kernelRatio z)
          (max (Nat.log 2 (j.natAbs + 1) - k) (Nat.log 2 (n.natAbs + 1) - l)) := by
  obtain ⟨Cψ, -, hCψ⟩ := kernelPlane_bump_bound hψ 2 hψ0
  obtain ⟨Cθ, -, hCθ⟩ := kernelPlane_bump_bound hθ (9 / 10) hθ0
  obtain ⟨Cm, hCm, hcore⟩ := kernelPlane_chart_core hψ hθ hψ1 hθ0 hCψ hCθ
  refine ⟨64 * Cm, by positivity, fun z j n M k l hz hne hM hr1 hr2 hk1 hkM hl1 hlm => ?_⟩
  set r : ℝ := |z.re| + z.im with hr
  set m₂ := max 2 (M - k) with hm₂
  set W := kernelPlane_weight (kernelRatio z)
    (max (Nat.log 2 (j.natAbs + 1) - k) (Nat.log 2 (n.natAbs + 1) - l)) with hW
  have hR1 := kernelPlane_ratio_ge_one z hz
  have hW0 : 0 ≤ W := kernelPlane_weight_nonneg _ hR1 _
  set P : ℝ → ℝ := fun u => kernelPlane_cutoff ψ k M (2 ^ k * Real.cos u) with hP
  set Q : ℝ → ℝ := fun v => kernelPlane_cutoff ψ l m₂ (2 ^ l * Real.cos v) with hQ
  set E : ℝ → ℝ → ℂ := fun u v => Complex.exp (Complex.I * ((u * (j : ℝ) + v * (n : ℝ) : ℝ) : ℂ)) *
    (((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z)⁻¹ with hE
  have hPc : Continuous P :=
    (kernelPlane_atom_continuous hψ.continuous k M).comp (continuous_const.mul Real.continuous_cos)
  have hQc : Continuous Q :=
    (kernelPlane_atom_continuous hψ.continuous l m₂).comp (continuous_const.mul Real.continuous_cos)
  have hEc : Continuous fun p : ℝ × ℝ => E p.1 p.2 := by
    simp only [hE]
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun p => hne p.1 p.2)
  have hPp : ∀ x, P (x + 2 * π) = P x := fun x => by simp only [hP, Real.cos_add_two_pi]
  have hQp : ∀ x, Q (x + 2 * π) = Q x := fun x => by simp only [hQ, Real.cos_add_two_pi]
  have hexp : ∀ (u v : ℝ) (t : ℤ) (w : ℝ),
      Complex.exp (Complex.I * ((u * (t : ℝ) + w : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((u + 2 * π) * (t : ℝ) + w : ℝ) : ℂ)) := by
    intro u v t w
    have e : Complex.I * ((((u + 2 * π) * (t : ℝ) + w : ℝ)) : ℂ) =
        Complex.I * (((u * (t : ℝ) + w : ℝ)) : ℂ) + (t : ℂ) * (2 * π * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hEu : ∀ u v, E (u + 2 * π) v = E u v := fun u v => by
    simp only [hE, Real.cos_add_two_pi]
    rw [← hexp u v j (v * (n : ℝ))]
  have hEv : ∀ u v, E u (v + 2 * π) = E u v := fun u v => by
    simp only [hE, Real.cos_add_two_pi]
    have := hexp v u n (u * (j : ℝ))
    rw [show u * (j : ℝ) + (v + 2 * π) * (n : ℝ) = (v + 2 * π) * (n : ℝ) + u * (j : ℝ) by ring,
      ← this, show v * (n : ℝ) + u * (j : ℝ) = u * (j : ℝ) + v * (n : ℝ) by ring]
  obtain ⟨a₁, c₁, c₂, hc₁, hc₂, h1, h2⟩ :=
    kernelPlane_window_data hψ1 hψ0 hθ1 hθ0 k M hk1 (fun _ => by omega)
  obtain ⟨a₂, c₁', c₂', hc₁', hc₂', h1', h2'⟩ :=
    kernelPlane_window_data hψ1 hψ0 hθ1 hθ0 l m₂ hl1 (fun _ => by
      have := le_max_left 2 (M - k); omega)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  -- the position of the piece relative to the level set
  have hcase : (k ≠ M ∧ l ≠ m₂ ∧ 64 * r ≤ ((2 : ℝ) ^ k * 2 ^ l)⁻¹) ∨
      (r / 4 ≤ ((2 : ℝ) ^ k * 2 ^ l)⁻¹ ∧ ((2 : ℝ) ^ k * 2 ^ l)⁻¹ < 64 * r ∧ (2 ≤ k ∨ 2 ≤ l)) := by
    have e2 : (2 : ℝ) ^ k * 2 ^ l = 2 ^ (k + l) := by rw [pow_add]
    rw [e2]
    have hpos : (0 : ℝ) < 2 ^ (k + l) := by positivity
    by_cases hkl : k + l + 6 ≤ M
    · left
      have hm₂' : m₂ = M - k := max_eq_right (by omega)
      refine ⟨by omega, by omega, ?_⟩
      rw [← one_div, le_div_iff₀ hpos]
      have : (2 : ℝ) ^ (k + l + 6) ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hkl
      rw [pow_add] at this
      nlinarith
    · right
      push Not at hkl
      have hup : k + l ≤ M + 2 := by
        rcases le_total 2 (M - k) with h | h
        · rw [hm₂, max_eq_right h] at hlm; omega
        · rw [hm₂, max_eq_left h] at hlm; omega
      have h1' : (2 : ℝ) ^ (k + l) ≤ 4 * 2 ^ M := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hup
        rw [pow_add (2 : ℝ) M 2] at this; linarith
      have h2' : 2 * (2 : ℝ) ^ M ≤ 64 * 2 ^ (k + l) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show M + 1 ≤ k + l + 6 by omega)
        rw [pow_succ (2 : ℝ) M, pow_add (2 : ℝ) (k + l) 6] at this; linarith
      have hr0 : 0 ≤ r := by positivity
      refine ⟨?_, ?_, by omega⟩
      · rw [← one_div, le_div_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_left h1' hr0]
      · rw [← one_div, div_lt_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_left h2' hr0]
  have hB : ∀ c c', (c = c₁ ∨ c = c₂) → (c' = c₁' ∨ c' = c₂') →
      ‖∫ p : ℝ × ℝ, ((P (c + 4 / 2 ^ k * p.1) * θ p.1 * (Q (c' + 4 / 2 ^ l * p.2) * θ p.2) : ℝ) :
          ℂ) * E (c + 4 / 2 ^ k * p.1) (c' + 4 / 2 ^ l * p.2)‖ ≤
        ((2 : ℝ) ^ k * 2 ^ l) * (Cm * W) := by
    intro c c' hc hc'
    have hcc : (k = 1 ∧ (c = 0 ∨ c = π)) ∨ (2 ≤ k ∧ (c = π / 2 ∨ c = 3 * π / 2)) := by
      rcases hc with rfl | rfl
      · exact hc₁
      · exact hc₂
    have hcc' : (l = 1 ∧ (c' = 0 ∨ c' = π)) ∨ (2 ≤ l ∧ (c' = π / 2 ∨ c' = 3 * π / 2)) := by
      rcases hc' with rfl | rfl
      · exact hc₁'
      · exact hc₂'
    have hFG : ∀ X Z, 4 * Real.cos (c + 4 / 2 ^ k * X) * Real.cos (c' + 4 / 2 ^ l * Z) =
        ((2 : ℝ) ^ k * 2 ^ l)⁻¹ * (2 * kernelPlane_amp k c X * (2 * kernelPlane_amp l c' Z)) := by
      intro X Z
      simp only [kernelPlane_amp]
      field_simp
      ring
    set D : ℝ := max |4 / 2 ^ k * (j : ℝ)| |4 / 2 ^ l * (n : ℝ)| with hD
    have hD0 : 0 ≤ D := le_max_of_le_left (abs_nonneg _)
    have hw : (2 : ℝ) ^ (max (Nat.log 2 (j.natAbs + 1) - k) (Nat.log 2 (n.natAbs + 1) - l)) ≤
        1 + D := by
      rcases le_total (Nat.log 2 (j.natAbs + 1) - k) (Nat.log 2 (n.natAbs + 1) - l) with h | h
      · rw [max_eq_right h]
        exact (kernelPlane_pow_le n l).trans (by gcongr; exact le_max_right _ _)
      · rw [max_eq_left h]
        exact (kernelPlane_pow_le j k).trans (by gcongr; exact le_max_left _ _)
    have hHW := kernelPlane_H_le_weight (kernelRatio z) D hR1 hD0 _ hw
    calc _ = (((2 : ℝ) ^ k * 2 ^ l)⁻¹)⁻¹ * ‖∫ p : ℝ × ℝ,
          Complex.exp (Complex.I * ((4 / 2 ^ k * (j : ℝ) * p.1 + 4 / 2 ^ l * (n : ℝ) * p.2 : ℝ) :
            ℂ)) * ((kernelPlane_cutoff ψ k M (kernelPlane_amp k c p.1) * θ p.1 *
              (kernelPlane_cutoff ψ l m₂ (kernelPlane_amp l c' p.2) * θ p.2) : ℝ) : ℂ) /
            (((2 * kernelPlane_amp k c p.1 * (2 * kernelPlane_amp l c' p.2) : ℝ) : ℂ) -
              z / ((((2 : ℝ) ^ k * 2 ^ l)⁻¹ : ℝ) : ℂ))‖ :=
          kernelPlane_chart_eq (j : ℝ) (n : ℝ) z (by positivity) c (4 / 2 ^ k) c' (4 / 2 ^ l)
            (fun X => P (c + 4 / 2 ^ k * X) * θ X) (fun Z => Q (c' + 4 / 2 ^ l * Z) * θ Z)
            (fun X => 2 * kernelPlane_amp k c X) (fun Z => 2 * kernelPlane_amp l c' Z) hFG
      _ ≤ ((2 : ℝ) ^ k * 2 ^ l) * (Cm * ((1 + D) ^ (-(2 : ℝ)) + (1 + D) ^ (-(1 / 2 : ℝ)) *
            (1 + D / (64 * kernelRatio z)) ^ (-(2 : ℝ)))) := by
          rw [inv_inv]
          gcongr
          exact hcore k l M m₂ c c' z _ _ hcc hcc' hz hcase
      _ ≤ ((2 : ℝ) ^ k * 2 ^ l) * (Cm * W) := by gcongr
  refine (kernelPlane_piece_le hθ.continuous hθ0 hPc hQc hEc hPp hQp hEu hEv
    (by positivity : (0 : ℝ) < 4 / 2 ^ k) h1 h2 (by positivity : (0 : ℝ) < 4 / 2 ^ l) h1' h2'
    hB).trans (le_of_eq ?_)
  field_simp
  ring

/-- Inserting two partitions of unity `Σ_k P_k(u) = 1` and `Σ_l Q_{k,l}(v) = 1` into a double
integral over one period. -/
private theorem kernelPlane_expand (P : ℕ → ℝ → ℝ) (Q : ℕ → ℕ → ℝ → ℝ) (E : ℝ → ℝ → ℂ)
    (S₁ : Finset ℕ) (S₂ : ℕ → Finset ℕ) (hP : ∀ k, Continuous (P k))
    (hQ : ∀ k l, Continuous (Q k l)) (hE : Continuous fun p : ℝ × ℝ => E p.1 p.2)
    (hP1 : ∀ u, ∑ k ∈ S₁, P k u = 1) (hQ1 : ∀ k ∈ S₁, ∀ v, ∑ l ∈ S₂ k, Q k l v = 1) :
    ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, E u v =
      ∑ k ∈ S₁, ∑ l ∈ S₂ k, ∫ u in (0 : ℝ)..2 * π,
        (P k u : ℂ) * ∫ v in (0 : ℝ)..2 * π, (Q k l v : ℂ) * E u v := by
  have hpar : ∀ g : ℝ → ℂ, Continuous g →
      Continuous fun u => ∫ v in (0 : ℝ)..2 * π, g v * E u v := fun g hg =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => g v * E u v) ((hg.comp continuous_snd).mul hE) 0 (2 * π)
  have hEu : ∀ u, Continuous (E u) := fun u => hE.comp (Continuous.prodMk_right u)
  have hK0 : Continuous fun u => ∫ v in (0 : ℝ)..2 * π, E u v := by
    have := hpar (fun _ => 1) continuous_const
    simpa using this
  have hc : ∀ (f : ℝ → ℝ), Continuous f → Continuous fun x => (f x : ℂ) :=
    fun f hf => Complex.continuous_ofReal.comp hf
  have step1 : ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, E u v =
      ∑ k ∈ S₁, ∫ u in (0 : ℝ)..2 * π, (P k u : ℂ) * ∫ v in (0 : ℝ)..2 * π, E u v := by
    rw [← intervalIntegral.integral_finsetSum
      (f := fun k u => (P k u : ℂ) * ∫ v in (0 : ℝ)..2 * π, E u v) (fun k _ =>
      ((hc _ (hP k)).mul hK0).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hP1 u, Complex.ofReal_one, one_mul]
  rw [step1]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hin : ∀ u, ∫ v in (0 : ℝ)..2 * π, E u v =
      ∑ l ∈ S₂ k, ∫ v in (0 : ℝ)..2 * π, (Q k l v : ℂ) * E u v := by
    intro u
    rw [← intervalIntegral.integral_finsetSum (f := fun l v => (Q k l v : ℂ) * E u v) (fun l _ =>
      ((hc _ (hQ k l)).mul (hEu u)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hQ1 k hk v, Complex.ofReal_one, one_mul]
  simp_rw [hin, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum
    (f := fun l u => (P k u : ℂ) * ∫ v in (0 : ℝ)..2 * π, (Q k l v : ℂ) * E u v) (fun l _ =>
    ((hc _ (hP k)).mul (hpar _ (hc _ (hQ k l)))).intervalIntegrable _ _)]

/-! ### The pointwise bound -/

/-- (12.3) [fr:point] on the plane: `|F^∞(y)| ≤ C·Π(𝓡, η⟨j⟩⟨n⟩)`, `j = y₁ + y₂`,
`n = y₁ − y₂`, for `0 < η` and `|α| + η ≤ r₀`. -/
theorem planeKernel_point : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ z : ℂ, 0 < z.im → |z.re| + z.im ≤ r₀ → ∀ y : ℤ × ℤ,
      ‖planeKernel z y‖ ≤ C * kernelProfile (kernelRatio z)
        (z.im * ((1 + |y.1 + y.2| : ℤ) : ℝ) * ((1 + |y.1 - y.2| : ℤ) : ℝ)) := by
  obtain ⟨ψ, hψ, hψ1, hψ0⟩ := kernelPlane_bump 1 2 one_pos one_lt_two
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := kernelPlane_bump (4 / 5) (9 / 10) (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp, hpiece⟩ := kernelPlane_piece_bound hψ hθ hψ1 hψ0 hθ1 hθ0
  obtain ⟨Cs, hCs, hsum⟩ := kernelPlane_sum_profile
  refine ⟨1 / 512, Cp * Cs, by norm_num, by positivity, fun z hz hr y => ?_⟩
  set r : ℝ := |z.re| + z.im with hrdef
  have hr0 : 0 < r := by positivity
  -- the dyadic scale `2^{−M}` of `|α| + η`
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near (x := 1 / r) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hr0]; linarith) one_lt_two
  have hrM1 : r * 2 ^ M ≤ 1 := by
    rw [le_div_iff₀ hr0] at hM1; linarith
  have hrM2 : 1 < 2 * r * 2 ^ M := by
    rw [div_lt_iff₀ hr0, pow_succ] at hM2; linarith
  have hM : 8 ≤ M := by
    by_contra h
    push Not at h
    have h1 : (2 : ℝ) ^ (M + 1) ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (512 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
    linarith [hM2.trans_le h1]
  have hR1 := kernelPlane_ratio_ge_one z hz
  -- the frequency scales
  set J : ℕ := (y.1 + y.2).natAbs + 1 with hJ
  set N : ℕ := (y.1 - y.2).natAbs + 1 with hN
  set a := Nat.log 2 J with ha
  set b := Nat.log 2 N with hb
  have hJc : ((1 + |y.1 + y.2| : ℤ) : ℝ) = (J : ℝ) := by
    rw [hJ]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring
  have hNc : ((1 + |y.1 - y.2| : ℤ) : ℝ) = (N : ℝ) := by
    rw [hN]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring
  rw [hJc, hNc]
  -- the partition of the period square
  set E : ℝ → ℝ → ℂ := fun u v =>
    Complex.exp (Complex.I * ((u * (y.1 + y.2 : ℤ) + v * (y.1 - y.2 : ℤ) : ℝ) : ℂ)) *
      (((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z)⁻¹ with hE
  have hne : ∀ u v : ℝ, ((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z ≠ 0 := fun u v h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hEc : Continuous fun p : ℝ × ℝ => E p.1 p.2 := by
    simp only [hE]
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun p => hne p.1 p.2)
  have hexp : ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, E u v =
      ∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (max 2 (M - k)), ∫ u in (0 : ℝ)..2 * π,
        ((kernelPlane_cutoff ψ k M (2 ^ k * Real.cos u) : ℝ) : ℂ) * ∫ v in (0 : ℝ)..2 * π,
          ((kernelPlane_cutoff ψ l (max 2 (M - k)) (2 ^ l * Real.cos v) : ℝ) : ℂ) * E u v :=
    kernelPlane_expand (fun k u => kernelPlane_cutoff ψ k M (2 ^ k * Real.cos u))
      (fun k l v => kernelPlane_cutoff ψ l (max 2 (M - k)) (2 ^ l * Real.cos v)) E
      (Finset.Icc 1 M) (fun k => Finset.Icc 1 (max 2 (M - k)))
      (fun k => (kernelPlane_atom_continuous hψ.continuous k M).comp
        (continuous_const.mul Real.continuous_cos))
      (fun k l => (kernelPlane_atom_continuous hψ.continuous l _).comp
        (continuous_const.mul Real.continuous_cos)) hEc
      (fun u => kernelPlane_atom_sum ψ M (by omega) (Real.cos u))
      (fun k _ v => kernelPlane_atom_sum ψ _ (le_trans (by norm_num) (le_max_left 2 (M - k)))
        (Real.cos v))
  rw [planeKernel_eq_cover z hz y]
  rw [show (∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π,
      Complex.exp (Complex.I * ((u * (y.1 + y.2 : ℤ) + v * (y.1 - y.2 : ℤ) : ℝ) : ℂ)) *
        (((4 * Real.cos u * Real.cos v : ℝ) : ℂ) - z)⁻¹) =
      ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π, E u v from rfl, hexp]
  -- the weight of each piece
  set G := kernelPlane_weight (kernelRatio z)
  have hG0 : ∀ w, 0 ≤ G w := kernelPlane_weight_nonneg _ hR1
  have hnorm : ‖((2 * π : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_two]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  set K := M + 2 with hK
  set Tri := (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => p.1 + p.2 ≤ K)
  have hpieces : ‖∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (max 2 (M - k)),
      ∫ u in (0 : ℝ)..2 * π, ((kernelPlane_cutoff ψ k M (2 ^ k * Real.cos u) : ℝ) : ℂ) *
        ∫ v in (0 : ℝ)..2 * π,
          ((kernelPlane_cutoff ψ l (max 2 (M - k)) (2 ^ l * Real.cos v) : ℝ) : ℂ) * E u v‖ ≤
      Cp * ∑ p ∈ Tri, G (max (a - p.1) (b - p.2)) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (max 2 (M - k)),
          Cp * G (max (a - k) (b - l)) := by
          refine Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun l hl => ?_)
          rw [Finset.mem_Icc] at hk hl
          exact hpiece z (y.1 + y.2) (y.1 - y.2) M k l hz hne hM hrM1 hrM2 hk.1 hk.2 hl.1 hl.2
      _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if k + l ≤ K then Cp * G (max (a - k) (b - l)) else 0 := by
          have hnn : ∀ k l, 0 ≤ if k + l ≤ K then Cp * G (max (a - k) (b - l)) else 0 :=
            fun k l => by split_ifs <;> [exact mul_nonneg hCp.le (hG0 _); exact le_refl 0]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc 1 M)
            (t := Finset.range (K + 1)) (fun k hk => by
              rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
            (fun k _ _ => Finset.sum_nonneg fun l _ => hnn k l)).trans' ?_
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          calc ∑ l ∈ Finset.Icc 1 (max 2 (M - k)), Cp * G (max (a - k) (b - l))
              = ∑ l ∈ Finset.Icc 1 (max 2 (M - k)),
                  if k + l ≤ K then Cp * G (max (a - k) (b - l)) else 0 := by
                refine Finset.sum_congr rfl fun l hl => ?_
                rw [Finset.mem_Icc] at hl
                have : k + l ≤ K := by
                  rcases le_total 2 (M - k) with h | h
                  · rw [max_eq_right h] at hl; omega
                  · rw [max_eq_left h] at hl; omega
                simp only [this, ↓reduceIte]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
                  rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]
                  rcases le_total 2 (M - k) with h | h
                  · rw [max_eq_right h] at hl; omega
                  · rw [max_eq_left h] at hl; omega)
                (fun l _ _ => hnn k l)
      _ = Cp * ∑ p ∈ Tri, G (max (a - p.1) (b - p.2)) := by
          rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp
  -- the comparison of the dyadic sum with the profile
  have hJ1 : 1 ≤ J := by omega
  have hN1 : 1 ≤ N := by omega
  have hJa : (2 : ℝ) ^ a ≤ J := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hJa' : (J : ℝ) < 2 ^ (a + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) J
  have hNb : (2 : ℝ) ^ b ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hNb' : (N : ℝ) < 2 ^ (b + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hRt : kernelRatio z * (z.im * (J : ℝ) * (N : ℝ)) = r * J * N := by
    unfold kernelRatio; field_simp; rfl
  have ht : 0 < z.im * (J : ℝ) * (N : ℝ) := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    positivity
  have h2K : (2 : ℝ) ^ K = 4 * 2 ^ M := by rw [hK, pow_add]; ring
  have hab : (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  have hlo : 2 * (2 : ℝ) ^ (a + b) < kernelRatio z * (z.im * (J : ℝ) * (N : ℝ)) * 2 ^ K := by
    rw [hRt, h2K, hab]
    have h1 : (2 : ℝ) ^ a * 2 ^ b ≤ J * N := mul_le_mul hJa hNb (by positivity) (by positivity)
    have hJN : (0 : ℝ) < J * N := by positivity
    nlinarith
  have hhi : kernelRatio z * (z.im * (J : ℝ) * (N : ℝ)) * 2 ^ K < 16 * 2 ^ (a + b) := by
    rw [hRt, h2K, hab]
    have h1 : (J : ℝ) * N < 2 ^ (a + 1) * 2 ^ (b + 1) :=
      mul_lt_mul'' hJa' hNb' (by positivity) (by positivity)
    rw [pow_succ, pow_succ] at h1
    have hJN : (0 : ℝ) < J * N := by positivity
    nlinarith
  have hfinal := (kernelPlane_tri_sum G hG0 K a b).trans
    (hsum (kernelRatio z) _ K a b hR1 ht hlo hhi)
  calc ‖((2 * π : ℂ) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 (max 2 (M - k)),
        ∫ u in (0 : ℝ)..2 * π, ((kernelPlane_cutoff ψ k M (2 ^ k * Real.cos u) : ℝ) : ℂ) *
          ∫ v in (0 : ℝ)..2 * π,
            ((kernelPlane_cutoff ψ l (max 2 (M - k)) (2 ^ l * Real.cos v) : ℝ) : ℂ) * E u v‖
      ≤ 1 * (Cp * ∑ p ∈ Tri, G (max (a - p.1) (b - p.2))) := by
        rw [norm_mul]; gcongr
    _ ≤ Cp * (Cs * kernelProfile (kernelRatio z) (z.im * (J : ℝ) * (N : ℝ))) := by
        rw [one_mul]; gcongr
    _ = Cp * Cs * kernelProfile (kernelRatio z) (z.im * (J : ℝ) * (N : ℝ)) := by ring

end Anderson2D.Free
