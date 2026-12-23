module

public import Anderson2D.MainDefs
public import Anderson2D.Transmission.Params
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Real.Sign

/-!
# The carrier of the resonant profile, §37.4.2

The carrier `s_j = sin(kj + α)`, the cumulative function `g` with (37.12), and the choice of the
phase with absolute constants.
-/

@[expose] public section

open Matrix Filter MeasureTheory

noncomputable section

namespace Anderson2D.Transmission.Resonant

/-- The carrier `s_j = sin(kj + α)` with `k = arccos(E/4)`, §37.4.2. -/
def carrier (E α : ℝ) (j : ℤ) : ℝ := Real.sin (Real.arccos (E / 4) * j + α)

/-- `g` of §37.4.2: `g(0) = 0`, `g(j+1) - g(j) = sgn(j + 1/2) s_j² s_{j+1}²`. -/
def carrierG (E α : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then ∑ i ∈ Finset.range j.toNat, carrier E α i ^ 2 * carrier E α (i + 1) ^ 2
  else ∑ i ∈ Finset.range j.natAbs, carrier E α (-(i : ℤ) - 1) ^ 2 * carrier E α (-(i : ℤ)) ^ 2

/-- The phase conditions of §37.4.2 on the window `|α - π/4| ≤ π/32`. -/
def GoodPhase (c₁ c₀ : ℝ) (L : ℕ) (E α : ℝ) : Prop :=
  |α - Real.pi / 4| ≤ Real.pi / 32 ∧
    (∀ j : ℤ, |j| ≤ 2 * L + 2 → c₁ / L ≤ |carrier E α j|) ∧
    c₀ ≤ |carrier E α (-1)| ∧ c₀ ≤ |carrier E α 1|

/-! ### Elementary trigonometric estimates -/

/-- Jordan's inequality in absolute value: `(2/π)|y| ≤ |sin y|` for `|y| ≤ π/2`. -/
private theorem carrier_jordan (y : ℝ) (hy : |y| ≤ Real.pi / 2) :
    2 / Real.pi * |y| ≤ |Real.sin y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin h hy
  · rw [abs_of_nonpos h] at hy ⊢
    rw [← abs_neg (Real.sin y), ← Real.sin_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin (by linarith) hy

/-- Every real `t` lies within `(π/2)|sin t|` of an integer multiple of `π`. -/
private theorem carrier_near_int (t : ℝ) :
    ∃ m : ℤ, |t - m * Real.pi| ≤ Real.pi / 2 * |Real.sin t| := by
  have hpi := Real.pi_pos
  refine ⟨round (t / Real.pi), ?_⟩
  set m : ℤ := round (t / Real.pi) with hm
  have hy1 : |t - m * Real.pi| ≤ Real.pi / 2 := by
    have h := abs_sub_round (t / Real.pi)
    have h2 : t - m * Real.pi = Real.pi * (t / Real.pi - m) := by field_simp
    rw [h2, abs_mul, abs_of_pos hpi]
    nlinarith
  have hsin : |Real.sin (t - m * Real.pi)| = |Real.sin t| := by
    have h := Real.sin_add_int_mul_pi (t - m * Real.pi) m
    rw [sub_add_cancel] at h
    rw [h, abs_mul]
    simp
  have hj := carrier_jordan _ hy1
  rw [hsin] at hj
  have h3 : |t - m * Real.pi| = Real.pi / 2 * (2 / Real.pi * |t - m * Real.pi|) := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- The points of a window of length `π/16` where `|sin(θ + α)| < δ`, `δ ≤ 1/2`, have diameter
at most `πδ`, hence measure at most `πδ`. -/
private theorem carrier_bad_volume (θ δ a b : ℝ) (hδ : δ ≤ 1 / 2)
    (hab : b - a ≤ Real.pi / 16) :
    volume {α : ℝ | α ∈ Set.Icc a b ∧ |Real.sin (θ + α)| < δ} ≤
      ENNReal.ofReal (Real.pi * δ) := by
  have hpi := Real.pi_pos
  refine (Real.volume_le_diam _).trans ?_
  refine Metric.ediam_le (fun x hx y hy => ?_)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨⟨hxa, hxb⟩, hxs⟩ := hx
  obtain ⟨⟨hya, hyb⟩, hys⟩ := hy
  obtain ⟨mx, hmx⟩ := carrier_near_int (θ + x)
  obtain ⟨my, hmy⟩ := carrier_near_int (θ + y)
  have hx1 : |θ + x - mx * Real.pi| ≤ Real.pi / 2 * δ :=
    hmx.trans (mul_le_mul_of_nonneg_left hxs.le (by positivity))
  have hy1 : |θ + y - my * Real.pi| ≤ Real.pi / 2 * δ :=
    hmy.trans (mul_le_mul_of_nonneg_left hys.le (by positivity))
  have hxy : |x - y| ≤ Real.pi / 16 := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_le] at hx1 hy1 hxy
  by_cases hm : mx = my
  · subst hm
    rw [abs_le]; constructor <;> nlinarith
  · exfalso
    have h1 : (1 : ℝ) ≤ |(mx : ℝ) - my| := by
      have := Int.one_le_abs (sub_ne_zero.mpr hm)
      exact_mod_cast this
    have hδ' : Real.pi / 2 * δ ≤ Real.pi / 4 := by nlinarith
    rcases le_abs.mp h1 with h | h
    · nlinarith
    · nlinarith

/-- Choice of phase, §37.4.2, with absolute constants `c₁ = 1/200`, `c₀ = 1/100`. -/
theorem carrier_phase (L : ℕ) (hL : 2 ≤ L) (E : ℝ) :
    ∃ α : ℝ, GoodPhase (1 / 200) (1 / 100) L E α := by
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set k : ℝ := Real.arccos (E / 4) with hk
  set W : Set ℝ := Set.Icc (Real.pi / 4 - Real.pi / 32) (Real.pi / 4 + Real.pi / 32) with hW
  set T : Finset ℤ := Finset.Icc (-(2 * (L : ℤ) + 2)) (2 * L + 2) with hT
  set bad : ℤ → ℝ → Set ℝ := fun j δ => {α | α ∈ W ∧ |Real.sin (k * j + α)| < δ} with hbad
  have hsub : W ⊆ (⋃ j ∈ T, bad j (1 / 200 / L)) ∪ bad (-1) (1 / 100) ∪ bad 1 (1 / 100) := by
    intro α hα
    have hwin : |α - Real.pi / 4| ≤ Real.pi / 32 := by
      rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
    by_contra hnot
    refine hcon α ⟨hwin, fun j hj => ?_, ?_, ?_⟩
    · by_contra h
      push Not at h
      apply hnot
      left; left
      simp only [Set.mem_iUnion]
      refine ⟨j, ?_, hα, h⟩
      rw [hT, Finset.mem_Icc]
      rw [abs_le] at hj
      exact hj
    · by_contra h
      push Not at h
      apply hnot
      left; right
      exact ⟨hα, h⟩
    · by_contra h
      push Not at h
      apply hnot
      right
      exact ⟨hα, h⟩
  have hvolW : volume W = ENNReal.ofReal (Real.pi / 16) := by
    rw [hW, Real.volume_Icc]; congr 1; ring
  have hb : ∀ (j : ℤ) (δ : ℝ), δ ≤ 1 / 2 →
      volume (bad j δ) ≤ ENNReal.ofReal (Real.pi * δ) := fun j δ hδ =>
    carrier_bad_volume (k * j) δ _ _ hδ (by linarith)
  have hδ1 : (1 : ℝ) / 200 / L ≤ 1 / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcard : T.card = 4 * L + 5 := by
    rw [hT, Int.card_Icc]; omega
  have hmeas : volume W ≤ ENNReal.ofReal ((4 * L + 5 : ℝ) * (Real.pi * (1 / 200 / L)) +
      Real.pi * (1 / 100) + Real.pi * (1 / 100)) := by
    calc volume W
        ≤ volume ((⋃ j ∈ T, bad j (1 / 200 / L)) ∪ bad (-1) (1 / 100) ∪ bad 1 (1 / 100)) :=
          measure_mono hsub
      _ ≤ volume ((⋃ j ∈ T, bad j (1 / 200 / L)) ∪ bad (-1) (1 / 100)) +
            volume (bad 1 (1 / 100)) := measure_union_le _ _
      _ ≤ volume (⋃ j ∈ T, bad j (1 / 200 / L)) + volume (bad (-1) (1 / 100)) +
            volume (bad 1 (1 / 100)) := by gcongr; exact measure_union_le _ _
      _ ≤ (∑ j ∈ T, volume (bad j (1 / 200 / L))) + volume (bad (-1) (1 / 100)) +
            volume (bad 1 (1 / 100)) := by gcongr; exact measure_biUnion_finset_le _ _
      _ ≤ (∑ j ∈ T, ENNReal.ofReal (Real.pi * (1 / 200 / L))) +
            ENNReal.ofReal (Real.pi * (1 / 100)) + ENNReal.ofReal (Real.pi * (1 / 100)) := by
          gcongr with j hj
          · exact hb _ _ hδ1
          · exact hb _ _ (by norm_num)
          · exact hb _ _ (by norm_num)
      _ = ENNReal.ofReal ((4 * L + 5 : ℝ) * (Real.pi * (1 / 200 / L)) +
            Real.pi * (1 / 100) + Real.pi * (1 / 100)) := by
          have hc : ((4 * L + 5 : ℕ) : ENNReal) = ENNReal.ofReal (4 * L + 5) := by
            rw [show (4 * (L : ℝ) + 5) = ((4 * L + 5 : ℕ) : ℝ) by push_cast; ring,
              ENNReal.ofReal_natCast]
          rw [Finset.sum_const, hcard, nsmul_eq_mul, hc,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hvolW, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
  have hLpos : (0 : ℝ) < L := by linarith
  have h1 : (4 * L + 5 : ℝ) * (1 / 200 / L) ≤ 13 / 400 := by
    rw [div_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

/-! ### The cumulative function `g` along a ray -/

/-- The partial sum `∑_{i<n} s_i² s_{i+1}²` for the carrier `s_j = sin(kj + α)`: the value of `g`
of §37.4.2 on the positive ray, and, with `k` replaced by `-k`, on the negative ray. -/
def carrier_ray (k α : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.sin (k * i + α) ^ 2 * Real.sin (k * (i + 1) + α) ^ 2

private theorem carrier_ray_nonneg (k α : ℝ) (n : ℕ) : 0 ≤ carrier_ray k α n :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem carrier_ray_le (k α : ℝ) (n : ℕ) : carrier_ray k α n ≤ n := by
  unfold carrier_ray
  calc ∑ i ∈ Finset.range n, Real.sin (k * i + α) ^ 2 * Real.sin (k * (i + 1) + α) ^ 2
      ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := Real.sin_sq_le_one (k * i + α)
        have h2 := Real.sin_sq_le_one (k * (i + 1) + α)
        have h3 := sq_nonneg (Real.sin (k * i + α))
        have h4 := sq_nonneg (Real.sin (k * (i + 1) + α))
        nlinarith
    _ = n := by simp

private theorem carrier_ray_mono (k α : ℝ) {m n : ℕ} (h : m ≤ n) :
    carrier_ray k α m ≤ carrier_ray k α n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

/-- Product-to-sum: `s_i s_{i+1} = (cos k - cos ψ_i)/2` with `ψ_i = 2α + (2i+1)k`. -/
private theorem carrier_ray_term (k α : ℝ) (i : ℕ) :
    Real.sin (k * i + α) ^ 2 * Real.sin (k * (i + 1) + α) ^ 2 =
      (Real.cos k - Real.cos (2 * α + (2 * i + 1) * k)) ^ 2 / 4 := by
  have h1 : Real.cos k = Real.cos (k * (i + 1) + α) * Real.cos (k * i + α) +
      Real.sin (k * (i + 1) + α) * Real.sin (k * i + α) := by
    rw [← Real.cos_sub]; congr 1; ring
  have h2 : Real.cos (2 * α + (2 * i + 1) * k) = Real.cos (k * (i + 1) + α) *
      Real.cos (k * i + α) - Real.sin (k * (i + 1) + α) * Real.sin (k * i + α) := by
    rw [← Real.cos_add]; congr 1; ring
  rw [h1, h2]; ring

/-- Telescoping sum of the first harmonic. -/
private theorem carrier_sum_cos (k α : ℝ) (n : ℕ) :
    2 * Real.sin k * ∑ i ∈ Finset.range n, Real.cos (2 * α + (2 * i + 1) * k) =
      Real.sin (2 * α + 2 * n * k) - Real.sin (2 * α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.sin (2 * α + 2 * ((n + 1 : ℕ) : ℝ) * k) =
        Real.sin ((2 * α + (2 * n + 1) * k) + k) := by
      congr 1; push_cast; ring
    have h2 : Real.sin (2 * α + 2 * (n : ℝ) * k) =
        Real.sin ((2 * α + (2 * n + 1) * k) - k) := by
      congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

/-- Telescoping sum of the second harmonic. -/
private theorem carrier_sum_cos2 (k α : ℝ) (n : ℕ) :
    2 * Real.sin (2 * k) * ∑ i ∈ Finset.range n, Real.cos (2 * (2 * α + (2 * i + 1) * k)) =
      Real.sin (4 * α + 4 * n * k) - Real.sin (4 * α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.sin (4 * α + 4 * ((n + 1 : ℕ) : ℝ) * k) =
        Real.sin (2 * (2 * α + (2 * n + 1) * k) + 2 * k) := by
      congr 1; push_cast; ring
    have h2 : Real.sin (4 * α + 4 * (n : ℝ) * k) =
        Real.sin (2 * (2 * α + (2 * n + 1) * k) - 2 * k) := by
      congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

/-- The block inequality: `4 g ≥ ∑ cos² ψ_i - 2/σ`, written with the second harmonic. -/
private theorem carrier_ray_block (σ k α : ℝ) (hσ : 0 < σ) (hsk : σ ≤ |Real.sin k|) (n : ℕ) :
    n / 2 + (∑ i ∈ Finset.range n, Real.cos (2 * (2 * α + (2 * i + 1) * k))) / 2 - 2 / σ ≤
      4 * carrier_ray k α n := by
  set S1 := ∑ i ∈ Finset.range n, Real.cos (2 * α + (2 * i + 1) * k) with hS1
  set S2 := ∑ i ∈ Finset.range n, Real.cos (2 * (2 * α + (2 * i + 1) * k)) with hS2
  have hS1b : |S1| ≤ 1 / σ := by
    rw [le_div_iff₀ hσ]
    have e := carrier_sum_cos k α n
    have h2 : |2 * Real.sin k * S1| ≤ 2 := by
      rw [← hS1] at e
      rw [e]
      have := Real.abs_sin_le_one (2 * α + 2 * n * k)
      have := Real.abs_sin_le_one (2 * α)
      calc |Real.sin (2 * α + 2 * n * k) - Real.sin (2 * α)|
          ≤ |Real.sin (2 * α + 2 * n * k)| + |Real.sin (2 * α)| := abs_sub _ _
        _ ≤ 2 := by linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 : σ * |S1| ≤ |Real.sin k| * |S1| := mul_le_mul_of_nonneg_right hsk (abs_nonneg _)
    nlinarith
  have hcosS1 : 2 * Real.cos k * S1 ≤ 2 / σ := by
    have h1 : Real.cos k * S1 ≤ |S1| := by
      calc Real.cos k * S1 ≤ |Real.cos k * S1| := le_abs_self _
        _ = |Real.cos k| * |S1| := abs_mul _ _
        _ ≤ 1 * |S1| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one k) (abs_nonneg _)
        _ = |S1| := one_mul _
    calc 2 * Real.cos k * S1 = 2 * (Real.cos k * S1) := by ring
      _ ≤ 2 * (1 / σ) := by linarith
      _ = 2 / σ := by ring
  have hsum : ∑ i ∈ Finset.range n, (Real.cos k - Real.cos (2 * α + (2 * i + 1) * k)) ^ 2 =
      4 * carrier_ray k α n := by
    unfold carrier_ray
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [carrier_ray_term]; ring
  have hkey : ∀ i ∈ Finset.range n, (1 / 2 + Real.cos (2 * (2 * α + (2 * i + 1) * k)) / 2) -
      2 * Real.cos k * Real.cos (2 * α + (2 * i + 1) * k) ≤
      (Real.cos k - Real.cos (2 * α + (2 * i + 1) * k)) ^ 2 := by
    intro i _
    have := Real.cos_sq (2 * α + (2 * i + 1) * k)
    nlinarith [sq_nonneg (Real.cos k)]
  have hlow := Finset.sum_le_sum hkey
  rw [hsum] at hlow
  have hexp : ∑ i ∈ Finset.range n, ((1 / 2 + Real.cos (2 * (2 * α + (2 * i + 1) * k)) / 2) -
      2 * Real.cos k * Real.cos (2 * α + (2 * i + 1) * k)) =
        n / 2 + S2 / 2 - 2 * Real.cos k * S1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← hS1, ← hS2]
    ring
  rw [hexp] at hlow
  linarith

/-- Near `k ≡ π/2 (mod π)`, with `α` in the window, the second harmonic of `ψ_i` is nonnegative
as long as `(2i+1)|cos k| ≤ 3/8`. -/
private theorem carrier_cos_two_psi_nonneg (k α : ℝ) (hα : |α - Real.pi / 4| ≤ Real.pi / 32)
    (i : ℕ) (h : (2 * i + 1) * |Real.cos k| ≤ 3 / 8) :
    0 ≤ Real.cos (2 * (2 * α + (2 * i + 1) * k)) := by
  have hpi := Real.pi_pos
  set r : ℤ := round ((k - Real.pi / 2) / Real.pi) with hr
  set Δ : ℝ := k - Real.pi / 2 - r * Real.pi with hΔ
  have hΔ1 : |Δ| ≤ Real.pi / 2 := by
    have h1 := abs_sub_round ((k - Real.pi / 2) / Real.pi)
    have h2 : Δ = Real.pi * ((k - Real.pi / 2) / Real.pi - r) := by rw [hΔ]; field_simp
    rw [h2, abs_mul, abs_of_pos hpi]; nlinarith
  have hcosk : |Real.cos k| = |Real.sin Δ| := by
    have h1 : k = (Δ + Real.pi / 2) + r * Real.pi := by rw [hΔ]; ring
    rw [h1, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_neg]
    simp
  have hjor := carrier_jordan Δ hΔ1
  have hΔb : |Δ| ≤ Real.pi / 2 * |Real.cos k| := by
    rw [hcosk]
    calc |Δ| = Real.pi / 2 * (2 / Real.pi * |Δ|) := by field_simp
      _ ≤ Real.pi / 2 * |Real.sin Δ| := mul_le_mul_of_nonneg_left hjor (by positivity)
  have hd : 0 ≤ 2 * (2 * (i : ℝ) + 1) := by positivity
  have h3 : |2 * (2 * (i : ℝ) + 1) * Δ| ≤ 3 * Real.pi / 8 := by
    rw [abs_mul, abs_of_nonneg hd]
    calc 2 * (2 * (i : ℝ) + 1) * |Δ|
        ≤ 2 * (2 * (i : ℝ) + 1) * (Real.pi / 2 * |Real.cos k|) :=
          mul_le_mul_of_nonneg_left hΔb hd
      _ = Real.pi * ((2 * i + 1) * |Real.cos k|) := by ring
      _ ≤ Real.pi * (3 / 8) := mul_le_mul_of_nonneg_left h hpi.le
      _ = 3 * Real.pi / 8 := by ring
  have hx : |4 * α + 2 * (2 * (i : ℝ) + 1) * Δ - Real.pi| ≤ Real.pi / 2 := by
    have hα' := abs_le.mp hα
    have h3' := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith [hα'.1, hα'.2, h3'.1, h3'.2]
  have hid : 2 * (2 * α + (2 * i + 1) * k) = (4 * α + 2 * (2 * (i : ℝ) + 1) * Δ - Real.pi) +
      (((i : ℤ) + 1 + 2 * (i : ℤ) * r + r : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hΔ]; push_cast; ring
  rw [hid, Real.cos_add_int_mul_two_pi]
  have hx' := abs_le.mp hx
  exact Real.cos_nonneg_of_mem_Icc ⟨hx'.1, hx'.2⟩

/-- Away from `k ≡ π/2 (mod π)`: the second harmonic sum is at most `n/2`, so
`g ≥ n/16 - 1/(2σ)`. -/
private theorem carrier_ray_caseA (σ k α : ℝ) (hσ : 0 < σ) (hsk : σ ≤ |Real.sin k|) (n : ℕ)
    (h : 2 ≤ n * |Real.sin (2 * k)|) :
    n / 16 - 1 / (2 * σ) ≤ carrier_ray k α n := by
  have hb := carrier_ray_block σ k α hσ hsk n
  set S2 := ∑ i ∈ Finset.range n, Real.cos (2 * (2 * α + (2 * i + 1) * k)) with hS2
  have hS2b : |S2| ≤ n / 2 := by
    have e := carrier_sum_cos2 k α n
    have h2 : |2 * Real.sin (2 * k) * S2| ≤ 2 := by
      rw [← hS2] at e
      rw [e]
      have := Real.abs_sin_le_one (4 * α + 4 * n * k)
      have := Real.abs_sin_le_one (4 * α)
      calc |Real.sin (4 * α + 4 * n * k) - Real.sin (4 * α)|
          ≤ |Real.sin (4 * α + 4 * n * k)| + |Real.sin (4 * α)| := abs_sub _ _
        _ ≤ 2 := by linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 : |Real.sin (2 * k)| * |S2| ≤ 1 := by linarith
    have h4 := mul_nonneg (sub_nonneg.mpr h) (abs_nonneg S2)
    have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  have h6 := (abs_le.mp hS2b).1
  have h7 : 2 / σ = 4 * (1 / (2 * σ)) := by field_simp; norm_num
  linarith

/-- Near `k ≡ π/2 (mod π)`: `g ≥ σn/64 - 1/σ`, using the first `⌊σn/8⌋` edges. -/
private theorem carrier_ray_caseB (σ k α : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hsk : σ ≤ |Real.sin k|) (hα : |α - Real.pi / 4| ≤ Real.pi / 32) (n : ℕ)
    (h : n * |Real.sin (2 * k)| < 2) :
    σ * n / 64 - 1 / σ ≤ carrier_ray k α n := by
  set m : ℕ := ⌊σ * n / 8⌋₊ with hm
  have hm1 : (m : ℝ) ≤ σ * n / 8 := Nat.floor_le (by positivity)
  have hm2 : σ * n / 8 < m + 1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by
    have : (m : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast this
  have hcos : n * σ * |Real.cos k| < 1 := by
    have h2 : |Real.sin (2 * k)| = 2 * |Real.sin k| * |Real.cos k| := by
      rw [Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2] at h
    have h3 : n * σ * |Real.cos k| ≤ n * |Real.sin k| * |Real.cos k| := by
      gcongr
    nlinarith
  have hnn : 0 ≤ ∑ i ∈ Finset.range m, Real.cos (2 * (2 * α + (2 * i + 1) * k)) := by
    refine Finset.sum_nonneg fun i hi => carrier_cos_two_psi_nonneg k α hα i ?_
    have hi' : (i : ℝ) + 1 ≤ m := by
      have := Finset.mem_range.mp hi
      exact_mod_cast this
    have hle : 2 * (i : ℝ) + 1 ≤ σ * n / 4 := by linarith
    have h4 := mul_le_mul_of_nonneg_right hle (abs_nonneg (Real.cos k))
    nlinarith
  have hb := carrier_ray_block σ k α hσ0 hsk m
  have hmono := carrier_ray_mono k α hmn
  have h2σ : 2 / σ = 2 * (1 / σ) := by ring
  have h1σ : 1 ≤ 1 / σ := by rw [le_div_iff₀ hσ0]; linarith
  linarith

/-- The lower bound `g ≥ σn/64 - 1/σ` along a ray, uniformly in `|sin k| ≥ σ` and in the phase
window. -/
private theorem carrier_ray_lower (σ k α : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hsk : σ ≤ |Real.sin k|) (hα : |α - Real.pi / 4| ≤ Real.pi / 32) (n : ℕ) :
    σ * n / 64 - 1 / σ ≤ carrier_ray k α n := by
  by_cases h : 2 ≤ n * |Real.sin (2 * k)|
  · have h1 := carrier_ray_caseA σ k α hσ0 hsk n h
    have h2 : 1 / (2 * σ) ≤ 1 / σ := by
      apply one_div_le_one_div_of_le hσ0; linarith
    have h3 : σ * n / 64 ≤ n / 16 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    linarith
  · exact carrier_ray_caseB σ k α hσ0 hσ1 hsk hα n (not_le.mp h)

/-- The first edge contributes at least `c₀²/4`. -/
private theorem carrier_ray_first (k α c₀ : ℝ) (hα : |α - Real.pi / 4| ≤ Real.pi / 32)
    (hc0 : 0 ≤ c₀) (hc : c₀ ≤ |Real.sin (k + α)|) (n : ℕ) (hn : 1 ≤ n) :
    c₀ ^ 2 / 4 ≤ carrier_ray k α n := by
  have hpi := Real.pi_pos
  have hα' := abs_le.mp hα
  have hs : (1 : ℝ) / 2 ≤ Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h1 : carrier_ray k α 1 = Real.sin α ^ 2 * Real.sin (k + α) ^ 2 := by
    simp [carrier_ray]
  have h2 : c₀ ^ 2 ≤ Real.sin (k + α) ^ 2 := by
    rw [← sq_abs (Real.sin (k + α))]
    exact pow_le_pow_left₀ hc0 hc 2
  have h3 : (1 : ℝ) / 4 ≤ Real.sin α ^ 2 := by nlinarith
  have h4 : c₀ ^ 2 / 4 ≤ carrier_ray k α 1 := by
    rw [h1]; nlinarith [sq_nonneg c₀]
  exact h4.trans (carrier_ray_mono k α hn)

/-- The ray bound `g ≥ cg · n` with `cg` depending on `σ` and `c₀` only. -/
private theorem carrier_ray_bounds (σ c₀ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc₀ : 0 < c₀) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ k α : ℝ, σ ≤ |Real.sin k| → |α - Real.pi / 4| ≤ Real.pi / 32 →
      c₀ ≤ |Real.sin (k + α)| → ∀ n : ℕ, cg * n ≤ carrier_ray k α n := by
  refine ⟨min (σ / 128) (c₀ ^ 2 * σ ^ 2 / 512), lt_min (by positivity) (by positivity), ?_⟩
  intro k α hsk hα hc n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : 128 ≤ σ ^ 2 * n
  · have h1 := carrier_ray_lower σ k α hσ0 hσ1 hsk hα n
    have h2 : 1 / σ ≤ σ * n / 128 := by
      rw [div_le_div_iff₀ hσ0 (by norm_num)]; nlinarith
    have h3 : min (σ / 128) (c₀ ^ 2 * σ ^ 2 / 512) * n ≤ σ / 128 * n :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
    have h4 : σ / 128 * n = σ * n / 128 := by ring
    linarith
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simpa using carrier_ray_nonneg k α 0
    · have h1 := carrier_ray_first k α c₀ hα hc₀.le hc n hn
      have h3 : min (σ / 128) (c₀ ^ 2 * σ ^ 2 / 512) * n ≤ c₀ ^ 2 * σ ^ 2 / 512 * n :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hn0
      push Not at h
      have h5 : c₀ ^ 2 * σ ^ 2 / 512 * n = c₀ ^ 2 / 512 * (σ ^ 2 * n) := by ring
      have h6 : c₀ ^ 2 / 512 * (σ ^ 2 * n) ≤ c₀ ^ 2 / 512 * 128 :=
        mul_le_mul_of_nonneg_left h.le (by positivity)
      linarith

/-- `g` on the positive ray is `carrier_ray` with `k = arccos(E/4)`. -/
private theorem carrierG_of_nonneg (E α : ℝ) (n : ℕ) :
    carrierG E α n = carrier_ray (Real.arccos (E / 4)) α n := by
  unfold carrierG carrier_ray carrier
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rfl

/-- `g` on the negative ray is `carrier_ray` with `k = -arccos(E/4)`. -/
private theorem carrierG_of_neg (E α : ℝ) (n : ℕ) (hn : 0 < n) :
    carrierG E α (-(n : ℤ)) = carrier_ray (-Real.arccos (E / 4)) α n := by
  unfold carrierG carrier_ray carrier
  have hneg : ¬ (0 ≤ -(n : ℤ)) := by omega
  simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  have e1 : Real.arccos (E / 4) * (-(i : ℝ) - 1) + α = -Real.arccos (E / 4) * (i + 1) + α := by
    ring
  have e2 : Real.arccos (E / 4) * -(i : ℝ) + α = -Real.arccos (E / 4) * i + α := by ring
  rw [e1, e2, mul_comm]

/-- (37.12): `c|j| ≤ g(j) ≤ |j|`, uniformly in `|E| ≤ 4 - κ/2` and in the phase. -/
theorem carrierG_bounds (κ c₀ : ℝ) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ E α : ℝ, |E| ≤ 4 - κ / 2 → |α - Real.pi / 4| ≤ Real.pi / 32 →
      c₀ ≤ |carrier E α (-1)| → c₀ ≤ |carrier E α 1| →
      ∀ j : ℤ, cg * |(j : ℝ)| ≤ carrierG E α j ∧ carrierG E α j ≤ |(j : ℝ)| := by
  obtain ⟨cg, hcg, h⟩ := carrier_ray_bounds (min (κ / 8) 1) c₀ (lt_min (by positivity) one_pos)
    (min_le_right _ _) hc₀
  refine ⟨cg, hcg, fun E α hE hα hm1 hp1 j => ?_⟩
  have hE4 : |E / 4| ≤ 1 - κ / 8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hsin : min (κ / 8) 1 ≤ |Real.sin (Real.arccos (E / 4))| := by
    have hE4' := abs_le.mp hE4
    have hcos : Real.cos (Real.arccos (E / 4)) = E / 4 :=
      Real.cos_arccos (by linarith [abs_nonneg (E / 4)]) (by linarith [abs_nonneg (E / 4)])
    have hs0 : 0 ≤ Real.sin (Real.arccos (E / 4)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hs1 := Real.sin_le_one (Real.arccos (E / 4))
    have hsq : Real.sin (Real.arccos (E / 4)) ^ 2 = 1 - (E / 4) ^ 2 := by
      rw [Real.sin_sq, hcos]
    have hk8 : κ / 8 ≤ 1 := by linarith [abs_nonneg (E / 4)]
    have h2 : (E / 4) ^ 2 ≤ (1 - κ / 8) ^ 2 := by
      rw [← sq_abs (E / 4)]; exact pow_le_pow_left₀ (abs_nonneg _) hE4 2
    have h3 : κ / 8 ≤ Real.sin (Real.arccos (E / 4)) ^ 2 := by nlinarith
    calc min (κ / 8) 1 ≤ κ / 8 := min_le_left _ _
      _ ≤ Real.sin (Real.arccos (E / 4)) := by nlinarith
      _ = |Real.sin (Real.arccos (E / 4))| := (abs_of_nonneg hs0).symm
  have hm1' : c₀ ≤ |Real.sin (-Real.arccos (E / 4) + α)| := by
    have e : carrier E α (-1) = Real.sin (-Real.arccos (E / 4) + α) := by
      unfold carrier; push_cast; congr 1; ring
    rwa [e] at hm1
  have hp1' : c₀ ≤ |Real.sin (Real.arccos (E / 4) + α)| := by
    have e : carrier E α 1 = Real.sin (Real.arccos (E / 4) + α) := by
      unfold carrier; push_cast; congr 1; ring
    rwa [e] at hp1
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [carrierG_of_nonneg]
    have e : |((n : ℤ) : ℝ)| = n := by simp
    rw [e]
    exact ⟨h _ α hsin hα hp1' n, carrier_ray_le _ _ _⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨j.natAbs, by omega⟩
    have hn0 : 0 < n := by omega
    rw [carrierG_of_neg E α n hn0]
    have e : |((-(n : ℤ) : ℤ) : ℝ)| = n := by simp
    rw [e]
    exact ⟨h _ α (by rwa [Real.sin_neg, abs_neg]) hα hm1' n, carrier_ray_le _ _ _⟩

end Anderson2D.Transmission.Resonant
