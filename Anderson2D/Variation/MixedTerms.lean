module

public import Anderson2D.Variation.Omitted

/-!
# Mixed terms of the frozen-score generator, (41.26)–(41.28)

The first variation of `Ŷ_ac` at one closure for general data, the aperture identities of a
mixed triple, and the bound of the mixed terms by `V₁^∨ + V_*` on windows of the closing update.
-/

@[expose] public section

open MeasureTheory Matrix Complex ComplexConjugate
open scoped ENNReal NNReal

noncomputable section

universe u

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary

section MixedAux

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The rows of a unitary matrix are orthonormal: `Σ_l M_il conj M_kl = δ_ik`. -/
private theorem mt_row {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (i k : κ) :
    ∑ l, M i l * conj (M k l) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hM) i) k
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Complex.star_def] using h

/-- (41.26) [eq:SB20] with `X_b = 0` and no condition on `z`: the expansion of the first
variation at one closure. -/
private theorem mt_fv_aux (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) (hX : X b = 0)
    (hb : ‖S b b‖ < 1) (z : ℂ) {a c : κ} (ha : a ≠ b) (hc : c ≠ b) :
    vecY (redheffer S b z) X a c =
      vecY S X a c +
        cmul (closeU (S b b) z / (closeAperture (S b b) : ℂ) * S a b) (vecY S X b c) +
        cmul (conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) * conj (S c b))
          (vecY S X a b) +
        cmul ((‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 : ℝ) * S a b * conj (S c b))
          (vecY S X b b) := by
  set γ := closeGamma (S b b) z with hγ
  have hϖ : closeAperture (S b b) ≠ 0 := by
    have h0 : 0 ≤ ‖S b b‖ := norm_nonneg _
    have : ‖S b b‖ ^ 2 < 1 := by nlinarith
    rw [closeAperture]
    linarith
  have hϖc : (closeAperture (S b b) : ℂ) ≠ 0 := by exact_mod_cast hϖ
  have h1 : closeU (S b b) z / (closeAperture (S b b) : ℂ) = γ := by
    rw [closeU, mul_div_cancel_left₀ _ hϖc]
  have h2 : conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) = conj γ := by
    rw [closeU, map_mul, Complex.conj_ofReal, mul_div_cancel_left₀ _ hϖc]
  have h3 : (((‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 : ℝ)) : ℂ) = γ * conj γ := by
    rw [closeU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hϖ), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpair : ∀ (w : ℂ) (q : κ → ℂ),
      cmul w (∑ l, (q l).re • X l, ∑ l, (q l).im • X l) =
        (∑ l, (w * q l).re • X l, ∑ l, (w * q l).im • X l) := by
    intro w q
    simp only [cmul, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← sub_smul, ← add_smul, Complex.mul_re, Complex.mul_im]
  rw [h1, h2, h3]
  simp only [vecY, ha, hc.symm, hX, ite_self, ite_false, sub_zero, hpair]
  have key : ∀ l, X l ≠ 0 → redheffer S b z a l * conj (redheffer S b z c l) =
      S a l * conj (S c l) + γ * S a b * (S b l * conj (S c l)) +
        conj γ * conj (S c b) * (S a l * conj (S b l)) +
        γ * conj γ * S a b * conj (S c b) * (S b l * conj (S b l)) := fun l hl => by
    have hlb : l ≠ b := fun h => hl (h ▸ hX)
    rw [redheffer_offLabel S b z ha hlb, redheffer_offLabel S b z hc hlb]
    simp only [map_add, map_mul]
    ring
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add]
  · rw [Finset.sum_congr rfl fun l _ => show
        (redheffer S b z a l * conj (redheffer S b z c l)).re • X l =
          (S a l * conj (S c l)).re • X l + (γ * S a b * (S b l * conj (S c l))).re • X l +
            (conj γ * conj (S c b) * (S a l * conj (S b l))).re • X l +
            (γ * conj γ * S a b * conj (S c b) * (S b l * conj (S b l))).re • X l by
          by_cases hl : X l = 0
          · simp [hl]
          · rw [key l hl]
            simp only [Complex.add_re, add_smul]]
    simp only [Finset.sum_add_distrib]
    abel
  · rw [Finset.sum_congr rfl fun l _ => show
        (redheffer S b z a l * conj (redheffer S b z c l)).im • X l =
          (S a l * conj (S c l)).im • X l + (γ * S a b * (S b l * conj (S c l))).im • X l +
            (conj γ * conj (S c b) * (S a l * conj (S b l))).im • X l +
            (γ * conj γ * S a b * conj (S c b) * (S b l * conj (S b l))).im • X l by
          by_cases hl : X l = 0
          · simp [hl]
          · rw [key l hl]
            simp only [Complex.add_im, add_smul]]
    simp only [Finset.sum_add_distrib]

/-- `‖x + y‖² = ‖x‖² + ‖y‖² + 2 Re(x ȳ)` in `ℂ`. -/
private theorem mt_sq_add (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * conj y).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]

/-- The real inequalities behind (41.27) [eq:SB21]: with `x_a = −y_a − t²u²ϖ_a`,
`x_c = −y_c − t²v²ϖ_c`, `|y_a| ≤ 2tu`, `|y_c| ≤ 2tv`, `t(u + v) ≤ 5` and
`P' = (1 + x_a)(1 + x_c) + h + y_m + t²uv`, `Re(U c₁) = −y_a − y_c + y_m`. -/
private theorem mt_ap_real {ya yc ym u v h t pa pc nc P' re : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : 0 ≤ h) (ht : 0 ≤ t) (hpa0 : 0 ≤ pa) (hpa1 : pa ≤ 1)
    (hpc0 : 0 ≤ pc) (hpc1 : pc ≤ 1) (hya : |ya| ≤ 2 * t * u) (hyc : |yc| ≤ 2 * t * v)
    (htw : t * (u + v) ≤ 5) (hnc : nc ≤ 3 * Real.sqrt (1 + h) * (u + v))
    (hre : |re| ≤ t * nc) (hre' : re = -ya - yc + ym)
    (hP : P' = (1 + (-ya - t ^ 2 * u ^ 2 * pa)) * (1 + (-yc - t ^ 2 * v ^ 2 * pc)) + h + ym +
      t ^ 2 * (u * v)) :
    |P' - (1 + h) - re| ≤ 1000 * t ^ 2 * (u + v) ^ 2 ∧
      |P' - (1 + h)| ≤ 1000 * Real.sqrt (1 + h) * t * (u + v) ∧ P' ≤ 1000 * (1 + h) := by
  set xa := -ya - t ^ 2 * u ^ 2 * pa with hxa
  set xc := -yc - t ^ 2 * v ^ 2 * pc with hxc
  have htu : t * u ≤ 5 := le_trans (mul_le_mul_of_nonneg_left (by linarith) ht) htw
  have htv : t * v ≤ 5 := le_trans (mul_le_mul_of_nonneg_left (by linarith) ht) htw
  have htu0 : 0 ≤ t * u := mul_nonneg ht hu
  have htv0 : 0 ≤ t * v := mul_nonneg ht hv
  have hu2 : t ^ 2 * u ^ 2 ≤ 5 * (t * u) := by
    calc t ^ 2 * u ^ 2 = (t * u) * (t * u) := by ring
      _ ≤ 5 * (t * u) := mul_le_mul_of_nonneg_right htu htu0
  have hv2 : t ^ 2 * v ^ 2 ≤ 5 * (t * v) := by
    calc t ^ 2 * v ^ 2 = (t * v) * (t * v) := by ring
      _ ≤ 5 * (t * v) := mul_le_mul_of_nonneg_right htv htv0
  have hqa0 : 0 ≤ t ^ 2 * u ^ 2 * pa := by positivity
  have hqa2 : t ^ 2 * u ^ 2 * pa ≤ t ^ 2 * u ^ 2 :=
    mul_le_of_le_one_right (by positivity) hpa1
  have hqc0 : 0 ≤ t ^ 2 * v ^ 2 * pc := by positivity
  have hqc2 : t ^ 2 * v ^ 2 * pc ≤ t ^ 2 * v ^ 2 :=
    mul_le_of_le_one_right (by positivity) hpc1
  have hxa1 : |xa| ≤ 7 * (t * u) := by
    rw [abs_le] at hya ⊢
    constructor <;> linarith
  have hxc1 : |xc| ≤ 7 * (t * v) := by
    rw [abs_le] at hyc ⊢
    constructor <;> linarith
  have hprod : |xa * xc| ≤ 49 * (t ^ 2 * (u * v)) := by
    rw [abs_mul]
    calc |xa| * |xc| ≤ (7 * (t * u)) * (7 * (t * v)) :=
          mul_le_mul hxa1 hxc1 (abs_nonneg _) (by positivity)
      _ = 49 * (t ^ 2 * (u * v)) := by ring
  have hrem : P' - (1 + h) - re =
      xa * xc - t ^ 2 * u ^ 2 * pa - t ^ 2 * v ^ 2 * pc + t ^ 2 * (u * v) := by
    rw [hP, hre']; ring
  have huv0 : 0 ≤ t ^ 2 * (u * v) := by positivity
  have he : t ^ 2 * (u + v) ^ 2 = t ^ 2 * u ^ 2 + 2 * (t ^ 2 * (u * v)) + t ^ 2 * v ^ 2 := by
    ring
  have hu20 : 0 ≤ t ^ 2 * u ^ 2 := by positivity
  have hv20 : 0 ≤ t ^ 2 * v ^ 2 := by positivity
  have hR : |P' - (1 + h) - re| ≤ 25 * (t ^ 2 * (u + v) ^ 2) := by
    rw [hrem]
    rw [abs_le] at hprod ⊢
    constructor <;> linarith
  have hsP : 1 ≤ Real.sqrt (1 + h) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hsP2 : Real.sqrt (1 + h) ^ 2 = 1 + h := Real.sq_sqrt (by linarith)
  have h3 : 0 ≤ Real.sqrt (1 + h) := Real.sqrt_nonneg _
  have htw0 : 0 ≤ t * (u + v) := by positivity
  have hre2 : |re| ≤ 3 * (Real.sqrt (1 + h) * (t * (u + v))) := by
    calc |re| ≤ t * nc := hre
      _ ≤ t * (3 * Real.sqrt (1 + h) * (u + v)) := mul_le_mul_of_nonneg_left hnc ht
      _ = 3 * (Real.sqrt (1 + h) * (t * (u + v))) := by ring
  have hsq : t ^ 2 * (u + v) ^ 2 ≤ 5 * (t * (u + v)) := by
    calc t ^ 2 * (u + v) ^ 2 = (t * (u + v)) * (t * (u + v)) := by ring
      _ ≤ 5 * (t * (u + v)) := mul_le_mul_of_nonneg_right htw htw0
  have hsPtw : t * (u + v) ≤ Real.sqrt (1 + h) * (t * (u + v)) := by
    have := mul_le_mul_of_nonneg_right hsP htw0
    linarith
  have hD : |P' - (1 + h)| ≤ 128 * (Real.sqrt (1 + h) * (t * (u + v))) := by
    calc |P' - (1 + h)| = |(P' - (1 + h) - re) + re| := by rw [sub_add_cancel]
      _ ≤ |P' - (1 + h) - re| + |re| := abs_add_le _ _
      _ ≤ 128 * (Real.sqrt (1 + h) * (t * (u + v))) := by linarith
  have hsPw0 : 0 ≤ Real.sqrt (1 + h) * (t * (u + v)) := mul_nonneg h3 htw0
  have hsq0 : 0 ≤ t ^ 2 * (u + v) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc |P' - (1 + h) - re| ≤ 25 * (t ^ 2 * (u + v) ^ 2) := hR
      _ ≤ 1000 * t ^ 2 * (u + v) ^ 2 := by linarith
  · calc |P' - (1 + h)| ≤ 128 * (Real.sqrt (1 + h) * (t * (u + v))) := hD
      _ ≤ 1000 * Real.sqrt (1 + h) * t * (u + v) := by linarith
  · have h1 : P' - (1 + h) ≤ 128 * (Real.sqrt (1 + h) * (t * (u + v))) := (abs_le.1 hD).2
    have h2 : Real.sqrt (1 + h) ≤ 1 + h := by
      have := mul_le_mul_of_nonneg_left hsP h3
      nlinarith
    have h4 : Real.sqrt (1 + h) * (t * (u + v)) ≤ Real.sqrt (1 + h) * 5 :=
      mul_le_mul_of_nonneg_left htw h3
    linarith

/-- `xK ≤ λx² + μ` whenever `K² ≤ λμ`, all four nonnegative. -/
private theorem mt_amgm {x K l m : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : K ^ 2 ≤ l * m) : x * K ≤ l * x ^ 2 + m := by
  have h1 : (x * K) ^ 2 ≤ (l * x ^ 2) * m := by
    calc (x * K) ^ 2 = x ^ 2 * K ^ 2 := by ring
      _ ≤ x ^ 2 * (l * m) := mul_le_mul_of_nonneg_left h (sq_nonneg x)
      _ = (l * x ^ 2) * m := by ring
  have h2 : (l * x ^ 2) * m ≤ (l * x ^ 2 + m) ^ 2 := by
    nlinarith [sq_nonneg (l * x ^ 2 - m), mul_nonneg hl (sq_nonneg x)]
  have h3 : 0 ≤ l * x ^ 2 + m := by positivity
  exact (sq_le_sq₀ (mul_nonneg hx hK) h3).1 (h1.trans h2)

/-- The powers of the window radius `r = 5/(1 + u + v)` used in (41.28) [eq:SB22]. -/
private theorem mt_radius {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (5 / (1 + u + v)) ^ 2 * v ≤ 25 * (v / (1 + v)) ∧
      (5 / (1 + u + v)) ^ 2 * u ≤ 25 * (u / (1 + u)) ∧
      (5 / (1 + u + v)) ^ 3 * (u * v) ≤ 125 * (v / (1 + v)) ∧
      (5 / (1 + u + v)) ^ 3 * (u * v) ≤ 125 * (u / (1 + u)) ∧
      (5 / (1 + u + v)) ^ 4 * v ≤ 625 ∧ (5 / (1 + u + v)) ^ 5 * (u * v) ≤ 3125 := by
  set d := 1 + u + v with hd
  have hd1 : 1 ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  have hdu : 1 + u ≤ d := by linarith
  have hdv : 1 + v ≤ d := by linarith
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hd3 : d ^ 2 ≤ d ^ 3 := by nlinarith
  have hd4 : d ^ 3 ≤ d ^ 4 := by nlinarith
  have hd5 : d ^ 4 ≤ d ^ 5 := by nlinarith
  have hpu : 0 < 1 + u := by linarith
  have hpv : 0 < 1 + v := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hpv]
    nlinarith [mul_le_mul_of_nonneg_left (hdv.trans hd2) hv]
  · rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hpu]
    nlinarith [mul_le_mul_of_nonneg_left (hdu.trans hd2) hu]
  · rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hpv]
    have h1 : u * (1 + v) ≤ d ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hv]
  · rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hpu]
    have h1 : v * (1 + u) ≤ d ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hu]
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : v ≤ d ^ 4 := by nlinarith
    nlinarith
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : u * v ≤ d ^ 5 := by nlinarith [mul_le_mul hdu hdv hpv.le (by linarith)]
    nlinarith

/-- The bound of the cost of one triple in (41.28) [eq:SB22] by the five summands of
`V₁^∨` and `V_*`: `x = X⁰_ac`, `q = √(uv)`, `A = |Ŝ_ab|`, `B = |Ŝ_bc|`, `y₁ = |Ŷ_bc|`,
`y₂ = |Ŷ_ab|`, `d₃ = |D̂_b|`, `r = 5/(1 + u + v)`. -/
private theorem mt_cost_real {x q u v r ϖ pa pc A B y1 y2 d3 : ℝ} (hx : 0 ≤ x) (hq0 : 0 ≤ q)
    (hq : q ^ 2 = u * v) (hu : 0 ≤ u) (hv : 0 ≤ v) (hϖ : 0 < ϖ) (hpa : 0 ≤ pa) (hpc : 0 ≤ pc)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hd3 : 0 ≤ d3)
    (huA : u = A ^ 2 / (pa * ϖ)) (hvB : v = B ^ 2 / (ϖ * pc)) (hr : r = 5 / (1 + u + v)) :
    ϖ * r * (x * q * (A * y1 / ϖ + B * y2 / ϖ + r * (A * B * d3) / ϖ ^ 2) +
        u * v * r ^ 2 * (A * y1 / ϖ + B * y2 / ϖ + r * (A * B * d3) / ϖ ^ 2) ^ 2) ≤
      2 * (A ^ 2 / pa * x ^ 2) + B ^ 2 / pc * x ^ 2 +
        400 * (A ^ 2 / ϖ * (v / (1 + v) * y1 ^ 2)) +
        400 * (B ^ 2 / ϖ * (u / (1 + u) * y2 ^ 2)) +
        10000 * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ)) := by
  obtain ⟨rb1, rb2, rb3, rb4, rb5, rb6⟩ := mt_radius hu hv
  rw [← hr] at rb1 rb2 rb3 rb4 rb5 rb6
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hp1 : 0 ≤ v / (1 + v) := by positivity
  have hp2 : 0 ≤ u / (1 + u) := by positivity
  have e1 : ϖ * r * (x * q * (A * y1 / ϖ + B * y2 / ϖ + r * (A * B * d3) / ϖ ^ 2)) =
      x * (r * q * (A * y1)) + x * (r * q * (B * y2)) + x * (r ^ 2 * q * (A * B * d3) / ϖ) := by
    field_simp
  have m1 : x * (r * q * (A * y1)) ≤
      A ^ 2 / pa * x ^ 2 + 25 * (A ^ 2 / ϖ * (v / (1 + v) * y1 ^ 2)) := by
    refine mt_amgm hx (by positivity) (by positivity) (by positivity) ?_
    calc (r * q * (A * y1)) ^ 2 = (r ^ 2 * v) * (u * A ^ 2 * y1 ^ 2) := by
          rw [mul_pow, mul_pow, hq]; ring
      _ ≤ (25 * (v / (1 + v))) * (u * A ^ 2 * y1 ^ 2) :=
          mul_le_mul_of_nonneg_right rb1 (by positivity)
      _ = A ^ 2 / pa * (25 * (A ^ 2 / ϖ * (v / (1 + v) * y1 ^ 2))) := by rw [huA]; ring
  have m2 : x * (r * q * (B * y2)) ≤
      B ^ 2 / pc * x ^ 2 + 25 * (B ^ 2 / ϖ * (u / (1 + u) * y2 ^ 2)) := by
    refine mt_amgm hx (by positivity) (by positivity) (by positivity) ?_
    calc (r * q * (B * y2)) ^ 2 = (r ^ 2 * u) * (v * B ^ 2 * y2 ^ 2) := by
          rw [mul_pow, mul_pow, hq]; ring
      _ ≤ (25 * (u / (1 + u))) * (v * B ^ 2 * y2 ^ 2) :=
          mul_le_mul_of_nonneg_right rb2 (by positivity)
      _ = B ^ 2 / pc * (25 * (B ^ 2 / ϖ * (u / (1 + u) * y2 ^ 2))) := by rw [hvB]; ring
  have m3 : x * (r ^ 2 * q * (A * B * d3) / ϖ) ≤
      A ^ 2 / pa * x ^ 2 + 625 * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ)) := by
    refine mt_amgm hx (by positivity) (by positivity) (by positivity) ?_
    calc (r ^ 2 * q * (A * B * d3) / ϖ) ^ 2 =
          (r ^ 4 * v) * (u * A ^ 2 * B ^ 2 * d3 ^ 2 / ϖ ^ 2) := by
          rw [div_pow, mul_pow, mul_pow, hq]; ring
      _ ≤ 625 * (u * A ^ 2 * B ^ 2 * d3 ^ 2 / ϖ ^ 2) :=
          mul_le_mul_of_nonneg_right rb5 (by positivity)
      _ = A ^ 2 / pa * (625 * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ))) := by rw [huA]; ring
  set α1 := A * y1 / ϖ
  set α2 := B * y2 / ϖ
  set α3 := r * (A * B * d3) / ϖ ^ 2
  have hsq3 : (α1 + α2 + α3) ^ 2 ≤ 3 * (α1 ^ 2 + α2 ^ 2 + α3 ^ 2) := by
    nlinarith [sq_nonneg (α1 - α2), sq_nonneg (α1 - α3), sq_nonneg (α2 - α3)]
  have e2 : ϖ * r * (u * v * r ^ 2 * (3 * (α1 ^ 2 + α2 ^ 2 + α3 ^ 2))) =
      3 * (r ^ 3 * (u * v)) * (A ^ 2 / ϖ * y1 ^ 2) + 3 * (r ^ 3 * (u * v)) * (B ^ 2 / ϖ * y2 ^ 2) +
        3 * (r ^ 5 * (u * v)) * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ)) := by
    simp only [α1, α2, α3]
    field_simp
  have p2 : ϖ * r * (u * v * r ^ 2 * (α1 + α2 + α3) ^ 2) ≤
      ϖ * r * (u * v * r ^ 2 * (3 * (α1 ^ 2 + α2 ^ 2 + α3 ^ 2))) := by
    have : 0 ≤ ϖ * r * (u * v * r ^ 2) := by positivity
    nlinarith
  have s1 : 3 * (r ^ 3 * (u * v)) * (A ^ 2 / ϖ * y1 ^ 2) ≤
      375 * (A ^ 2 / ϖ * (v / (1 + v) * y1 ^ 2)) := by
    have := mul_le_mul_of_nonneg_right rb3 (show 0 ≤ 3 * (A ^ 2 / ϖ * y1 ^ 2) by positivity)
    linarith
  have s2 : 3 * (r ^ 3 * (u * v)) * (B ^ 2 / ϖ * y2 ^ 2) ≤
      375 * (B ^ 2 / ϖ * (u / (1 + u) * y2 ^ 2)) := by
    have := mul_le_mul_of_nonneg_right rb4 (show 0 ≤ 3 * (B ^ 2 / ϖ * y2 ^ 2) by positivity)
    linarith
  have s3 : 3 * (r ^ 5 * (u * v)) * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ)) ≤
      9375 * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ)) := by
    have := mul_le_mul_of_nonneg_right rb6
      (show 0 ≤ 3 * (A ^ 2 / ϖ * (B ^ 2 / ϖ) * (d3 ^ 2 / ϖ)) by positivity)
    linarith
  rw [mul_add, e1]
  linarith

/-- The pointwise bound of the integrand of (41.28) [eq:SB22] on `|U| ≤ r`, given
`√|ΔT₀|² ≤ |U| Al`. -/
private theorem mt_point_real {x t q uv sd Al r : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (htr : t ≤ r)
    (hq : 0 ≤ q) (huv : 0 ≤ uv) (hsd0 : 0 ≤ sd) (hsd : sd ≤ t * Al) :
    x * t * q * sd + t ^ 2 * uv * sd ^ 2 ≤ (x * q * Al + uv * r ^ 2 * Al ^ 2) * t ^ 2 := by
  have h1 : x * t * q * sd ≤ x * t * q * (t * Al) :=
    mul_le_mul_of_nonneg_left hsd (by positivity)
  have h2 : sd ^ 2 ≤ (t * Al) ^ 2 := pow_le_pow_left₀ hsd0 hsd 2
  have h3 : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht htr 2
  have h4 : t ^ 2 * uv * sd ^ 2 ≤ t ^ 2 * uv * (t * Al) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : uv * t ^ 2 * Al ^ 2 ≤ uv * r ^ 2 * Al ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 huv) (sq_nonneg Al)
  have h6 : (uv * t ^ 2 * Al ^ 2) * t ^ 2 ≤ (uv * r ^ 2 * Al ^ 2) * t ^ 2 :=
    mul_le_mul_of_nonneg_right h5 (sq_nonneg t)
  have e1 : x * t * q * (t * Al) = x * q * Al * t ^ 2 := by ring
  have e2 : t ^ 2 * uv * (t * Al) ^ 2 = (uv * t ^ 2 * Al ^ 2) * t ^ 2 := by ring
  have e3 : (x * q * Al + uv * r ^ 2 * Al ^ 2) * t ^ 2 =
      x * q * Al * t ^ 2 + (uv * r ^ 2 * Al ^ 2) * t ^ 2 := by ring
  linarith

/-- `ϖ_a ≥ 0` for a unitary matrix. -/
private theorem mt_cAp_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a : κ) :
    0 ≤ cAp S a := by
  have h := entry_norm_bound_of_unitary hS a a
  unfold cAp
  nlinarith [norm_nonneg (S a a)]

/-- `û_ab ≥ 0` for a unitary matrix. -/
private theorem mt_cU_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a b : κ) :
    0 ≤ cU S a b :=
  div_nonneg (sq_nonneg _) (mul_nonneg (mt_cAp_nonneg hS a) (mt_cAp_nonneg hS b))

/-- `ĥ_ab ≥ 0` for a unitary matrix. -/
private theorem mt_cH_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (a b : κ) :
    0 ≤ cH S a b := by
  have := mt_cU_nonneg hS a b
  unfold cH
  positivity

/-- `P̂_ba ≥ 0` for a unitary matrix. -/
private theorem mt_cP_nonneg {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (b a : κ) :
    0 ≤ cP S b a :=
  div_nonneg (sq_nonneg _) (mt_cAp_nonneg hS b)

omit [DecidableEq κ] in
/-- `|Ŷ_ik|² ≥ 0`. -/
private theorem mt_vecYsq_nonneg [DecidableEq κ] (S : Matrix κ κ ℂ) (X : κ → F) (i k : κ) :
    0 ≤ vecYsq S X i k := by
  unfold vecYsq
  positivity

/-- The rows of a unitary matrix have unit length: `Σ_l |M_kl|² = 1`. -/
private theorem mt_row_norm {M : Matrix κ κ ℂ} (hM : M ∈ unitaryGroup κ ℂ) (k : κ) :
    ∑ l, ‖M k l‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (mt_row hM k k)
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re] at h
  simpa [Complex.normSq_eq_norm_sq] using h

/-- `Σ_{l ∈ t} P̂_kl ≤ 1` for a unitary matrix and `k ∉ t`. -/
private theorem mt_cP_sum_le {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (k : κ)
    (t : Finset κ) (hk : k ∉ t) : ∑ l ∈ t, cP S k l ≤ 1 := by
  unfold cP
  rw [← Finset.sum_div]
  have hsub : t ⊆ Finset.univ.erase k := fun l hl =>
    Finset.mem_erase.2 ⟨fun h => hk (h ▸ hl), Finset.mem_univ _⟩
  have h1 : ∑ l ∈ t, ‖S k l‖ ^ 2 ≤ cAp S k := by
    calc ∑ l ∈ t, ‖S k l‖ ^ 2 ≤ ∑ l ∈ Finset.univ.erase k, ‖S k l‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = cAp S k := by
          rw [cAp, ← mt_row_norm hS k, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          ring
  rcases (mt_cAp_nonneg hS k).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]; exact h1

omit [Fintype κ] [DecidableEq κ] in
/-- `û_ab = û_ba` for a symmetric matrix. -/
private theorem mt_cU_comm {S : Matrix κ κ ℂ} (hsym : Sᵀ = S) (a b : κ) :
    cU S a b = cU S b a := by
  have h : S b a = S a b := by
    have := congrFun (congrFun hsym a) b
    rwa [Matrix.transpose_apply] at this
  unfold cU
  rw [h, mul_comm (cAp S a)]

omit [DecidableEq κ] in
/-- `|Ŷ_ik|² = |Ŷ_ki|²`. -/
private theorem mt_vecYsq_comm [DecidableEq κ] (S : Matrix κ κ ℂ) (X : κ → F) (i k : κ) :
    vecYsq S X i k = vecYsq S X k i := by
  by_cases h : i = k
  · subst h; rfl
  have hc : ∀ l, S k l * conj (S i l) = conj (S i l * conj (S k l)) := by
    intro l
    rw [map_mul, Complex.conj_conj, mul_comm]
  simp only [vecYsq, vecY, hc, Complex.conj_re, Complex.conj_im, h, Ne.symm h, ite_false,
    neg_smul, Finset.sum_neg_distrib, norm_neg]

omit [DecidableEq κ] in
/-- `|Ŷ_bb|² = |D̂_b|²`: the imaginary part of a diagonal entry vanishes. -/
private theorem mt_vecYsq_diag [DecidableEq κ] (S : Matrix κ κ ℂ) (X : κ → F) (b : κ) :
    vecYsq S X b b = ‖vecD S X b‖ ^ 2 := by
  have h : (vecY S X b b).2 = 0 := by
    simp only [vecY, Complex.mul_conj, Complex.ofReal_im, zero_smul, Finset.sum_const_zero]
  rw [vecYsq, h, norm_zero, vecD]
  ring

/-- The sum over distinct triples written over the full cube with an indicator. -/
private theorem mt_sum_erase3 {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → α → α → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, ∑ r ∈ (s.erase p).erase q, g p q r =
      ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, if q ≠ p ∧ r ≠ p ∧ r ≠ q then g p q r else 0 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : s.erase p = s.filter (fun q => q ≠ p) := by
    ext q; simp [and_comm]
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h2 : (s.filter (fun q => q ≠ p)).erase q = s.filter (fun r => r ≠ p ∧ r ≠ q) := by
    ext r; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [h2, Finset.sum_filter]
  by_cases hq : q = p
  · simp [hq]
  · simp only [hq, ne_eq, not_false_eq_true, true_and, ite_true]

/-- The sum over distinct triples `(p, q, r)` is invariant under `p ↔ r`. -/
private theorem mt_sum_swap13 {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α → α → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, ∑ r ∈ (s.erase p).erase q, f p q r =
      ∑ p ∈ s, ∑ q ∈ s.erase p, ∑ r ∈ (s.erase p).erase q, f r q p := by
  rw [mt_sum_erase3, mt_sum_erase3]
  have e : ∀ G : α → α → α → ℝ,
      ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, G p q r = ∑ r ∈ s, ∑ q ∈ s, ∑ p ∈ s, G p q r := by
    intro G
    calc ∑ p ∈ s, ∑ q ∈ s, ∑ r ∈ s, G p q r = ∑ q ∈ s, ∑ p ∈ s, ∑ r ∈ s, G p q r :=
          Finset.sum_comm
      _ = ∑ q ∈ s, ∑ r ∈ s, ∑ p ∈ s, G p q r :=
          Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ r ∈ s, ∑ q ∈ s, ∑ p ∈ s, G p q r := Finset.sum_comm
  rw [e]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun p _ => ?_
  have hiff : (q ≠ p ∧ r ≠ p ∧ r ≠ q) ↔ (q ≠ r ∧ p ≠ r ∧ p ≠ q) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨Ne.symm h3, Ne.symm h2, Ne.symm h1⟩
  exact if_congr hiff rfl rfl

/-- `Σ_{b ∈ t} Σ_{c ∈ t, c ≠ b} f b c = Σ_{c ∈ t} Σ_{b ∈ t, b ≠ c} f b c`. -/
private theorem mt_sum_offdiag_comm {α : Type*} [DecidableEq α] (t : Finset α)
    (f : α → α → ℝ) :
    ∑ b ∈ t, ∑ c ∈ t.erase b, f b c = ∑ c ∈ t, ∑ b ∈ t.erase c, f b c := by
  simp only [← Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  exact if_congr ne_comm rfl rfl

/-- `√|w p|² = |w| √|p|²` for the (real part, imaginary part) pairs. -/
private theorem mt_cmul_sqrt (ω : ℂ) (p : F × F) :
    Real.sqrt (‖(cmul ω p).1‖ ^ 2 + ‖(cmul ω p).2‖ ^ 2) =
      ‖ω‖ * Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  have h : ‖(cmul ω p).1‖ ^ 2 + ‖(cmul ω p).2‖ ^ 2 = ‖ω‖ ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    simp only [cmul]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p.1 p.2, Complex.sq_norm, Complex.normSq_apply]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [InnerProductSpace ℝ F] in
/-- The triangle inequality for `√(|p₁|² + |p₂|²)` on pairs. -/
private theorem mt_sqrtN_add (p q : F × F) :
    Real.sqrt (‖(p + q).1‖ ^ 2 + ‖(p + q).2‖ ^ 2) ≤
      Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) + Real.sqrt (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
  have h1 : ‖(p + q).1‖ ≤ ‖p.1‖ + ‖q.1‖ := norm_add_le _ _
  have h2 : ‖(p + q).2‖ ≤ ‖p.2‖ + ‖q.2‖ := norm_add_le _ _
  set a1 := ‖p.1‖
  set a2 := ‖p.2‖
  set b1 := ‖q.1‖
  set b2 := ‖q.2‖
  have ha1 : 0 ≤ a1 := norm_nonneg _
  have ha2 : 0 ≤ a2 := norm_nonneg _
  have hb1 : 0 ≤ b1 := norm_nonneg _
  have hb2 : 0 ≤ b2 := norm_nonneg _
  have hA := Real.sq_sqrt (show 0 ≤ a1 ^ 2 + a2 ^ 2 by positivity)
  have hB := Real.sq_sqrt (show 0 ≤ b1 ^ 2 + b2 ^ 2 by positivity)
  have hcs : a1 * b1 + a2 * b2 ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have e1 : ‖(p + q).1‖ ^ 2 ≤ (a1 + b1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have e2 : ‖(p + q).2‖ ^ 2 ≤ (a2 + b2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The law `ν` of (37.3) has finite total mass. -/
private theorem mt_shiftLaw_finite (χ : ℝ → ℝ) (A : ℝ) (b : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ A b) := by
  unfold shiftLaw
  simp only
  set μ := (ProbabilityTheory.cauchyMeasure 0 b).withDensity
    fun y => ENNReal.ofReal (χ (y / A)) with hμ
  by_cases h0 : μ Set.univ = 0
  · have : μ = 0 := Measure.measure_univ_eq_zero.1 h0
    rw [this, smul_zero]
    infer_instance
  · by_cases ht : μ Set.univ = ⊤
    · rw [ht, ENNReal.inv_top, zero_smul]
      infer_instance
    · refine ⟨?_⟩
      simp only [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))
        (lt_top_iff_ne_top.2 ht)

end MixedAux

section MixedTerms

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `Ŷ` is unchanged when a constant is subtracted from the data, on two orthonormal rows
(§41.2.4, "subtracting the datum at `b`"). -/
theorem vecY_sub_const (M : Matrix κ κ ℂ) (X : κ → F) (x₀ : F) {i k : κ}
    (hrow : ∑ l, M i l * conj (M k l) = if i = k then 1 else 0) :
    vecY M (fun l => X l - x₀) i k = vecY M X i k := by
  have hre : ∑ l, (M i l * conj (M k l)).re = if i = k then 1 else 0 := by
    have h := congrArg Complex.re hrow
    rw [Complex.re_sum] at h
    rw [h]
    split_ifs <;> simp
  have him : ∑ l, (M i l * conj (M k l)).im = 0 := by
    have h := congrArg Complex.im hrow
    rw [Complex.im_sum] at h
    rw [h]
    split_ifs <;> simp
  simp only [vecY, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hre, him, zero_smul,
    sub_zero]
  split_ifs <;> simp

/-- (41.26) for general data: `S` unitary, `‖S_bb‖ < 1`, `‖z‖ ≤ 1`, `a, c ≠ b`. -/
theorem first_variation' {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (X : κ → F) (b : κ)
    (hb : ‖S b b‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) {a c : κ} (ha : a ≠ b) (hc : c ≠ b) :
    vecY (redheffer S b z) X a c =
      vecY S X a c +
        cmul (closeU (S b b) z / (closeAperture (S b b) : ℂ) * S a b) (vecY S X b c) +
        cmul (conj (closeU (S b b) z) / (closeAperture (S b b) : ℂ) * conj (S c b))
          (vecY S X a b) +
        cmul ((‖closeU (S b b) z‖ ^ 2 / closeAperture (S b b) ^ 2 : ℝ) * S a b * conj (S c b))
          (vecY S X b b) := by
  have hd : 1 - z * S b b ≠ 0 := by
    intro h
    have h1 : ‖z * S b b‖ < 1 := by
      rw [norm_mul]
      calc ‖z‖ * ‖S b b‖ ≤ 1 * ‖S b b‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hb
    rw [show z * S b b = 1 by linear_combination -h, norm_one] at h1
    exact lt_irrefl _ h1
  have hS' := redheffer_mem_unitaryGroup' hS b hz hd
  rw [← vecY_sub_const (redheffer S b z) X (X b) (mt_row hS' a c),
    mt_fv_aux S (fun l => X l - X b) b (sub_self _) hb z ha hc,
    vecY_sub_const S X (X b) (mt_row hS a c), vecY_sub_const S X (X b) (mt_row hS b c),
    vecY_sub_const S X (X b) (mt_row hS a b), vecY_sub_const S X (X b) (mt_row hS b b)]

/-- (41.27): with `P = 1 + û_ac`, `P' = (ϖ'_a ϖ'_c + |Ŝ'_ac|²)/(ϖ_a ϖ_c)` and
`w = û_ab + û_bc`, a phase-free `c₁` with `|c₁| ≤ 3√P w` such that on `|U| w ≤ 5`:
`|ΔP − Re(U c₁)| ≤ C|U|²w²`, `|ΔP| ≤ C√P|U|w`, `P' ≤ CP`. -/
theorem mixed_aperture : ∃ C : ℝ, 0 < C ∧
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℂ), S ∈ unitaryGroup κ ℂ →
      Sᵀ = S → ∀ a b c : κ, a ≠ b → b ≠ c → a ≠ c → 0 < cAp S a → 0 < cAp S c →
      ‖S b b‖ < 1 →
      ∃ c₁ : ℂ, ‖c₁‖ ≤ 3 * Real.sqrt (1 + cU S a c) * (cU S a b + cU S b c) ∧
        ∀ z : ℂ, ‖z‖ = 1 →
          ‖closeU (S b b) z‖ * (cU S a b + cU S b c) ≤ 5 →
          let P' := (cAp (redheffer S b z) a * cAp (redheffer S b z) c +
            ‖redheffer S b z a c‖ ^ 2) / (cAp S a * cAp S c)
          |P' - (1 + cU S a c) - (closeU (S b b) z * c₁).re| ≤
              C * ‖closeU (S b b) z‖ ^ 2 * (cU S a b + cU S b c) ^ 2 ∧
            |P' - (1 + cU S a c)| ≤
              C * Real.sqrt (1 + cU S a c) * ‖closeU (S b b) z‖ * (cU S a b + cU S b c) ∧
            P' ≤ C * (1 + cU S a c) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro κ _ _ S _ hsym a b c hab hbc hac hpa hpc hb
  have hsymE : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  set ϖ := closeAperture (S b b) with hϖdef
  have hϖ : 0 < ϖ := by
    rw [hϖdef, closeAperture]; nlinarith [norm_nonneg (S b b)]
  set pa := cAp S a with hpadef
  set pc := cAp S c with hpcdef
  have hpa1 : pa ≤ 1 := by
    rw [hpadef, cAp]; nlinarith [norm_nonneg (S a a)]
  have hpc1 : pc ≤ 1 := by
    rw [hpcdef, cAp]; nlinarith [norm_nonneg (S c c)]
  have hnaa : ‖S a a‖ ≤ 1 := by
    have : ‖S a a‖ ^ 2 < 1 := by rw [hpadef, cAp] at hpa; linarith
    nlinarith [norm_nonneg (S a a)]
  have hncc : ‖S c c‖ ≤ 1 := by
    have : ‖S c c‖ ^ 2 < 1 := by rw [hpcdef, cAp] at hpc; linarith
    nlinarith [norm_nonneg (S c c)]
  set u := cU S a b with hudef
  set v := cU S b c with hvdef
  set h := cU S a c with hhdef
  have hu : u = ‖S a b‖ ^ 2 / (pa * ϖ) := rfl
  have hv : v = ‖S b c‖ ^ 2 / (ϖ * pc) := rfl
  have hh : h = ‖S a c‖ ^ 2 / (pa * pc) := rfl
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  set la : ℂ := ((-2 / (ϖ * pa) : ℝ) : ℂ) * (conj (S a a) * S a b ^ 2) with hla
  set lc : ℂ := ((-2 / (ϖ * pc) : ℝ) : ℂ) * (conj (S c c) * S b c ^ 2) with hlc
  set m : ℂ := ((2 / (ϖ * pa * pc) : ℝ) : ℂ) * (conj (S a c) * S a b * S b c) with hm
  have hsP : 1 ≤ Real.sqrt (1 + h) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hnla : ‖la‖ ≤ 2 * u := by
    rw [hla, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj,
      norm_pow, abs_of_neg (by apply div_neg_of_neg_of_pos (by norm_num); positivity), hu]
    have h1 : ‖S a a‖ * ‖S a b‖ ^ 2 ≤ ‖S a b‖ ^ 2 := by
      have := sq_nonneg ‖S a b‖; nlinarith
    calc -(-2 / (ϖ * pa)) * (‖S a a‖ * ‖S a b‖ ^ 2) ≤ -(-2 / (ϖ * pa)) * ‖S a b‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by rw [neg_div, neg_neg]; positivity)
      _ = 2 * (‖S a b‖ ^ 2 / (pa * ϖ)) := by ring
  have hnlc : ‖lc‖ ≤ 2 * v := by
    rw [hlc, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj,
      norm_pow, abs_of_neg (by apply div_neg_of_neg_of_pos (by norm_num); positivity), hv]
    have h1 : ‖S c c‖ * ‖S b c‖ ^ 2 ≤ ‖S b c‖ ^ 2 := by
      have := sq_nonneg ‖S b c‖; nlinarith
    calc -(-2 / (ϖ * pc)) * (‖S c c‖ * ‖S b c‖ ^ 2) ≤ -(-2 / (ϖ * pc)) * ‖S b c‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by rw [neg_div, neg_neg]; positivity)
      _ = 2 * (‖S b c‖ ^ 2 / (ϖ * pc)) := by ring
  have hnm : ‖m‖ ≤ Real.sqrt (1 + h) * (u + v) := by
    have hm2 : ‖m‖ ^ 2 = 4 * h * u * v := by
      rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
        Complex.norm_conj, abs_of_pos (by positivity), hu, hv, hh]
      field_simp
      ring
    have h1 : 4 * h * u * v ≤ (1 + h) * (u + v) ^ 2 := by
      have h2 : 4 * u * v ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
      have h3 : 0 ≤ (u + v) ^ 2 := sq_nonneg _
      nlinarith
    have h4 : (Real.sqrt (1 + h) * (u + v)) ^ 2 = (1 + h) * (u + v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [hm2, h4]; exact h1)
  refine ⟨la + lc + m, ?_, ?_⟩
  · calc ‖la + lc + m‖ ≤ ‖la‖ + ‖lc‖ + ‖m‖ := norm_add₃_le
      _ ≤ 2 * u + 2 * v + Real.sqrt (1 + h) * (u + v) := by linarith
      _ ≤ 3 * Real.sqrt (1 + h) * (u + v) := by
        have := mul_le_mul_of_nonneg_right hsP (add_nonneg hu0 hv0)
        linarith
  intro z hz htw P'
  set γ := closeGamma (S b b) z with hγ
  have hU : closeU (S b b) z = (ϖ : ℂ) * γ := rfl
  set t := ‖closeU (S b b) z‖ with htdef
  have ht : t = ϖ * ‖γ‖ := by
    rw [htdef, hU, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
  have hcb : c ≠ b := fun h => hbc h.symm
  have haa : redheffer S b z a a = S a a + γ * S a b * S a b := by
    rw [redheffer_offLabel S b z hab hab, hsymE b a]
  have hcc : redheffer S b z c c = S c c + γ * S b c * S b c := by
    rw [redheffer_offLabel S b z hcb hcb, hsymE c b]
  have hac' : redheffer S b z a c = S a c + γ * S a b * S b c := by
    rw [redheffer_offLabel S b z hab hcb]
  set ra := (γ * (conj (S a a) * S a b ^ 2)).re with hra
  set rc := (γ * (conj (S c c) * S b c ^ 2)).re with hrc
  set rm := (γ * (conj (S a c) * S a b * S b c)).re with hrm
  have hpa' : cAp (redheffer S b z) a = pa - 2 * ra - ‖γ‖ ^ 2 * ‖S a b‖ ^ 4 := by
    rw [cAp, haa, mt_sq_add, hpadef, cAp]
    have e1 : (S a a * conj (γ * S a b * S a b)).re = ra := by
      rw [hra, ← Complex.conj_re]
      congr 1
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [e1, norm_mul, norm_mul]
    ring
  have hpc' : cAp (redheffer S b z) c = pc - 2 * rc - ‖γ‖ ^ 2 * ‖S b c‖ ^ 4 := by
    rw [cAp, hcc, mt_sq_add, hpcdef, cAp]
    have e1 : (S c c * conj (γ * S b c * S b c)).re = rc := by
      rw [hrc, ← Complex.conj_re]
      congr 1
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [e1, norm_mul, norm_mul]
    ring
  have hM : ‖redheffer S b z a c‖ ^ 2 =
      ‖S a c‖ ^ 2 + 2 * rm + ‖γ‖ ^ 2 * (‖S a b‖ ^ 2 * ‖S b c‖ ^ 2) := by
    rw [hac', mt_sq_add]
    have e1 : (S a c * conj (γ * S a b * S b c)).re = rm := by
      rw [hrm, ← Complex.conj_re]
      congr 1
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [e1, norm_mul, norm_mul]
    ring
  have hre : (closeU (S b b) z * (la + lc + m)).re =
      -(2 * ra / pa) - 2 * rc / pc + 2 * rm / (pa * pc) := by
    have e : closeU (S b b) z * (la + lc + m) =
        ((ϖ * (-2 / (ϖ * pa)) : ℝ) : ℂ) * (γ * (conj (S a a) * S a b ^ 2)) +
          ((ϖ * (-2 / (ϖ * pc)) : ℝ) : ℂ) * (γ * (conj (S c c) * S b c ^ 2)) +
          ((ϖ * (2 / (ϖ * pa * pc)) : ℝ) : ℂ) * (γ * (conj (S a c) * S a b * S b c)) := by
      rw [hU, hla, hlc, hm]
      push_cast
      ring
    rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← hra, ← hrc, ← hrm]
    field_simp
    ring
  have hya : |2 * ra / pa| ≤ 2 * t * u := by
    have h1 : |ra| ≤ ‖γ‖ * ‖S a b‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow]
      have := sq_nonneg ‖S a b‖
      have := norm_nonneg γ
      have h2 : ‖S a a‖ * ‖S a b‖ ^ 2 ≤ ‖S a b‖ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpa,
      div_le_iff₀ hpa, ht, hu]
    have e : 2 * (ϖ * ‖γ‖) * (‖S a b‖ ^ 2 / (pa * ϖ)) * pa = 2 * (‖γ‖ * ‖S a b‖ ^ 2) := by
      field_simp
    rw [e]
    linarith
  have hyc : |2 * rc / pc| ≤ 2 * t * v := by
    have h1 : |rc| ≤ ‖γ‖ * ‖S b c‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow]
      have := sq_nonneg ‖S b c‖
      have := norm_nonneg γ
      have h2 : ‖S c c‖ * ‖S b c‖ ^ 2 ≤ ‖S b c‖ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpc,
      div_le_iff₀ hpc, ht, hv]
    have e : 2 * (ϖ * ‖γ‖) * (‖S b c‖ ^ 2 / (ϖ * pc)) * pc = 2 * (‖γ‖ * ‖S b c‖ ^ 2) := by
      field_simp
    rw [e]
    linarith
  have hP : P' = (1 + (-(2 * ra / pa) - t ^ 2 * u ^ 2 * pa)) *
      (1 + (-(2 * rc / pc) - t ^ 2 * v ^ 2 * pc)) + h + 2 * rm / (pa * pc) +
      t ^ 2 * (u * v) := by
    change (cAp (redheffer S b z) a * cAp (redheffer S b z) c + ‖redheffer S b z a c‖ ^ 2) /
      (cAp S a * cAp S c) = _
    rw [hpa', hpc', hM, ← hpadef, ← hpcdef, ht, hu, hv, hh]
    field_simp
    ring
  have hreb : |(closeU (S b b) z * (la + lc + m)).re| ≤ t * ‖la + lc + m‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
  have hnc : ‖la + lc + m‖ ≤ 3 * Real.sqrt (1 + h) * (u + v) := by
    calc ‖la + lc + m‖ ≤ ‖la‖ + ‖lc‖ + ‖m‖ := norm_add₃_le
      _ ≤ 2 * u + 2 * v + Real.sqrt (1 + h) * (u + v) := by linarith
      _ ≤ 3 * Real.sqrt (1 + h) * (u + v) := by
        have := mul_le_mul_of_nonneg_right hsP (add_nonneg hu0 hv0)
        linarith
  exact mt_ap_real hu0 hv0 hh0 (norm_nonneg _) hpa.le hpa1 hpc.le hpc1 hya hyc htw hnc hreb hre hP

/-- One triple of (41.28) [eq:SB22]: for `‖S_bb‖ < 1`, a measurable window
`I ⊆ {|U| ≤ 5/(1 + u + v)}` and the second window moment `∫_I |U|² dν ≤ C ϖ r`, the integral of
`X⁰_ac |U||F||ΔT₀| + |U|²|F|²|ΔT₀|²` over `I` is at most `C` times five summands of `V₁^∨` and
`V_*`; for `‖S_bb‖ = 1` the integrand vanishes. -/
private theorem mt_triple {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (hsym : Sᵀ = S)
    (X : κ → F) {β : ℝ} (hβ : 0 < β) {ν : Measure ℝ} [IsFiniteMeasure ν] {Cw : ℝ}
    (hCw : 0 ≤ Cw)
    (hW : ∀ s : ℂ, ‖s‖ < 1 → ∀ r : ℝ, 0 < r → ∀ I : Set ℝ, MeasurableSet I →
      I ⊆ {y | ‖closeU s (closePhase β y)‖ ≤ r} →
      ∫ y in I, ‖closeU s (closePhase β y)‖ ^ 2 ∂ν ≤ Cw * closeAperture s * r)
    {a b c : κ} (hab : a ≠ b) (hcb : c ≠ b) {I : Set ℝ} (hI : MeasurableSet I)
    (hIsub : I ⊆ {y | ‖closeU (S b b) (closePhase β y)‖ ≤ 5 / (1 + cU S a b + cU S b c)}) :
    ∫ y in I,
        (let U := closeU (S b b) (closePhase β y)
         let Δ := vecY (redheffer S b (closePhase β y)) X a c - vecY S X a c
         let dd := ‖Δ.1‖ ^ 2 + ‖Δ.2‖ ^ 2
         Real.sqrt (cH S a c * vecYsq S X a c) * ‖U‖ *
             Real.sqrt (cU S a b * cU S b c) * Real.sqrt dd +
           ‖U‖ ^ 2 * (cU S a b * cU S b c) * dd) ∂ν ≤
      Cw * (2 * (cP S a b * (cH S a c * vecYsq S X a c)) +
        cP S c b * (cH S a c * vecYsq S X a c) +
        400 * (cP S b a * (cH S b c * vecYsq S X b c)) +
        400 * (cP S b c * (cH S a b * vecYsq S X a b)) +
        10000 * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b))) := by
  have hsymE : ∀ i j, S j i = S i j := fun i j => by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  have hΦ : 0 ≤ 2 * (cP S a b * (cH S a c * vecYsq S X a c)) +
      cP S c b * (cH S a c * vecYsq S X a c) +
      400 * (cP S b a * (cH S b c * vecYsq S X b c)) +
      400 * (cP S b c * (cH S a b * vecYsq S X a b)) +
      10000 * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b)) := by
    have := mt_cP_nonneg hS a b
    have := mt_cP_nonneg hS c b
    have := mt_cP_nonneg hS b a
    have := mt_cP_nonneg hS b c
    have := mt_cH_nonneg hS a c
    have := mt_cH_nonneg hS b c
    have := mt_cH_nonneg hS a b
    have := mt_vecYsq_nonneg S X a c
    have := mt_vecYsq_nonneg S X b c
    have := mt_vecYsq_nonneg S X a b
    have := mt_vecYsq_nonneg S X b b
    have := mt_cAp_nonneg hS b
    positivity
  rcases (entry_norm_bound_of_unitary hS b b).lt_or_eq with hb | hb
  swap
  · have hU0 : ∀ z, closeU (S b b) z = 0 := by
      intro z
      simp [closeU, closeAperture, hb]
    simp only [hU0, norm_zero]
    simp only [mul_zero, zero_mul, add_zero, zero_pow two_ne_zero, integral_zero]
    exact mul_nonneg hCw hΦ
  set ϖ := closeAperture (S b b) with hϖdef
  have hϖ : 0 < ϖ := by
    rw [hϖdef, closeAperture]; nlinarith [norm_nonneg (S b b)]
  have hpb : cAp S b = ϖ := rfl
  set u := cU S a b with hudef
  set v := cU S b c with hvdef
  have hu0 : 0 ≤ u := mt_cU_nonneg hS a b
  have hv0 : 0 ≤ v := mt_cU_nonneg hS b c
  set r := 5 / (1 + u + v) with hrdef
  have hr0 : 0 < r := by positivity
  set x := Real.sqrt (cH S a c * vecYsq S X a c) with hxdef
  set q := Real.sqrt (u * v) with hqdef
  set A := ‖S a b‖ with hAdef
  set B := ‖S b c‖ with hBdef
  set y1 := Real.sqrt (vecYsq S X b c) with hy1def
  set y2 := Real.sqrt (vecYsq S X a b) with hy2def
  set d3 := Real.sqrt (vecYsq S X b b) with hd3def
  set Al := A * y1 / ϖ + B * y2 / ϖ + r * (A * B * d3) / ϖ ^ 2 with hAl
  set K := x * q * Al + u * v * r ^ 2 * Al ^ 2 with hK
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hy10 : 0 ≤ y1 := Real.sqrt_nonneg _
  have hy20 : 0 ≤ y2 := Real.sqrt_nonneg _
  have hd30 : 0 ≤ d3 := Real.sqrt_nonneg _
  have hAl0 : 0 ≤ Al := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hcbA : ‖S c b‖ = B := by rw [hBdef, hsymE b c]
  have hbaA : ‖S b a‖ = A := by rw [hAdef, hsymE a b]
  have hmeas : Measurable fun y => ‖closeU (S b b) (closePhase β y)‖ := by
    unfold closeU closeGamma closePhase
    fun_prop
  have hpt : ∀ y ∈ I,
      (let U := closeU (S b b) (closePhase β y)
       let Δ := vecY (redheffer S b (closePhase β y)) X a c - vecY S X a c
       let dd := ‖Δ.1‖ ^ 2 + ‖Δ.2‖ ^ 2
       Real.sqrt (cH S a c * vecYsq S X a c) * ‖U‖ *
           Real.sqrt (cU S a b * cU S b c) * Real.sqrt dd +
         ‖U‖ ^ 2 * (cU S a b * cU S b c) * dd) ≤
        K * ‖closeU (S b b) (closePhase β y)‖ ^ 2 := by
    intro y hy
    have htr : ‖closeU (S b b) (closePhase β y)‖ ≤ r := hIsub hy
    have hz : ‖closePhase β y‖ = 1 := norm_closePhase hβ y
    set z := closePhase β y with hzdef
    set t := ‖closeU (S b b) z‖ with htdef
    have ht0 : 0 ≤ t := norm_nonneg _
    have hfv := first_variation' hS X b hb hz.le hab hcb
    set dd := ‖(vecY (redheffer S b z) X a c - vecY S X a c).1‖ ^ 2 +
      ‖(vecY (redheffer S b z) X a c - vecY S X a c).2‖ ^ 2 with hdddef
    have hdd0 : 0 ≤ dd := by positivity
    have hn1 : ‖closeU (S b b) z / (ϖ : ℂ) * S a b‖ = t / ϖ * A := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hϖ.le]
    have hn2 : ‖conj (closeU (S b b) z) / (ϖ : ℂ) * conj (S c b)‖ = t / ϖ * B := by
      rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hϖ.le, Complex.norm_conj, hcbA]
    have hn3 : ‖((t ^ 2 / ϖ ^ 2 : ℝ) : ℂ) * S a b * conj (S c b)‖ = t ^ 2 / ϖ ^ 2 * (A * B) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_conj, hcbA]
      ring
    have hsd : Real.sqrt dd ≤ t * Al := by
      have hΔ : vecY (redheffer S b z) X a c - vecY S X a c =
          (cmul (closeU (S b b) z / (ϖ : ℂ) * S a b) (vecY S X b c) +
            cmul (conj (closeU (S b b) z) / (ϖ : ℂ) * conj (S c b)) (vecY S X a b)) +
          cmul ((t ^ 2 / ϖ ^ 2 : ℝ) * S a b * conj (S c b)) (vecY S X b b) := by
        rw [hfv]; abel
      have h1 := mt_sqrtN_add
        (cmul (closeU (S b b) z / (ϖ : ℂ) * S a b) (vecY S X b c) +
          cmul (conj (closeU (S b b) z) / (ϖ : ℂ) * conj (S c b)) (vecY S X a b))
        (cmul ((t ^ 2 / ϖ ^ 2 : ℝ) * S a b * conj (S c b)) (vecY S X b b))
      have h2 := mt_sqrtN_add
        (cmul (closeU (S b b) z / (ϖ : ℂ) * S a b) (vecY S X b c))
        (cmul (conj (closeU (S b b) z) / (ϖ : ℂ) * conj (S c b)) (vecY S X a b))
      rw [mt_cmul_sqrt, mt_cmul_sqrt] at h2
      rw [mt_cmul_sqrt] at h1
      rw [hn1, hn2] at h2
      rw [hn3] at h1
      have h3 : t ^ 2 / ϖ ^ 2 * (A * B) * d3 ≤ t * (r * (A * B * d3) / ϖ ^ 2) := by
        have : t ^ 2 / ϖ ^ 2 * (A * B) * d3 = t * (t * (A * B * d3) / ϖ ^ 2) := by ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ ht0
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htr (by positivity))
          (sq_nonneg _)
      have e : t * Al = t / ϖ * A * y1 + t / ϖ * B * y2 + t * (r * (A * B * d3) / ϖ ^ 2) := by
        rw [hAl]; ring
      have ey1 : Real.sqrt (‖(vecY S X b c).1‖ ^ 2 + ‖(vecY S X b c).2‖ ^ 2) = y1 := rfl
      have ey2 : Real.sqrt (‖(vecY S X a b).1‖ ^ 2 + ‖(vecY S X a b).2‖ ^ 2) = y2 := rfl
      have ed3 : Real.sqrt (‖(vecY S X b b).1‖ ^ 2 + ‖(vecY S X b b).2‖ ^ 2) = d3 := rfl
      rw [ey1, ey2] at h2
      rw [ed3] at h1
      rw [hdddef, hΔ]
      linarith
    have hpr := mt_point_real hx0 ht0 htr hq0 (mul_nonneg hu0 hv0) (Real.sqrt_nonneg dd) hsd
    rw [Real.sq_sqrt hdd0] at hpr
    exact hpr
  have hint : Integrable (fun y => K * ‖closeU (S b b) (closePhase β y)‖ ^ 2) (ν.restrict I) := by
    refine Integrable.of_bound ((hmeas.pow_const 2).const_mul K).aestronglyMeasurable (K * r ^ 2)
      ((ae_restrict_iff' hI).2 (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hIsub hy) 2) hK0
  have hx2 : x ^ 2 = cH S a c * vecYsq S X a c :=
    Real.sq_sqrt (mul_nonneg (mt_cH_nonneg hS a c) (mt_vecYsq_nonneg S X a c))
  have hy12 : y1 ^ 2 = vecYsq S X b c := Real.sq_sqrt (mt_vecYsq_nonneg S X b c)
  have hy22 : y2 ^ 2 = vecYsq S X a b := Real.sq_sqrt (mt_vecYsq_nonneg S X a b)
  have hd32 : d3 ^ 2 = vecYsq S X b b := Real.sq_sqrt (mt_vecYsq_nonneg S X b b)
  have hcPab : cP S a b = A ^ 2 / cAp S a := rfl
  have hcPcb : cP S c b = B ^ 2 / cAp S c := by rw [cP, hcbA]
  have hcPba : cP S b a = A ^ 2 / ϖ := by rw [cP, hbaA, hpb]
  have hcPbc : cP S b c = B ^ 2 / ϖ := rfl
  have hcHbc : cH S b c = v / (1 + v) := rfl
  have hcHab : cH S a b = u / (1 + u) := rfl
  have hcost := mt_cost_real hx0 hq0 (Real.sq_sqrt (mul_nonneg hu0 hv0)) hu0 hv0 hϖ
    (mt_cAp_nonneg hS a) (mt_cAp_nonneg hS c) hA0 hB0 hy10 hy20 hd30 rfl rfl rfl
  rw [hx2, hy12, hy22, hd32] at hcost
  rw [hcPab, hcPcb, hcPba, hcPbc, hcHbc, hcHab, hpb]
  refine le_trans (integral_mono_of_nonneg ?_ hint ?_) ?_
  · refine ae_of_all _ fun y => ?_
    dsimp only
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hu0 hv0)) (by positivity))
  · exact (ae_restrict_iff' hI).2 (ae_of_all _ fun y hy => hpt y hy)
  calc ∫ y in I, K * ‖closeU (S b b) (closePhase β y)‖ ^ 2 ∂ν =
        K * ∫ y in I, ‖closeU (S b b) (closePhase β y)‖ ^ 2 ∂ν := integral_const_mul _ _
    _ ≤ K * (Cw * ϖ * r) := mul_le_mul_of_nonneg_left (hW (S b b) hb r hr0 I hI hIsub) hK0
    _ = Cw * (ϖ * r * K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost hCw

/-- `Σ^θ_{a,b,c} P̂_ab ĥ_ac |Ŷ_ac|² ≤ V₁^∨` over distinct triples, for scores in `[0, 1]`. -/
private theorem mt_sum1 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (cP S a b * (cH S a c * vecYsq S X a c)) ≤ scoreV1or 𝒜 S X θ := by
  unfold scoreV1or
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mt_sum_offdiag_comm (𝒜.erase a)
    (fun b c => θ a * θ c * (cP S a b * (cH S a c * vecYsq S X a c)))]
  refine Finset.sum_le_sum fun c _ => ?_
  have hH : 0 ≤ cH S a c * vecYsq S X a c :=
    mul_nonneg (mt_cH_nonneg hS a c) (mt_vecYsq_nonneg S X a c)
  have hP := mt_cP_sum_le hS a ((𝒜.erase a).erase c) (by simp)
  calc ∑ b ∈ (𝒜.erase a).erase c, θ a * θ c * (cP S a b * (cH S a c * vecYsq S X a c)) =
        θ a * θ c * (cH S a c * vecYsq S X a c) * ∑ b ∈ (𝒜.erase a).erase c, cP S a b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ θ a * θ c * (cH S a c * vecYsq S X a c) * 1 :=
        mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg (hθ a).1 (hθ c).1) hH)
    _ ≤ θ a * cH S a c * vecYsq S X a c := by
        have := mul_le_mul_of_nonneg_left (hθ c).2 (mul_nonneg (hθ a).1 hH)
        linarith

/-- `Σ^θ_{a,b,c} P̂_bc ĥ_ab |Ŷ_ab|² ≤ V₁^∨` over distinct triples, for scores in `[0, 1]`. -/
private theorem mt_sum4 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (cP S b c * (cH S a b * vecYsq S X a b)) ≤ scoreV1or 𝒜 S X θ := by
  unfold scoreV1or
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hH : 0 ≤ cH S a b * vecYsq S X a b :=
    mul_nonneg (mt_cH_nonneg hS a b) (mt_vecYsq_nonneg S X a b)
  have hP := mt_cP_sum_le hS b ((𝒜.erase a).erase b) (by simp)
  calc ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c * (cP S b c * (cH S a b * vecYsq S X a b)) ≤
        ∑ c ∈ (𝒜.erase a).erase b, θ a * (cH S a b * vecYsq S X a b) * cP S b c := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hθ c).2
          (mul_nonneg (mul_nonneg (hθ a).1 hH) (mt_cP_nonneg hS b c))
        linarith
    _ = θ a * (cH S a b * vecYsq S X a b) * ∑ c ∈ (𝒜.erase a).erase b, cP S b c :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ θ a * (cH S a b * vecYsq S X a b) * 1 :=
        mul_le_mul_of_nonneg_left hP (mul_nonneg (hθ a).1 hH)
    _ = θ a * cH S a b * vecYsq S X a b := by ring

/-- `Σ^θ_{a,b,c} P̂_ba P̂_bc |D̂_b|²/ϖ_b ≤ V_*` over distinct triples, for scores in `[0, 1]`. -/
private theorem mt_sum5 {S : Matrix κ κ ℂ} (hS : S ∈ unitaryGroup κ ℂ) (𝒜 : Finset κ) (X : κ → F)
    {θ : κ → ℝ} (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) :
    ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b)) ≤
      scoreVstar 𝒜 S X θ := by
  have hV0 : 0 ≤ scoreV0 𝒜 S X θ := by
    unfold scoreV0
    exact Finset.sum_nonneg fun a _ =>
      div_nonneg (mul_nonneg (hθ a).1 (sq_nonneg _)) (mt_cAp_nonneg hS a)
  unfold scoreVstar
  have h : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b)) ≤
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hE : 0 ≤ θ a * cP S b a * (vecYsq S X b b / cAp S b) :=
      mul_nonneg (mul_nonneg (hθ a).1 (mt_cP_nonneg hS b a))
        (div_nonneg (mt_vecYsq_nonneg S X b b) (mt_cAp_nonneg hS b))
    have hP := mt_cP_sum_le hS b ((𝒜.erase a).erase b) (by simp)
    calc ∑ c ∈ (𝒜.erase a).erase b,
          θ a * θ c * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b)) ≤
          ∑ c ∈ (𝒜.erase a).erase b, θ a * cP S b a * (vecYsq S X b b / cAp S b) * cP S b c := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hθ c).2 (mul_nonneg hE (mt_cP_nonneg hS b c))
          linarith
      _ = θ a * cP S b a * (vecYsq S X b b / cAp S b) *
            ∑ c ∈ (𝒜.erase a).erase b, cP S b c := (Finset.mul_sum _ _ _).symm
      _ ≤ θ a * cP S b a * (vecYsq S X b b / cAp S b) * 1 := mul_le_mul_of_nonneg_left hP hE
      _ = θ a * cP S b a * ‖vecD S X b‖ ^ 2 / cAp S b := by
          rw [mt_vecYsq_diag]; ring
  linarith

/-- (41.28): for measurable windows `I_abc ⊆ {|U_b| ≤ 5R}`, `R = 1/(1 + w)`,
`Σ^θ ∫_I (X⁰_ac |U||F||ΔT₀| + |U|²|F|²|ΔT₀|²) dν ≤ C(V₁^∨ + V_*)`, scores in `[0, 1]`. -/
theorem mixed_terms {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℂ), S ∈ unitaryGroup κ ℂ →
      Sᵀ = S → ∀ (𝒜 : Finset κ) (X : κ → F) (θ : κ → ℝ), (∀ a, 0 ≤ θ a ∧ θ a ≤ 1) →
      ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ →
      ∀ I : κ → κ → κ → Set ℝ, (∀ a b c, MeasurableSet (I a b c)) →
      (∀ a b c, I a b c ⊆
        {y | ‖closeU (S b b) (closePhase β y)‖ ≤ 5 / (1 + cU S a b + cU S b c)}) →
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b, θ a * θ c *
          ∫ y in I a b c,
            (let U := closeU (S b b) (closePhase β y)
             let Δ := vecY (redheffer S b (closePhase β y)) X a c - vecY S X a c
             let dd := ‖Δ.1‖ ^ 2 + ‖Δ.2‖ ^ 2
             Real.sqrt (cH S a c * vecYsq S X a c) * ‖U‖ *
                 Real.sqrt (cU S a b * cU S b c) * Real.sqrt dd +
               ‖U‖ ^ 2 * (cU S a b * cU S b c) * dd) ∂(shiftLaw χ Λ β.toNNReal) ≤
        C * (scoreV1or 𝒜 S X θ + scoreVstar 𝒜 S X θ) := by
  obtain ⟨c₀, Cw, hc₀, hCw, hW⟩ := window_moments hχ
  refine ⟨c₀, 10000 * Cw, hc₀, by positivity, ?_⟩
  intro κ _ _ S hS hsym 𝒜 X θ hθ β Λ hβ hΛ hβΛ I hI hIsub
  have := mt_shiftLaw_finite χ Λ β.toNNReal
  have hW2 : ∀ s : ℂ, ‖s‖ < 1 → ∀ r : ℝ, 0 < r → ∀ J : Set ℝ, MeasurableSet J →
      J ⊆ {y | ‖closeU s (closePhase β y)‖ ≤ r} →
      ∫ y in J, ‖closeU s (closePhase β y)‖ ^ 2 ∂(shiftLaw χ Λ β.toNNReal) ≤
        Cw * closeAperture s * r := by
    intro s hs r hr J hJ hJsub
    have h := hW β Λ hβ hΛ hβΛ s hs r hr J hJ hJsub 2 le_rfl
    norm_num at h
    exact h
  have hstep := Finset.sum_le_sum fun a (_ : a ∈ 𝒜) =>
    Finset.sum_le_sum fun b (hb : b ∈ 𝒜.erase a) =>
      Finset.sum_le_sum fun c (hc : c ∈ (𝒜.erase a).erase b) => mul_le_mul_of_nonneg_left
        (mt_triple hS hsym X hβ hCw.le hW2 (Ne.symm (Finset.mem_erase.1 hb).1)
          (Finset.mem_erase.1 hc).1 (hI a b c) (hIsub a b c))
        (mul_nonneg (hθ a).1 (hθ c).1)
  refine hstep.trans ?_
  have hsplit : ∀ a b c, θ a * θ c * (Cw * (2 * (cP S a b * (cH S a c * vecYsq S X a c)) +
      cP S c b * (cH S a c * vecYsq S X a c) +
      400 * (cP S b a * (cH S b c * vecYsq S X b c)) +
      400 * (cP S b c * (cH S a b * vecYsq S X a b)) +
      10000 * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b)))) =
      (2 * Cw) * (θ a * θ c * (cP S a b * (cH S a c * vecYsq S X a c))) +
      Cw * (θ a * θ c * (cP S c b * (cH S a c * vecYsq S X a c))) +
      (400 * Cw) * (θ a * θ c * (cP S b a * (cH S b c * vecYsq S X b c))) +
      (400 * Cw) * (θ a * θ c * (cP S b c * (cH S a b * vecYsq S X a b))) +
      (10000 * Cw) * (θ a * θ c * (cP S b a * cP S b c * (vecYsq S X b b / cAp S b))) :=
    fun a b c => by ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hHc : ∀ i k, cH S k i * vecYsq S X k i = cH S i k * vecYsq S X i k := by
    intro i k
    rw [cH, cH, mt_cU_comm hsym k i, mt_vecYsq_comm S X k i]
  have h2 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      θ a * θ c * (cP S c b * (cH S a c * vecYsq S X a c)) =
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (cP S a b * (cH S a c * vecYsq S X a c)) := by
    rw [mt_sum_swap13]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [hHc a c]
    ring
  have h3 : ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
      θ a * θ c * (cP S b a * (cH S b c * vecYsq S X b c)) =
      ∑ a ∈ 𝒜, ∑ b ∈ 𝒜.erase a, ∑ c ∈ (𝒜.erase a).erase b,
        θ a * θ c * (cP S b c * (cH S a b * vecYsq S X a b)) := by
    rw [mt_sum_swap13]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [hHc a b]
    ring
  rw [h2, h3]
  have hT1 := mt_sum1 hS 𝒜 X hθ
  have hT4 := mt_sum4 hS 𝒜 X hθ
  have hT5 := mt_sum5 hS 𝒜 X hθ
  have hV1 : 0 ≤ scoreV1or 𝒜 S X θ := by
    unfold scoreV1or
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (hθ a).1 (mt_cH_nonneg hS a c)) (mt_vecYsq_nonneg S X a c)
  have k1 := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 3 * Cw by positivity)
  have k4 := mul_le_mul_of_nonneg_left hT4 (show 0 ≤ 800 * Cw by positivity)
  have k5 := mul_le_mul_of_nonneg_left hT5 (show 0 ≤ 10000 * Cw by positivity)
  have kV := mul_nonneg hCw.le hV1
  nlinarith

end MixedTerms

end Anderson2D.Variation
