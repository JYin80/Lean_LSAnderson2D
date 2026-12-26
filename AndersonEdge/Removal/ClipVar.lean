module

public import AndersonEdge.Removal.Basic
public import AndersonEdge.Removal.StageDefs
public import AndersonEdge.Removal.EntropyVar
public import Anderson2D.Profiles.ClipVar

/-!
# The square rate of the clipped entropy

The variance step in the proof of (55.3) [eq:C13], §55.2 [sub:entropy-2].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace AndersonEdge

open Anderson2D Anderson2D.Variation
open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### One row of the row-argument change

For one row with weights `x_l` before and `W'_l` after a closure, the change of
`Σ_k W'_k v_k Λ(u_k, h'_k)` from the row argument `u_k = Σ_l x_l φ_{kl}/α` to
`u'_k = Σ_l W'_l φ_{kl}/α'`, minus a linear form `Σ_l t_l M_l`, is bounded by the size
`D = Σ_l |W'_l − x_l|` of the row change. -/

section Row

variable {ι : Type*} [Fintype ι]

/-- `|log a' − log a − (a' − a)/a| ≤ (a' − a)²/ϑ²` for `a, a' ≥ ϑ > 0`. -/
private theorem cv_log_taylor {ϑ a a' : ℝ} (hϑ : 0 < ϑ) (ha : ϑ ≤ a) (ha' : ϑ ≤ a') :
    |Real.log a' - Real.log a - (a' - a) / a| ≤ (a' - a) ^ 2 / ϑ ^ 2 := by
  have ha0 : 0 < a := by linarith
  have ha'0 : 0 < a' := by linarith
  have hlo : (a' - a) / a' ≤ Real.log a' - Real.log a := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 ha'0); rw [Real.log_div ha0.ne' ha'0.ne'] at h
    have : a / a' - 1 = -((a' - a) / a') := by field_simp; ring
    linarith
  have hhi : Real.log a' - Real.log a ≤ (a' - a) / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha'0 ha0); rw [Real.log_div ha'0.ne' ha0.ne'] at h
    have : a' / a - 1 = (a' - a) / a := by field_simp
    linarith
  have hgap : (a' - a) / a - (a' - a) / a' = (a' - a) ^ 2 / (a * a') := by
    field_simp
  have hden : (a' - a) ^ 2 / (a * a') ≤ (a' - a) ^ 2 / ϑ ^ 2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity); nlinarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a' - a)]

/-- `log(1 + s/ϑ) = log(ϑ + s) − log ϑ` for `s ≥ 0`. -/
private theorem cv_log_one_add {ϑ s : ℝ} (hϑ : 0 < ϑ) (hs : 0 ≤ s) :
    Real.log (1 + s / ϑ) = Real.log (ϑ + s) - Real.log ϑ := by
  rw [← Real.log_div (by linarith) hϑ.ne']
  congr 1; field_simp

/-- `|1/(ϑ + a) − 1/(ϑ + b)| ≤ ϑ⁻² min(1, |a − b|)` for `a, b ≥ 0`, `0 < ϑ ≤ 1`. -/
private theorem cv_inv_diff {ϑ a b : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |1 / (ϑ + a) - 1 / (ϑ + b)| ≤ (ϑ ^ 2)⁻¹ * min 1 |a - b| := by
  have hA : 0 < ϑ + a := by linarith
  have hB : 0 < ϑ + b := by linarith
  have hϑ2 : 0 < ϑ ^ 2 := by positivity
  have hprod : ϑ ^ 2 ≤ (ϑ + a) * (ϑ + b) := by nlinarith
  rcases le_total |a - b| 1 with h | h
  · have e : 1 / (ϑ + a) - 1 / (ϑ + b) = (b - a) / ((ϑ + a) * (ϑ + b)) := by
      field_simp; ring
    rw [min_eq_right h, e, abs_div, abs_of_pos (mul_pos hA hB), abs_sub_comm,
      div_le_iff₀ (mul_pos hA hB), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hϑ2]
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  · rw [min_eq_left h, mul_one]
    have h1 : 1 / (ϑ + a) ≤ 1 / ϑ := one_div_le_one_div_of_le hϑ (by linarith)
    have h2 : 1 / (ϑ + b) ≤ 1 / ϑ := one_div_le_one_div_of_le hϑ (by linarith)
    have h1' : 0 < 1 / (ϑ + a) := by positivity
    have h2' : 0 < 1 / (ϑ + b) := by positivity
    have hϑϑ : 1 / ϑ ≤ (ϑ ^ 2)⁻¹ := by
      rw [one_div, inv_le_inv₀ hϑ hϑ2]; nlinarith
    have : |1 / (ϑ + a) - 1 / (ϑ + b)| ≤ 1 / ϑ := by
      rw [abs_le]; constructor <;> linarith
    linarith

/-- The row change. With `Δ_l = W'_l − x_l`, `D = Σ_l |Δ_l|`, `m = Σ_k x_k v_k/α`
and `M_l = Σ_k (x_k/α) v_k (φ_{kl} − u_k)/(ϑ + u_k + h_k)`, the change of
`Σ_k W'_k v_k Λ(·, h'_k)` from `u` to `u'` minus `Σ_l t_l M_l` is bounded by the denominator
term, the numerator term, the outer weights, the change of `h` and the Taylor remainder. -/
private theorem cv_row {ϑ α α' : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hα : 0 < α) (hα' : 0 < α')
    {x W' v u u' h h' t : ι → ℝ} {φ : ι → ι → ℝ}
    (hv : ∀ k, 0 ≤ v k) (hx : ∀ k, 0 ≤ x k) (hW' : ∀ k, 0 ≤ W' k)
    (hφ : ∀ k l, 0 ≤ φ k l ∧ φ k l ≤ 1) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1)
    (hu' : ∀ k, 0 ≤ u' k ∧ u' k ≤ 1) (hh : ∀ k, 0 ≤ h k) (hh' : ∀ k, 0 ≤ h' k)
    (hαx : ∑ l, x l = α) (hαW : ∑ l, W' l = α')
    (hux : ∀ k, α * u k = ∑ l, x l * φ k l) (hu'W : ∀ k, α' * u' k = ∑ l, W' l * φ k l) :
    |(∑ k, W' k * v k * (Real.log (1 + (u' k + h' k) / ϑ) - Real.log (1 + (u k + h' k) / ϑ))) -
        ∑ l, t l * ∑ k, x k / α * v k * (1 / (ϑ + u k + h k)) * (φ k l - u k)| ≤
      (ϑ ^ 2)⁻¹ * (|α / α' - 1| * (∑ k, x k / α * v k) * (∑ l, |W' l - x l|) +
        (∑ k, x k / α * v k) * (∑ l, |W' l - x l - t l|) +
        (∑ l, |W' l - x l|) / α' * (∑ k, |W' k - x k| * v k) +
        (∑ k, W' k * v k * min 1 |h' k - h k|) * min 1 ((∑ l, |W' l - x l|) / α') +
        (∑ k, W' k * v k) * min 1 ((∑ l, |W' l - x l|) / α') ^ 2) := by
  set D := ∑ l, |W' l - x l| with hD; set m := ∑ k, x k / α * v k with hm
  set r := min 1 (D / α') with hr; set lam : ι → ℝ := fun k => 1 / (ϑ + u k + h k) with hlam
  set lam' : ι → ℝ := fun k => 1 / (ϑ + u k + h' k) with hlam'
  set M : ι → ℝ := fun l => ∑ k, x k / α * v k * lam k * (φ k l - u k) with hM
  set g : ι → ℝ := fun k => ∑ l, (W' l - x l) * (φ k l - u k) with hg
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (hx k) hα.le) (hv k)
  have hr0 : 0 ≤ r := le_min zero_le_one (div_nonneg hD0 hα'.le)
  have hr1 : r ≤ 1 := min_le_left _ _; have hϑ2 : 0 < ϑ ^ 2 := by positivity
  have hϑϑ : ϑ⁻¹ ≤ (ϑ ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hϑ hϑ2]; nlinarith
  -- the row argument after the closure
  have hgk : ∀ k, α' * (u' k - u k) = g k := by
    intro k
    have e : g k = (∑ l, W' l * φ k l) - (∑ l, x l * φ k l) - ((∑ l, W' l) - ∑ l, x l) * u k := by
      simp only [hg, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [e, hαW, hαx, ← hux, ← hu'W]; ring
  have hφu : ∀ k l, |φ k l - u k| ≤ 1 := fun k l => by
    rw [abs_le]; constructor <;> linarith [(hφ k l).1, (hφ k l).2, (hu k).1, (hu k).2]
  have hgD : ∀ k, |g k| ≤ D := by
    intro k
    calc |g k| ≤ ∑ l, |(W' l - x l) * (φ k l - u k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |W' l - x l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφu k l)
  have hdu : ∀ k, |u' k - u k| ≤ r := by
    intro k; refine le_min ?_ ?_
    · rw [abs_le]; constructor <;> linarith [(hu k).1, (hu k).2, (hu' k).1, (hu' k).2]
    · have e : u' k - u k = g k / α' := by rw [← hgk k]; field_simp
      rw [e, abs_div, abs_of_pos hα']; exact div_le_div_of_nonneg_right (hgD k) hα'.le
  have hlam0 : ∀ k, 0 < lam k := fun k => by
    simp only [hlam]; have := (hu k).1; have := hh k; positivity
  have hlam1 : ∀ k, lam k ≤ ϑ⁻¹ := fun k => by
    simp only [hlam]; rw [one_div]; exact inv_anti₀ hϑ (by linarith [(hu k).1, hh k])
  have hMb : ∀ l, |M l| ≤ m * ϑ⁻¹ := by
    intro l
    calc |M l| ≤ ∑ k, |x k / α * v k * lam k * (φ k l - u k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, x k / α * v k * ϑ⁻¹ := Finset.sum_le_sum fun k _ => by
          have h0 : 0 ≤ x k / α * v k := mul_nonneg (div_nonneg (hx k) hα.le) (hv k)
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (hlam0 k)]
          calc x k / α * v k * lam k * |φ k l - u k| ≤ x k / α * v k * ϑ⁻¹ * 1 := by
                gcongr
                · exact hlam1 k
                · exact hφu k l
            _ = x k / α * v k * ϑ⁻¹ := mul_one _
      _ = m * ϑ⁻¹ := by rw [hm, Finset.sum_mul]
  -- the Taylor expansion in the row argument
  set R : ι → ℝ := fun k => Real.log (1 + (u' k + h' k) / ϑ) -
    Real.log (1 + (u k + h' k) / ϑ) - lam' k * (u' k - u k) with hR
  have hRb : ∀ k, |R k| ≤ (ϑ ^ 2)⁻¹ * r ^ 2 := by
    intro k; have h1 := cv_log_one_add hϑ (add_nonneg (hu' k).1 (hh' k))
    have h2 := cv_log_one_add hϑ (add_nonneg (hu k).1 (hh' k))
    have hT := cv_log_taylor hϑ (a := ϑ + (u k + h' k)) (a' := ϑ + (u' k + h' k))
      (by linarith [(hu k).1, hh' k]) (by linarith [(hu' k).1, hh' k])
    have e : R k = Real.log (ϑ + (u' k + h' k)) - Real.log (ϑ + (u k + h' k)) -
        (ϑ + (u' k + h' k) - (ϑ + (u k + h' k))) / (ϑ + (u k + h' k)) := by
      simp only [hR, hlam', h1, h2]; field_simp; ring
    rw [e]; refine hT.trans ?_
    have e2 : ϑ + (u' k + h' k) - (ϑ + (u k + h' k)) = u' k - u k := by ring
    rw [e2, div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hϑ2.le)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdu k) 2
  have hdlam : ∀ k, |lam' k - lam k| ≤ (ϑ ^ 2)⁻¹ * min 1 |h' k - h k| := by
    intro k; have := cv_inv_diff hϑ hϑ1 (add_nonneg (hu k).1 (hh' k)) (add_nonneg (hu k).1 (hh k))
    simp only [hlam, hlam']
    rw [show ϑ + u k + h' k = ϑ + (u k + h' k) by ring,
      show ϑ + u k + h k = ϑ + (u k + h k) by ring]
    rw [show u k + h' k - (u k + h k) = h' k - h k by ring] at this
    exact this
  -- the decomposition
  have hsplit : ∑ k, W' k * v k * (Real.log (1 + (u' k + h' k) / ϑ) -
      Real.log (1 + (u k + h' k) / ϑ)) =
      (∑ k, W' k * v k * lam k * (u' k - u k)) +
        (∑ k, W' k * v k * (lam' k - lam k) * (u' k - u k)) + ∑ k, W' k * v k * R k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; simp only [hR]; ring
  have hmain : ∑ k, W' k * v k * lam k * (u' k - u k) =
      α / α' * (∑ l, (W' l - x l) * M l) + 1 / α' * ∑ k, (W' k - x k) * v k * lam k * g k := by
    have e1 : ∀ k, W' k * v k * lam k * (u' k - u k) =
        1 / α' * (x k * v k * lam k * g k) + 1 / α' * ((W' k - x k) * v k * lam k * g k) := by
      intro k; rw [← hgk k]; field_simp; ring
    have e2 : ∑ k, x k * v k * lam k * g k = α * ∑ l, (W' l - x l) * M l := by
      simp only [hg, hM, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_; field_simp
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, e2]
    field_simp
  have hlin : ∑ l, t l * ∑ k, x k / α * v k * (1 / (ϑ + u k + h k)) * (φ k l - u k) =
      ∑ l, t l * M l := rfl
  rw [hlin, hsplit, hmain]
  have hdec : α / α' * (∑ l, (W' l - x l) * M l) +
      1 / α' * (∑ k, (W' k - x k) * v k * lam k * g k) +
      (∑ k, W' k * v k * (lam' k - lam k) * (u' k - u k)) + (∑ k, W' k * v k * R k) -
        ∑ l, t l * M l =
      (α / α' - 1) * (∑ l, (W' l - x l) * M l) + (∑ l, (W' l - x l - t l) * M l) +
        1 / α' * (∑ k, (W' k - x k) * v k * lam k * g k) +
        (∑ k, W' k * v k * (lam' k - lam k) * (u' k - u k)) + ∑ k, W' k * v k * R k := by
    have : ∑ l, (W' l - x l - t l) * M l = (∑ l, (W' l - x l) * M l) - ∑ l, t l * M l := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]; ring
  rw [hdec]
  -- the five bounds
  have b1 : |(α / α' - 1) * ∑ l, (W' l - x l) * M l| ≤ |α / α' - 1| * m * D * ϑ⁻¹ := by
    rw [abs_mul]
    have : |∑ l, (W' l - x l) * M l| ≤ D * (m * ϑ⁻¹) := by
      calc _ ≤ ∑ l, |(W' l - x l) * M l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, |W' l - x l| * (m * ϑ⁻¹) := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb l) (abs_nonneg _)
        _ = D * (m * ϑ⁻¹) := by rw [← Finset.sum_mul]
    calc |α / α' - 1| * |∑ l, (W' l - x l) * M l| ≤ |α / α' - 1| * (D * (m * ϑ⁻¹)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  have b2 : |∑ l, (W' l - x l - t l) * M l| ≤ m * (∑ l, |W' l - x l - t l|) * ϑ⁻¹ := by
    calc _ ≤ ∑ l, |(W' l - x l - t l) * M l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |W' l - x l - t l| * (m * ϑ⁻¹) := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb l) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have b3 : |1 / α' * ∑ k, (W' k - x k) * v k * lam k * g k| ≤
      D / α' * (∑ k, |W' k - x k| * v k) * ϑ⁻¹ := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / α')]
    have : |∑ k, (W' k - x k) * v k * lam k * g k| ≤ (∑ k, |W' k - x k| * v k) * (ϑ⁻¹ * D) := by
      calc _ ≤ ∑ k, |(W' k - x k) * v k * lam k * g k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, |W' k - x k| * v k * (ϑ⁻¹ * D) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hv k), abs_of_pos (hlam0 k), mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hlam1 k) (hgD k) (abs_nonneg _)
              (inv_nonneg.2 hϑ.le)) (mul_nonneg (abs_nonneg _) (hv k))
        _ = _ := by rw [Finset.sum_mul]
    calc 1 / α' * |∑ k, (W' k - x k) * v k * lam k * g k| ≤
        1 / α' * ((∑ k, |W' k - x k| * v k) * (ϑ⁻¹ * D)) := by gcongr
      _ = _ := by field_simp
  have b4 : |∑ k, W' k * v k * (lam' k - lam k) * (u' k - u k)| ≤
      (ϑ ^ 2)⁻¹ * ((∑ k, W' k * v k * min 1 |h' k - h k|) * r) := by
    calc _ ≤ ∑ k, |W' k * v k * (lam' k - lam k) * (u' k - u k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, W' k * v k * ((ϑ ^ 2)⁻¹ * min 1 |h' k - h k|) * r := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hW' k), abs_of_nonneg (hv k)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hdlam k) (mul_nonneg (hW' k) (hv k)))
            (hdu k) (abs_nonneg _) (mul_nonneg (mul_nonneg (hW' k) (hv k))
              (mul_nonneg (inv_nonneg.2 hϑ2.le) (le_min zero_le_one (abs_nonneg _))))
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have b5 : |∑ k, W' k * v k * R k| ≤ (ϑ ^ 2)⁻¹ * ((∑ k, W' k * v k) * r ^ 2) := by
    calc _ ≤ ∑ k, |W' k * v k * R k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, W' k * v k * ((ϑ ^ 2)⁻¹ * r ^ 2) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (hW' k), abs_of_nonneg (hv k)]
          exact mul_le_mul_of_nonneg_left (hRb k) (mul_nonneg (hW' k) (hv k))
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hA1 : 0 ≤ |α / α' - 1| * m * D := by positivity
  have hA2 : 0 ≤ m * (∑ l, |W' l - x l - t l|) :=
    mul_nonneg hm0 (Finset.sum_nonneg fun l _ => abs_nonneg _)
  have hA3 : 0 ≤ D / α' * (∑ k, |W' k - x k| * v k) := mul_nonneg (div_nonneg hD0 hα'.le)
      (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hv k))
  have c1 : |α / α' - 1| * m * D * ϑ⁻¹ ≤ |α / α' - 1| * m * D * (ϑ ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left hϑϑ hA1
  have c2 : m * (∑ l, |W' l - x l - t l|) * ϑ⁻¹ ≤ m * (∑ l, |W' l - x l - t l|) * (ϑ ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left hϑϑ hA2
  have c3 : D / α' * (∑ k, |W' k - x k| * v k) * ϑ⁻¹ ≤
      D / α' * (∑ k, |W' k - x k| * v k) * (ϑ ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_left hϑϑ hA3
  calc _ ≤ |(α / α' - 1) * ∑ l, (W' l - x l) * M l| + |∑ l, (W' l - x l - t l) * M l| +
        |1 / α' * ∑ k, (W' k - x k) * v k * lam k * g k| +
        |∑ k, W' k * v k * (lam' k - lam k) * (u' k - u k)| + |∑ k, W' k * v k * R k| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by
        nlinarith [b1, b2, b3, b4, b5, c1, c2, c3]



set_option maxHeartbeats 1000000 in
-- the scalar inequalities of the row bound exceed the default limit
/-- A row with `ε ≤ 1/8`, in scalar form: the five terms of the row change are
at most `200 (εαm + UC + E + p d α m + p x_j m + p x_j v_j)`. -/
private theorem cv_good {α α' m A Y P D U ε p di C E Tv Rv R2 Wv S4 Tw xj vj : ℝ}
    (hα : 0 < α) (hm : 0 ≤ m) (hU0 : 0 ≤ U) (hU2 : U ≤ 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8)
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 32) (hdi0 : 0 ≤ di) (hdi1 : di ≤ 1) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hxj0 : 0 ≤ xj) (hxj : xj ≤ α) (hvj : 0 ≤ vj)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 32 / 31 * U * ε * α) (hA0 : 0 ≤ A) (hA2 : A ^ 2 ≤ 4 * α * Y)
    (hP0 : 0 ≤ P) (hP : P ≤ p * (di * (2 * α + 2 * Y) + 2 * xj + 2 * Y))
    (hD0 : 0 ≤ D) (hD : D ≤ A + Y + P) (hα' : 72 / 100 * α ≤ α')
    (hrat : |α / α' - 1| ≤ (p * di + 2 * ε) / (72 / 100))
    (hTv0 : 0 ≤ Tv) (hTv : Tv ≤ U * (α * m + C))
    (hcross : A / α * Tv ≤ 2 * (32 / 31) * U * ε * α * m + 2 * U ^ 2 * C)
    (hRv0 : 0 ≤ Rv) (hRv : Rv ≤ 2 * p * di * α * m + 2 * p * xj * vj + 6 / 5 * U ^ 2 * C)
    (hR2 : R2 ≤ Y + P) (hWv : Wv ≤ 2 * α * m + 2 * U ^ 2 * C)
    (hS4 : S4 ≤ Tv + U ^ 2 * C + 2 * ε * α * m + 3 * E)
    (hTw : Tw ≤ Tv + Rv) :
    |α / α' - 1| * m * D + m * R2 + D / α' * Tw + S4 * min 1 (D / α') + Wv * min 1 (D / α') ^ 2 ≤
      200 * (ε * α * m + U * C + E + p * di * α * m + p * xj * m + p * xj * vj) := by
  have hα'0 : 0 < α' := by linarith
  have hUU : U ^ 2 ≤ 2 * U := by nlinarith
  have hYa : Y ≤ 26 / 100 * α := by
    have : U * ε ≤ 2 * (1 / 8) := mul_le_mul hU2 hε hε0 (by norm_num)
    have : 32 / 31 * U * ε * α ≤ 32 / 31 * (2 * (1 / 8)) * α := by
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 32 / 31); nlinarith
    linarith
  have hAa : A ≤ 102 / 100 * α := by nlinarith
  have hPa : P ≤ 16 / 100 * α := by
    have h1 : di * (2 * α + 2 * Y) ≤ 1 * (2 * α + 2 * Y) :=
      mul_le_mul_of_nonneg_right hdi1 (by linarith)
    have h2 : p * (di * (2 * α + 2 * Y) + 2 * xj + 2 * Y) ≤
        1 / 32 * (2 * α + 2 * Y + 2 * xj + 2 * Y) :=
      mul_le_mul hp (by linarith) (by positivity) (by norm_num)
    linarith
  have hDa : D ≤ 144 / 100 * α := by linarith
  -- the ratio `r = D/α'`
  have hr0 : 0 ≤ D / α' := div_nonneg hD0 hα'0.le
  have hrA : D / α' ≤ (A + Y + P) / (72 / 100 * α) :=
    div_le_div₀ (by linarith) hD (by positivity) hα'
  generalize D / α' = r at hr0 hrA ⊢
  have hr2 : r ≤ 2 := by
    refine hrA.trans ?_; rw [div_le_iff₀ (by positivity)]; linarith
  have hYm : m * Y ≤ 64 / 31 * (ε * α * m) := by
    have : m * Y ≤ m * (32 / 31 * U * ε * α) := mul_le_mul_of_nonneg_left hY hm
    have h2 : U * (ε * α * m) ≤ 2 * (ε * α * m) := mul_le_mul_of_nonneg_right hU2 (by positivity)
    linear_combination this + 32 / 31 * h2
  have hPm : m * P ≤ 2 * (p * di * α * m) + 2 * (p * xj * m) + 1 / 2 * (ε * α * m) := by
    have h1 : m * P ≤ m * (p * (di * (2 * α + 2 * Y) + 2 * xj + 2 * Y)) :=
      mul_le_mul_of_nonneg_left hP hm
    have h2 : p * di * (m * Y) ≤ 1 / 32 * 1 * (64 / 31 * (ε * α * m)) :=
      mul_le_mul (mul_le_mul hp hdi1 hdi0 (by norm_num)) hYm (by positivity) (by norm_num)
    have h3 : p * (m * Y) ≤ 1 / 32 * (64 / 31 * (ε * α * m)) :=
      mul_le_mul hp hYm (by positivity) (by norm_num)
    have h4 : 0 ≤ ε * α * m := by positivity
    linarith only [h1, h2, h3, h4]
  -- T1
  have t1 : |α / α' - 1| * m * D ≤ 2 * (p * di * α * m) + 4 * (ε * α * m) := by
    have h := mul_le_mul hrat (mul_le_mul_of_nonneg_left hDa hm) (by positivity) (by positivity)
    calc |α / α' - 1| * m * D = |α / α' - 1| * (m * D) := by ring
      _ ≤ (p * di + 2 * ε) / (72 / 100) * (m * (144 / 100 * α)) := h
      _ = _ := by ring
  -- T2
  have t2 : m * R2 ≤ 64 / 31 * (ε * α * m) + 2 * (p * di * α * m) + 2 * (p * xj * m) +
      1 / 2 * (ε * α * m) := by
    have := mul_le_mul_of_nonneg_left hR2 hm; linarith
  -- the cross product `r · Tv`
  have hrTv : r * Tv ≤ 100 / 72 * (2 * (32 / 31) * U * ε * α * m + 2 * U ^ 2 * C +
      (U * (m * Y) + 26 / 100 * (U * C)) + (U * (m * P) + 16 / 100 * (U * C))) := by
    have hb : Y / α * Tv ≤ U * (m * Y) + 26 / 100 * (U * C) := by
      have h1 : Y / α * Tv ≤ Y / α * (U * (α * m + C)) :=
        mul_le_mul_of_nonneg_left hTv (div_nonneg hY0 hα.le)
      have h2 : Y / α ≤ 26 / 100 := by rw [div_le_iff₀ hα]; linarith
      have e : Y / α * (U * (α * m + C)) = U * (m * Y) + Y / α * (U * C) := by
        field_simp
      have h3 : Y / α * (U * C) ≤ 26 / 100 * (U * C) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have hpi : P / α * Tv ≤ U * (m * P) + 16 / 100 * (U * C) := by
      have h1 : P / α * Tv ≤ P / α * (U * (α * m + C)) :=
        mul_le_mul_of_nonneg_left hTv (div_nonneg hP0 hα.le)
      have h2 : P / α ≤ 16 / 100 := by rw [div_le_iff₀ hα]; linarith
      have e : P / α * (U * (α * m + C)) = U * (m * P) + P / α * (U * C) := by
        field_simp
      have h3 : P / α * (U * C) ≤ 16 / 100 * (U * C) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have e : (A + Y + P) / (72 / 100 * α) * Tv =
        100 / 72 * (A / α * Tv + Y / α * Tv + P / α * Tv) := by
      field_simp
    calc r * Tv ≤ (A + Y + P) / (72 / 100 * α) * Tv := mul_le_mul_of_nonneg_right hrA hTv0
      _ = _ := e
      _ ≤ _ := by gcongr
  have hUmY : U * (m * Y) ≤ 128 / 31 * (ε * α * m) := by
    have := mul_le_mul hU2 hYm (by positivity) (by norm_num); linarith
  have hUmP : U * (m * P) ≤ 2 * (m * P) := mul_le_mul_of_nonneg_right hU2 (by positivity)
  have hUe : U * ε * α * m ≤ 2 * (ε * α * m) := by
    have := mul_le_mul_of_nonneg_right hU2 (by positivity : (0 : ℝ) ≤ ε * α * m); linarith
  have hUC : U ^ 2 * C ≤ 2 * (U * C) := by nlinarith
  -- T3
  have t3 : r * Tw ≤ r * Tv + 2 * Rv := by
    calc r * Tw ≤ r * (Tv + Rv) := mul_le_mul_of_nonneg_left hTw hr0
      _ = r * Tv + r * Rv := by ring
      _ ≤ r * Tv + 2 * Rv := by gcongr
  -- T4
  have t4 : S4 * min 1 r ≤ r * Tv + U ^ 2 * C + 2 * (ε * α * m) + 3 * E := by
    have hm1 : min 1 r ≤ 1 := min_le_left _ _; have hmr : min 1 r ≤ r := min_le_right _ _
    have hm0 : 0 ≤ min 1 r := le_min zero_le_one hr0
    calc S4 * min 1 r ≤ (Tv + (U ^ 2 * C + 2 * ε * α * m + 3 * E)) * min 1 r :=
          mul_le_mul_of_nonneg_right (by linarith) hm0
      _ = Tv * min 1 r + (U ^ 2 * C + 2 * ε * α * m + 3 * E) * min 1 r := by ring
      _ ≤ Tv * r + (U ^ 2 * C + 2 * ε * α * m + 3 * E) * 1 := by
          gcongr
      _ = _ := by ring
  -- T5
  have t5 : Wv * min 1 r ^ 2 ≤ 2 * U ^ 2 * C + 2 * α * m * r ^ 2 := by
    have hm1 : min 1 r ≤ 1 := min_le_left _ _; have hmr : min 1 r ≤ r := min_le_right _ _
    have hm0 : 0 ≤ min 1 r := le_min zero_le_one hr0
    have hsq1 : min 1 r ^ 2 ≤ 1 := pow_le_one₀ hm0 hm1
    have hsqr : min 1 r ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hm0 hmr 2
    have a1 := mul_le_mul_of_nonneg_right hWv (sq_nonneg (min 1 r))
    have a2 : 2 * α * m * min 1 r ^ 2 ≤ 2 * α * m * r ^ 2 :=
      mul_le_mul_of_nonneg_left hsqr (by positivity)
    have a3 : 2 * U ^ 2 * C * min 1 r ^ 2 ≤ 2 * U ^ 2 * C :=
      mul_le_of_le_one_right (by positivity) hsq1
    linarith only [a1, a2, a3]
  have hr2b : α * m * r ^ 2 ≤ 25 * (m * Y) + m * P := by
    have hs : r * (72 / 100 * α) ≤ A + Y + P := (le_div_iff₀ (by positivity)).1 hrA
    have hs2 : (r * (72 / 100 * α)) ^ 2 ≤ (A + Y + P) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0 (by positivity)) hs 2
    have hsum : (A + Y + P) ^ 2 ≤ 3 * (A ^ 2 + Y ^ 2 + P ^ 2) := by
      nlinarith only [sq_nonneg (A - Y), sq_nonneg (A - P), sq_nonneg (Y - P)]
    have hY2 : Y ^ 2 ≤ 26 / 100 * α * Y := by
      have := mul_le_mul_of_nonneg_left hYa hY0; nlinarith only [this]
    have hP2 : P ^ 2 ≤ 16 / 100 * α * P := by
      have := mul_le_mul_of_nonneg_left hPa hP0; nlinarith only [this]
    have hk : r ^ 2 * α ^ 2 * (5184 / 10000) ≤ 3 * α * (426 / 100 * Y + 16 / 100 * P) := by
      linarith only [hs2, hsum, hY2, hP2, hA2]
    have hkm := mul_le_mul_of_nonneg_left hk hm
    have hk3 : α * m * r ^ 2 * (5184 / 10000) ≤ 3 * m * (426 / 100 * Y + 16 / 100 * P) := by
      refine le_of_mul_le_mul_right (a := α) ?_ hα; linarith only [hkm]
    have h0 : 0 ≤ m * P := by positivity
    have h1 : 0 ≤ m * Y := by positivity
    linarith only [hk3, h0, h1]
  have n1 : 0 ≤ ε * α * m := by positivity
  have n2 : 0 ≤ U * C := by positivity
  have n4 : 0 ≤ p * di * α * m := by positivity
  have n5 : 0 ≤ p * xj * m := by positivity
  have n6 : 0 ≤ p * xj * vj := by positivity
  have n7 : 0 ≤ m * P := by positivity
  have n8 : 0 ≤ m * Y := by positivity
  linarith only [t1, t2, hrTv, hUmY, hUmP, hUe, hUC, hPm, hYm, t3, hRv, t4, t5, hr2b, n1, n2, hE,
    n4, n5, n6, n7, n8]


/-- `|log(1 + (a + h)/ϑ) − log(1 + (b + h)/ϑ)| ≤ |a − b|/ϑ` for `a, b, h ≥ 0`. -/
private theorem cv_log_lip {ϑ a b h : ℝ} (hϑ : 0 < ϑ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    |Real.log (1 + (a + h) / ϑ) - Real.log (1 + (b + h) / ϑ)| ≤ |a - b| / ϑ := by
  rw [cv_log_one_add hϑ (add_nonneg ha hh), cv_log_one_add hϑ (add_nonneg hb hh)]
  have hA : 0 < ϑ + (a + h) := by linarith
  have hB : 0 < ϑ + (b + h) := by linarith
  have h1 : Real.log (ϑ + (a + h)) - Real.log (ϑ + (b + h)) ≤ (a - b) / (ϑ + (b + h)) := by
    have := Real.log_le_sub_one_of_pos (div_pos hA hB); rw [Real.log_div hA.ne' hB.ne'] at this
    have e : (ϑ + (a + h)) / (ϑ + (b + h)) - 1 = (a - b) / (ϑ + (b + h)) := by
      field_simp; ring
    linarith
  have h2 : Real.log (ϑ + (b + h)) - Real.log (ϑ + (a + h)) ≤ (b - a) / (ϑ + (a + h)) := by
    have := Real.log_le_sub_one_of_pos (div_pos hB hA); rw [Real.log_div hB.ne' hA.ne'] at this
    have e : (ϑ + (b + h)) / (ϑ + (a + h)) - 1 = (b - a) / (ϑ + (a + h)) := by
      field_simp; ring
    linarith
  have h3 : (a - b) / (ϑ + (b + h)) ≤ |a - b| / ϑ := by
    rcases le_total 0 (a - b) with hab | hab
    · rw [abs_of_nonneg hab]
      exact div_le_div_of_nonneg_left hab hϑ (by linarith)
    · exact (div_nonpos_of_nonpos_of_nonneg hab hB.le).trans (by positivity)
  have h4 : (b - a) / (ϑ + (a + h)) ≤ |a - b| / ϑ := by
    rcases le_total 0 (b - a) with hab | hab
    · rw [abs_sub_comm, abs_of_nonneg hab]
      exact div_le_div_of_nonneg_left hab hϑ (by linarith)
    · exact (div_nonpos_of_nonpos_of_nonneg hab hA.le).trans (by positivity)
  rw [abs_le]
  constructor <;> linarith

variable [DecidableEq ι]

set_option maxHeartbeats 1000000 in
-- the scalar inequalities of the row bound exceed the default limit
/-- One row in scalar form: the change of `Σ_k W'_k v_k Λ(·, h'_k)` from the
row argument `u` to `u'`, minus the linear form `Σ_l t_l M_l`, is at most
`200 ϑ⁻² (ε α m + U C + E + p d α m + p x_j m + p x_j v_j)`. -/
private theorem cv_row_bound {ϑ p U σ αj β α ν H di : ℝ} {j : ι}
    {b g v u u' h h' t W' w εk : ι → ℝ} {φ : ι → ι → ℝ}
    (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 32) (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hσ : 0 < σ) (hαj : αj ≤ 32 / 31 * σ)
    (hb : ∀ l, 0 ≤ b l) (hgs : ∑ l, g l ^ 2 = αj) (hβ : β = b j)
    (hα : ∑ l, b l ^ 2 = α) (hv : ∀ l, 0 ≤ v l)
    (hφ : ∀ k l, 0 ≤ φ k l ∧ φ k l ≤ 1) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1)
    (hu' : ∀ k, 0 ≤ u' k ∧ u' k ≤ 1) (hh : ∀ k, 0 ≤ h k) (hh' : ∀ k, 0 ≤ h' k)
    (ht : ∀ l, |t l| ≤ 2 * U * b l * (β * g l / σ))
    (hw : ∀ l, 0 ≤ w l ∧ w l ≤ 1 ∧ 1 - w l ≤ p * (di + if l = j then 1 else 0))
    (hW' : ∀ l, W' l = w l * (b l ^ 2 + t l + U ^ 2 * (β * g l / σ) ^ 2))
    (hdi0 : 0 ≤ di) (hdi1 : di ≤ 1) (hν : ν = 1 - p * di)
    (hα' : ∑ l, W' l = ν * α * H)
    (hH : |1 - H| ≤ 2 * (U * β ^ 2 / (α * σ))) (hεk : ∀ k, 0 ≤ εk k)
    (hent : U * β ^ 2 / (α * σ) ≤ 1 / 8 → ∀ k, W' k * min 1 |h' k - h k| ≤
      |t k| + U ^ 2 * (β * g k / σ) ^ 2 + b k ^ 2 * (2 * (U * β ^ 2 / (α * σ)) + 3 * εk k))
    (hux : ∀ k, α * u k = ∑ l, b l ^ 2 * φ k l)
    (hu'W : ∀ k, (∑ l, W' l) * u' k = ∑ l, W' l * φ k l) :
    |(∑ k, W' k * v k * (Real.log (1 + (u' k + h' k) / ϑ) - Real.log (1 + (u k + h' k) / ϑ))) -
        ∑ l, t l * ∑ k, b k ^ 2 / α * v k * (1 / (ϑ + u k + h k)) * (φ k l - u k)| ≤
      200 / ϑ ^ 2 * (U * β ^ 2 / (α * σ) * α * (∑ k, b k ^ 2 / α * v k) +
        U * (∑ k, (β * g k / σ) ^ 2 * v k) + (∑ k, b k ^ 2 * v k * εk k) +
        p * di * α * (∑ k, b k ^ 2 / α * v k) + p * b j ^ 2 * (∑ k, b k ^ 2 / α * v k) +
        p * b j ^ 2 * v j) := by
  set ε := U * β ^ 2 / (α * σ) with hεdef; set m := ∑ k, b k ^ 2 / α * v k with hm
  set C := ∑ k, (β * g k / σ) ^ 2 * v k with hCdef; set E := ∑ k, b k ^ 2 * v k * εk k with hEdef
  have hϑ2 : 0 < ϑ ^ 2 := by positivity
  have hβ0 : 0 ≤ β := hβ ▸ hb j
  have hα0 : 0 ≤ α := hα ▸ Finset.sum_nonneg fun l _ => sq_nonneg (b l)
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (sq_nonneg _) hα0) (hv k)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hv k)
  have hE0 : 0 ≤ E :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hv k)) (hεk k)
  have hε0 : 0 ≤ ε := by positivity
  have hRHS0 : 0 ≤ 200 / ϑ ^ 2 * (ε * α * m + U * C + E + p * di * α * m + p * b j ^ 2 * m +
      p * b j ^ 2 * v j) := by
    have := hv j; positivity
  -- the empty row
  rcases hα0.eq_or_lt with hαz | hαp
  · have hb0 : ∀ l, b l = 0 := by
      intro l; have h1 : ∑ l, b l ^ 2 = 0 := hα.trans hαz.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (b l)).1 h1 l
        (Finset.mem_univ l)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hβz : β = 0 := by rw [hβ, hb0 j]
    have ht0 : ∀ l, t l = 0 := fun l => by
      have := ht l; rw [hb0 l, hβz] at this; simpa using this
    have hW0 : ∀ l, W' l = 0 := fun l => by rw [hW' l, hb0 l, ht0 l, hβz]; simp
    simp only [hW0, ht0, zero_mul, Finset.sum_const_zero, sub_self, abs_zero]; exact hRHS0
  -- row quantities
  have hgj : g j ^ 2 ≤ αj := by
    rw [← hgs]
    exact Finset.single_le_sum (f := fun l => g l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have hαj0 : 0 ≤ αj := (sq_nonneg _).trans hgj
  set y : ι → ℝ := fun l => U ^ 2 * (β * g l / σ) ^ 2 with hydef; set Y := ∑ l, y l with hYdef
  have hy0 : ∀ l, 0 ≤ y l := fun l => by positivity
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun l _ => hy0 l
  have hYe : Y = U ^ 2 * β ^ 2 * αj / σ ^ 2 := by
    rw [hYdef, ← hgs, Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hydef]; field_simp
  have hYε : Y ≤ 32 / 31 * U * ε * α := by
    rw [hYe, hεdef]
    have e : 32 / 31 * U * (U * β ^ 2 / (α * σ)) * α = U ^ 2 * β ^ 2 * (32 / 31 * σ) / σ ^ 2 := by
      field_simp
    rw [e]; gcongr
  have hyY : ∀ l, y l ≤ Y := fun l =>
    Finset.single_le_sum (f := y) (fun l _ => hy0 l) (Finset.mem_univ l)
  set A := ∑ l, |t l| with hAdef; have hA0 : 0 ≤ A := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hA2 : A ^ 2 ≤ 4 * α * Y := by
    have h1 : A ≤ 2 * U * β / σ * ∑ l, b l * g l := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ => (ht l).trans (le_of_eq ?_)
      field_simp
    have h2 : (∑ l, b l * g l) ^ 2 ≤ α * αj := by
      rw [← hα, ← hgs]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : A ^ 2 ≤ (2 * U * β / σ) ^ 2 * (∑ l, b l * g l) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hA0 h1 2
    have h4 : (2 * U * β / σ) ^ 2 * (∑ l, b l * g l) ^ 2 ≤ (2 * U * β / σ) ^ 2 * (α * αj) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have e : (2 * U * β / σ) ^ 2 * (α * αj) = 4 * α * Y := by rw [hYe]; field_simp; ring
    linarith only [h3, h4, e]
  have hAY : A ≤ α + Y := by
    nlinarith only [hA2, hA0, hα0, hY0, sq_nonneg (α - Y), sq_nonneg (A - α - Y)]
  -- the matrix entries before and after
  have hWh0 : ∀ l, 0 ≤ b l ^ 2 + t l + y l := by
    intro l; have h1 := (abs_le.1 (ht l)).1
    have h2 : 2 * U * b l * (β * g l / σ) ≤ b l ^ 2 + y l := by
      simp only [hydef]; linarith only [sq_nonneg (b l - U * (β * g l / σ))]
    linarith only [h1, h2]
  have hW'0 : ∀ l, 0 ≤ W' l := fun l => by rw [hW' l]; exact mul_nonneg (hw l).1 (hWh0 l)
  have hWv : ∑ k, W' k * v k ≤ 2 * α * m + 2 * U ^ 2 * C := by
    have e1 : α * m = ∑ k, b k ^ 2 * v k := by
      rw [hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by field_simp
    have e2 : U ^ 2 * C = ∑ k, y k * v k := by
      rw [hCdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [hydef]; ring
    rw [mul_assoc, mul_assoc, e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_; rw [hW' k]; have h1 := (abs_le.1 (ht k)).2
    have h2 : 2 * U * b k * (β * g k / σ) ≤ b k ^ 2 + y k := by
      simp only [hydef]; linarith only [sq_nonneg (b k - U * (β * g k / σ))]
    have h3 : w k * (b k ^ 2 + t k + y k) ≤ b k ^ 2 + t k + y k :=
      mul_le_of_le_one_left (hWh0 k) (hw k).2.1
    have h4 := mul_le_mul_of_nonneg_right h3 (hv k)
    have h5 := mul_le_mul_of_nonneg_right (h1.trans h2) (hv k); linarith only [h4, h5]
  have hbt : ∀ l, |t l| ≤ b l ^ 2 + y l := fun l => by
    refine (ht l).trans ?_; simp only [hydef]; linarith only [sq_nonneg (b l - U * (β * g l / σ))]
  have hdev : ∀ l, |W' l - b l ^ 2 - t l| ≤
      p * (di + if l = j then 1 else 0) * (b l ^ 2 + t l + y l) + y l := by
    intro l
    have e : W' l - b l ^ 2 - t l = (w l - 1) * (b l ^ 2 + t l + y l) + y l := by
      rw [hW' l]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonpos (by linarith [(hw l).2.1]), abs_of_nonneg (hy0 l),
      abs_of_nonneg (hWh0 l)]
    have := mul_le_mul_of_nonneg_right (show -(w l - 1) ≤ p * (di + if l = j then 1 else 0) by
      linarith [(hw l).2.2]) (hWh0 l)
    linarith only [this]
  have hsplit : ∀ f : ι → ℝ, ∑ l, (p * (di + if l = j then 1 else 0) * f l) =
      p * di * (∑ l, f l) + p * f j := by
    intro f
    simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hxv : α * m = ∑ k, b k ^ 2 * v k := by
    rw [hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by field_simp
  have hyv : U ^ 2 * C = ∑ k, y k * v k := by
    rw [hCdef, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [hydef]; ring
  have hyvj : y j * v j ≤ U ^ 2 * C := by
    rw [hyv]
    exact Finset.single_le_sum (f := fun k => y k * v k) (fun k _ => mul_nonneg (hy0 k) (hv k))
      (Finset.mem_univ j)
  have hWhv : ∑ k, (b k ^ 2 + t k + y k) * v k ≤ 2 * α * m + 2 * U ^ 2 * C := by
    rw [mul_assoc, mul_assoc, hxv, hyv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (abs_le.1 (hbt k)).2 (hv k); linarith only [this]
  set Tv := ∑ k, |t k| * v k with hTvdef
  have hTv0 : 0 ≤ Tv := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hv k)
  have hTv : Tv ≤ U * (α * m + C) := by
    have e : U * (α * m + C) = ∑ k, U * (b k ^ 2 + (β * g k / σ) ^ 2) * v k := by
      rw [hxv, hCdef, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]; refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((ht k).trans ?_) (hv k)
    linarith only [mul_nonneg hU0 (sq_nonneg (b k - β * g k / σ))]
  -- the bad rows
  by_cases hgood : ε ≤ 1 / 8
  swap
  · push Not at hgood
    have hMb : ∀ l, |∑ k, b k ^ 2 / α * v k * (1 / (ϑ + u k + h k)) * (φ k l - u k)| ≤ m * ϑ⁻¹ := by
      intro l; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [hm, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have h0 : 0 ≤ b k ^ 2 / α * v k := mul_nonneg (div_nonneg (sq_nonneg _) hα0) (hv k)
      have hl : 0 < 1 / (ϑ + u k + h k) := by have := (hu k).1; have := hh k; positivity
      have hl1 : 1 / (ϑ + u k + h k) ≤ ϑ⁻¹ := by
        rw [one_div]; exact inv_anti₀ hϑ (by linarith [(hu k).1, hh k])
      have hφu : |φ k l - u k| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hφ k l).1, (hφ k l).2, (hu k).1, (hu k).2]
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos hl]
      calc b k ^ 2 / α * v k * (1 / (ϑ + u k + h k)) * |φ k l - u k|
          ≤ b k ^ 2 / α * v k * ϑ⁻¹ * 1 := by gcongr
        _ = _ := mul_one _
    have hlin : |∑ l, t l * ∑ k, b k ^ 2 / α * v k * (1 / (ϑ + u k + h k)) * (φ k l - u k)| ≤
        A * (m * ϑ⁻¹) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [hAdef, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb l) (abs_nonneg _)
    have hjump : |∑ k, W' k * v k * (Real.log (1 + (u' k + h' k) / ϑ) -
        Real.log (1 + (u k + h' k) / ϑ))| ≤ (2 * α * m + 2 * U ^ 2 * C) * ϑ⁻¹ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∑ k, |W' k * v k * (Real.log (1 + (u' k + h' k) / ϑ) -
          Real.log (1 + (u k + h' k) / ϑ))| ≤ ∑ k, W' k * v k * ϑ⁻¹ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hW'0 k) (hv k))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hW'0 k) (hv k))
        refine (cv_log_lip hϑ (hu' k).1 (hu k).1 (hh' k)).trans ?_; rw [div_eq_mul_inv]
        refine mul_le_of_le_one_left (inv_nonneg.2 hϑ.le) ?_
        rw [abs_le]; constructor <;> linarith [(hu k).1, (hu k).2, (hu' k).1, (hu' k).2]
      refine h1.trans ?_; rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hϑ.le)
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) hWhv; rw [hW' k]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hWh0 k) (hw k).2.1) (hv k)
    have hA8 : A ≤ 82 / 10 * ε * α := by
      have h1 : U * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right hU2 hε0
      have h2 : A ^ 2 ≤ (82 / 10 * ε * α) ^ 2 := by
        have : A ^ 2 ≤ 4 * α * (32 / 31 * U * ε * α) :=
          hA2.trans (mul_le_mul_of_nonneg_left hYε (by positivity))
        have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
        have h3 := mul_le_mul_of_nonneg_right hgood.le (mul_nonneg hε0 (sq_nonneg α))
        linarith only [this, h1', h3, sq_nonneg (ε * α)]
      exact (pow_le_pow_iff_left₀ hA0 (by positivity) (by norm_num)).1 h2
    have hUC : U ^ 2 * C ≤ 2 * (U * C) := by
      have := mul_le_mul_of_nonneg_right hU2 (mul_nonneg hU0 hC0); nlinarith only [this]
    have hαm : α * m ≤ 8 * (ε * α * m) := by
      linarith only [mul_le_mul_of_nonneg_right hgood.le (mul_nonneg hαp.le hm0)]
    have hϑϑ : ϑ⁻¹ ≤ 1 / ϑ ^ 2 := by
      rw [one_div, inv_le_inv₀ hϑ hϑ2]; nlinarith only [hϑ, hϑ1]
    have hbad : |(∑ k, W' k * v k * (Real.log (1 + (u' k + h' k) / ϑ) -
        Real.log (1 + (u k + h' k) / ϑ))) -
        ∑ l, t l * ∑ k, b k ^ 2 / α * v k * (1 / (ϑ + u k + h k)) * (φ k l - u k)| ≤
        (2 * α * m + 2 * U ^ 2 * C + A * m) * ϑ⁻¹ := by
      refine (abs_sub _ _).trans ?_; have := hlin.trans_eq (by ring : A * (m * ϑ⁻¹) = A * m * ϑ⁻¹)
      rw [add_mul]; exact add_le_add hjump this
    refine hbad.trans ?_
    have hK : 2 * α * m + 2 * U ^ 2 * C + A * m ≤ 200 * (ε * α * m + U * C + E +
        p * di * α * m + p * b j ^ 2 * m + p * b j ^ 2 * v j) := by
      have h1 : A * m ≤ 82 / 10 * ε * α * m := mul_le_mul_of_nonneg_right hA8 hm0
      have h2 : 0 ≤ p * di * α * m := by positivity
      have h3 : 0 ≤ p * b j ^ 2 * m := by positivity
      have h4 : 0 ≤ p * b j ^ 2 * v j := by have := hv j; positivity
      have h5 : 0 ≤ ε * α * m := by positivity
      have h6 : 0 ≤ U * C := by positivity
      linarith only [h1, h2, h3, h4, h5, h6, hE0, hUC, hαm]
    have hK0 : 0 ≤ 2 * α * m + 2 * U ^ 2 * C + A * m := by positivity
    calc (2 * α * m + 2 * U ^ 2 * C + A * m) * ϑ⁻¹ ≤ (2 * α * m + 2 * U ^ 2 * C + A * m) *
          (1 / ϑ ^ 2) := mul_le_mul_of_nonneg_left hϑϑ hK0
      _ ≤ 200 * (ε * α * m + U * C + E + p * di * α * m + p * b j ^ 2 * m + p * b j ^ 2 * v j) *
          (1 / ϑ ^ 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  -- the good rows
  have hH34 : 3 / 4 ≤ H := by linarith [(abs_le.1 hH).2]
  have hH54 : H ≤ 5 / 4 := by linarith [(abs_le.1 hH).1]
  have hpdi : p * di ≤ 1 / 32 := by
    have := mul_le_mul hp hdi1 hdi0 (by norm_num); linarith only [this]
  have hν0 : 31 / 32 ≤ ν := by rw [hν]; linarith only [hpdi]
  have hν1 : ν ≤ 1 := by rw [hν]; linarith only [mul_nonneg hp0 hdi0]
  set α' := ∑ l, W' l with hα'def
  have hα'l : 72 / 100 * α ≤ α' := by
    rw [hα']
    have : 72 / 100 ≤ ν * H := by
      have := mul_le_mul hν0 hH34 (by norm_num) (by linarith only [hν0]); linarith only [this]
    have := mul_le_mul_of_nonneg_right this hα0; linarith only [this]
  have hα'p : 0 < α' := by linarith only [hα'l, hαp]
  have hrat : |α / α' - 1| ≤ (p * di + 2 * ε) / (72 / 100) := by
    have e : α / α' - 1 = α / α' * (1 - ν * H) := by
      rw [hα']; field_simp
    have h1 : |1 - ν * H| ≤ p * di + 2 * ε := by
      have e2 : 1 - ν * H = p * di + ν * (1 - H) := by rw [hν]; ring
      rw [e2]; refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by linarith)]
      have := mul_le_mul hν1 hH (abs_nonneg _) zero_le_one; linarith only [this]
    have h2 : α / α' ≤ 1 / (72 / 100) := by
      rw [div_le_div_iff₀ hα'p (by norm_num)]; linarith only [hα'l]
    rw [e, abs_mul, abs_of_nonneg (div_nonneg hα0 hα'p.le)]
    calc α / α' * |1 - ν * H| ≤ 1 / (72 / 100) * (p * di + 2 * ε) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  -- the sizes of the row change
  set Wh : ι → ℝ := fun l => b l ^ 2 + t l + y l with hWhdef
  set P := p * (di * (∑ l, Wh l) + Wh j) with hPdef
  have hαh : ∑ l, Wh l ≤ 2 * α + 2 * Y := by
    have e : ∑ l, Wh l = α + (∑ l, t l) + Y := by
      simp only [hWhdef, Finset.sum_add_distrib, hα, hYdef]
    have : ∑ l, t l ≤ A := Finset.sum_le_sum fun l _ => le_abs_self _; linarith only [e, this, hAY]
  have hWhj : Wh j ≤ 2 * b j ^ 2 + 2 * Y := by
    have h1 := (abs_le.1 (hbt j)).2; have h2 := hyY j; simp only [hWhdef]; linarith only [h1, h2]
  have hP0 : 0 ≤ P := by
    have : 0 ≤ ∑ l, Wh l := Finset.sum_nonneg fun l _ => hWh0 l; have := hWh0 j; positivity
  have hP : P ≤ p * (di * (2 * α + 2 * Y) + 2 * b j ^ 2 + 2 * Y) := by
    have h1 : di * ∑ l, Wh l ≤ di * (2 * α + 2 * Y) := mul_le_mul_of_nonneg_left hαh hdi0
    have := mul_le_mul_of_nonneg_left (show di * (∑ l, Wh l) + Wh j ≤
      di * (2 * α + 2 * Y) + 2 * b j ^ 2 + 2 * Y by linarith only [h1, hWhj]) hp0
    linarith only [this]
  have hR2 : ∑ l, |W' l - b l ^ 2 - t l| ≤ Y + P := by
    calc ∑ l, |W' l - b l ^ 2 - t l| ≤ ∑ l, (p * (di + if l = j then 1 else 0) * Wh l + y l) :=
          Finset.sum_le_sum fun l _ => hdev l
      _ = Y + P := by rw [Finset.sum_add_distrib, hsplit]; ring
  have hD : ∑ l, |W' l - b l ^ 2| ≤ A + Y + P := by
    have : ∑ l, |W' l - b l ^ 2| ≤ ∑ l, (|t l| + |W' l - b l ^ 2 - t l|) :=
      Finset.sum_le_sum fun l _ => by
        have := abs_add_le (t l) (W' l - b l ^ 2 - t l)
        rwa [show t l + (W' l - b l ^ 2 - t l) = W' l - b l ^ 2 by ring] at this
    rw [Finset.sum_add_distrib] at this; linarith only [this, hR2]
  have hRv : ∑ k, |W' k - b k ^ 2 - t k| * v k ≤
      2 * p * di * α * m + 2 * p * b j ^ 2 * v j + 6 / 5 * U ^ 2 * C := by
    calc ∑ k, |W' k - b k ^ 2 - t k| * v k ≤
          ∑ k, (p * (di + if k = j then 1 else 0) * (Wh k * v k) + y k * v k) :=
          Finset.sum_le_sum fun k _ => by
            have := mul_le_mul_of_nonneg_right (hdev k) (hv k); simp only [hWhdef]
            linarith only [this]
      _ = p * di * (∑ k, Wh k * v k) + p * (Wh j * v j) + U ^ 2 * C := by
          rw [Finset.sum_add_distrib, hsplit, hyv]
      _ ≤ _ := by
          have h1 : ∑ k, Wh k * v k ≤ 2 * α * m + 2 * U ^ 2 * C := hWhv
          have h2 : Wh j * v j ≤ 2 * b j ^ 2 * v j + 2 * (U ^ 2 * C) := by
            have := mul_le_mul_of_nonneg_right (show Wh j ≤ 2 * b j ^ 2 + 2 * y j by
                have := (abs_le.1 (hbt j)).2; simp only [hWhdef]; linarith only [this]) (hv j)
            linarith only [this, hyvj]
          have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 hdi0)
          have h4 := mul_le_mul_of_nonneg_left h2 hp0; have h5 : 0 ≤ U ^ 2 * C := by positivity
          have h6 : p * di * (2 * U ^ 2 * C) ≤ 1 / 32 * (2 * U ^ 2 * C) :=
            mul_le_mul_of_nonneg_right hpdi (by positivity)
          have h7 : p * (2 * (U ^ 2 * C)) ≤ 1 / 32 * (2 * (U ^ 2 * C)) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
          nlinarith only [h3, h4, h5, h6, h7]
  have hTw : ∑ k, |W' k - b k ^ 2| * v k ≤ Tv + ∑ k, |W' k - b k ^ 2 - t k| * v k := by
    rw [hTvdef, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ => ?_; rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hv k); have := abs_add_le (t k) (W' k - b k ^ 2 - t k)
    rwa [show t k + (W' k - b k ^ 2 - t k) = W' k - b k ^ 2 by ring] at this
  have hS4 : ∑ k, W' k * v k * min 1 |h' k - h k| ≤ Tv + U ^ 2 * C + 2 * ε * α * m + 3 * E := by
    have e : Tv + U ^ 2 * C + 2 * ε * α * m + 3 * E =
        ∑ k, (|t k| + y k + b k ^ 2 * (2 * ε + 3 * εk k)) * v k := by
      have e1 : 2 * ε * α * m = ∑ k, 2 * ε * (b k ^ 2 * v k) := by
        rw [← Finset.mul_sum, ← hxv]; ring
      rw [hyv, e1, hEdef, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]; refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (hent hgood k) (hv k)
    calc W' k * v k * min 1 |h' k - h k| = W' k * min 1 |h' k - h k| * v k := by ring
      _ ≤ _ := this
  have hcross : A / α * Tv ≤ 2 * (32 / 31) * U * ε * α * m + 2 * U ^ 2 * C := by
    have ha2 : (A / α) ^ 2 ≤ 4 * (32 / 31) * U * ε := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hYε (by positivity : (0 : ℝ) ≤ 4 * α)
      linarith only [this, hA2]
    have ha0 : 0 ≤ A / α := div_nonneg hA0 hα0
    have e : 2 * (32 / 31) * U * ε * α * m + 2 * U ^ 2 * C =
        ∑ k, (2 * (32 / 31) * U * ε * b k ^ 2 + 2 * U ^ 2 * (β * g k / σ) ^ 2) * v k := by
      have e1 : 2 * (32 / 31) * U * ε * α * m = ∑ k, 2 * (32 / 31) * U * ε * (b k ^ 2 * v k) := by
        rw [← Finset.mul_sum, ← hxv]; ring
      rw [e1, hCdef, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, hTvdef, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_; rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hv k)
    have h1 : A / α * |t k| ≤ A / α * (2 * U * b k * (β * g k / σ)) :=
      mul_le_mul_of_nonneg_left (ht k) ha0
    have h2 : A / α * (2 * U * b k * (β * g k / σ)) ≤
        (A / α) ^ 2 / 2 * b k ^ 2 + 2 * U ^ 2 * (β * g k / σ) ^ 2 := by
      linarith only [sq_nonneg (A / α * b k - 2 * U * (β * g k / σ))]
    have h3 : (A / α) ^ 2 / 2 * b k ^ 2 ≤ 2 * (32 / 31) * U * ε * b k ^ 2 := by
      have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (b k)); linarith only [this]
    linarith only [h1, h2, h3]
  have hxjα : b j ^ 2 ≤ α := by
    rw [← hα]
    exact Finset.single_le_sum (f := fun l => b l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have hrow := cv_row hϑ hϑ1 hαp hα'p (x := fun l => b l ^ 2) (W' := W') (t := t) hv
    (fun k => sq_nonneg (b k)) hW'0 hφ hu hu' hh hh' hα rfl hux hu'W
  have hgd := cv_good (α := α) (α' := α') (m := m) (A := A) (Y := Y) (P := P)
    (D := ∑ l, |W' l - b l ^ 2|) (U := U) (ε := ε) (p := p) (di := di) (C := C) (E := E)
    (Tv := Tv) (Rv := ∑ k, |W' k - b k ^ 2 - t k| * v k) (R2 := ∑ l, |W' l - b l ^ 2 - t l|)
    (Wv := ∑ k, W' k * v k) (S4 := ∑ k, W' k * v k * min 1 |h' k - h k|)
    (Tw := ∑ k, |W' k - b k ^ 2| * v k) (xj := b j ^ 2) (vj := v j)
    hαp hm0 hU0 hU2 hε0 hgood hp0 hp hdi0 hdi1 hC0 hE0 (sq_nonneg _)
    hxjα (hv j) hY0 hYε hA0 hA2 hP0 hP
    (Finset.sum_nonneg fun l _ => abs_nonneg _) hD hα'l hrat hTv0 hTv hcross
    (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hv k)) hRv hR2
    (hWv.trans_eq rfl) hS4 hTw
  refine hrow.trans ?_
  calc (ϑ ^ 2)⁻¹ * _ ≤ (ϑ ^ 2)⁻¹ * (200 * (ε * α * m + U * C + E + p * di * α * m +
        p * b j ^ 2 * m + p * b j ^ 2 * v j)) := mul_le_mul_of_nonneg_left hgd (by positivity)
    _ = _ := by ring

end Row

/-! ### Matrix facts for a symmetric unitary matrix -/

section MatrixFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `W_{ik} ≥ 0`. -/
private theorem cve_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW; positivity

/-- `α_i ≥ 0`. -/
private theorem cve_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => cve_W_nonneg S i k

/-- `W_{ik} ≤ α_i`. -/
private theorem cve_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (f := fun k => scatW S i k) (fun k _ => cve_W_nonneg S i k)
    (Finset.mem_univ k)

omit [Fintype ι] in
/-- `W_{ki} = W_{ik}` for symmetric `S`. -/
private theorem cve_W_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    scatW S k i = scatW S i k := by
  have h := congrFun (congrFun hsym i) k; rw [Matrix.transpose_apply] at h; unfold scatW
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

omit [Fintype ι] in
/-- `B_{ki} = B_{ik}` for symmetric `S`. -/
private theorem cve_B_symm {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (i k : ι) :
    (S - 1) k i = (S - 1) i k := by
  have h := congrFun (congrFun hsym i) k; rw [Matrix.transpose_apply] at h
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

/-- Column sums: `Σ_i W_{ij} = α_j` for symmetric `S`. -/
private theorem cve_col_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (j : ι) :
    ∑ i, scatW S i j = scatAlpha S j := by
  unfold scatAlpha; exact Finset.sum_congr rfl fun i _ => cve_W_symm hsym j i

/-- `Σ_k S_{ik} conj(S_{lk}) = δ_{il}` for unitary `S`. -/
private theorem cve_unitary_rows {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i l : ι) :
    ∑ k, S i k * starRingEnd ℂ (S l k) = if i = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hS) i) l
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h

/-- `Σ_k |S_{jk}|² = 1` for unitary `S`. -/
private theorem cve_row_norm {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) :
    ∑ k, ‖S j k‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective; push_cast; simp only [← Complex.mul_conj']
  rw [cve_unitary_rows hS j j]; simp

/-- `α_j ≤ 4` for unitary `S`. -/
private theorem cve_alpha_le_four {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) :
    scatAlpha S j ≤ 4 := by
  rw [scatAlpha_eq hS j]
  have h1 : ‖S j j‖ ^ 2 ≤ 1 := by
    rw [← cve_row_norm hS j]
    exact Finset.single_le_sum (f := fun k => ‖S j k‖ ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : ‖S j j‖ ≤ 1 := by nlinarith [norm_nonneg (S j j)]
  have h3 : -((S - 1) j j).re ≤ ‖(S - 1) j j‖ := by
    have := Complex.abs_re_le_norm ((S - 1) j j); have := neg_abs_le ((S - 1) j j).re
    linarith [neg_le_abs ((S - 1) j j).re]
  have h4 : ‖(S - 1) j j‖ ≤ 2 := by
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    calc ‖S j j - 1‖ ≤ ‖S j j‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  linarith

/-- `σ_row > 0`, `σ_row ≤ α_j` and `(1 − p) α_j ≤ σ_row`. -/
private theorem cve_sigma_bounds {S : Matrix ι ι ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    0 < closeRowSigma S p j ∧ closeRowSigma S p j ≤ scatAlpha S j ∧
      (1 - p) * scatAlpha S j ≤ closeRowSigma S p j := by
  have h1 := cve_W_le_alpha S j j; have h0 := cve_W_nonneg S j j
  have hge : 0 ≤ closeRowSigma S p j := by
    unfold closeRowSigma; nlinarith [mul_nonneg hp0.le h0, mul_nonneg (sub_nonneg.2 hp1.le) h0]
  refine ⟨lt_of_le_of_ne hge (Ne.symm hσ), ?_, ?_⟩ <;> unfold closeRowSigma <;>
    nlinarith [mul_nonneg hp0.le h0, mul_nonneg hp0.le (sub_nonneg.2 h1)]

/-- `‖b₀‖ < 1` and `ϖ = p σ_row` when `σ_row ≠ 0`. -/
private theorem cve_b0_lt {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) :
    ‖closeB0 S p j‖ < 1 ∧ closeAperture (closeB0 S p j) = p * closeRowSigma S p j := by
  obtain ⟨-, -, hap, -⟩ := close_rank_one hS hsym hp0 hp j hσ (z := 1) (by simp)
  have hσp := (cve_sigma_bounds hp0 (by linarith) hσ).1; refine ⟨?_, hap⟩
  have h1 : 0 < closeAperture (closeB0 S p j) := by rw [hap]; positivity
  unfold closeAperture at h1; nlinarith [norm_nonneg (closeB0 S p j)]

omit [Fintype ι] [DecidableEq ι] in
/-- `y ↦ U(z(y))` is measurable. -/
private theorem cve_U_meas (b : ℂ) (β : ℝ) : Measurable fun y : ℝ => closeU b (closePhase β y) := by
  unfold closeU closeGamma closePhase
  fun_prop

/-- The shift law is a finite measure. -/
private theorem cve_shift_finite (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    IsFiniteMeasure (shiftLaw χ Λ β) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩; rw [shiftLaw, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- The real mass of the shift law is at most `1`. -/
private theorem cve_shift_real_le (χ : ℝ → ℝ) (Λ : ℝ) (β : ℝ≥0) :
    (shiftLaw χ Λ β).real Set.univ ≤ 1 := by
  rw [measureReal_def]; refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, shiftLaw, smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_le_one _

end MatrixFacts

/-! ### Entry functions smooth in `log q` -/

section LogSmooth

variable {ℓ : ℝ} {L : ℝ → ℝ}

/-- `ℓ ≥ 0`. -/
private theorem cve_ls_nonneg (hL : IsLogSmooth ℓ L) : 0 ≤ ℓ := (abs_nonneg _).trans (hL.le 0)

/-- `t ↦ L(e^t)` is differentiable. -/
private theorem cve_ls_diff (hL : IsLogSmooth ℓ L) : Differentiable ℝ fun t => L (Real.exp t) :=
  hL.smooth.differentiable (by norm_num)

/-- The derivative of `t ↦ L(e^t)` is differentiable. -/
private theorem cve_ls_diff2 (hL : IsLogSmooth ℓ L) :
    Differentiable ℝ (deriv fun t => L (Real.exp t)) := by
  have h := hL.smooth; rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h
  exact h.2.2.differentiable (by norm_num)

/-- `|L(q)| ≤ ℓ` for `q > 0`. -/
private theorem cve_ls_le_pos (hL : IsLogSmooth ℓ L) {q : ℝ} (hq : 0 < q) : |L q| ≤ ℓ := by
  have := hL.le (Real.log q)
  rwa [Real.exp_log hq] at this

/-- `|L(q)| ≤ ℓ` for `q ≥ 0`, by continuity at `0`. -/
private theorem cve_ls_le (hL : IsLogSmooth ℓ L) {q : ℝ} (hq : 0 ≤ q) : |L q| ≤ ℓ := by
  rcases hq.lt_or_eq with hq | rfl
  · exact cve_ls_le_pos hL hq
  have h1 : Filter.Tendsto L (𝓝[Set.Ioi 0] 0) (𝓝 (L 0)) :=
    hL.cont.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h2 : Filter.Tendsto (fun q => |L q|) (𝓝[Set.Ioi 0] 0) (𝓝 (|L 0|)) := h1.abs
  exact le_of_tendsto h2 (eventually_nhdsWithin_of_forall fun q hq => cve_ls_le_pos hL hq)

/-- `|L(a') − L(a)| ≤ ℓ |log a' − log a|` for `a, a' > 0`. -/
private theorem cve_ls_lip (hL : IsLogSmooth ℓ L) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    |L a' - L a| ≤ ℓ * |Real.log a' - Real.log a| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := fun t => L (Real.exp t))
    (C := ℓ) (fun t _ => (cve_ls_diff hL) t) (fun t _ => by
      rw [Real.norm_eq_abs]; exact hL.le_deriv t) convex_univ (Set.mem_univ (Real.log a))
    (Set.mem_univ (Real.log a'))
  simp only [Real.exp_log ha, Real.exp_log ha', Real.norm_eq_abs] at h; exact h

/-- `|f'(t') − f'(t)| ≤ ℓ |t' − t|`. -/
private theorem cve_ls_lip2 (hL : IsLogSmooth ℓ L) (t t' : ℝ) :
    |deriv (fun t => L (Real.exp t)) t' - deriv (fun t => L (Real.exp t)) t| ≤ ℓ * |t' - t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (f := deriv fun t => L (Real.exp t)) (C := ℓ) (fun t _ => (cve_ls_diff2 hL) t)
    (fun s _ => by
      have h2 := hL.le_deriv2 s; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      rw [Real.norm_eq_abs]; exact h2) convex_univ (Set.mem_univ t) (Set.mem_univ t')
  simpa only [Real.norm_eq_abs] using h

/-- Taylor: `|f(t') − f(t) − (t' − t) f'(t)| ≤ ℓ (t' − t)²`. -/
private theorem cve_ls_taylor (hL : IsLogSmooth ℓ L) (t t' : ℝ) :
    |L (Real.exp t') - L (Real.exp t) - (t' - t) * deriv (fun t => L (Real.exp t)) t| ≤
      ℓ * (t' - t) ^ 2 := by
  set f : ℝ → ℝ := fun t => L (Real.exp t) with hf; set c := deriv f t
  set g : ℝ → ℝ := fun s => f s - f t - (s - t) * c with hg
  have hgd : ∀ s, HasDerivAt g (deriv f s - c) s := by
    intro s; have h1 : HasDerivAt f (deriv f s) s := ((cve_ls_diff hL) s).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - t) * c) (1 * c) s :=
      ((hasDerivAt_id s).sub_const t).mul_const c
    have h3 := (h1.sub_const (f t)).sub h2; rw [one_mul] at h3; exact h3
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.uIcc t t') (f := g)
    (C := ℓ * |t' - t|) (fun s _ => (hgd s).differentiableAt)
    (fun s hs => by
      rw [(hgd s).deriv, Real.norm_eq_abs]
      exact (cve_ls_lip2 hL t s).trans
        (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hs) (cve_ls_nonneg hL)))
    (convex_uIcc t t') (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hgt : g t = 0 := by simp [hg]
  rw [hgt, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |L (Real.exp t') - L (Real.exp t) - (t' - t) * c| = |g t'| := rfl
    _ ≤ ℓ * |t' - t| * |t' - t| := h
    _ = ℓ * (t' - t) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `|D_H(x)| ≤ 2ℓ`. -/
private theorem cve_D_le (hL : IsLogSmooth ℓ L) (H x : ℝ) : |entropyVar_D L H x| ≤ 2 * ℓ := by
  unfold entropyVar_D; have h1 := hL.le (Real.log (x / H))
  have h2 := hL.le_deriv (Real.log (x / H))
  calc _ ≤ |L (Real.exp (Real.log (x / H)))| +
        |deriv (fun t => L (Real.exp t)) (Real.log (x / H))| := abs_add_le _ _
    _ ≤ 2 * ℓ := by linarith

/-- `δ/x' ≤ log x' − log x ≤ δ/x` for `x, x' > 0`, `δ = x' − x`. -/
private theorem cve_log_sandwich {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') :
    (x' - x) / x' ≤ Real.log x' - Real.log x ∧ Real.log x' - Real.log x ≤ (x' - x) / x := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
    rw [Real.log_div hx.ne' hx'.ne'] at h
    have : x / x' - 1 = -((x' - x) / x') := by field_simp; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx' hx)
    rw [Real.log_div hx'.ne' hx.ne'] at h; have : x' / x - 1 = (x' - x) / x := by field_simp
    linarith

/-- The entry expansion: for `H > 0`, `x, y ≥ 0`, `l² ≤ 4xy` and `x' = x + l + y ≥ 0`,
`|x' L(x'/H) − x L(x/H) − l D_H(x)| ≤ 100 ℓ y`. -/
private theorem cve_entry_rem (hL : IsLogSmooth ℓ L) {H : ℝ} (hH : 0 < H) {x y l : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : l ^ 2 ≤ 4 * x * y) (hx' : 0 ≤ x + l + y) :
    |(x + l + y) * L ((x + l + y) / H) - x * L (x / H) - l * entropyVar_D L H x| ≤ 100 * ℓ * y := by
  have hℓ := cve_ls_nonneg hL; have hD := cve_D_le hL H x; set x' := x + l + y with hx'def
  rcases le_or_gt x (16 * y) with hxy | hxy
  · -- crude case `x ≤ 16 y`
    have hl8 : |l| ≤ 8 * y := by
      have : l ^ 2 ≤ (8 * y) ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq' this (by linarith) |> fun h => abs_le.2 h
    have h1 : |x' * L (x' / H)| ≤ ℓ * x' := by
      rw [abs_mul, abs_of_nonneg hx']; have := cve_ls_le hL (div_nonneg hx' hH.le); nlinarith
    have h2 : |x * L (x / H)| ≤ ℓ * x := by
      rw [abs_mul, abs_of_nonneg hx]; have := cve_ls_le hL (div_nonneg hx hH.le); nlinarith
    have h3 : |l * entropyVar_D L H x| ≤ 8 * y * (2 * ℓ) := by
      rw [abs_mul]; exact mul_le_mul hl8 hD (abs_nonneg _) (by linarith)
    have hx'25 : x' ≤ 25 * y := by
      have := le_abs_self l; rw [hx'def]; linarith
    calc |x' * L (x' / H) - x * L (x / H) - l * entropyVar_D L H x|
        ≤ |x' * L (x' / H)| + |x * L (x / H)| + |l * entropyVar_D L H x| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ ℓ * (25 * y) + ℓ * (16 * y) + 8 * y * (2 * ℓ) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left hx'25 hℓ)
          · exact h2.trans (mul_le_mul_of_nonneg_left hxy hℓ)
      _ ≤ 100 * ℓ * y := by nlinarith
  · -- main case `x > 16 y`
    have hxpos : 0 < x := by linarith
    have hlx : |l| ≤ x / 2 := by
      have : l ^ 2 ≤ (x / 2) ^ 2 := by nlinarith
      exact abs_le.2 (abs_le_of_sq_le_sq' this (by linarith))
    have hx'lo : x / 2 ≤ x' := by have := neg_abs_le l; rw [hx'def]; linarith
    have hx'hi : x' ≤ 2 * x := by have := le_abs_self l; rw [hx'def]; linarith
    have hx'pos : 0 < x' := by linarith
    set δ := x' - x with hδ; have hδl : δ = l + y := by rw [hδ, hx'def]; ring
    have hδ2 : δ ^ 2 ≤ 9 * x * y := by
      rw [hδl]; nlinarith [sq_nonneg (l - y)]
    set t := Real.log (x / H); set t' := Real.log (x' / H)
    have htt : t' - t = Real.log x' - Real.log x := by
      simp only [t, t', Real.log_div hxpos.ne' hH.ne', Real.log_div hx'pos.ne' hH.ne']; ring
    obtain ⟨hlo, hhi⟩ := cve_log_sandwich hxpos hx'pos
    have hlamlo : δ / x' ≤ t' - t := by rw [htt]; exact hlo
    have hlamhi : t' - t ≤ δ / x := by rw [htt]; exact hhi
    -- `|λ| ≤ 2|δ|/x`
    have hlamabs : (t' - t) ^ 2 ≤ 4 * δ ^ 2 / x ^ 2 := by
      have h1 : |δ / x'| ≤ 2 * |δ| / x := by
        rw [abs_div, abs_of_pos hx'pos, div_le_div_iff₀ hx'pos hxpos]; nlinarith [abs_nonneg δ]
      have h2 : |δ / x| ≤ 2 * |δ| / x := by
        rw [abs_div, abs_of_pos hxpos]
        exact div_le_div_of_nonneg_right (by linarith [abs_nonneg δ]) hxpos.le
      have h3 : |(t' - t)| ≤ 2 * |δ| / x := by
        rcases le_or_gt 0 (t' - t) with h | h
        · rw [abs_of_nonneg h]; exact hlamhi.trans ((le_abs_self _).trans h2)
        · rw [abs_of_neg h]; have := neg_abs_le (δ / x'); linarith
      calc (t' - t) ^ 2 = |(t' - t)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |δ| / x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = 4 * δ ^ 2 / x ^ 2 := by rw [div_pow, mul_pow, sq_abs]; norm_num
    -- `0 ≤ x'λ − δ ≤ δ²/x`
    have hφ0 : 0 ≤ x' * (t' - t) - δ := by
      have := mul_le_mul_of_nonneg_left hlamlo hx'pos.le
      rw [mul_div_cancel₀ _ hx'pos.ne'] at this; linarith
    have hφ1 : x' * (t' - t) - δ ≤ δ ^ 2 / x := by
      have := mul_le_mul_of_nonneg_left hlamhi hx'pos.le
      have e : x' * (δ / x) - δ = δ ^ 2 / x := by rw [hδ]; field_simp
      linarith
    -- the decomposition
    have hLx : L (x / H) = L (Real.exp t) := by rw [Real.exp_log (div_pos hxpos hH)]
    have hLx' : L (x' / H) = L (Real.exp t') := by rw [Real.exp_log (div_pos hx'pos hH)]
    set f0 := L (Real.exp t); set f1 := L (Real.exp t'); set d0 := deriv (fun t => L (Real.exp t)) t
    have hDe : entropyVar_D L H x = f0 + d0 := rfl
    have hdec : x' * f1 - x * f0 - l * (f0 + d0) =
        x' * (f1 - f0 - (t' - t) * d0) + y * f0 + d0 * (x' * (t' - t) - δ) + d0 * y := by
      rw [hδl]; ring
    have hT := cve_ls_taylor hL t t'; have hf0 : |f0| ≤ ℓ := hL.le t
    have hd0 : |d0| ≤ ℓ := hL.le_deriv t; rw [hLx, hLx', hDe, hdec]
    have e1 : |x' * (f1 - f0 - (t' - t) * d0)| ≤ 2 * x * (ℓ * (4 * δ ^ 2 / x ^ 2)) := by
      rw [abs_mul, abs_of_pos hx'pos]
      exact mul_le_mul hx'hi (hT.trans (mul_le_mul_of_nonneg_left hlamabs hℓ)) (abs_nonneg _)
        (by linarith)
    have e1' : 2 * x * (ℓ * (4 * δ ^ 2 / x ^ 2)) ≤ 72 * ℓ * y := by
      have : 2 * x * (ℓ * (4 * δ ^ 2 / x ^ 2)) = 8 * ℓ * (δ ^ 2 / x) := by
        field_simp; ring
      rw [this]
      have : δ ^ 2 / x ≤ 9 * y := by
        rw [div_le_iff₀ hxpos]; linarith
      nlinarith
    have e2 : |y * f0| ≤ ℓ * y := by
      rw [abs_mul, abs_of_nonneg hy]; nlinarith
    have e3 : |d0 * (x' * (t' - t) - δ)| ≤ ℓ * (9 * y) := by
      rw [abs_mul, abs_of_nonneg hφ0]
      have : δ ^ 2 / x ≤ 9 * y := by rw [div_le_iff₀ hxpos]; linarith
      exact mul_le_mul hd0 (hφ1.trans this) hφ0 hℓ
    have e4 : |d0 * y| ≤ ℓ * y := by
      rw [abs_mul, abs_of_nonneg hy]; nlinarith
    calc |x' * (f1 - f0 - (t' - t) * d0) + y * f0 + d0 * (x' * (t' - t) - δ) + d0 * y|
        ≤ |x' * (f1 - f0 - (t' - t) * d0)| + |y * f0| + |d0 * (x' * (t' - t) - δ)| + |d0 * y| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ 72 * ℓ * y + ℓ * y + ℓ * (9 * y) + ℓ * y :=
          add_le_add (add_le_add (add_le_add (e1.trans e1') e2) e3) e4
      _ = 83 * (ℓ * y) := by ring
      _ ≤ 100 * (ℓ * y) := by have := mul_nonneg hℓ hy; linarith
      _ = 100 * ℓ * y := by ring

end LogSmooth

/-! ### One entry of one closure -/

section Entry

variable {ℓ : ℝ} {L : ℝ → ℝ}

/-- `|B + h|² = |B|² + 2 Re(B̄h) + |h|²`. -/
private theorem cve_norm_add_sq (B h : ℂ) :
    ‖B + h‖ ^ 2 = ‖B‖ ^ 2 + 2 * (starRingEnd ℂ B * h).re + ‖h‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- `(2 Re(B̄h))² ≤ 4|B|²|h|²`. -/
private theorem cve_re_sq_le (B h : ℂ) :
    (2 * (starRingEnd ℂ B * h).re) ^ 2 ≤ 4 * ‖B‖ ^ 2 * ‖h‖ ^ 2 := by
  have h1 : |(starRingEnd ℂ B * h).re| ≤ ‖B‖ * ‖h‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_; rw [norm_mul, Complex.norm_conj]
  have h2 : (starRingEnd ℂ B * h).re ^ 2 ≤ (‖B‖ * ‖h‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

/-- `|log H| ≤ 2|H − 1|` for `H ≥ 1/2`. -/
private theorem cve_log_le_two {H : ℝ} (hH : 1 / 2 ≤ H) : |Real.log H| ≤ 2 * |H - 1| := by
  have hpos : 0 < H := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 : 1 - 1 / H ≤ Real.log H := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos); rw [Real.log_inv] at this
    rw [one_div]; linarith
  have h3 : -(2 * |H - 1|) ≤ 1 - 1 / H := by
    have e : 1 - 1 / H = (H - 1) / H := by field_simp
    rw [e, le_div_iff₀ hpos]; rcases le_or_gt 1 H with h | h
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith)]; nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self (H - 1), abs_nonneg (H - 1)]

/-- Restoring the denominators: for `H_i, H_k ≥ 0` with `|1 − H_i| ≤ ε_i`, `|1 − H_k| ≤ ε_k`,
`|L(a/(H H_i H_k)) − L(a/H)| ≤ 8ℓ(ε_i + ε_k)`. -/
private theorem cve_denom (hL : IsLogSmooth ℓ L) {H Hi Hk εi εk : ℝ} (hH : 0 < H)
    (hHi : 0 ≤ Hi) (hHk : 0 ≤ Hk) (hεi : |1 - Hi| ≤ εi) (hεk : |1 - Hk| ≤ εk) {a : ℝ}
    (ha : 0 ≤ a) : |L (a / (H * (Hi * Hk))) - L (a / H)| ≤ ℓ * (8 * (εi + εk)) := by
  have hℓ := cve_ls_nonneg hL; have hεi0 : 0 ≤ εi := (abs_nonneg _).trans hεi
  have hεk0 : 0 ≤ εk := (abs_nonneg _).trans hεk
  have hglob : |L (a / (H * (Hi * Hk))) - L (a / H)| ≤ 2 * ℓ := by
    have h1 := cve_ls_le hL (div_nonneg ha (mul_nonneg hH.le (mul_nonneg hHi hHk)))
    have h2 := cve_ls_le hL (div_nonneg ha hH.le)
    calc _ ≤ |L (a / (H * (Hi * Hk)))| + |L (a / H)| := abs_sub _ _
      _ ≤ 2 * ℓ := by linarith
  by_cases hsmall : εi ≤ 1 / 2 ∧ εk ≤ 1 / 2
  · obtain ⟨hi, hk⟩ := hsmall
    have hHi2 : 1 / 2 ≤ Hi := by have := abs_le.1 hεi; linarith [this.2]
    have hHk2 : 1 / 2 ≤ Hk := by have := abs_le.1 hεk; linarith [this.2]
    rcases ha.lt_or_eq with ha | rfl
    · have hHipos : 0 < Hi := by linarith
      have hHkpos : 0 < Hk := by linarith
      have h := cve_ls_lip hL (div_pos ha hH) (div_pos ha (mul_pos hH (mul_pos hHipos hHkpos)))
      rw [Real.log_div ha.ne' (mul_pos hH (mul_pos hHipos hHkpos)).ne',
        Real.log_div ha.ne' hH.ne', Real.log_mul hH.ne' (mul_pos hHipos hHkpos).ne',
        Real.log_mul hHipos.ne' hHkpos.ne'] at h
      have e : Real.log a - (Real.log H + (Real.log Hi + Real.log Hk)) -
          (Real.log a - Real.log H) = -(Real.log Hi + Real.log Hk) := by ring
      rw [e, abs_neg] at h; have l1 := cve_log_le_two hHi2; have l2 := cve_log_le_two hHk2
      rw [abs_sub_comm] at hεi hεk
      calc _ ≤ ℓ * |Real.log Hi + Real.log Hk| := h
        _ ≤ ℓ * (|Real.log Hi| + |Real.log Hk|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hℓ
        _ ≤ ℓ * (8 * (εi + εk)) := by
          apply mul_le_mul_of_nonneg_left _ hℓ; linarith
    · simp only [zero_div, sub_self, abs_zero]; positivity
  · refine hglob.trans ?_
    rw [not_and_or, not_le, not_le] at hsmall; rcases hsmall with h | h <;> nlinarith

/-- The jump of one entry: with `x = |B|²`, `y = |h|²`, `l = 2 Re(B̄h)`, `x' = |B + h|²`,
`|ν x' L(x'/(H g)) − x L(x/H) − l D_H(x)| ≤ ℓ(e(2x + 2y) + 2xm + 104y)`, if `|1 − ν| ≤ e`,
`g ≥ 0` and the denominator change is at most `ℓ m`. -/
private theorem cve_entry_total (hL : IsLogSmooth ℓ L) {H : ℝ} (hH : 0 < H) (B h : ℂ)
    {ν g m e : ℝ} (hνe : |1 - ν| ≤ e) (hg : 0 ≤ g)
    (hm : ∀ a, 0 ≤ a → |L (a / (H * g)) - L (a / H)| ≤ ℓ * m) :
    |ν * ‖B + h‖ ^ 2 * L (‖B + h‖ ^ 2 / (H * g)) - ‖B‖ ^ 2 * L (‖B‖ ^ 2 / H) -
        2 * (starRingEnd ℂ B * h).re * entropyVar_D L H (‖B‖ ^ 2)| ≤
      ℓ * (e * (2 * ‖B‖ ^ 2 + 2 * ‖h‖ ^ 2) + 2 * ‖B‖ ^ 2 * m + 104 * ‖h‖ ^ 2) := by
  have hℓ := cve_ls_nonneg hL; set x := ‖B‖ ^ 2 with hx; set y := ‖h‖ ^ 2 with hy
  set l := 2 * (starRingEnd ℂ B * h).re with hl; set x' := ‖B + h‖ ^ 2 with hx'
  have hx0 : 0 ≤ x := sq_nonneg _; have hy0 : 0 ≤ y := sq_nonneg _
  have hx'0 : 0 ≤ x' := sq_nonneg _; have hsum : x' = x + l + y := cve_norm_add_sq B h
  have hl2 : l ^ 2 ≤ 4 * x * y := cve_re_sq_le B h
  have hx'le : x' ≤ 2 * x + 2 * y := by
    rw [hsum]; nlinarith [sq_nonneg (l / 2 - y), sq_nonneg (x - y)]
  have hrem := cve_entry_rem hL hH hx0 hy0 hl2 (hsum ▸ hx'0); rw [← hsum] at hrem
  have hq0 : 0 ≤ x' / (H * g) := div_nonneg hx'0 (mul_nonneg hH.le hg); have hLq := cve_ls_le hL hq0
  have hdec : ν * x' * L (x' / (H * g)) - x * L (x / H) - l * entropyVar_D L H x =
      (ν - 1) * x' * L (x' / (H * g)) + x' * (L (x' / (H * g)) - L (x' / H)) +
        (x' * L (x' / H) - x * L (x / H) - l * entropyVar_D L H x) := by ring
  rw [hdec]
  have t1 : |(ν - 1) * x' * L (x' / (H * g))| ≤ e * (2 * x + 2 * y) * ℓ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx'0, abs_sub_comm]
    have he : 0 ≤ e := (abs_nonneg _).trans hνe
    exact mul_le_mul (mul_le_mul hνe hx'le hx'0 he) hLq (abs_nonneg _) (mul_nonneg he (by linarith))
  have t2 : |x' * (L (x' / (H * g)) - L (x' / H))| ≤ ℓ * (2 * x * m + 4 * y) := by
    rw [abs_mul, abs_of_nonneg hx'0]; have hD1 := hm x' hx'0
    have hD2 : |L (x' / (H * g)) - L (x' / H)| ≤ 2 * ℓ := by
      have := cve_ls_le hL (div_nonneg hx'0 hH.le)
      calc _ ≤ |L (x' / (H * g))| + |L (x' / H)| := abs_sub _ _
        _ ≤ 2 * ℓ := by linarith
    have hm0 : 0 ≤ ℓ * m := (abs_nonneg _).trans (hm 0 le_rfl)
    have hA := abs_nonneg (L (x' / (H * g)) - L (x' / H))
    calc x' * |L (x' / (H * g)) - L (x' / H)| ≤ (2 * x + 2 * y) * |L (x' / (H * g)) - L (x' / H)| :=
          mul_le_mul_of_nonneg_right hx'le hA
      _ = (2 * x) * |L (x' / (H * g)) - L (x' / H)| +
          (2 * y) * |L (x' / (H * g)) - L (x' / H)| := by ring
      _ ≤ (2 * x) * (ℓ * m) + (2 * y) * (2 * ℓ) := by gcongr
      _ = ℓ * (2 * x * m + 4 * y) := by ring
  calc _ ≤ |(ν - 1) * x' * L (x' / (H * g))| + |x' * (L (x' / (H * g)) - L (x' / H))| +
        |x' * L (x' / H) - x * L (x / H) - l * entropyVar_D L H x| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ e * (2 * x + 2 * y) * ℓ + ℓ * (2 * x * m + 4 * y) + 100 * ℓ * y := by
        gcongr
    _ = ℓ * (e * (2 * x + 2 * y) + 2 * x * m + 104 * y) := by ring

end Entry

/-! ### The jump of the entropy at one closure -/

section Jump

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- `|1 − ν_i ν_k| ≤ p(1_{i=j} + 1_{k=j})`. -/
private theorem cve_nu_prod {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j i k : ι) :
    |1 - closeNu p j i * closeNu p j k| ≤
      p * ((if i = j then 1 else 0) + (if k = j then 1 else 0)) := by
  unfold closeNu
  by_cases hi : i = j <;> by_cases hk : k = j <;> simp only [hi, hk, ite_true, ite_false] <;>
    rw [abs_le] <;> constructor <;> nlinarith

omit [Fintype ι] in
/-- `0 < ν_i` for `p < 1`. -/
private theorem cve_nu_pos {p : ℝ} (hp1 : p < 1) (j i : ι) : 0 < closeNu p j i := by
  unfold closeNu; split_ifs <;> linarith

omit [Fintype ι] in
/-- `(1 + X) − 1 = X`. -/
private theorem cve_one_add_sub (X : Matrix ι ι ℂ) : (1 + X) - 1 = X := by abel

/-- The pointwise bound for one entry of one closure at `j`. -/
private theorem cve_jump_entry {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hS' : 1 + closeNew S p j z ∈ unitaryGroup ι ℂ) {ℓ : ℝ} {L : ℝ → ℝ}
    (hL : IsLogSmooth ℓ L) (i k : ι) :
    |scatW (1 + closeNew S p j z) i k * L (wQ (scatW (1 + closeNew S p j z)) i k) -
        scatW S i k * L (wQ (scatW S) i k) -
        2 * (starRingEnd ℂ ((S - 1) i k) * (closeU (closeB0 S p j) z * closeC S p j i k)).re *
          entropyVar_D L (scatAlpha S i * scatAlpha S k) (scatW S i k)| ≤
      105 * ℓ * (‖closeU (closeB0 S p j) z‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
        ‖closeU (closeB0 S p j) z‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) +
        p * scatW S i k * ((if i = j then 1 else 0) + (if k = j then 1 else 0))) := by
  have hℓ := cve_ls_nonneg hL; have hp1 : p < 1 := by linarith
  set U := closeU (closeB0 S p j) z with hU
  obtain ⟨hentry, hdiag, -, -, hqv, hHnn⟩ := close_rank_one hS hsym hp0 hp j hσ hz
  have hW0 := cve_W_nonneg S i k
  have hq0 : ∀ a b, 0 ≤ wQ (scatW S) a b := fun a b => by
    unfold wQ wAlpha
    exact div_nonneg (cve_W_nonneg S a b) (mul_nonneg (cve_alpha_nonneg S a) (cve_alpha_nonneg S b))
  have hRHS : 0 ≤ ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
      ‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) +
      p * scatW S i k * ((if i = j then 1 else 0) + (if k = j then 1 else 0)) := by
    have : (0 : ℝ) ≤ (if i = j then 1 else 0) + (if k = j then 1 else 0) := by
      split_ifs <;> norm_num
    have := hq0 i j; have := hq0 k j; positivity
  -- the new weights
  have hW' : scatW (1 + closeNew S p j z) i k =
      closeNu p j i * closeNu p j k * ‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 := by
    unfold scatW
    rw [cve_one_add_sub, hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (mul_nonneg (cve_nu_pos hp1 j i).le (cve_nu_pos hp1 j k).le)]
  have hα' : ∀ a, scatAlpha (1 + closeNew S p j z) a =
      closeNu p j a * scatAlpha S a * closeHfac S p j a U := by
    intro a; rw [scatAlpha_eq hS' a, cve_one_add_sub, hdiag a]
  have hq' : wQ (scatW (1 + closeNew S p j z)) i k = ‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 /
        (scatAlpha S i * scatAlpha S k * (closeHfac S p j i U * closeHfac S p j k U)) := by
    have e1 : wAlpha (scatW (1 + closeNew S p j z)) i = scatAlpha (1 + closeNew S p j z) i := rfl
    have e2 : wAlpha (scatW (1 + closeNew S p j z)) k = scatAlpha (1 + closeNew S p j z) k := rfl
    unfold wQ; rw [e1, e2, hα', hα', hW']
    have hν : closeNu p j i * closeNu p j k ≠ 0 :=
      mul_ne_zero (cve_nu_pos hp1 j i).ne' (cve_nu_pos hp1 j k).ne'
    rw [show closeNu p j i * scatAlpha S i * closeHfac S p j i U *
        (closeNu p j k * scatAlpha S k * closeHfac S p j k U) =
        (closeNu p j i * closeNu p j k) *
          (scatAlpha S i * scatAlpha S k * (closeHfac S p j i U * closeHfac S p j k U)) by ring,
      mul_div_mul_left _ _ hν]
  have hq : wQ (scatW S) i k = scatW S i k / (scatAlpha S i * scatAlpha S k) := rfl
  rw [hW', hq', hq]
  by_cases hα : scatAlpha S i = 0 ∨ scatAlpha S k = 0
  · -- a zero row: `B_{ik} = 0` and `c_{ik} = 0`
    have hB : (S - 1) i k = 0 ∧ closeC S p j i k = 0 := by
      have hrow : ∀ a b, scatAlpha S a = 0 → (S - 1) a b = 0 := fun a b h => by
        have h1 := cve_W_le_alpha S a b; have h0 := cve_W_nonneg S a b
        have h2 : scatW S a b = 0 := by linarith
        unfold scatW at h2; exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
      rcases hα with h | h
      · exact ⟨hrow i k h, by simp [closeC, hrow i j h]⟩
      · refine ⟨by rw [← cve_B_symm hsym]; exact hrow k i h, ?_⟩
        have hjk : (S - 1) j k = 0 := by rw [cve_B_symm hsym k j]; exact hrow k j h
        simp [closeC, hjk]
    have hW : scatW S i k = 0 := by unfold scatW; rw [hB.1]; simp
    rw [hB.1, hB.2, hW]
    simp only [mul_zero, add_zero, norm_zero, zero_div, map_zero, zero_mul, Complex.zero_re,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_zero]
    positivity
  rw [not_or] at hα
  have hH : 0 < scatAlpha S i * scatAlpha S k :=
    mul_pos (lt_of_le_of_ne (cve_alpha_nonneg S i) (Ne.symm hα.1))
      (lt_of_le_of_ne (cve_alpha_nonneg S k) (Ne.symm hα.2))
  -- the denominators
  have hε : ∀ a, |1 - closeHfac S p j a U| ≤ 4 * ‖U‖ * wQ (scatW S) a j := by
    intro a; obtain ⟨-, h2⟩ := hqv a
    have hv : ‖closeV S p j a‖ ≤ 2 * wQ (scatW S) a j := by nlinarith [norm_nonneg (closeV S p j a)]
    unfold closeHfac; rw [sub_sub_cancel, abs_mul, abs_two]
    have := (Complex.abs_re_le_norm (U * closeV S p j a)).trans (norm_mul _ _).le
    nlinarith [norm_nonneg U]
  have hm : ∀ a, 0 ≤ a → |L (a / (scatAlpha S i * scatAlpha S k *
      (closeHfac S p j i U * closeHfac S p j k U))) - L (a / (scatAlpha S i * scatAlpha S k))| ≤
      ℓ * (8 * (4 * ‖U‖ * wQ (scatW S) i j + 4 * ‖U‖ * wQ (scatW S) k j)) :=
    fun a ha => cve_denom hL hH (hHnn i) (hHnn k) (hε i) (hε k) ha
  have hT := cve_entry_total hL hH ((S - 1) i k) (U * closeC S p j i k)
    (cve_nu_prod hp0.le hp1.le j i k) (mul_nonneg (hHnn i) (hHnn k)) hm
  have hWB : scatW S i k = ‖(S - 1) i k‖ ^ 2 := rfl; rw [hWB]; refine hT.trans ?_; rw [hWB] at hRHS
  set x := ‖(S - 1) i k‖ ^ 2
  set e := p * ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0)) with he
  have he0 : 0 ≤ e := by rw [he]; split_ifs <;> positivity
  have he1 : e ≤ 1 / 16 := by rw [he]; split_ifs <;> linarith
  have hx0 : 0 ≤ x := sq_nonneg _
  have hy : ‖U * closeC S p j i k‖ ^ 2 = ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 := by
    rw [norm_mul, mul_pow]
  rw [hy]; have hy0 : 0 ≤ ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 := by positivity
  have hqU : 0 ≤ ‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j) := by
    have := hq0 i j; have := hq0 k j; positivity
  have hpe : p * x * ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0)) = e * x := by
    rw [he]; ring
  rw [hpe]; have hex : 0 ≤ e * x := mul_nonneg he0 hx0
  have h1 : e * (2 * ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2) ≤ ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 := by
    nlinarith
  calc ℓ * (e * (2 * x + 2 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) +
        2 * x * (8 * (4 * ‖U‖ * wQ (scatW S) i j + 4 * ‖U‖ * wQ (scatW S) k j)) +
        104 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2))
      = ℓ * (2 * (e * x) + e * (2 * ‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2) +
        64 * (‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j)) +
        104 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) := by ring
    _ ≤ ℓ * (105 * (e * x) + 105 * (‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j)) +
        105 * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hℓ; linarith
    _ = 105 * ℓ * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
        ‖U‖ * x * (wQ (scatW S) i j + wQ (scatW S) k j) + e * x) := by ring

end Jump

/-! ### Sums over the entries -/

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The jump of `ℋ(v)` at one closure minus its linear part `2 Re Σ 𝖫̄ U c`. -/
private theorem cve_jump_pt {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {z : ℂ}
    (hz : ‖z‖ = 1) (hS' : 1 + closeNew S p j z ∈ unitaryGroup ι ℂ) {ℓ : ℝ}
    {v : ι → ι → ℝ} {Lf : ι → ι → ℝ → ℝ} (hv : ∀ i k, 0 ≤ v i k)
    (hL : ∀ i k, IsLogSmooth ℓ (Lf i k)) :
    |entropyHL (1 + closeNew S p j z) v Lf - entropyHL S v Lf -
        2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) * closeU (closeB0 S p j) z *
          closeC S p j i k).re| ≤
      105 * ℓ * (‖closeU (closeB0 S p j) z‖ ^ 2 * (∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2) +
        ‖closeU (closeB0 S p j) z‖ * entropyVar_Hs S v j + p * entropyVar_I S v j) := by
  set U := closeU (closeB0 S p j) z with hU
  set E : ι → ι → ℝ := fun i k =>
    scatW (1 + closeNew S p j z) i k * Lf i k (wQ (scatW (1 + closeNew S p j z)) i k) -
      scatW S i k * Lf i k (wQ (scatW S) i k) -
      2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) with hE
  have hlin : 2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) * U * closeC S p j i k).re =
      ∑ i, ∑ k, v i k * (2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k)) := by
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [entropyVar_Lm, map_mul, Complex.conj_ofReal]
    rw [show (((v i k * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) : ℝ)
        : ℂ) *
        starRingEnd ℂ ((S - 1) i k)) * U * closeC S p j i k =
        ((v i k * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) : ℝ) : ℂ) *
          (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)) by ring,
      Complex.re_ofReal_mul]
    ring
  have hsplit : entropyHL (1 + closeNew S p j z) v Lf - entropyHL S v Lf -
      ∑ i, ∑ k, v i k * (2 * (starRingEnd ℂ ((S - 1) i k) * (U * closeC S p j i k)).re *
        entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k)) =
      ∑ i, ∑ k, v i k * E i k := by
    unfold entropyHL; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; simp only [hE]; ring
  rw [hlin, hsplit]; have hent := fun i k => cve_jump_entry hS hsym hp0 hp hσ hz hS' (hL i k) i k
  have hI : ∑ i, ∑ k, v i k * (105 * ℓ * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2 +
        ‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j) +
        p * scatW S i k * ((if i = j then 1 else 0) + (if k = j then 1 else 0)))) =
      105 * ℓ * (‖U‖ ^ 2 * (∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2) +
        ‖U‖ * entropyVar_Hs S v j + p * entropyVar_I S v j) := by
    have h1 : ∑ i, ∑ k, v i k * (p * scatW S i k *
        ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0))) = p * entropyVar_I S v j := by
      have ha : ∀ i, ∑ k, v i k * (p * scatW S i k *
          ((if i = j then (1 : ℝ) else 0) + (if k = j then 1 else 0))) =
          p * ((if i = j then ∑ k, scatW S j k * v j k else 0) + scatW S i j * v i j) := by
        intro i
        by_cases hi : i = j
        · subst hi
          simp only [ite_true]
          have e : ∀ k, v i k * (p * scatW S i k * (1 + if k = i then (1 : ℝ) else 0)) =
              p * (scatW S i k * v i k) + (if k = i then p * (scatW S i i * v i i) else 0) := by
            intro k
            by_cases hk : k = i
            · subst hk; simp; ring
            · simp [hk]; ring
          rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ← Finset.mul_sum]
          simp only [Finset.mem_univ, ite_true]; ring
        · simp only [hi, ite_false, zero_add]
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro k _ hk; simp [hk]
          · simp
      simp only [ha]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [entropyVar_I]
    have h2 : ∑ i, ∑ k, v i k * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2) =
        ‖U‖ ^ 2 * ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    have h3 : ∑ i, ∑ k, v i k * (‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)) =
        ‖U‖ * entropyVar_Hs S v j := by
      rw [entropyVar_Hs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    calc _ = ∑ i, ∑ k, (105 * ℓ * (v i k * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) +
          105 * ℓ * (v i k * (‖U‖ * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j))) +
          105 * ℓ * (v i k * (p * scatW S i k *
            ((if i = j then 1 else 0) + (if k = j then 1 else 0))))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_; ring
      _ = 105 * ℓ * (∑ i, ∑ k, v i k * (‖U‖ ^ 2 * ‖closeC S p j i k‖ ^ 2)) +
          105 * ℓ * (∑ i, ∑ k, v i k * (‖U‖ * scatW S i k *
            (wQ (scatW S) i j + wQ (scatW S) k j))) +
          105 * ℓ * (∑ i, ∑ k, v i k * (p * scatW S i k *
            ((if i = j then 1 else 0) + (if k = j then 1 else 0)))) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [h1, h2, h3]; ring
  rw [← hI]
  calc |∑ i, ∑ k, v i k * E i k| ≤ ∑ i, |∑ k, v i k * E i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, |v i k * E i k| := Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hv i k)]; exact mul_le_mul_of_nonneg_left (hent i k) (hv i k)

/-- `Σ_k W_{ak}/α_a ≤ 1`. -/
private theorem cve_P_row (S : Matrix ι ι ℂ) (a : ι) : ∑ k, scatW S a k / scatAlpha S a ≤ 1 := by
  rw [← Finset.sum_div]; change scatAlpha S a / scatAlpha S a ≤ 1
  rcases eq_or_ne (scatAlpha S a) 0 with h | h
  · rw [h, div_zero]; norm_num
  · rw [div_self h]

/-- `Σ_{ik} v_{ik}|c_{ik}|² ≤ 2 T_j`. -/
private theorem cve_c_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) {j : ι} (hσ : closeRowSigma S p j ≠ 0) {v : ι → ι → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) :
    ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 ≤ 2 * entropyVar_T S v j := by
  obtain ⟨hσp, hσα, hσα'⟩ := cve_sigma_bounds hp0 (by linarith) hσ; set σ := closeRowSigma S p j
  have hα : 0 < scatAlpha S j := lt_of_lt_of_le hσp hσα
  have hκ : (scatAlpha S j / σ) ^ 2 ≤ 2 := by
    have h1 : scatAlpha S j / σ ≤ 32 / 31 := by
      rw [div_le_iff₀ hσp]; nlinarith
    have h0 : 0 ≤ scatAlpha S j / σ := by positivity
    nlinarith
  have hc : ∀ i k, ‖closeC S p j i k‖ ^ 2 =
      (scatAlpha S j / σ) ^ 2 * (scatP S j i * scatP S j k) := by
    intro i k; unfold closeC scatP
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσp.le]
    have e1 : ‖(S - 1) i j‖ ^ 2 = scatW S j i := by rw [← cve_W_symm hsym j i]; rfl
    have e2 : ‖(S - 1) j k‖ ^ 2 = scatW S j k := rfl; rw [div_pow, mul_pow, e1, e2]; field_simp
  have hT0 : 0 ≤ entropyVar_T S v j := by
    unfold entropyVar_T scatP
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (cve_W_nonneg S j i) hα.le)
        (div_nonneg (cve_W_nonneg S j k) hα.le)) (hv i k)
  calc ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 = (scatAlpha S j / σ) ^ 2 * entropyVar_T S v j := by
        simp only [hc, entropyVar_T, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_; ring
    _ ≤ 2 * entropyVar_T S v j := mul_le_mul_of_nonneg_right hκ hT0

/-- `T_j ≤ v_*`. -/
private theorem cve_T_le (S : Matrix ι ι ℂ) {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (j : ι) : entropyVar_T S v j ≤ vs := by
  have hP : ∀ i, 0 ≤ scatP S j i := fun i =>
    div_nonneg (cve_W_nonneg S j i) (cve_alpha_nonneg S j)
  have hrow : ∑ i, scatP S j i ≤ 1 := cve_P_row S j
  calc entropyVar_T S v j ≤ ∑ i, ∑ k, scatP S j i * scatP S j k * vs := by
        unfold entropyVar_T
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hv i k).2 (mul_nonneg (hP i) (hP k))
    _ = vs * ((∑ i, scatP S j i) * ∑ k, scatP S j k) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ ≤ vs * (1 * 1) := by
        gcongr
        exact Finset.sum_nonneg fun i _ => hP i
    _ = vs := by ring

/-- `Σ_k W_{ik} q_{ij} ≤ W_{ij}/α_j` and `Σ_i W_{ik} q_{kj} ≤ W_{kj}/α_j`. -/
private theorem cve_Wq_row (S : Matrix ι ι ℂ) (i j : ι) :
    ∑ k, scatW S i k * wQ (scatW S) i j ≤ scatW S i j / scatAlpha S j := by
  have e : ∑ k, scatW S i k * wQ (scatW S) i j =
      (∑ k, scatW S i k / scatAlpha S i) * (scatW S i j / scatAlpha S j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; unfold wQ wAlpha
    change scatW S i k * (scatW S i j / (scatAlpha S i * scatAlpha S j)) = _
    rw [div_mul_div_comm, mul_div_assoc', mul_comm (scatW S i k)]
  rw [e]
  have h0 : 0 ≤ scatW S i j / scatAlpha S j :=
    div_nonneg (cve_W_nonneg S i j) (cve_alpha_nonneg S j)
  calc _ ≤ 1 * (scatW S i j / scatAlpha S j) := mul_le_mul_of_nonneg_right (cve_P_row S i) h0
    _ = _ := one_mul _

/-- `H_j^* ≤ 2 v_*`. -/
private theorem cve_Hs_le {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (j : ι) : entropyVar_Hs S v j ≤ 2 * vs := by
  have hq0 : ∀ a b, 0 ≤ wQ (scatW S) a b := fun a b => by
    unfold wQ wAlpha
    exact div_nonneg (cve_W_nonneg S a b) (mul_nonneg (cve_alpha_nonneg S a) (cve_alpha_nonneg S b))
  have hcol : ∑ i, scatW S i j / scatAlpha S j ≤ 1 := by
    rw [← Finset.sum_div, cve_col_sum hsym j]; rcases eq_or_ne (scatAlpha S j) 0 with h | h
    · rw [h, div_zero]; norm_num
    · rw [div_self h]
  have hqsym : ∀ a b, wQ (scatW S) a b = wQ (scatW S) b a := fun a b => by
    unfold wQ wAlpha; rw [cve_W_symm hsym a b, mul_comm]
  calc entropyVar_Hs S v j ≤ ∑ i, ∑ k, vs * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)
      := by
        unfold entropyVar_Hs; refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        have := add_nonneg (hq0 i j) (hq0 k j); have := cve_W_nonneg S i k
        gcongr
        exact (hv i k).2
    _ = vs * (∑ i, ∑ k, scatW S i k * wQ (scatW S) i j) +
        vs * (∑ i, ∑ k, scatW S i k * wQ (scatW S) k j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = vs * (∑ i, ∑ k, scatW S i k * wQ (scatW S) i j) +
        vs * (∑ k, ∑ i, scatW S k i * wQ (scatW S) k j) := by
        have e2 : ∑ i, ∑ k, scatW S i k * wQ (scatW S) k j =
            ∑ k, ∑ i, scatW S k i * wQ (scatW S) k j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          rw [cve_W_symm hsym i k]
        rw [e2]
    _ ≤ vs * 1 + vs * 1 := by
        gcongr
        · exact (Finset.sum_le_sum fun i _ => cve_Wq_row S i j).trans hcol
        · exact (Finset.sum_le_sum fun k _ => cve_Wq_row S k j).trans hcol
    _ = 2 * vs := by ring

/-- `I_j ≤ 2 v_* α_j`. -/
private theorem cve_I_le {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (j : ι) : entropyVar_I S v j ≤ 2 * vs * scatAlpha S j := by
  unfold entropyVar_I
  have h1 : ∑ k, scatW S j k * v j k ≤ vs * scatAlpha S j := by
    rw [scatAlpha, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm vs]; exact mul_le_mul_of_nonneg_left (hv j k).2 (cve_W_nonneg S j k)
  have h2 : ∑ i, scatW S i j * v i j ≤ vs * scatAlpha S j := by
    rw [← cve_col_sum hsym j, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm vs]; exact mul_le_mul_of_nonneg_left (hv i j).2 (cve_W_nonneg S i j)
  linarith

/-- `Σ_j α_j H_j^* ≤ 2 d(v)`. -/
private theorem cve_Hs_sum (S : Matrix ι ι ℂ) {v : ι → ι → ℝ} (hv : ∀ i k, 0 ≤ v i k) :
    ∑ j, scatAlpha S j * entropyVar_Hs S v j ≤ 2 * wEnergy S v := by
  have hq : ∀ a, ∑ j, scatAlpha S j * wQ (scatW S) a j ≤ 1 := by
    intro a
    calc ∑ j, scatAlpha S j * wQ (scatW S) a j ≤ ∑ j, scatW S a j / scatAlpha S a := by
          refine Finset.sum_le_sum fun j _ => ?_; unfold wQ wAlpha
          change scatAlpha S j * (scatW S a j / (scatAlpha S a * scatAlpha S j)) ≤ _
          rcases eq_or_ne (scatAlpha S j) 0 with h | h
          · rw [h, zero_mul]
            exact div_nonneg (cve_W_nonneg S a j) (cve_alpha_nonneg S a)
          · refine le_of_eq ?_
            rcases eq_or_ne (scatAlpha S a) 0 with ha | ha
            · simp [ha]
            · field_simp
      _ ≤ 1 := cve_P_row S a
  have e : ∑ j, scatAlpha S j * entropyVar_Hs S v j = ∑ i, ∑ k, v i k * scatW S i k *
        ((∑ j, scatAlpha S j * wQ (scatW S) i j) + ∑ j, scatAlpha S j * wQ (scatW S) k j) := by
    unfold entropyVar_Hs
    have h : ∀ i k, v i k * scatW S i k * ((∑ j, scatAlpha S j * wQ (scatW S) i j) +
        ∑ j, scatAlpha S j * wQ (scatW S) k j) = ∑ j, scatAlpha S j *
          (v i k * scatW S i k * (wQ (scatW S) i j + wQ (scatW S) k j)) := by
      intro i k; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    simp only [h, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [e, wEnergy, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ v i k * scatW S i k := mul_nonneg (hv i k) (cve_W_nonneg S i k)
  calc v i k * scatW S i k * ((∑ j, scatAlpha S j * wQ (scatW S) i j) +
        ∑ j, scatAlpha S j * wQ (scatW S) k j) ≤ v i k * scatW S i k * (1 + 1) := by
        gcongr
        · exact hq i
        · exact hq k
    _ = 2 * (scatW S i k * v i k) := by ring

/-- `Σ_j I_j = 2 d(v)`. -/
private theorem cve_I_sum (S : Matrix ι ι ℂ) (v : ι → ι → ℝ) :
    ∑ j, entropyVar_I S v j = 2 * wEnergy S v := by
  unfold entropyVar_I wEnergy
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j i => scatW S i j * v i j)]; ring

end Sums

/-! ### The squared rate at one closing site -/

section Rate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `a² ≤ 2l² + 66150 ℓ²(4T²u⁴ + H²u² + p²I²)` if `|a − l| ≤ 105ℓ(2Tu² + uH + pI)`. -/
private theorem cve_sq_split {a l ℓ u T Hs p I : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hH : 0 ≤ Hs) (hp : 0 ≤ p) (hI : 0 ≤ I)
    (h : |a - l| ≤ 105 * ℓ * (2 * T * u ^ 2 + u * Hs + p * I)) :
    a ^ 2 ≤ 2 * l ^ 2 + 66150 * ℓ ^ 2 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2) := by
  set r := 2 * T * u ^ 2 + u * Hs + p * I with hr; have hr0 : 0 ≤ r := by positivity
  have hR2 : (a - l) ^ 2 ≤ (105 * ℓ) ^ 2 * r ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hsq : r ^ 2 ≤ 3 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2) := by
    rw [hr]
    nlinarith [sq_nonneg (2 * T * u ^ 2 - u * Hs), sq_nonneg (2 * T * u ^ 2 - p * I),
      sq_nonneg (u * Hs - p * I)]
  have h2 : a ^ 2 ≤ 2 * l ^ 2 + 2 * (a - l) ^ 2 := by nlinarith [sq_nonneg (a - 2 * l)]
  have h3 : (105 * ℓ) ^ 2 * r ^ 2 ≤
      (105 * ℓ) ^ 2 * (3 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2)) :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have e : 2 * ((105 * ℓ) ^ 2 * (3 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2))) =
      66150 * ℓ ^ 2 * (4 * T ^ 2 * u ^ 4 + Hs ^ 2 * u ^ 2 + p ^ 2 * I ^ 2) := by ring
  linarith

/-- The bounds of the remainder terms at one closing site. -/
private theorem cve_rows {n p σ α T Hs I vs ℓ E2 E4 m : ℝ} (hn : 0 ≤ n) (hnp : n * p ≤ 1)
    (hp0 : 0 < p) (hp : p ≤ 1 / 32) (hσ0 : 0 ≤ σ) (hσα : σ ≤ α) (hα4 : α ≤ 4) (hE4 : E4 ≤ 4 * E2)
    (hE2 : E2 ≤ 2 * (p * σ)) (hm1 : m ≤ 1) (hT0 : 0 ≤ T) (hT : T ≤ vs)
    (hH0 : 0 ≤ Hs) (hH : Hs ≤ 2 * vs) (hI0 : 0 ≤ I) (hI : I ≤ 2 * vs * α) :
    n * (66150 * ℓ ^ 2 * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m)) ≤
      2200000 * ℓ ^ 2 * vs * (α * T + α * Hs + I) := by
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg _; have hvs : 0 ≤ vs := hT0.trans hT
  have h1 : 4 * T ^ 2 * E4 ≤ 4 * T ^ 2 * (8 * (p * σ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : Hs ^ 2 * E2 ≤ Hs ^ 2 * (2 * (p * σ)) := mul_le_mul_of_nonneg_left hE2 (sq_nonneg _)
  have h3 : p ^ 2 * I ^ 2 * m ≤ p ^ 2 * I ^ 2 := by
    have : 0 ≤ p ^ 2 * I ^ 2 := by positivity
    nlinarith
  set Q := 32 * σ * T ^ 2 + 2 * σ * Hs ^ 2 + p * I ^ 2 with hQ; have hQ0 : 0 ≤ Q := by positivity
  have h4 : n * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m) ≤ Q := by
    calc n * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m)
        ≤ n * (4 * T ^ 2 * (8 * (p * σ)) + Hs ^ 2 * (2 * (p * σ)) + p ^ 2 * I ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hn; linarith
      _ = (n * p) * Q := by rw [hQ]; ring
      _ ≤ 1 * Q := mul_le_mul_of_nonneg_right hnp hQ0
      _ = Q := one_mul Q
  have r1 : σ * T ^ 2 ≤ α * T * vs := by
    calc σ * T ^ 2 ≤ α * T ^ 2 := mul_le_mul_of_nonneg_right hσα (sq_nonneg _)
      _ = α * T * T := by ring
      _ ≤ α * T * vs := mul_le_mul_of_nonneg_left hT (mul_nonneg (hσ0.trans hσα) hT0)
  have r2 : σ * Hs ^ 2 ≤ α * Hs * (2 * vs) := by
    calc σ * Hs ^ 2 ≤ α * Hs ^ 2 := mul_le_mul_of_nonneg_right hσα (sq_nonneg _)
      _ = α * Hs * Hs := by ring
      _ ≤ α * Hs * (2 * vs) := mul_le_mul_of_nonneg_left hH (mul_nonneg (hσ0.trans hσα) hH0)
  have r3 : p * I ^ 2 ≤ I * vs := by
    have : p * I ≤ (1 / 32) * (2 * vs * 4) := by
      calc p * I ≤ (1 / 32) * (2 * vs * α) := mul_le_mul hp hI hI0 (by norm_num)
        _ ≤ (1 / 32) * (2 * vs * 4) := by gcongr
    calc p * I ^ 2 = (p * I) * I := by ring
      _ ≤ ((1 / 32) * (2 * vs * 4)) * I := mul_le_mul_of_nonneg_right this hI0
      _ ≤ I * vs := by nlinarith
  have hQb : Q ≤ 32 * (vs * (α * T + α * Hs + I)) := by
    rw [hQ]; nlinarith
  calc n * (66150 * ℓ ^ 2 * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m))
      = 66150 * ℓ ^ 2 * (n * (4 * T ^ 2 * E4 + Hs ^ 2 * E2 + p ^ 2 * I ^ 2 * m)) := by ring
    _ ≤ 66150 * ℓ ^ 2 * (32 * (vs * (α * T + α * Hs + I))) :=
        mul_le_mul_of_nonneg_left (h4.trans hQb) (by positivity)
    _ ≤ 2200000 * ℓ ^ 2 * vs * (α * T + α * Hs + I) := by
        have : 0 ≤ ℓ ^ 2 * (vs * (α * T + α * Hs + I)) := by
          have : 0 ≤ α := hσ0.trans hσα; positivity
        nlinarith

/-- `∫(a f + (c₁ u₄ + c₂ u₂ + c₃)) = a∫f + (c₁∫u₄ + c₂∫u₂ + c₃ m)`. -/
private theorem cve_int_split {ν : Measure ℝ} [IsFiniteMeasure ν] {f u2 u4 : ℝ → ℝ}
    (hf : Integrable f ν) (h2 : Integrable u2 ν) (h4 : Integrable u4 ν) (a c₁ c₂ c₃ : ℝ) :
    ∫ y, (a * f y + (c₁ * u4 y + c₂ * u2 y + c₃)) ∂ν =
      a * ∫ y, f y ∂ν + (c₁ * ∫ y, u4 y ∂ν + c₂ * ∫ y, u2 y ∂ν + c₃ * ν.real Set.univ) := by
  have i1 : Integrable (fun y => c₁ * u4 y + c₂ * u2 y) ν := (h4.const_mul c₁).add (h2.const_mul c₂)
  have i2 : Integrable (fun y => c₁ * u4 y + c₂ * u2 y + c₃) ν := i1.add (integrable_const c₃)
  rw [integral_add (hf.const_mul a) i2, integral_add i1 (integrable_const c₃),
    integral_add (h4.const_mul c₁) (h2.const_mul c₂), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul, mul_comm (ν.real Set.univ)]

/-- The squared rate of the jump of `ℋ(v)` at the closing site `j`. -/
private theorem cve_jump_rate {χ : ℝ → ℝ} {c₀ : ℝ}
    (hU : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, closeU b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal =
        (closeAperture b : ℂ) * closeMean (shiftLaw χ Λ β.toNNReal) β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal =
        closeAperture b * (1 + 2 * (b * closeMean (shiftLaw χ Λ β.toNNReal) β b).re) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤ 2 * closeAperture b)
    {β Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) (hw : β / Λ ≤ c₀) {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    {j : ι} (hσ : closeRowSigma S p j ≠ 0)
    (hS' : ∀ y, 1 + closeNew S p j (closePhase β y) ∈ unitaryGroup ι ℂ) {n : ℕ}
    (hn : (n : ℝ) * p ≤ 1) {ℓ vs : ℝ} (hℓ : 0 ≤ ℓ) {v : ι → ι → ℝ} {Lf : ι → ι → ℝ → ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (hL : ∀ i k, IsLogSmooth ℓ (Lf i k)) :
    (n : ℝ) * ∫ y, (entropyHL (1 + closeNew S p j (closePhase β y)) v Lf - entropyHL S v Lf) ^ 2
        ∂shiftLaw χ Λ β.toNNReal ≤
      2 * ((n : ℝ) * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
          closeU (closeB0 S p j) (closePhase β y) * closeC S p j i k).re) ^ 2
          ∂shiftLaw χ Λ β.toNNReal) +
        2200000 * ℓ ^ 2 * vs * (scatAlpha S j * entropyVar_T S v j + scatAlpha S j *
            entropyVar_Hs S v j +
          entropyVar_I S v j) := by
  have hfin := cve_shift_finite χ Λ β.toNNReal; obtain ⟨hb, hap⟩ := cve_b0_lt hS hsym hp0 hp hσ
  obtain ⟨hUb, -, -, hU2⟩ := hU β Λ hβ hΛ hw _ hb
  obtain ⟨hσp, hσα, -⟩ := cve_sigma_bounds hp0 (by linarith) hσ
  have hUm' : Measurable fun y => closeU (closeB0 S p j) (closePhase β y) := cve_U_meas _ _
  have hUle' : ∀ y, ‖closeU (closeB0 S p j) (closePhase β y)‖ ≤ 2 := fun y =>
    (hUb _ (norm_closePhase hβ y)).trans (by linarith)
  have hv0 : ∀ i k, 0 ≤ v i k := fun i k => (hv i k).1
  have hT0 : 0 ≤ entropyVar_T S v j := by
    unfold entropyVar_T scatP
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (cve_W_nonneg S j i) (cve_alpha_nonneg S j))
        (div_nonneg (cve_W_nonneg S j k) (cve_alpha_nonneg S j))) (hv0 i k)
  have hHs0 : 0 ≤ entropyVar_Hs S v j := by
    unfold entropyVar_Hs; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
    have h1 : 0 ≤ wQ (scatW S) i j := by
      unfold wQ wAlpha
      exact div_nonneg (cve_W_nonneg S i j)
        (mul_nonneg (cve_alpha_nonneg S i) (cve_alpha_nonneg S j))
    have h2 : 0 ≤ wQ (scatW S) k j := by
      unfold wQ wAlpha
      exact div_nonneg (cve_W_nonneg S k j)
        (mul_nonneg (cve_alpha_nonneg S k) (cve_alpha_nonneg S j))
    exact mul_nonneg (mul_nonneg (hv0 i k) (cve_W_nonneg S i k)) (add_nonneg h1 h2)
  have hI0 : 0 ≤ entropyVar_I S v j := by
    unfold entropyVar_I
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (cve_W_nonneg S j k) (hv0 j k))
      (Finset.sum_nonneg fun i _ => mul_nonneg (cve_W_nonneg S i j) (hv0 i j))
  have hcT := cve_c_sum hsym hp0 hp hσ hv0; generalize hTd : entropyVar_T S v j = T at hT0 hcT ⊢
  generalize hHd : entropyVar_Hs S v j = Hs at hHs0 ⊢
  generalize hId : entropyVar_I S v j = I at hI0 ⊢
  generalize hUd : (fun y => closeU (closeB0 S p j) (closePhase β y)) = U
  have hUy : ∀ y, closeU (closeB0 S p j) (closePhase β y) = U y := fun y => by rw [← hUd]
  have hUm : Measurable U := by rw [← hUd]; exact hUm'
  have hUle : ∀ y, ‖U y‖ ≤ 2 := fun y => by rw [← hUy]; exact hUle' y
  simp only [hUy]; simp only [hUy] at hU2; set Lm := entropyVar_Lm S v Lf with hLm
  set ν := shiftLaw χ Λ β.toNNReal with hνdef
  -- the linear part and its integrability
  have hlinb : ∀ y, |2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re| ≤
      2 * ∑ i, ∑ k, ‖Lm i k‖ * 2 * ‖closeC S p j i k‖ := by
    intro y; rw [abs_mul, abs_two]
    gcongr
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    gcongr
    exact hUle y
  have hlinm : Measurable fun y =>
      2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re := by
    have hc : Continuous fun u : ℂ =>
        2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * u * closeC S p j i k).re := by fun_prop
    exact hc.measurable.comp hUm
  have hlinI : Integrable (fun y =>
      (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re) ^ 2) ν := by
    refine Integrable.of_bound (hlinm.pow_const 2).aestronglyMeasurable
      ((2 * ∑ i, ∑ k, ‖Lm i k‖ * 2 * ‖closeC S p j i k‖) ^ 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hlinb y) 2
  have hU2I : Integrable (fun y => ‖U y‖ ^ 2) ν := by
    refine Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hUle y, norm_nonneg (U y)]
  have hU4I : Integrable (fun y => ‖U y‖ ^ 4) ν := by
    refine Integrable.of_bound (hUm.norm.pow_const 4).aestronglyMeasurable 16
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖U y‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hUle y) 4
      _ = 16 := by norm_num
  have hU4 : ∫ y, ‖U y‖ ^ 4 ∂ν ≤ 4 * ∫ y, ‖U y‖ ^ 2 ∂ν := by
    rw [← integral_const_mul]; refine integral_mono hU4I (hU2I.const_mul 4) fun y => ?_
    have h0 := norm_nonneg (U y); have : ‖U y‖ ^ 2 ≤ 4 := by nlinarith [hUle y]
    calc ‖U y‖ ^ 4 = ‖U y‖ ^ 2 * ‖U y‖ ^ 2 := by ring
      _ ≤ 4 * ‖U y‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- the pointwise bound
  have hpt : ∀ y, (entropyHL (1 + closeNew S p j (closePhase β y)) v Lf - entropyHL S v Lf) ^ 2 ≤
      2 * (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re) ^ 2 +
        (66150 * ℓ ^ 2 * (4 * T ^ 2) * ‖U y‖ ^ 4 + 66150 * ℓ ^ 2 * Hs ^ 2 * ‖U y‖ ^ 2 +
          66150 * ℓ ^ 2 * (p ^ 2 * I ^ 2)) := by
    intro y; have h := cve_jump_pt hS hsym hp0 hp hσ (norm_closePhase hβ y) (hS' y) hv0 hL
    rw [hUy, hHd, hId] at h
    have h' : |entropyHL (1 + closeNew S p j (closePhase β y)) v Lf - entropyHL S v Lf -
        2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y * closeC S p j i k).re| ≤
        105 * ℓ * (2 * T * ‖U y‖ ^ 2 + ‖U y‖ * Hs + p * I) := by
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : ‖U y‖ ^ 2 * ∑ i, ∑ k, v i k * ‖closeC S p j i k‖ ^ 2 ≤ ‖U y‖ ^ 2 * (2 * T) :=
        mul_le_mul_of_nonneg_left hcT (sq_nonneg _)
      linarith
    have := cve_sq_split (norm_nonneg _) hT0 hHs0 hp0.le hI0 h'; linarith
  have hint := integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (by
      have := (hlinI.const_mul 2).add ((((hU4I.const_mul (66150 * ℓ ^ 2 * (4 * T ^ 2))).add
        (hU2I.const_mul (66150 * ℓ ^ 2 * Hs ^ 2))).add
        (integrable_const (66150 * ℓ ^ 2 * (p ^ 2 * I ^ 2)))))
      exact this) (ae_of_all ν hpt)
  rw [cve_int_split hlinI hU2I hU4I] at hint
  have hrows := cve_rows (n := (n : ℝ)) (Nat.cast_nonneg n) hn hp0 hp hσp.le hσα
    (cve_alpha_le_four hS j) hU4 (hU2.trans (by rw [hap]))
    (cve_shift_real_le χ Λ β.toNNReal) hT0 (hTd ▸ cve_T_le S hv hvs j) hHs0
    (hHd ▸ cve_Hs_le hsym hv hvs j) hI0 (hId ▸ cve_I_le hsym hv j) (ℓ := ℓ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 66150 * ℓ ^ 2 * (4 * T ^ 2) * ∫ y, ‖U y‖ ^ 4 ∂ν +
      66150 * ℓ ^ 2 * Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν +
      66150 * ℓ ^ 2 * (p ^ 2 * I ^ 2) * ν.real Set.univ =
      66150 * ℓ ^ 2 * (4 * T ^ 2 * ∫ y, ‖U y‖ ^ 4 ∂ν + Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν +
        p ^ 2 * I ^ 2 * ν.real Set.univ) := by ring
  rw [e] at hint
  calc (n : ℝ) * ∫ y, (entropyHL (1 + closeNew S p j (closePhase β y)) v Lf -
        entropyHL S v Lf) ^ 2 ∂ν
      ≤ (n : ℝ) * (2 * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y *
          closeC S p j i k).re) ^ 2 ∂ν + 66150 * ℓ ^ 2 * (4 * T ^ 2 * ∫ y, ‖U y‖ ^ 4 ∂ν +
          Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν + p ^ 2 * I ^ 2 * ν.real Set.univ)) :=
        mul_le_mul_of_nonneg_left hint hn0
    _ = 2 * ((n : ℝ) * ∫ y, (2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U y *
          closeC S p j i k).re) ^ 2 ∂ν) + (n : ℝ) * (66150 * ℓ ^ 2 * (4 * T ^ 2 *
          ∫ y, ‖U y‖ ^ 4 ∂ν + Hs ^ 2 * ∫ y, ‖U y‖ ^ 2 ∂ν + p ^ 2 * I ^ 2 * ν.real Set.univ)) := by
        ring
    _ ≤ _ := by linarith

end Rate

/-! ### One closure in the physical model -/

section Physical

variable {N : ℕ} [NeZero N] {ncp : ℕ}

omit [NeZero N] in
/-- Closing the copy `(i, k₀)` leaves `n_x` unchanged at every `x ≠ i`. -/
private theorem cvp_openCount_of_ne {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : openCount (insert (i, k₀) A) x = openCount A x := by
  unfold openCount; exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp [h])

omit [NeZero N] in
/-- Closing the open copy `(i, k₀)` lowers `n_i` by one. -/
private theorem cvp_openCount_self {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) : openCount (insert (i, k₀) A) i + 1 = openCount A i := by
  unfold openCount
  have h : (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ insert (i, k₀) A) =
      (Finset.univ.filter fun k : Fin ncp => (i, k) ∉ A).erase k₀ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      Prod.mk.injEq, true_and]
    tauto
  rw [h]; exact Finset.card_erase_add_one (by simpa using ha)

omit [NeZero N] in
/-- `t_x` is unchanged at `x ≠ i` by the closure of `(i, k₀)`. -/
private theorem cvp_copyT_of_ne {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i x : Site N}
    (k₀ : Fin ncp) (h : x ≠ i) : copyT τ (insert (i, k₀) A) x = copyT τ A x := by
  unfold copyT; rw [cvp_openCount_of_ne k₀ h]

omit [NeZero N] in
/-- `t_i` drops by `β` at the closure of the open copy `(i, k₀)`. -/
private theorem cvp_copyT_self {τ : ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) :
    copyT τ (insert (i, k₀) A) i = copyT τ A i - copyBeta τ ncp := by
  unfold copyT
  have h : (openCount A i : ℝ) = (openCount (insert (i, k₀) A) i : ℝ) + 1 := by
    exact_mod_cast (cvp_openCount_self ha).symm
  rw [h]; ring

omit [NeZero N] in
/-- The shift sum at `x` gains the term `σ_i y_{(i,k₀)}` exactly at `x = i`. -/
private theorem cvp_shift_insert {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)} {i : Site N}
    {k₀ : Fin ncp} (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (x : Site N) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (∑ k, if (x, k) ∈ A then σ x * y (x, k) else 0) + if x = i then σ i * y (i, k₀) else 0 := by
  have hk : ∀ k : Fin ncp, (if (x, k) ∈ insert (i, k₀) A then σ x * y (x, k) else 0) =
      (if (x, k) ∈ A then σ x * y (x, k) else 0) +
        if k = k₀ then (if x = i then σ x * y (x, k) else 0) else 0 := by
    intro k
    by_cases hx : x = i
    · subst hx
      by_cases hkk : k = k₀
      · subst hkk
        simp [ha]
      · simp [hkk]
    · simp [hx]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx]

omit [NeZero N] in
/-- The argument after the closure of `(i, k₀)` is the argument before it plus `w e_i e_iᵀ`,
`w = σ_i y + iσ_iβ`: the removal of the strength `σ_iβ` and the shift at `i`. -/
private theorem cvp_scatArg_insert {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (ha : (i, k₀) ∉ A)
    (y : Site N × Fin ncp → ℝ) (E : ℝ) :
    scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 =
      scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 +
        ((σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I) •
          Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0) := by
  ext x x'
  by_cases hxx : x = x'
  · subst hxx
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      cvp_shift_insert (σ := σ) ha y x]
    by_cases hx : x = i
    · subst hx
      rw [cvp_copyT_self ha]; simp only [ite_true]; push_cast; ring
    · rw [cvp_copyT_of_ne k₀ hx]
      simp only [hx, ite_false]; push_cast; ring
  · simp [scatArg, physHam, hxx]

/-- The entries of `S − I = 2i U G U`. -/
private theorem cvp_scatMatrix_sub_one (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    (scatMatrix H a E 0 - 1) k l = 2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) *
      scatResolvent H a E 0 k l * ((Real.sqrt (a l) : ℝ) : ℂ) := by
  simp only [scatMatrix, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The entries of `S = I + 2i U G U`. -/
private theorem cvp_scatMatrix_apply (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (k l : Site N) :
    scatMatrix H a E 0 k l = (1 : Matrix (Site N) (Site N) ℂ) k l +
      2 * Complex.I * ((Real.sqrt (a k) : ℝ) : ℂ) * scatResolvent H a E 0 k l *
        ((Real.sqrt (a l) : ℝ) : ℂ) := by
  rw [← cvp_scatMatrix_sub_one, Matrix.sub_apply]; ring

/-- The phase identity of one closure,
`1 − (1 + 2ib_0G_ii)z = −2ib_0(1 + wG_ii)/(y_0 − ib_0)` in units of `σ_i`, and the resulting form
`γ = iw/(2b_0(1 + wG_ii))` of `γ = z/(1 − bz)`. -/
private theorem cvp_gamma (s β y g : ℂ) (hy : y - β * Complex.I ≠ 0)
    (hd : 1 - (y + β * Complex.I) / (y - β * Complex.I) * (1 + 2 * Complex.I * (s * β) * g) ≠ 0) :
    1 + (s * y + s * β * Complex.I) * g ≠ 0 ∧
      4 * (s * β) * closeGamma (1 + 2 * Complex.I * (s * β) * g)
          ((y + β * Complex.I) / (y - β * Complex.I)) * (1 + (s * y + s * β * Complex.I) * g) =
        2 * Complex.I * (s * y + s * β * Complex.I) := by
  have hz : (y + β * Complex.I) / (y - β * Complex.I) * (y - β * Complex.I) =
      y + β * Complex.I := div_mul_cancel₀ _ hy
  have hkey : (1 - (y + β * Complex.I) / (y - β * Complex.I) *
      (1 + 2 * Complex.I * (s * β) * g)) * (y - β * Complex.I) =
      -2 * Complex.I * β * (1 + (s * y + s * β * Complex.I) * g) := by
    linear_combination (-(1 + 2 * Complex.I * (s * β) * g)) * hz
  have hw : 1 + (s * y + s * β * Complex.I) * g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hkey; exact mul_ne_zero hd hy hkey
  refine ⟨hw, ?_⟩
  have hd' : 1 - (1 + 2 * Complex.I * (s * β) * g) * ((y + β * Complex.I) / (y - β * Complex.I))
      ≠ 0 := by rwa [mul_comm]
  unfold closeGamma; set z := (y + β * Complex.I) / (y - β * Complex.I) with hzdef
  set D := 1 - (1 + 2 * Complex.I * (s * β) * g) * z with hDdef
  set W := 1 + (s * y + s * β * Complex.I) * g with hWdef
  have hDK : D * (y - β * Complex.I) = -2 * Complex.I * β * W := by
    rw [← hkey, hDdef]; ring
  have hγK : z / D * (-2 * Complex.I * β * W) = y + β * Complex.I := by
    rw [← hDK, ← mul_assoc, div_mul_cancel₀ _ hd', hz]
  linear_combination (2 * Complex.I * s) * hγK + (4 * s * β * (z / D) * W) * Complex.I_mul_I

/-- The closure identity at residual `τ ≥ 0`: removing strength `σ_iβ` and adding the shift
`σ_i y` is the aggregate update with `p = p_i` and `γ = z/(1 − bz)`. -/
private theorem cve_physCopyState_insert {H : Matrix (Site N) (Site N) ℝ}
    {σ : Site N → ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hncp : 0 < ncp)
    {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp} (hσi : 0 < σ i)
    (ha : (i, k₀) ∉ A) (y : Site N × Fin ncp → ℝ) (E : ℝ)
    (hinv : IsUnit (scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0).det)
    (hd : 1 - closePhase (copyBeta τ ncp) (y (i, k₀)) *
      (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i) ≠ 0) :
    IsUnit (scatArg (physHam H σ (insert (i, k₀) A) y)
        (physAbsorb σ τ (insert (i, k₀) A)) E 0).det ∧
      physCopyState H σ τ (insert (i, k₀) A) y E =
        1 + closeAggregate (physCopyState H σ τ A y E) (copyP τ A i) i
          (closeGamma (1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i)
            (closePhase (copyBeta τ ncp) (y (i, k₀)))) := by
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have ht : 0 < copyT τ A i := by
    have hn : 1 ≤ openCount A i := by have := cvp_openCount_self ha; omega
    have hn' : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left hn' hβ.le; unfold copyT; linarith
  -- the strengths before and after the closure
  have hai : 0 < physAbsorb σ τ A i := mul_pos hσi ht
  have hpa : copyP τ A i * physAbsorb σ τ A i = σ i * copyBeta τ ncp := by
    unfold copyP physAbsorb; field_simp
  have ha'i : physAbsorb σ τ (insert (i, k₀) A) i = physAbsorb σ τ A i * (1 - copyP τ A i) := by
    unfold physAbsorb copyP; rw [cvp_copyT_self ha]; field_simp
  have hsq : ∀ k, Real.sqrt (physAbsorb σ τ (insert (i, k₀) A) k) =
      (if k = i then Real.sqrt (1 - copyP τ A i) else 1) * Real.sqrt (physAbsorb σ τ A k) := by
    intro k
    by_cases hk : k = i
    · subst hk
      rw [ha'i, Real.sqrt_mul hai.le, mul_comm]; simp
    · simp only [hk, ite_false, one_mul]
      unfold physAbsorb; rw [cvp_copyT_of_ne k₀ hk]
  have hu : ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)
      = (physAbsorb σ τ A i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hai.le]
  have hpa' : (copyP τ A i : ℂ) * (physAbsorb σ τ A i : ℂ) = (σ i : ℂ) * (copyBeta τ ncp : ℂ) := by
    exact_mod_cast hpa
  -- the resolvent before the closure
  set M := scatArg (physHam H σ A y) (physAbsorb σ τ A) E 0 with hMdef; set G := M⁻¹ with hGdef
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv M hinv; set g := G i i with hgdef
  have hB : ∀ k l, (physCopyState H σ τ A y E - 1) k l = 2 * Complex.I *
      ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) * G k l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) := by
    intro k l; rw [physCopyState, cvp_scatMatrix_sub_one, scatResolvent_eq]
  have hb : 1 + (copyP τ A i : ℂ) * (physCopyState H σ τ A y E - 1) i i =
      1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g := by
    rw [hB]
    linear_combination (2 * Complex.I * g * (copyP τ A i : ℂ)) * hu + (2 * Complex.I * g) * hpa'
  have hy : ((y (i, k₀) : ℝ) : ℂ) - (copyBeta τ ncp : ℂ) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  rw [hb] at hd ⊢
  obtain ⟨hw, hγ⟩ := cvp_gamma (σ i : ℂ) (copyBeta τ ncp : ℂ) (y (i, k₀) : ℂ) g hy hd
  -- the resolvent after the closure, by the rank-one formula
  set w : ℂ := (σ i : ℂ) * (y (i, k₀) : ℂ) + (σ i : ℂ) * (copyBeta τ ncp : ℂ) * Complex.I
    with hwdef
  set c : ℂ := w / (1 + w * g) with hcdef
  set P : Matrix (Site N) (Site N) ℂ := Matrix.diagonal (fun x => if x = i then (1 : ℂ) else 0)
    with hPdef
  have hPG : ∀ X : Matrix (Site N) (Site N) ℂ, ∀ k l, (P * X) k l = if k = i then X k l else 0 := by
    intro X k l; rw [hPdef, Matrix.diagonal_mul]; split_ifs <;> simp
  have hGPG : ∀ k l, (G * (P * G)) k l = G k i * G i l := by
    intro k l; rw [Matrix.mul_apply]; simp only [hPG, mul_ite, mul_zero]; rw [Finset.sum_ite_eq']
    simp
  have hPGPG : P * (G * (P * G)) = g • (P * G) := by
    ext k l
    rw [hPG, hGPG, Matrix.smul_apply, hPG, smul_eq_mul]; split_ifs with hk
    · subst hk; rfl
    · simp
  have hc : w - c - w * c * g = 0 := by
    rw [hcdef]; field_simp; ring
  set G' := G - c • (G * (P * G)) with hG'def
  have hM'G' : scatArg (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 *
      G' = 1 := by
    rw [cvp_scatArg_insert ha y E, ← hMdef, ← hwdef, ← hPdef, hG'def]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [← Matrix.mul_assoc M G (P * G), hMG, Matrix.one_mul, hPGPG]
    calc _ = 1 + (w - c - w * c * g) • (P * G) := by module
      _ = 1 := by rw [hc, zero_smul, add_zero]
  have hres : scatResolvent (physHam H σ (insert (i, k₀) A) y) (physAbsorb σ τ (insert (i, k₀) A))
      E 0 = G' := by
    rw [scatResolvent_eq]; exact Matrix.inv_eq_right_inv hM'G'
  have hG' : ∀ k l, G' k l = G k l - c * G k i * G i l := by
    intro k l; rw [hG'def, Matrix.sub_apply, Matrix.smul_apply, hGPG, smul_eq_mul]; ring
  refine ⟨Matrix.isUnit_det_of_right_inverse hM'G', ?_⟩
  -- the entries of the state after the closure
  set γ := closeGamma (1 + 2 * Complex.I * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * g)
    (closePhase (copyBeta τ ncp) (y (i, k₀))) with hγdef
  have hcγ : 2 * Complex.I * c = 4 * (copyP τ A i : ℂ) * γ *
      (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) *
        ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ)) := by
    refine mul_right_cancel₀ hw ?_; rw [hu, hcdef, mul_div_assoc', div_mul_cancel₀ _ hw]
    have h1 : 4 * ((σ i : ℂ) * (copyBeta τ ncp : ℂ)) * γ * (1 + w * g) = 2 * Complex.I * w := hγ
    linear_combination (-1 : ℂ) * h1 + (-(4 * γ * (1 + w * g))) * hpa'
  ext k l
  rw [physCopyState, cvp_scatMatrix_apply, hres, hG', Matrix.add_apply]; simp only [closeAggregate]
  rw [hB, hB, hB, hsq k, hsq l, Complex.ofReal_mul, Complex.ofReal_mul]
  generalize ((if k = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = Ek
  generalize ((if l = i then Real.sqrt (1 - copyP τ A i) else 1 : ℝ) : ℂ) = El
  generalize ((Real.sqrt (physAbsorb σ τ A k) : ℝ) : ℂ) = uk at hcγ ⊢
  linear_combination (-(Ek * El * uk * G k i * G i l * ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ)))
      * hcγ + (-(4 * (copyP τ A i : ℂ) * γ * Ek * El * uk * G k i * G i l *
        ((Real.sqrt (physAbsorb σ τ A l) : ℝ) : ℂ) *
        (((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ) * ((Real.sqrt (physAbsorb σ τ A i) : ℝ) : ℂ))))
      * Complex.I_mul_I

omit [NeZero N] in
/-- `t_x ≥ 0`. -/
private theorem cvi_copyT_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (A : Finset (Site N × Fin ncp)) (x : Site N) : 0 ≤ copyT τ A x := by
  unfold copyT copyBeta
  have : 0 ≤ (1 - τ) / (ncp : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have := mul_nonneg this (Nat.cast_nonneg (α := ℝ) (openCount A x)); linarith

omit [NeZero N] in
/-- The Hamiltonian after closures depends on the shifts of the closed copies only. -/
private theorem cvi_physHam_congr (H : Matrix (Site N) (Site N) ℝ) (σ : Site N → ℝ)
    {A : Finset (Site N × Fin ncp)} {Y Y' : Site N × Fin ncp → ℝ} (h : ∀ c ∈ A, Y c = Y' c) :
    physHam H σ A Y = physHam H σ A Y' := by
  unfold physHam; refine congrArg (fun d => H + Matrix.diagonal d) (funext fun x => ?_)
  refine Finset.sum_congr rfl fun k _ => ?_; split_ifs with hk
  · rw [h _ hk]
  · exact Eq.refl (0 : ℝ)

private theorem cvi_scat_singular (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ)
    (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) : scatMatrix H a E 0 = 1 := by
  have hG : scatResolvent H a E 0 = 0 := by
    rw [scatResolvent_eq]; exact Matrix.nonsing_inv_apply_not_isUnit _ h
  simp [scatMatrix, hG]

omit [NeZero N] in
/-- The shift sum at `x ≠ i` is unchanged by the closure of `(i, k₀)`. -/
private theorem cvi_shift_of_ne {σ : Site N → ℝ} {A : Finset (Site N × Fin ncp)}
    {i x : Site N} (k₀ : Fin ncp) (hx : x ≠ i) (Y : Site N × Fin ncp → ℝ) :
    (∑ k, if (x, k) ∈ insert (i, k₀) A then σ x * Y (x, k) else 0) =
      ∑ k, if (x, k) ∈ A then σ x * Y (x, k) else 0 := by
  refine Finset.sum_congr rfl fun k _ => ?_; simp [Finset.mem_insert, hx]

/-- A closure at a site of strength `0` leaves the state unchanged. -/
private theorem cvi_state_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} (τ : ℝ)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσ : σ i = 0)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) Y E = physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) Y = physHam H σ A Y := by
    unfold physHam; refine congrArg (fun d => H + Matrix.diagonal d) (funext fun x => ?_)
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · exact cvi_shift_of_ne k₀ hx Y
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    unfold physAbsorb
    by_cases hx : x = i
    · subst hx; simp [hσ]
    · rw [cvp_copyT_of_ne k₀ hx]
  unfold physCopyState; rw [h1, h2]

omit [NeZero N] in
/-- The argument after a closure at `i` agrees with the one before it off the entry `(i, i)`. -/
private theorem cvi_arg_of_ne {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (Y : Site N × Fin ncp → ℝ)
    (E : ℝ) {x x' : Site N} (h : x ≠ i ∨ x' ≠ i) :
    scatArg (physHam H σ (insert (i, k₀) A) Y) (physAbsorb σ τ (insert (i, k₀) A)) E 0 x x' =
      scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0 x x' := by
  by_cases hxx : x = x'
  · subst hxx
    have hx : x ≠ i := by tauto
    simp only [scatArg, physHam, physAbsorb, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      cvi_shift_of_ne k₀ hx Y, cvp_copyT_of_ne k₀ hx]
  · simp [scatArg, physHam, hxx]

omit [NeZero N] in
/-- The argument as a real symmetric part plus an imaginary diagonal. -/
private theorem cvi_scatArg_split (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E : ℝ) :
    scatArg H a E 0 = (H - E • (1 : Matrix (Site N) (Site N) ℝ)).map (fun t : ℝ => (t : ℂ)) +
      Matrix.diagonal (fun x => -(Complex.I * (a x : ℂ))) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [scatArg]; ring
  · simp [scatArg, h]

/-- The quadratic form of a real symmetric matrix is real. -/
private theorem cvi_realForm_im {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ) (hR : Rᵀ = R)
    (v : ι → ℂ) : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im = 0 := by
  have h1 : (star v ⬝ᵥ (R.map (fun t : ℝ => (t : ℂ)) *ᵥ v)).im =
      ∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : ∀ i j, (star (v j) * v i).im = -(star (v i) * v j).im := by
    intro i j; simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h3 : ∑ i, ∑ j, R i j * (star (v i) * v j).im = -∑ i, ∑ j, R i j * (star (v i) * v j).im := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hR i) j; rw [Matrix.transpose_apply] at this; rw [h2, ← this]; ring
  rw [h1]; linarith

/-- The imaginary part of the quadratic form of a diagonal matrix. -/
private theorem cvi_diag_form_im {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (v : ι → ℂ) : (star v ⬝ᵥ (Matrix.diagonal d *ᵥ v)).im = ∑ x, (d x).im * ‖v x‖ ^ 2 := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show star (v x) * (d x * v x) = d x * (star (v x) * v x) by ring, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, zero_add]

/-- A kernel vector of a singular argument vanishes where the strength is positive. -/
private theorem cvi_kernel {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (h : ¬ IsUnit (scatArg H a E 0).det) :
    ∃ v : Site N → ℂ, v ≠ 0 ∧ scatArg H a E 0 *ᵥ v = 0 ∧ ∀ x, 0 < a x → v x = 0 := by
  rw [isUnit_iff_ne_zero, not_not] at h; obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, hMv, fun x hx => ?_⟩
  have hR : (H - E • (1 : Matrix (Site N) (Site N) ℝ))ᵀ = H - E • 1 := by
    rw [Matrix.transpose_sub, hH, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (star v ⬝ᵥ (scatArg H a E 0 *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [cvi_scatArg_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im,
    cvi_realForm_im _ hR, cvi_diag_form_im, zero_add] at h1
  have him : ∀ x, (-(Complex.I * (a x : ℂ))).im = -a x := fun x => by simp
  simp only [him] at h1
  have hle : ∀ x ∈ (Finset.univ : Finset (Site N)), -a x * ‖v x‖ ^ 2 ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ha x)) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 h1 x (Finset.mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · simpa using h

/-- A singular argument stays singular after a closure at a site of positive strength. -/
private theorem cvi_singular_insert {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {σ : Site N → ℝ} (hσ : ∀ x, 0 ≤ σ x) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {A : Finset (Site N × Fin ncp)} {i : Site N} (k₀ : Fin ncp) (hσi : 0 < σ i)
    (hti : 0 < copyT τ A i)
    (Y : Site N × Fin ncp → ℝ) (E : ℝ)
    (h : ¬ IsUnit (scatArg (physHam H σ A Y) (physAbsorb σ τ A) E 0).det) :
    ¬ IsUnit (scatArg (physHam H σ (insert (i, k₀) A) Y)
      (physAbsorb σ τ (insert (i, k₀) A)) E 0).det := by
  have hpt : (physHam H σ A Y)ᵀ = physHam H σ A Y := by
    simp only [physHam, Matrix.transpose_add, hH, Matrix.diagonal_transpose]
  have ha : ∀ x, 0 ≤ physAbsorb σ τ A x := fun x =>
    mul_nonneg (hσ x) (cvi_copyT_nonneg hτ0 hτ1 A x)
  obtain ⟨v, hv, hMv, hva⟩ := cvi_kernel hpt ha E h; have hvi : v i = 0 := hva i (mul_pos hσi hti)
  rw [isUnit_iff_ne_zero, not_not]; refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  funext x
  have := congrFun hMv x; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
  rw [← this]; refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hx' : x' = i
  · subst hx'; rw [hvi, mul_zero, mul_zero]
  · rw [cvi_arg_of_ne k₀ Y E (Or.inr hx')]

/-- At scale `β = 0`, closing an open copy with shift `0` leaves the state unchanged. -/
private theorem cve_state_beta_zero {H : Matrix (Site N) (Site N) ℝ} {σ : Site N → ℝ} {τ : ℝ}
    (hβ : copyBeta τ ncp = 0) {A : Finset (Site N × Fin ncp)} {i : Site N} {k₀ : Fin ncp}
    (ha : (i, k₀) ∉ A) (Y : Site N × Fin ncp → ℝ) (E : ℝ) :
    physCopyState H σ τ (insert (i, k₀) A) (Function.update Y (i, k₀) 0) E =
      physCopyState H σ τ A Y E := by
  have h1 : physHam H σ (insert (i, k₀) A) (Function.update Y (i, k₀) 0) = physHam H σ A Y := by
    unfold physHam; refine congrArg (fun d => H + Matrix.diagonal d) (funext fun x => ?_)
    rw [cvp_shift_insert ha]; simp only [Function.update_self, mul_zero, ite_self, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_; split_ifs with hk
    · rw [Function.update_of_ne (fun h : (x, k) = (i, k₀) => ha (h ▸ hk))]
    · exact Eq.refl (0 : ℝ)
  have h2 : physAbsorb σ τ (insert (i, k₀) A) = physAbsorb σ τ A := by
    funext x
    simp only [physAbsorb, copyT, hβ, zero_mul]
  unfold physCopyState; rw [h1, h2]

end Physical

/-! ### A closure on a zero row -/

section Degenerate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A zero row: if `σ_row = 0` (with `p < 1`) the aggregate update is `B` itself. -/
private theorem cve_aggregate_zero_row {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) {j : ι} (hσ : closeRowSigma S p j = 0) (γ : ℂ) :
    closeAggregate S p j γ = S - 1 := by
  have h1 := cve_W_le_alpha S j j; have h0 := cve_W_nonneg S j j
  have hα : scatAlpha S j = 0 := by
    unfold closeRowSigma at hσ; nlinarith [mul_nonneg hp0 h0, mul_nonneg (sub_nonneg.2 hp1.le) h0]
  have hrow : ∀ k, (S - 1) j k = 0 := fun k => by
    have h1 := cve_W_le_alpha S j k; have h0 := cve_W_nonneg S j k
    have h2 : scatW S j k = 0 := by linarith
    unfold scatW at h2; exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have hcol : ∀ k, (S - 1) k j = 0 := fun k => by rw [cve_B_symm hsym j k]; exact hrow k
  ext k l
  unfold closeAggregate
  by_cases hk : k = j
  · subst hk; simp [hrow]
  · by_cases hl : l = j
    · subst hl; simp [hcol]
    · simp [hk, hl, hcol]

end Degenerate

/-! ### The squared rate on a removal experiment

The squared-jump rate of `ℋ(v)` at a state is a sum over the closing sites `j`, weighted by the
number `n_j` of open pieces at `j`, of the mean squared jump of one closure at `j`. -/

section Jumps

/-- The shift law at scale `0` is the point mass at `0`. -/
private theorem cve_shiftLaw_zero {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (Λ : ℝ) :
    shiftLaw χ Λ 0 = Measure.dirac 0 := by
  unfold shiftLaw; rw [cauchyMeasure_zero_scale, dirac_withDensity]
  simp [hχ.2.2.2.1 0 (by norm_num)]

/-- `2p(1 − p)(1 − Re s) ≤ 1 − |1 + p(s − 1)|²` for `|s| ≤ 1`. -/
private theorem cvi_b_sq {s : ℂ} (hs : ‖s‖ ≤ 1) (p : ℝ) :
    2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖1 + (p : ℂ) * (s - 1)‖ ^ 2 := by
  have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
    have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.sub_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, zero_mul, sub_zero,
    Complex.add_im, Complex.mul_im, add_zero, zero_add]
  nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hsn)]

/-- The closure denominator `1 − z b` does not vanish at a unit phase `z = (y + iβ)/(y − iβ)`,
`β > 0`, for `b = 1 + p(s − 1)`, `|s| ≤ 1`, `0 < p < 1`. -/
private theorem cvi_hd {s : ℂ} (hs : ‖s‖ ≤ 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    1 - closePhase β y * (1 + (p : ℂ) * (s - 1)) ≠ 0 := by
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs; rcases eq_or_lt_of_le hre with heq | hlt
  · have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    have him : s.im = 0 := by nlinarith
    have hs1 : s = 1 := Complex.ext (by simp [heq]) (by simp [him])
    rw [hs1, sub_self, mul_zero, add_zero, mul_one]; intro h
    have hden : (y : ℂ) - β * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have h1 : closePhase β y = 1 := by linear_combination -h
    unfold closePhase at h1; rw [div_eq_one_iff_eq hden] at h1; have := congrArg Complex.im h1
    simp at this; linarith
  · have hb := cvi_b_sq hs p
    have hpos : 0 < 2 * p * (1 - p) * (1 - s.re) := by
      have : 0 < 1 - p := by linarith
      have : 0 < 1 - s.re := by linarith
      positivity
    have hb1 : ‖1 + (p : ℂ) * (s - 1)‖ < 1 := by
      have := norm_nonneg (1 + (p : ℂ) * (s - 1)); nlinarith
    intro h; have h1 : closePhase β y * (1 + (p : ℂ) * (s - 1)) = 1 := by linear_combination -h
    have h2 := congrArg norm h1; rw [norm_mul, norm_closePhase hβ, one_mul, norm_one] at h2
    linarith

variable (e : Removal)

/-- The open piece labels counted by site: `Σ_{a ∉ A} f(i(a)) = Σ_i n_i f(i)`. -/
private theorem cve_fiber_sum (A : Finset (Fin e.m)) (f : Site e.N → ℝ) :
    ∑ a ∈ Aᶜ, f (e.lab.symm a).1 = ∑ i, (openCount (e.closed A) i : ℝ) * f i := by
  have hmem : ∀ c : e.Lab, c ∈ e.closed A ↔ e.lab c ∈ A := fun c => by
    simp [Removal.closed, Finset.mem_map_equiv]
  have hc : Aᶜ = Finset.univ.filter fun a => a ∉ A := by ext; simp
  rw [hc, Finset.sum_filter, ← e.lab.sum_comp]; simp only [Equiv.symm_apply_apply, ← hmem]
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun a _ => show f (i, a).1 = f i from rfl),
    Finset.sum_const, nsmul_eq_mul]
  unfold openCount
  rfl

/-- The state before a closure does not depend on the shift of the closing piece. -/
private theorem cve_state_update {w : e.Ω} {A : Finset (Fin e.m)} {c : e.Lab}
    (hc : c ∉ e.closed A) (y : Fin e.m → ℝ) (z : ℝ) :
    physCopyState (e.ham w) (e.str w) e.τ (e.closed A) (Function.update (y ∘ e.lab) c z) e.E =
      e.state w A y := by
  have h : physHam (e.ham w) (e.str w) (e.closed A) (Function.update (y ∘ e.lab) c z) =
      physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab) :=
    cvi_physHam_congr _ _ fun c' hc' => by
      rw [Function.update_of_ne (fun h : c' = c => hc (h ▸ hc'))]
  unfold Removal.state physCopyState; rw [h]

/-- The state after the closure of the open piece `(i, k₀)` with shift `z`, for an invertible
argument and `σ_i > 0`: `S' = 1 + B'` with `B'` the one-closure update at `p = p_i`, and `S'` is
unitary. -/
private theorem cve_after [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hinv : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det)
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) {i : Site e.N} {k₀ : Fin e.ncp}
    (hσi : 0 < e.str w i) (hca : (i, k₀) ∉ e.closed A) (z : ℝ) :
    1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ ∧
    physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.E =
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) := by
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hS := (e.state_unitary hτ0 hτ1.le hw A y).1
  have hn : (1 : ℝ) ≤ openCount (e.closed A) i := by
    have := cvp_openCount_self hca
    exact_mod_cast (show 1 ≤ openCount (e.closed A) i by omega)
  have ht : 0 < copyT e.τ (e.closed A) i := by
    unfold copyT; nlinarith
  have hp0 : 0 < copyP e.τ (e.closed A) i := div_pos hβ ht
  have hYz := cve_state_update e (w := w) hca y z
  have hinv' : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A)
      (Function.update (y ∘ e.lab) (i, k₀) z))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det := by
    have h : physHam (e.ham w) (e.str w) (e.closed A) (Function.update (y ∘ e.lab) (i, k₀) z) =
        physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab) :=
      cvi_physHam_congr _ _ fun c' hc' => by
        rw [Function.update_of_ne (fun h : c' = (i, k₀) => hca (h ▸ hc'))]
    rw [h]; exact hinv
  have hdiag : ‖e.state w A y i i‖ ≤ 1 := by
    have h1 : ‖e.state w A y i i‖ ^ 2 ≤ 1 := by
      rw [← cve_row_norm hS i]
      exact Finset.single_le_sum (f := fun k => ‖e.state w A y i k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (e.state w A y i i)]
  have hd : 1 - closePhase (copyBeta e.τ e.ncp) (Function.update (y ∘ e.lab) (i, k₀) z (i, k₀)) *
      (1 + (copyP e.τ (e.closed A) i : ℂ) * (physCopyState (e.ham w) (e.str w) e.τ
        (e.closed A) (Function.update (y ∘ e.lab) (i, k₀) z) e.E - 1) i i) ≠ 0 := by
    rw [Function.update_self, hYz]
    have : (e.state w A y - 1) i i = e.state w A y i i - 1 := by simp [Matrix.sub_apply]
    rw [this]; exact cvi_hd hdiag hp0 (by linarith [hp i]) hβ z
  obtain ⟨hU', hst⟩ := cve_physCopyState_insert hτ0 hτ1 hncp hσi hca _ e.E hinv' hd
  have heq : physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
      (Function.update (y ∘ e.lab) (i, k₀) z) e.E =
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) := by
    rw [hst, hYz, Function.update_self]; unfold closeNew closeB0; exact Eq.refl _
  refine ⟨?_, heq⟩; rw [← heq]
  exact scatMatrix_mem_unitaryGroup (e.physHam_symm w (e.str w) _ _)
    (fun x => mul_nonneg (hw x) (cvi_copyT_nonneg hτ0 hτ1.le _ x)) _ hU'

/-- The mean squared jump of `ℋ(v)` at the closure of an open piece at `i` is at most the mean
squared jump of the one-closure update at `i`, taken as `0` at a site of strength `0` or with
`σ_row = 0`. -/
private theorem cve_close_sq [h : e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) (v : Site e.N → Site e.N → ℝ)
    (Lf : Site e.N → Site e.N → ℝ → ℝ) {a : Fin e.m} (ha : a ∉ A) {i : Site e.N} {k₀ : Fin e.ncp}
    (hc : e.lab.symm a = (i, k₀)) :
    ∫ z, (entropyHL (e.state w (insert a A) (Function.update y a z)) v Lf -
        entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift ≤
      if 0 < e.str w i ∧ closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) i) i ≠ 0 then
        ∫ z, (entropyHL (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
          (closePhase (copyBeta e.τ e.ncp) z)) v Lf - entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift
      else 0 := by
  have hca : (i, k₀) ∉ e.closed A := by
    simp only [Removal.closed, Finset.mem_map_equiv, Equiv.symm_symm]
    rw [← hc, Equiv.apply_symm_apply]; exact ha
  have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
    simp only [Removal.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
  have hupd : ∀ z, (Function.update y a z) ∘ e.lab =
      Function.update (y ∘ e.lab) (i, k₀) z := fun z => by
    rw [Function.update_comp_equiv, hc]
  have hst : ∀ z, e.state w (insert a A) (Function.update y a z) =
      physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.E := fun z => by
    unfold Removal.state; rw [hins, hupd]
  have hD : (0 : ℝ) ≤
      if 0 < e.str w i ∧ closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) i) i ≠ 0 then
        ∫ z, (entropyHL (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
          (closePhase (copyBeta e.τ e.ncp) z)) v Lf - entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift
      else 0 := by
    split_ifs
    · exact integral_nonneg fun z => sq_nonneg _
    · exact le_rfl
  simp only [hst]
  -- a closure that leaves the state unchanged
  have hzero : (∀ z, physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
      (Function.update (y ∘ e.lab) (i, k₀) z) e.E = e.state w A y) →
      ∫ z, (entropyHL (physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.E) v Lf -
          entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift ≤
      if 0 < e.str w i ∧ closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) i) i ≠ 0 then
        ∫ z, (entropyHL (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
          (closePhase (copyBeta e.τ e.ncp) z)) v Lf - entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift
      else 0 := by
    intro heq
    simp only [heq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact hD
  rcases (hw i).eq_or_lt with hσ0 | hσi
  · refine hzero fun z => ?_
    rw [cvi_state_zero e.τ k₀ hσ0.symm, cve_state_update e (w := w) hca y z]
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hn : (1 : ℝ) ≤ openCount (e.closed A) i := by
    have := cvp_openCount_self hca
    exact_mod_cast (show 1 ≤ openCount (e.closed A) i by omega)
  have ht : 0 < copyT e.τ (e.closed A) i := by
    unfold copyT; nlinarith
  by_cases hinv : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det
  · have hS := e.state_unitary hτ0 hτ1.le hw A y
    have haf := cve_after e hτ0 hτ1 hncp hw hinv hp hσi hca
    by_cases hσ : closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) i) i = 0
    · refine hzero fun z => ?_
      rw [(haf z).2, closeNew, cve_aggregate_zero_row (p := copyP e.τ (e.closed A) i) hS.2
        (div_pos hβ ht).le (by linarith [hp i]) hσ]
      abel
    · simp only [fun z => (haf z).2]
      split_ifs with hcond
      · exact le_rfl
      · exact absurd ⟨hσi, hσ⟩ hcond
  · refine hzero fun z => ?_
    have hH : (e.ham w)ᵀ = e.ham w := h.symm w
    have hinv' : ¬ IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A)
        (Function.update (y ∘ e.lab) (i, k₀) z))
        (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det := by
      have h : physHam (e.ham w) (e.str w) (e.closed A) (Function.update (y ∘ e.lab) (i, k₀) z) =
          physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab) :=
        cvi_physHam_congr _ _ fun c' hc' => by
          rw [Function.update_of_ne (fun h : c' = (i, k₀) => hca (h ▸ hc'))]
      rw [h]; exact hinv
    have h1 := cvi_singular_insert hH hw hτ0 hτ1.le k₀ hσi ht _ e.E hinv'
    have hS1 : e.state w A y = 1 := by
      unfold Removal.state physCopyState; exact cvi_scat_singular _ _ _ hinv
    rw [hS1]; exact cvi_scat_singular _ _ _ h1

/-- The squared rate at a state is at most `Σ_j n_j D_j`, where `D_j` is the mean squared jump of
the one-closure update at `j`, taken as `0` at a site of strength `0` or with `σ_row = 0`. -/
private theorem cve_gamma_le [e.IsRegular] (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp)
    {w : e.Ω} (hw : ∀ x, 0 ≤ e.str w x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) (v : Site e.N → Site e.N → ℝ)
    (Lf : Site e.N → Site e.N → ℝ → ℝ) :
    clockSqRate (fun _ => e.shift) (fun A' y' _ => entropyHL (e.state w A' y') v Lf) A y 0 ≤
      ∑ j, (openCount (e.closed A) j : ℝ) *
        if 0 < e.str w j ∧ closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) j) j ≠ 0 then
          ∫ z, (entropyHL (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) j) j
            (closePhase (copyBeta e.τ e.ncp) z)) v Lf - entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift
        else 0 := by
  unfold clockSqRate; rw [← cve_fiber_sum e A]; refine Finset.sum_le_sum fun a ha => ?_
  exact cve_close_sq e hτ0 hτ1 hncp hw hp v Lf (Finset.mem_compl.1 ha) (Prod.mk.eta).symm

/-- At scale `β = 0` the squared rate of any function of the state vanishes. -/
private theorem cv_gamma_zero (hχ : IsShiftCutoff e.χ) (hβ : copyBeta e.τ e.ncp = 0)
    (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (F : Matrix (Site e.N) (Site e.N) ℂ → ℝ) :
    clockSqRate (fun _ => e.shift) (fun A' y' _ => F (e.state w A' y')) A y 0 = 0 := by
  have hsh : e.shift = Measure.dirac 0 := by
    unfold Removal.shift; rw [hβ, Real.toNNReal_zero]; exact cve_shiftLaw_zero hχ _
  unfold clockSqRate; refine Finset.sum_eq_zero fun a ha => ?_; rw [hsh, integral_dirac]
  rcases hc : e.lab.symm a with ⟨i, k₀⟩
  have hca : (i, k₀) ∉ e.closed A := by
    simp only [Removal.closed, Finset.mem_map_equiv, Equiv.symm_symm]
    rw [← hc, Equiv.apply_symm_apply]; exact Finset.mem_compl.1 ha
  have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
    simp only [Removal.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
  have hupd : (Function.update y a 0) ∘ e.lab = Function.update (y ∘ e.lab) (i, k₀) 0 := by
    rw [Function.update_comp_equiv, hc]
  have hst : e.state w (insert a A) (Function.update y a 0) = e.state w A y := by
    unfold Removal.state; rw [hins, hupd, cve_state_beta_zero hβ hca]
  beta_reduce
  rw [hst, sub_self]; norm_num

end Jumps

/-! ### Summation over the closing sites -/

section Total

variable (e : Removal)

/-- The squared rate at one closing site `j`, with the closure parameter `q` equal to `p_j` when a
piece is open at `j`. -/
private theorem cve_rate_site [e.IsRegular] {χ : ℝ → ℝ} {c₀ : ℝ}
    (hU : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, closeU b (closePhase β y) ∂shiftLaw χ Λ β.toNNReal =
        (closeAperture b : ℂ) * closeMean (shiftLaw χ Λ β.toNNReal) β b ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal =
        closeAperture b * (1 + 2 * (b * closeMean (shiftLaw χ Λ β.toNNReal) β b).re) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw χ Λ β.toNNReal ≤ 2 * closeAperture b)
    (hχe : e.χ = χ) (hΛ : 0 < e.Astar / e.sig) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1)
    (hncp : 0 < e.ncp) (hrat : copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hinv : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det)
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) {ℓ vs : ℝ} (hℓ : 0 ≤ ℓ)
    {v : Site e.N → Site e.N → ℝ} {Lf : Site e.N → Site e.N → ℝ → ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (hL : ∀ i k, IsLogSmooth ℓ (Lf i k))
    (j : Site e.N) {q : ℝ} (hq : 0 < openCount (e.closed A) j → q = copyP e.τ (e.closed A) j) :
    ((openCount (e.closed A) j : ℝ) *
        if 0 < e.str w j ∧ closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) j) j ≠ 0 then
          ∫ z, (entropyHL (1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) j) j
            (closePhase (copyBeta e.τ e.ncp) z)) v Lf - entropyHL (e.state w A y) v Lf) ^ 2 ∂e.shift
        else 0) ≤
      2 * ((openCount (e.closed A) j : ℝ) * ∫ z, (2 * (∑ i, ∑ k,
        starRingEnd ℂ (entropyVar_Lm (e.state w A y) v Lf i k) *
          closeU (closeB0 (e.state w A y) q j) (closePhase (copyBeta e.τ e.ncp) z) *
          closeC (e.state w A y) q j i k).re) ^ 2
          ∂shiftLaw χ (e.Astar / e.sig) (copyBeta e.τ e.ncp).toNNReal) +
        2200000 * ℓ ^ 2 * vs * (scatAlpha (e.state w A y) j * entropyVar_T (e.state w A y) v j +
          scatAlpha (e.state w A y) j * entropyVar_Hs (e.state w A y) v j +
          entropyVar_I (e.state w A y) v j) := by
  have hS := e.state_unitary hτ0 hτ1.le hw A y
  have haf : ∀ (i : Site e.N) (k₀ : Fin e.ncp), 0 < e.str w i → (i, k₀) ∉ e.closed A → ∀ z,
      1 + closeNew (e.state w A y) (copyP e.τ (e.closed A) i) i
        (closePhase (copyBeta e.τ e.ncp) z) ∈ unitaryGroup (Site e.N) ℂ :=
    fun i k₀ hσi hca z => (cve_after e hτ0 hτ1 hncp hw hinv hp hσi hca z).1
  have hsh : e.shift = shiftLaw χ (e.Astar / e.sig) (copyBeta e.τ e.ncp).toNNReal := by
    unfold Removal.shift; rw [hχe]
  rw [hsh]; generalize e.state w A y = S at hS haf ⊢; set n := openCount (e.closed A) j with hndef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hRHS : 0 ≤ 2 * ((n : ℝ) * ∫ z, (2 * (∑ i, ∑ k, starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
          closeU (closeB0 S q j) (closePhase (copyBeta e.τ e.ncp) z) *
          closeC S q j i k).re) ^ 2
          ∂shiftLaw χ (e.Astar / e.sig) (copyBeta e.τ e.ncp).toNNReal) +
        2200000 * ℓ ^ 2 * vs * (scatAlpha S j * entropyVar_T S v j +
          scatAlpha S j * entropyVar_Hs S v j + entropyVar_I S v j) := by
    have hv0 : ∀ i k, 0 ≤ v i k := fun i k => (hv i k).1
    have h1 : 0 ≤ entropyVar_T S v j := by
      unfold entropyVar_T scatP
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (div_nonneg (cve_W_nonneg S j i) (cve_alpha_nonneg S j))
          (div_nonneg (cve_W_nonneg S j k) (cve_alpha_nonneg S j))) (hv0 i k)
    have h2 : 0 ≤ entropyVar_Hs S v j := by
      unfold entropyVar_Hs; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
      have q1 : 0 ≤ wQ (scatW S) i j := by
        unfold wQ wAlpha
        exact div_nonneg (cve_W_nonneg S i j)
          (mul_nonneg (cve_alpha_nonneg S i) (cve_alpha_nonneg S j))
      have q2 : 0 ≤ wQ (scatW S) k j := by
        unfold wQ wAlpha
        exact div_nonneg (cve_W_nonneg S k j)
          (mul_nonneg (cve_alpha_nonneg S k) (cve_alpha_nonneg S j))
      exact mul_nonneg (mul_nonneg (hv0 i k) (cve_W_nonneg S i k)) (add_nonneg q1 q2)
    have h3 : 0 ≤ entropyVar_I S v j := by
      unfold entropyVar_I
      exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (cve_W_nonneg S j k) (hv0 j k))
        (Finset.sum_nonneg fun i _ => mul_nonneg (cve_W_nonneg S i j) (hv0 i j))
    have h4 := integral_nonneg (μ := shiftLaw χ (e.Astar / e.sig)
      (copyBeta e.τ e.ncp).toNNReal) fun z => sq_nonneg (2 * (∑ i, ∑ k,
        starRingEnd ℂ (entropyVar_Lm S v Lf i k) *
          closeU (closeB0 S q j) (closePhase (copyBeta e.τ e.ncp) z) *
          closeC S q j i k).re)
    have := cve_alpha_nonneg S j; positivity
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Nat.cast_zero, zero_mul]
    rwa [hn, Nat.cast_zero] at hRHS
  split_ifs with hc
  swap
  · rw [mul_zero]; exact hRHS
  obtain ⟨hσi, hσ⟩ := hc; rw [hq hn]
  -- a free label at `j`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin e.ncp, (j, k₀) ∉ e.closed A := by
    have := Finset.card_pos.1 hn; obtain ⟨k₀, hk⟩ := this; exact ⟨k₀, (Finset.mem_filter.1 hk).2⟩
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < copyT e.τ (e.closed A) j := by
    unfold copyT; rw [← hndef]; nlinarith
  have hp0 : 0 < copyP e.τ (e.closed A) j := div_pos hβ ht
  have hnp : (n : ℝ) * copyP e.τ (e.closed A) j ≤ 1 := by
    unfold copyP; rw [mul_div_assoc', div_le_one ht]; unfold copyT; rw [← hndef]; nlinarith
  exact cve_jump_rate hU hβ hΛ hrat hS.1 hS.2 hp0 (hp j) hσ (haf j k₀ hσi hk₀) hnp hℓ hv hvs hL

/-- `Σ_{ik} |𝖫_{ik}|² ≤ 4ℓ² v_* d(v)`. -/
private theorem cve_Lm_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) {ℓ vs : ℝ}
    {v : ι → ι → ℝ} {Lf : ι → ι → ℝ → ℝ} (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs)
    (hL : ∀ i k, IsLogSmooth ℓ (Lf i k)) :
    ∑ i, ∑ k, ‖entropyVar_Lm S v Lf i k‖ ^ 2 ≤ 4 * ℓ ^ 2 * vs * wEnergy S v := by
  unfold wEnergy; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hD := cve_D_le (hL i k) (scatAlpha S i * scatAlpha S k) (scatW S i k)
  have hℓ := cve_ls_nonneg (hL i k)
  have hD2 : entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) ^ 2 ≤
      4 * ℓ ^ 2 := by
    have := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2; nlinarith
  have hv2 : v i k ^ 2 ≤ vs * v i k := by nlinarith [(hv i k).1, (hv i k).2]
  have e1 : ‖entropyVar_Lm S v Lf i k‖ ^ 2 = v i k ^ 2 *
      entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) ^ 2 * scatW S i k := by
    unfold entropyVar_Lm scatW; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [e1]; have hW := cve_W_nonneg S i k; have hvs' : 0 ≤ vs := (hv i k).1.trans (hv i k).2
  calc v i k ^ 2 * entropyVar_D (Lf i k) (scatAlpha S i * scatAlpha S k) (scatW S i k) ^ 2 *
      scatW S i k
      ≤ (vs * v i k) * (4 * ℓ ^ 2) * scatW S i k :=
        mul_le_mul_of_nonneg_right (mul_le_mul hv2 hD2 (sq_nonneg _)
          (mul_nonneg hvs' (hv i k).1)) hW
    _ = 4 * ℓ ^ 2 * vs * (scatW S i k * v i k) := by ring

end Total

/-! ### The square rate of the entropy at one state -/

/-- The square rate of the entropy at one state: `Γ(ℋ(v)) ≤ Cℓ² v_* (d(v) + T_v)` for
`0 ≤ v ≤ v_*`, entry functions bounded by `ℓ` in `log q` and `max p_j ≤ 1/32`. -/
private theorem cve_entropy_var {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Removal), e.IsRegular → e.χ = χ → 0 ≤ e.τ →
      e.τ ≤ 1 → copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀ →
    ∀ (w : e.Ω), (∀ x, 0 ≤ e.str w x) → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      (∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) →
    ∀ (ℓ vs : ℝ) (v : Site e.N → Site e.N → ℝ) (Lf : Site e.N → Site e.N → ℝ → ℝ),
      (∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) → (∀ i k, IsLogSmooth ℓ (Lf i k)) →
      clockSqRate (fun _ => e.shift) (fun A' y' _ => entropyHL (e.state w A' y') v Lf) A y 0 ≤
        C * ℓ ^ 2 * vs * (wEnergy (e.state w A y) v + twoDraw (e.state w A y) v) := by
  obtain ⟨c₁, hc₁, hU⟩ := close_U_moments hχ; obtain ⟨c₂, C₂, hc₂, hC₂, hlin⟩ := clock_linear hχ
  refine ⟨min c₁ c₂, 8 * C₂ + 8800000, lt_min hc₁ hc₂, by positivity, ?_⟩
  intro e he hχe hτ0 hτ1 hrat w hw A y hp ℓ vs v Lf hv hL
  have hℓ0 : 0 ≤ ℓ := cve_ls_nonneg (hL 0 0); have hvs : 0 ≤ vs := ((hv 0 0).1).trans (hv 0 0).2
  have hS := e.state_unitary hτ0 hτ1 hw A y
  have hd0 : 0 ≤ wEnergy (e.state w A y) v := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (cve_W_nonneg _ i k) (hv i k).1
  have hT0 : 0 ≤ twoDraw (e.state w A y) v := by
    unfold twoDraw; refine Finset.sum_nonneg fun j _ => mul_nonneg (cve_alpha_nonneg _ j) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (cve_W_nonneg _ j i) (cve_alpha_nonneg _ j))
        (div_nonneg (cve_W_nonneg _ j k) (cve_alpha_nonneg _ j))) (hv i k).1
  have hRHS : 0 ≤ (8 * C₂ + 8800000) * ℓ ^ 2 * vs *
      (wEnergy (e.state w A y) v + twoDraw (e.state w A y) v) := by positivity
  -- the degenerate scale `β = 0`
  by_cases hβ0 : copyBeta e.τ e.ncp = 0
  · exact (cv_gamma_zero e (hχe ▸ hχ) hβ0 w A y fun S' => entropyHL S' v Lf).trans_le hRHS
  have hβ : 0 < copyBeta e.τ e.ncp := by
    have : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    exact lt_of_le_of_ne this (Ne.symm hβ0)
  have hncp : 0 < e.ncp := by
    rcases Nat.eq_zero_or_pos e.ncp with h | h
    · exfalso; apply hβ0; unfold copyBeta; rw [h]; simp
    · exact h
  have hτ1' : e.τ < 1 := by
    by_contra h
    apply hβ0; unfold copyBeta; rw [show e.τ = 1 by linarith]; simp
  have hΓ := cve_gamma_le e hτ0 hτ1' hncp hw (y := y) hp v Lf
  -- a singular argument: the rate vanishes
  by_cases hinv : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det
  swap
  · have hS1 : e.state w A y = 1 := by
      unfold Removal.state physCopyState; exact cvi_scat_singular _ _ _ hinv
    have hσ0 : ∀ j, closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) j) j = 0 := by
      intro j; rw [hS1]; simp [closeRowSigma, scatAlpha, scatW]
    refine hΓ.trans ?_; refine (Finset.sum_eq_zero fun j _ => ?_).le.trans hRHS; split_ifs with hc
    · exact absurd (hσ0 j) hc.2
    · rw [mul_zero]
  have hc₀1 : copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₁ := hrat.trans (min_le_left _ _)
  have hc₀2 : copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₂ := hrat.trans (min_le_right _ _)
  have hΛ : 0 < e.Astar / e.sig := div_pos he.astar_pos he.sig_pos
  -- the closure parameter fed to the linear bound: `p_j` where a piece is open, else `1/32`
  have hopen : ∀ j, 0 < openCount (e.closed A) j → 0 < copyT e.τ (e.closed A) j := by
    intro j hn; have hn1 : (1 : ℝ) ≤ openCount (e.closed A) j := by exact_mod_cast hn
    unfold copyT; nlinarith
  obtain ⟨q, hqo, hpp, hnp⟩ : ∃ q : Site e.N → ℝ,
      (∀ j, 0 < openCount (e.closed A) j → q j = copyP e.τ (e.closed A) j) ∧
      (∀ j, 0 < q j ∧ q j ≤ 1 / 32) ∧
      (∀ j, (openCount (e.closed A) j : ℝ) * q j ≤ 1) := by
    refine ⟨fun j => if 0 < openCount (e.closed A) j then copyP e.τ (e.closed A) j else 1 / 32,
      fun j hn => by simp only [hn, ite_true], fun j => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs with hn
      · exact ⟨div_pos hβ (hopen j hn), hp j⟩
      · norm_num
    · dsimp only
      split_ifs with hn
      · have ht := hopen j hn
        unfold copyP; rw [mul_div_assoc', div_le_one ht]; unfold copyT; nlinarith
      · rw [Nat.eq_zero_of_not_pos hn]; norm_num
  have hsite := fun j => cve_rate_site e hU hχe hΛ hτ0 hτ1' hncp hc₀1 hw hinv hp hℓ0 hv hvs hL j
    (hqo j)
  replace hΓ := hΓ.trans (Finset.sum_le_sum fun j _ => hsite j)
  generalize e.state w A y = S at hS hd0 hT0 hΓ ⊢
  have hL2 := hlin (copyBeta e.τ e.ncp) (e.Astar / e.sig) hβ hΛ hc₀2 S hS.1 hS.2
    (fun j => openCount (e.closed A) j) q hpp hnp (entropyVar_Lm S v Lf)
  have hLm := cve_Lm_sum S hv hL; have hHs := cve_Hs_sum S (fun i k => (hv i k).1) (v := v)
  have hIs := cve_I_sum S v
  have hsum : ∑ j, (scatAlpha S j * entropyVar_T S v j + scatAlpha S j * entropyVar_Hs S v j +
      entropyVar_I S v j) ≤
      twoDraw S v + 2 * wEnergy S v + 2 * wEnergy S v := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hIs]
    have : ∑ j, scatAlpha S j * entropyVar_T S v j = twoDraw S v := by unfold twoDraw entropyVar_T
                                                                       exact Eq.refl _
    linarith
  refine hΓ.trans ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc _ ≤ 2 * (C₂ * (4 * ℓ ^ 2 * vs * wEnergy S v)) +
          2200000 * ℓ ^ 2 * vs * (twoDraw S v + 2 * wEnergy S v + 2 * wEnergy S v) := by
        have hK : 0 ≤ 2200000 * ℓ ^ 2 * vs := by positivity
        gcongr
        exact hL2.trans (mul_le_mul_of_nonneg_left hLm hC₂.le)
    _ ≤ (8 * C₂ + 8800000) * ℓ ^ 2 * vs * (wEnergy S v + twoDraw S v) := by
        have h1 : 0 ≤ ℓ ^ 2 * vs * wEnergy S v := by positivity
        have h2 : 0 ≤ ℓ ^ 2 * vs * twoDraw S v := by positivity
        nlinarith

section Closure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One entry of a closure: for `W' = ν_iν_k Ŵ`, `α'_i = ν_i α_i H_i`,
`α'_k = ν_k α_k H_k` and `W' ≤ α'_i, α'_k`, the change of `h = q/(1 + q)` satisfies
`W' min(1, |h' − h|) ≤ |Ŵ − H_i H_k W|`. -/
private theorem cv_entry {W Wh W' αi αk αi' αk' νi νk Hi Hk : ℝ} (hW : 0 ≤ W) (hWh : 0 ≤ Wh)
    (hαi : 0 ≤ αi) (hαk : 0 ≤ αk) (hνi : 0 ≤ νi) (hνk : 0 ≤ νk) (hνi1 : νi ≤ 1) (hνk1 : νk ≤ 1)
    (hHi : 0 ≤ Hi) (hHk : 0 ≤ Hk) (hW' : W' = νi * νk * Wh)
    (hαi' : αi' = νi * αi * Hi) (hαk' : αk' = νk * αk * Hk) (hWi : W' ≤ αi') (hWk : W' ≤ αk') :
    W' * min 1 |W' / (αi' * αk') / (1 + W' / (αi' * αk')) -
        W / (αi * αk) / (1 + W / (αi * αk))| ≤ |Wh - Hi * Hk * W| := by
  have hν0 : 0 ≤ νi * νk := mul_nonneg hνi hνk; have hν1 : νi * νk ≤ 1 := by nlinarith
  have hW'0 : 0 ≤ W' := by rw [hW']; positivity
  rcases hW'0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact abs_nonneg _
  have hprod : 0 < (νi * νk) * ((αi * αk) * (Hi * Hk)) := by
    have h := mul_pos (hpos.trans_le hWi) (hpos.trans_le hWk); rw [hαi', hαk'] at h
    linarith [show νi * αi * Hi * (νk * αk * Hk) = (νi * νk) * ((αi * αk) * (Hi * Hk)) by ring]
  have hpos3 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 < x * (y * z) → 0 < x ∧ 0 < y ∧ 0 < z := by
    intro x y z hx hy hz h
    refine ⟨lt_of_le_of_ne hx fun e => ?_, lt_of_le_of_ne hy fun e => ?_,
      lt_of_le_of_ne hz fun e => ?_⟩ <;> rw [← e] at h <;> simp at h
  obtain ⟨hν, ha, hG⟩ := hpos3 _ _ _ hν0 (mul_nonneg hαi hαk) (mul_nonneg hHi hHk) hprod
  have hq' : W' / (αi' * αk') = Wh / ((αi * αk) * (Hi * Hk)) := by
    rw [hW', hαi', hαk', show νi * αi * Hi * (νk * αk * Hk) = (νi * νk) * (αi * αk * (Hi * Hk))
      by ring, mul_div_mul_left _ _ hν.ne']
  rw [hq']; generalize αi * αk = a at ha ⊢; generalize Hi * Hk = G at hG ⊢
  have hd1 : 0 < a * G + Wh := by positivity
  have hd2 : 0 < a + W := by positivity
  have hh' : Wh / (a * G) / (1 + Wh / (a * G)) = Wh / (a * G + Wh) := by field_simp
  have hh : W / a / (1 + W / a) = W / (a + W) := by field_simp
  have hdiff : Wh / (a * G + Wh) - W / (a + W) = a * (Wh - G * W) / ((a * G + Wh) * (a + W)) := by
    field_simp; ring
  rw [hh', hh, hdiff, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos hd1 hd2)]
  have hWW : W' ≤ Wh := by rw [hW']; exact mul_le_of_le_one_left hWh hν1
  have hm : min 1 (a * |Wh - G * W| / ((a * G + Wh) * (a + W))) ≤
      a * |Wh - G * W| / ((a * G + Wh) * (a + W)) := min_le_right _ _
  have hm0 : 0 ≤ min 1 (a * |Wh - G * W| / ((a * G + Wh) * (a + W))) :=
    le_min zero_le_one (by positivity)
  calc W' * min 1 (a * |Wh - G * W| / ((a * G + Wh) * (a + W)))
      ≤ Wh * (a * |Wh - G * W| / ((a * G + Wh) * (a + W))) := mul_le_mul hWW hm hm0 hWh
    _ = (Wh / (a * G + Wh)) * (a / (a + W)) * |Wh - G * W| := by field_simp
    _ ≤ 1 * 1 * |Wh - G * W| := by
        gcongr
        · exact (div_le_one hd1).2 (by nlinarith)
        · exact (div_le_one hd2).2 (by linarith)
    _ = _ := by ring

/-- The row bounds of one closure summed over the rows:
`Σ_i (ε_i α_i m_i + |U| C_i + E_i + p 1_{i=j} α_i m_i + p W_{ij}(m_i + v_{ij}))
≤ (32/31)² |U| Y_j + p α_j Z_j`. -/
private theorem cv_rows_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) {v : ι → ι → ℝ}
    (hv : ∀ i k, 0 ≤ v i k) {p σ U : ℝ} (hU0 : 0 ≤ U) {j : ι} (hσ : 0 < σ)
    (hσα : 31 / 32 * scatAlpha S j ≤ σ) (hσα' : σ ≤ scatAlpha S j) :
    ∑ i, (U * scatW S i j / (scatAlpha S i * σ) * scatAlpha S i *
        (∑ k, scatW S i k / scatAlpha S i * v i k) +
      U * (∑ k, (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / σ) ^ 2 * v i k) +
      (∑ k, scatW S i k * v i k * (U * scatW S k j / (scatAlpha S k * σ))) +
      p * (if i = j then 1 else 0) * scatAlpha S i * (∑ k, scatW S i k / scatAlpha S i * v i k) +
      p * scatW S i j * (∑ k, scatW S i k / scatAlpha S i * v i k) +
      p * scatW S i j * v i j) ≤
    (32 / 31) ^ 2 * (U * clipVar_Y S v j) + p * scatAlpha S j * clipVar_Z S v j := by
  have hαj : 0 < scatAlpha S j := hσ.trans_le hσα'; have hW0 := cve_W_nonneg S
  have hα0 := cve_alpha_nonneg S
  have hP0 : ∀ a b, 0 ≤ scatP S a b := fun a b => div_nonneg (hW0 a b) (hα0 a)
  have hrow : ∀ i, ∑ k, scatW S i k / scatAlpha S i * v i k = clipVar_row S v i := fun i => by
    unfold clipVar_row scatP; rfl
  have hrow0 : ∀ i, 0 ≤ clipVar_row S v i := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hP0 i k) (hv i k)
  have hcol0 : ∀ i, 0 ≤ clipVar_col S v i := fun i =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hP0 i k) (hv k i)
  have hWP : ∀ i, scatW S i j = scatAlpha S j * scatP S j i := fun i => by
    rw [← cve_W_symm hsym i j]; unfold scatP; field_simp
  have hWσ : ∀ i, scatW S i j / σ ≤ 32 / 31 * scatP S j i := fun i => by
    rw [div_le_iff₀ hσ, hWP i]; have := hP0 j i; nlinarith
  simp only [hrow]
  -- (a) the denominator terms
  have ha : ∀ i, U * scatW S i j / (scatAlpha S i * σ) * scatAlpha S i * clipVar_row S v i ≤
      32 / 31 * U * (scatP S j i * clipVar_row S v i) := fun i => by
    rcases (hα0 i).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, div_zero, mul_zero, zero_mul]
      have := hP0 j i; have := hrow0 i; positivity
    · have e : U * scatW S i j / (scatAlpha S i * σ) * scatAlpha S i = U * (scatW S i j / σ) := by
        field_simp
      rw [e]; have := mul_le_mul_of_nonneg_left (hWσ i) hU0
      have := mul_le_mul_of_nonneg_right this (hrow0 i); linarith
  -- (b) the numerator terms
  have hb : ∀ i, U * (∑ k, (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / σ) ^ 2 * v i k) ≤
      (32 / 31) ^ 2 * (U * ∑ k, scatP S j i * scatP S j k * v i k) := fun i => by
    rw [← mul_assoc, mul_comm ((32 / 31 : ℝ) ^ 2) U, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hU0; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have e : (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / σ) ^ 2 = scatW S i j / σ * (scatW S j k / σ) := by
      unfold scatW; ring
    rw [e, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (hv i k)
    have h2 : scatW S j k / σ ≤ 32 / 31 * scatP S j k := by
      calc scatW S j k / σ ≤ scatW S j k / (31 / 32 * scatAlpha S j) :=
            div_le_div_of_nonneg_left (hW0 j k) (by positivity) hσα
        _ = 32 / 31 * scatP S j k := by unfold scatP; field_simp
    calc scatW S i j / σ * (scatW S j k / σ) ≤ (32 / 31 * scatP S j i) * (32 / 31 * scatP S j k) :=
          mul_le_mul (hWσ i) h2 (div_nonneg (hW0 j k) hσ.le) (by have := hP0 j i; positivity)
      _ = _ := by ring
  -- (c) the column terms
  have hc : ∑ i, ∑ k, scatW S i k * v i k * (U * scatW S k j / (scatAlpha S k * σ)) ≤
      32 / 31 * U * ∑ k, scatP S j k * clipVar_col S v k := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul]
    have e : ∑ i, scatW S i k * v i k = scatAlpha S k * clipVar_col S v k := by
      rcases (hα0 k).eq_or_lt with h | h
      · rw [← h, zero_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : scatW S k i = 0 := le_antisymm (h ▸ cve_W_le_alpha S k i) (hW0 k i)
        rw [← cve_W_symm hsym, this, zero_mul]
      · unfold clipVar_col scatP
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← cve_W_symm hsym]; field_simp
    rw [e]; rcases (hα0 k).eq_or_lt with h | h
    · rw [← h]; simp only [zero_mul, mul_zero, div_zero, zero_mul]
      have := hP0 j k; have := hcol0 k; positivity
    · have e2 : scatAlpha S k * clipVar_col S v k * (U * scatW S k j / (scatAlpha S k * σ)) =
          U * (scatW S k j / σ) * clipVar_col S v k := by field_simp
      rw [e2]; have := mul_le_mul_of_nonneg_left (hWσ k) hU0
      have := mul_le_mul_of_nonneg_right this (hcol0 k); linarith
  -- (d)–(f) the terms linear in `p`
  have hd : ∑ i, p * (if i = j then 1 else 0) * scatAlpha S i * clipVar_row S v i =
      p * scatAlpha S j * clipVar_row S v j := by
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have he : ∑ i, p * scatW S i j * clipVar_row S v i =
      p * scatAlpha S j * ∑ i, scatP S j i * clipVar_row S v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hWP i]; ring
  have hf : ∑ i, p * scatW S i j * v i j = p * scatAlpha S j * clipVar_col S v j := by
    unfold clipVar_col; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hWP i]; ring
  have hsa : ∑ i, U * scatW S i j / (scatAlpha S i * σ) * scatAlpha S i * clipVar_row S v i ≤
      32 / 31 * U * ∑ i, scatP S j i * clipVar_row S v i := by
    calc _ ≤ ∑ i, 32 / 31 * U * (scatP S j i * clipVar_row S v i) :=
          Finset.sum_le_sum fun i _ => ha i
      _ = _ := by rw [← Finset.mul_sum]
  have hsb : ∑ i, U * (∑ k, (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / σ) ^ 2 * v i k) ≤
      (32 / 31) ^ 2 * (U * ∑ i, ∑ k, scatP S j i * scatP S j k * v i k) := by
    calc _ ≤ ∑ i, (32 / 31) ^ 2 * (U * ∑ k, scatP S j i * scatP S j k * v i k) :=
          Finset.sum_le_sum fun i _ => hb i
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, hd, he, hf]; unfold clipVar_Y clipVar_Z
  have hQ0 : 0 ≤ ∑ i, scatP S j i * clipVar_row S v i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP0 j i) (hrow0 i)
  have hQ0' : 0 ≤ ∑ k, scatP S j k * clipVar_col S v k :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP0 j i) (hcol0 i)
  have e3 : ∑ i, scatP S j i * (clipVar_row S v i + clipVar_col S v i) =
      (∑ i, scatP S j i * clipVar_row S v i) + ∑ k, scatP S j k * clipVar_col S v k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3]
  have hU1 : 32 / 31 * U * (∑ i, scatP S j i * clipVar_row S v i) ≤
      (32 / 31) ^ 2 * (U * ∑ i, scatP S j i * clipVar_row S v i) := by
    have := mul_nonneg hU0 hQ0; nlinarith
  have hU2 : 32 / 31 * U * (∑ k, scatP S j k * clipVar_col S v k) ≤
      (32 / 31) ^ 2 * (U * ∑ k, scatP S j k * clipVar_col S v k) := by
    have := mul_nonneg hU0 hQ0'; nlinarith
  linarith only [hsa, hsb, hc, hU1, hU2]

end Closure

/-! ### One closure in matrix form

At a closure at `j` with `S' = 1 + B'` the one-closure update: the change of `ℱ` with the
entry functions moved from `S` to `S'` is the linear form `2 Re Σ_{il} M_{il} B̄_{il} U c_{il}`
up to `220 ϑ⁻² (|U| Y_j + p α_j Z_j)`. -/

section ClosureMatrix

variable {N : ℕ} [NeZero N]

/-- `|a + b|² = |a|² + 2 Re(ā b) + |b|²`. -/
private theorem cv_norm_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re + ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have : (a * starRingEnd ℂ b).re = (starRingEnd ℂ a * b).re := by
    simp [Complex.mul_re]
  rw [this]; ring

/-- `0 ≤ φ_R(r) ≤ 1`. -/
private theorem cv_phi_bounds (R r : ℝ) : 0 ≤ phiR R r ∧ phiR R r ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- `0 ≤ u_i(R) ≤ 1`. -/
private theorem cv_rowU_bounds (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i : Site N) :
    0 ≤ rowU S R i ∧ rowU S R i ≤ 1 := by
  have hP : ∀ l, 0 ≤ scatP S i l := fun l => div_nonneg (cve_W_nonneg S i l) (cve_alpha_nonneg S i)
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (hP l) (cv_phi_bounds _ _).1, ?_⟩
  refine (Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (hP l) (cv_phi_bounds _ _).2).trans ?_
  unfold scatP; rw [← Finset.sum_div]; exact div_self_le_one _

/-- `α_i u_i(R) = Σ_l W_{il} φ_R(r_{il})`. -/
private theorem cv_rowU_mul (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (i : Site N) :
    scatAlpha S i * rowU S R i = ∑ l, scatW S i l * phiR R ‖siteVec N i - siteVec N l‖ := by
  unfold rowU scatP; rcases (cve_alpha_nonneg S i).eq_or_lt with h | h
  · rw [← h, zero_mul]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [le_antisymm (h ▸ cve_W_le_alpha S i l) (cve_W_nonneg S i l), zero_mul]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by field_simp

/-- `0 ≤ h_{ik} = q_{ik}/(1 + q_{ik})`. -/
private theorem cv_h_nonneg (S : Matrix (Site N) (Site N) ℂ) (i k : Site N) :
    0 ≤ wQ (scatW S) i k / (1 + wQ (scatW S) i k) := by
  have : 0 ≤ wQ (scatW S) i k := div_nonneg (cve_W_nonneg S i k)
    (mul_nonneg (cve_alpha_nonneg S i) (cve_alpha_nonneg S k))
  positivity

variable {S : Matrix (Site N) (Site N) ℂ} {p : ℝ} {j : Site N} {ζ : ℂ}

/-- The entries of the new state: `W'_{il} = ν_i ν_l |B_{il} + U c_{il}|²`. -/
private theorem cv_W'_eq (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S) (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) (hσ : closeRowSigma S p j ≠ 0) (hζ : ‖ζ‖ = 1) (i l : Site N) :
    scatW (1 + closeNew S p j ζ) i l = closeNu p j i * closeNu p j l *
      ‖(S - 1) i l + closeU (closeB0 S p j) ζ * closeC S p j i l‖ ^ 2 := by
  obtain ⟨hnew, -⟩ := close_rank_one hS hsym hp0 hp j hσ hζ
  have hnu : ∀ a, 0 ≤ closeNu p j a := fun a => by
    unfold closeNu; split_ifs <;> linarith
  unfold scatW
  rw [add_sub_cancel_left, hnew, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (mul_nonneg (hnu i) (hnu l))]

/-- `α'_i = ν_i α_i H_i` for the new state. -/
private theorem cv_alpha'_eq (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S) (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) (hσ : closeRowSigma S p j ≠ 0) (hζ : ‖ζ‖ = 1)
    (hS' : 1 + closeNew S p j ζ ∈ unitaryGroup (Site N) ℂ) (i : Site N) :
    scatAlpha (1 + closeNew S p j ζ) i =
      closeNu p j i * scatAlpha S i * closeHfac S p j i (closeU (closeB0 S p j) ζ) := by
  obtain ⟨-, hdiag, -⟩ := close_rank_one hS hsym hp0 hp j hσ hζ
  rw [scatAlpha_eq hS' i, add_sub_cancel_left, hdiag i]

/-- `|1 − H_k| ≤ 2|U| |v_k|` with `|v_k| = W_{kj}/(α_k σ)`. -/
private theorem cv_H_bound (U : ℂ) (k : Site N) (hσ : 0 ≤ closeRowSigma S p j) :
    |1 - closeHfac S p j k U| ≤
      2 * (‖U‖ * ‖(S - 1) k j‖ ^ 2 / (scatAlpha S k * closeRowSigma S p j)) := by
  unfold closeHfac closeV
  rw [show 1 - (1 - 2 * (U * ((S - 1) k j ^ 2 /
    ((scatAlpha S k * closeRowSigma S p j : ℝ) : ℂ))).re) = 2 * (U * ((S - 1) k j ^ 2 /
    ((scatAlpha S k * closeRowSigma S p j : ℝ) : ℂ))).re by ring, abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (le_of_eq ?_)) zero_le_two
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (cve_alpha_nonneg S k) hσ)]
  ring

/-- `|c_{ik}| = |B_{ij}| |B_{jk}|/σ`. -/
private theorem cv_c_norm (hσ : 0 < closeRowSigma S p j) (i k : Site N) :
    ‖closeC S p j i k‖ = ‖(S - 1) i j‖ * ‖(S - 1) j k‖ / closeRowSigma S p j := by
  unfold closeC; rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]

/-- `|B_{ik} + U c_{ik}|² = W_{ik} + t_{ik} + |U|² |c_{ik}|²` with
`t_{ik} = 2 Re(B̄_{ik} U c_{ik})`. -/
private theorem cv_Wh_eq (hσ : 0 < closeRowSigma S p j) (U : ℂ) (i k : Site N) :
    ‖(S - 1) i k + U * closeC S p j i k‖ ^ 2 = ‖(S - 1) i k‖ ^ 2 +
      2 * (starRingEnd ℂ ((S - 1) i k) * U * closeC S p j i k).re +
      ‖U‖ ^ 2 * (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / closeRowSigma S p j) ^ 2 := by
  rw [cv_norm_add_sq, norm_mul, mul_pow, cv_c_norm hσ, mul_assoc]

/-- The row change at a closure, summed over the rows: the change of `ℱ` with the
entry functions moved from `S` to `S' = 1 + B'` is `2 Re Σ_{il} M_{il} B̄_{il} U c_{il}` up to
`220 ϑ⁻² (|U| Y_j + p α_j Z_j)`. -/
private theorem cv_J2 (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S) (hp0 : 0 < p)
    (hp : p ≤ 1 / 32) (hσ : closeRowSigma S p j ≠ 0) (hζ : ‖ζ‖ = 1)
    (hS' : 1 + closeNew S p j ζ ∈ unitaryGroup (Site N) ℂ)
    (hsym' : (1 + closeNew S p j ζ)ᵀ = 1 + closeNew S p j ζ)
    (hU2 : ‖closeU (closeB0 S p j) ζ‖ ≤ 2) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k) :
    |clipF (1 + closeNew S p j ζ) v ϑ - entropyHL (1 + closeNew S p j ζ) v (clipEntry S ϑ) -
        2 * (∑ i, ∑ k, starRingEnd ℂ ((clipVar_M S v ϑ i k : ℂ) * (S - 1) i k) *
          closeU (closeB0 S p j) ζ * closeC S p j i k).re| ≤
      220 / ϑ ^ 2 * (‖closeU (closeB0 S p j) ζ‖ * clipVar_Y S v j +
        p * scatAlpha S j * clipVar_Z S v j) := by
  obtain ⟨-, -, -, -, -, hH0⟩ := close_rank_one hS hsym hp0 hp j hσ hζ
  obtain ⟨hσp, hσα, hσα'⟩ := cve_sigma_bounds hp0 (by linarith) hσ
  have hnu : ∀ a, 0 ≤ closeNu p j a ∧ closeNu p j a ≤ 1 := fun a => by
    unfold closeNu; split_ifs <;> constructor <;> linarith
  have hαj : scatAlpha S j ≤ 32 / 31 * closeRowSigma S p j := by nlinarith
  have hH : ∀ k, |1 - closeHfac S p j k (closeU (closeB0 S p j) ζ)| ≤
      2 * (‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) k j‖ ^ 2 /
        (scatAlpha S k * closeRowSigma S p j)) := fun k => cv_H_bound _ k hσp.le
  have hεk : ∀ k, 0 ≤ ‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) k j‖ ^ 2 /
      (scatAlpha S k * closeRowSigma S p j) := fun k => by
    have := cve_alpha_nonneg S k; positivity
  have hW' := cv_W'_eq hS hsym hp0 hp hσ hζ; have hα' := cv_alpha'_eq hS hsym hp0 hp hσ hζ hS'
  have hWh := fun i k => cv_Wh_eq hσp (closeU (closeB0 S p j) ζ) i k
  -- the entry bound of a good row
  have hent : ∀ i, ‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) i j‖ ^ 2 /
      (scatAlpha S i * closeRowSigma S p j) ≤ 1 / 8 → ∀ k,
      scatW (1 + closeNew S p j ζ) i k * min 1
        |wQ (scatW (1 + closeNew S p j ζ)) i k / (1 + wQ (scatW (1 + closeNew S p j ζ)) i k) -
          wQ (scatW S) i k / (1 + wQ (scatW S) i k)| ≤
      |2 * (starRingEnd ℂ ((S - 1) i k) * closeU (closeB0 S p j) ζ * closeC S p j i k).re| +
        ‖closeU (closeB0 S p j) ζ‖ ^ 2 * (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / closeRowSigma S p j) ^ 2 +
        ‖(S - 1) i k‖ ^ 2 * (2 * (‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) i j‖ ^ 2 /
          (scatAlpha S i * closeRowSigma S p j)) + 3 * (‖closeU (closeB0 S p j) ζ‖ *
            ‖(S - 1) k j‖ ^ 2 / (scatAlpha S k * closeRowSigma S p j))) := by
    intro i hεi k
    have hE := cv_entry (W := scatW S i k)
      (Wh := ‖(S - 1) i k + closeU (closeB0 S p j) ζ * closeC S p j i k‖ ^ 2)
      (W' := scatW (1 + closeNew S p j ζ) i k) (αi := scatAlpha S i) (αk := scatAlpha S k)
      (αi' := scatAlpha (1 + closeNew S p j ζ) i) (αk' := scatAlpha (1 + closeNew S p j ζ) k)
      (cve_W_nonneg S i k) (sq_nonneg _) (cve_alpha_nonneg S i) (cve_alpha_nonneg S k)
      (hnu i).1 (hnu k).1 (hnu i).2 (hnu k).2 (hH0 i) (hH0 k) (hW' i k) (hα' i) (hα' k)
      (cve_W_le_alpha _ i k) (by rw [← cve_W_symm hsym' i k]; exact cve_W_le_alpha _ k i)
    refine hE.trans ?_; rw [hWh i k]
    set G := closeHfac S p j i (closeU (closeB0 S p j) ζ) *
      closeHfac S p j k (closeU (closeB0 S p j) ζ) with hG
    have hHi := abs_le.1 (hH i)
    have hG1 : |1 - G| ≤ 2 * (‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) i j‖ ^ 2 /
        (scatAlpha S i * closeRowSigma S p j)) + 3 * (‖closeU (closeB0 S p j) ζ‖ *
          ‖(S - 1) k j‖ ^ 2 / (scatAlpha S k * closeRowSigma S p j)) := by
      have e : 1 - G = (1 - closeHfac S p j i (closeU (closeB0 S p j) ζ)) +
          closeHfac S p j i (closeU (closeB0 S p j) ζ) *
            (1 - closeHfac S p j k (closeU (closeB0 S p j) ζ)) := by rw [hG]; ring
      rw [e]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (hH0 i)]
      have h1 : closeHfac S p j i (closeU (closeB0 S p j) ζ) ≤ 5 / 4 := by linarith
      have h2 := mul_le_mul h1 (hH k) (abs_nonneg _) (by norm_num)
      have h3 := hεk k; linarith [hH i]
    have hW0 := cve_W_nonneg S i k
    have hy0 : 0 ≤ ‖closeU (closeB0 S p j) ζ‖ ^ 2 *
        (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / closeRowSigma S p j) ^ 2 := by positivity
    have e2 : ‖(S - 1) i k‖ ^ 2 + 2 * (starRingEnd ℂ ((S - 1) i k) * closeU (closeB0 S p j) ζ *
        closeC S p j i k).re + ‖closeU (closeB0 S p j) ζ‖ ^ 2 *
          (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / closeRowSigma S p j) ^ 2 - G * scatW S i k =
        2 * (starRingEnd ℂ ((S - 1) i k) * closeU (closeB0 S p j) ζ * closeC S p j i k).re +
          ‖closeU (closeB0 S p j) ζ‖ ^ 2 *
            (‖(S - 1) i j‖ * ‖(S - 1) j k‖ / closeRowSigma S p j) ^ 2 +
          scatW S i k * (1 - G) := by unfold scatW; ring
    rw [e2]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hW0]
    refine add_le_add ((abs_add_le _ _).trans (by rw [abs_of_nonneg hy0])) ?_
    exact mul_le_mul_of_nonneg_left hG1 hW0
  have ht : ∀ i l, |2 * (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
      closeC S p j i l).re| ≤ 2 * ‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) i l‖ *
        (‖(S - 1) i j‖ * ‖(S - 1) j l‖ / closeRowSigma S p j) := fun i l => by
    rw [abs_mul, abs_two, ← cv_c_norm hσp]
    have := Complex.abs_re_le_norm (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
      closeC S p j i l)
    rw [norm_mul, norm_mul, Complex.norm_conj] at this; nlinarith [norm_nonneg ((S - 1) i l)]
  have hw : ∀ i l, 0 ≤ closeNu p j i * closeNu p j l ∧ closeNu p j i * closeNu p j l ≤ 1 ∧
      1 - closeNu p j i * closeNu p j l ≤
        p * ((if i = j then 1 else 0) + if l = j then 1 else 0) := fun i l => by
    refine ⟨mul_nonneg (hnu i).1 (hnu l).1,
      (mul_le_mul (hnu i).2 (hnu l).2 (hnu l).1 zero_le_one).trans_eq (mul_one 1), ?_⟩
    unfold closeNu; split_ifs <;> nlinarith
  have hdi : ∀ i : Site N,
      (0 : ℝ) ≤ (if i = j then 1 else 0) ∧ (if i = j then (1 : ℝ) else 0) ≤ 1 :=
    fun i => by split_ifs <;> norm_num
  have hrow := fun i => cv_row_bound (ι := Site N) (j := j) (ϑ := ϑ) (p := p)
    (U := ‖closeU (closeB0 S p j) ζ‖) (σ := closeRowSigma S p j) (αj := scatAlpha S j)
    (β := ‖(S - 1) i j‖) (α := scatAlpha S i) (ν := closeNu p j i)
    (H := closeHfac S p j i (closeU (closeB0 S p j) ζ)) (di := if i = j then 1 else 0)
    (b := fun l => ‖(S - 1) i l‖) (g := fun l => ‖(S - 1) j l‖) (v := v i)
    (u := fun k => rowU S ‖siteVec N i - siteVec N k‖ i)
    (u' := fun k => rowU (1 + closeNew S p j ζ) ‖siteVec N i - siteVec N k‖ i)
    (h := fun k => wQ (scatW S) i k / (1 + wQ (scatW S) i k))
    (h' := fun k => wQ (scatW (1 + closeNew S p j ζ)) i k /
      (1 + wQ (scatW (1 + closeNew S p j ζ)) i k))
    (t := fun l => 2 * (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
      closeC S p j i l).re)
    (W' := fun l => scatW (1 + closeNew S p j ζ) i l)
    (w := fun l => closeNu p j i * closeNu p j l)
    (εk := fun k => ‖closeU (closeB0 S p j) ζ‖ * ‖(S - 1) k j‖ ^ 2 /
      (scatAlpha S k * closeRowSigma S p j))
    (φ := fun k l => phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖)
    hϑ hϑ1 hp0.le hp (norm_nonneg _) hU2 hσp hαj (fun l => norm_nonneg _) rfl rfl rfl
    (fun l => hv i l) (fun k l => cv_phi_bounds _ _) (fun k => cv_rowU_bounds _ _ _)
    (fun k => cv_rowU_bounds _ _ _) (fun k => cv_h_nonneg _ _ _) (fun k => cv_h_nonneg _ _ _)
    (ht i) (hw i) (fun l => by rw [hW' i l, hWh i l]) (hdi i).1 (hdi i).2 rfl
    (hα' i) (hH i) hεk (hent i) (fun k => cv_rowU_mul _ _ _) (fun k => cv_rowU_mul _ _ _)
  calc _ = |∑ i, ((∑ k, scatW (1 + closeNew S p j ζ) i k * v i k *
          (clipEntry (1 + closeNew S p j ζ) ϑ i k (wQ (scatW (1 + closeNew S p j ζ)) i k) -
            clipEntry S ϑ i k (wQ (scatW (1 + closeNew S p j ζ)) i k))) -
          ∑ l, 2 * (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
            closeC S p j i l).re * clipVar_M S v ϑ i l)| := by
        congr 1; rw [Finset.sum_sub_distrib]
        have h1 : clipF (1 + closeNew S p j ζ) v ϑ -
            entropyHL (1 + closeNew S p j ζ) v (clipEntry S ϑ) =
            ∑ i, ∑ k, scatW (1 + closeNew S p j ζ) i k * v i k *
              (clipEntry (1 + closeNew S p j ζ) ϑ i k (wQ (scatW (1 + closeNew S p j ζ)) i k) -
                clipEntry S ϑ i k (wQ (scatW (1 + closeNew S p j ζ)) i k)) := by
          unfold clipF entropyHL; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have h2 : 2 * (∑ i, ∑ k, starRingEnd ℂ ((clipVar_M S v ϑ i k : ℂ) * (S - 1) i k) *
            closeU (closeB0 S p j) ζ * closeC S p j i k).re =
            ∑ i, ∑ l, 2 * (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
              closeC S p j i l).re * clipVar_M S v ϑ i l := by
          rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, Complex.conj_ofReal, show (clipVar_M S v ϑ i l : ℂ) *
            starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ * closeC S p j i l =
            (clipVar_M S v ϑ i l : ℂ) * (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
              closeC S p j i l) by ring, Complex.re_ofReal_mul]
          ring
        rw [h1, h2]
    _ ≤ ∑ i, |(∑ k, scatW (1 + closeNew S p j ζ) i k * v i k *
          (clipEntry (1 + closeNew S p j ζ) ϑ i k (wQ (scatW (1 + closeNew S p j ζ)) i k) -
            clipEntry S ϑ i k (wQ (scatW (1 + closeNew S p j ζ)) i k))) -
          ∑ l, 2 * (starRingEnd ℂ ((S - 1) i l) * closeU (closeB0 S p j) ζ *
            closeC S p j i l).re * clipVar_M S v ϑ i l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i
    _ ≤ 200 / ϑ ^ 2 * ((32 / 31) ^ 2 * (‖closeU (closeB0 S p j) ζ‖ * clipVar_Y S v j) +
          p * scatAlpha S j * clipVar_Z S v j) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (cv_rows_sum hsym hv (norm_nonneg _) hσp
          (by nlinarith) hσα) (by positivity)
    _ ≤ _ := by
        have hP : ∀ a b, 0 ≤ scatP S a b := fun a b =>
          div_nonneg (cve_W_nonneg S a b) (cve_alpha_nonneg S a)
        have hr : ∀ a, 0 ≤ clipVar_row S v a := fun a =>
          Finset.sum_nonneg fun k _ => mul_nonneg (hP a k) (hv a k)
        have hc : ∀ a, 0 ≤ clipVar_col S v a := fun a =>
          Finset.sum_nonneg fun k _ => mul_nonneg (hP a k) (hv k a)
        have hY : 0 ≤ clipVar_Y S v j := add_nonneg
          (Finset.sum_nonneg fun i _ => mul_nonneg (hP j i) (add_nonneg (hr i) (hc i)))
          (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (mul_nonneg (hP j i) (hP j k)) (hv i k))
        have hZ : 0 ≤ clipVar_Z S v j := add_nonneg (add_nonneg (hr j) (hc j))
          (Finset.sum_nonneg fun i _ => mul_nonneg (hP j i) (hr i))
        have h1 : 0 ≤ ‖closeU (closeB0 S p j) ζ‖ * clipVar_Y S v j := by positivity
        have h2 : 0 ≤ p * scatAlpha S j * clipVar_Z S v j := by
          have := cve_alpha_nonneg S j; positivity
        have h3 : 0 ≤ 1 / ϑ ^ 2 := by positivity
        rw [div_eq_mul_one_div 200, div_eq_mul_one_div 220]
        have h4 : 200 * ((32 / 31) ^ 2 * (‖closeU (closeB0 S p j) ζ‖ * clipVar_Y S v j) +
            p * scatAlpha S j * clipVar_Z S v j) ≤ 220 * (‖closeU (closeB0 S p j) ζ‖ *
              clipVar_Y S v j + p * scatAlpha S j * clipVar_Z S v j) := by nlinarith
        nlinarith


/-- `(g + h)² ≤ 2g² + 4L² + 8c²(u²Y² + q²)` when `|h − L| ≤ c(uY + q)`. -/
private theorem cv_sq_split {g h L c u Y q : ℝ} (hb : |h - L| ≤ c * (u * Y + q)) :
    (g + h) ^ 2 ≤ 2 * g ^ 2 + 4 * L ^ 2 + 8 * c ^ 2 * (Y ^ 2 * u ^ 2 + q ^ 2) := by
  have h1 : (h - L) ^ 2 ≤ (c * (u * Y + q)) ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  nlinarith [sq_nonneg (g - h), sq_nonneg (h - 2 * L), sq_nonneg (u * Y - q), sq_nonneg c]

/-- One closure at `j` in mean square: the jump of `ℱ` is at most twice the jump of `ℋ` with
the entries frozen at `S`, plus four times the mean square of the linear part, plus
`8 (220 ϑ⁻²)² (2 p α_j Y_j² + (p α_j Z_j)²)`. -/
private theorem cv_jump {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hS : S ∈ unitaryGroup (Site N) ℂ) (hsym : Sᵀ = S) (hp0 : 0 < p) (hp : p ≤ 1 / 32)
    (hσ : closeRowSigma S p j ≠ 0) {β : ℝ} (hβ : 0 < β)
    (hS' : ∀ z, 1 + closeNew S p j (closePhase β z) ∈ unitaryGroup (Site N) ℂ)
    (hsym' : ∀ z, (1 + closeNew S p j (closePhase β z))ᵀ = 1 + closeNew S p j (closePhase β z))
    (hUb : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖closeU (closeB0 S p j) ζ‖ ≤ 1 + ‖closeB0 S p j‖)
    (hU2 : ∫ z, ‖closeU (closeB0 S p j) (closePhase β z)‖ ^ 2 ∂ν ≤
      2 * closeAperture (closeB0 S p j))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ1 : ϑ ≤ 1) {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k)
    {K : ℝ}
    (hHm : Measurable fun z => entropyHL (1 + closeNew S p j (closePhase β z)) v (clipEntry S ϑ))
    (hHb : ∀ z, 0 ≤ entropyHL (1 + closeNew S p j (closePhase β z)) v (clipEntry S ϑ) ∧
      entropyHL (1 + closeNew S p j (closePhase β z)) v (clipEntry S ϑ) ≤ K)
    (hHS : 0 ≤ entropyHL S v (clipEntry S ϑ) ∧ entropyHL S v (clipEntry S ϑ) ≤ K) :
    ∫ z, (clipF (1 + closeNew S p j (closePhase β z)) v ϑ - clipF S v ϑ) ^ 2 ∂ν ≤
      2 * ∫ z, (entropyHL (1 + closeNew S p j (closePhase β z)) v (clipEntry S ϑ) -
        entropyHL S v (clipEntry S ϑ)) ^ 2 ∂ν +
      (4 * ∫ z, (2 * (∑ i, ∑ k, starRingEnd ℂ ((clipVar_M S v ϑ i k : ℂ) * (S - 1) i k) *
          closeU (closeB0 S p j) (closePhase β z) * closeC S p j i k).re) ^ 2 ∂ν +
        8 * (220 / ϑ ^ 2) ^ 2 * (2 * p * scatAlpha S j * clipVar_Y S v j ^ 2 +
          (p * scatAlpha S j * clipVar_Z S v j) ^ 2)) := by
  obtain ⟨hb0, hap⟩ := cve_b0_lt hS hsym hp0 hp hσ
  obtain ⟨hσp, hσα, -⟩ := cve_sigma_bounds hp0 (by linarith) hσ
  have hUle : ∀ z, ‖closeU (closeB0 S p j) (closePhase β z)‖ ≤ 2 := fun z =>
    (hUb _ (norm_closePhase hβ z)).trans (by linarith)
  have hJ := fun z => cv_J2 hS hsym hp0 hp hσ (norm_closePhase hβ z) (hS' z) (hsym' z)
    (hUle z) hϑ hϑ1 hv
  have hUm := cve_U_meas (closeB0 S p j) β; rw [hap] at hU2
  have hY0 : 0 ≤ clipVar_Y S v j ^ 2 := sq_nonneg _; have hα0 := cve_alpha_nonneg S j
  generalize clipVar_Y S v j = Y at hJ hY0 ⊢; generalize clipVar_Z S v j = Z at hJ ⊢
  generalize scatAlpha S j = α at hJ hσα hα0 ⊢
  generalize hUd : (fun z => closeU (closeB0 S p j) (closePhase β z)) = U at hUm
  have hUy : ∀ z, closeU (closeB0 S p j) (closePhase β z) = U z := fun z => by rw [← hUd]
  simp only [hUy] at hJ hUle hU2 ⊢
  generalize hLd : (fun i k => (clipVar_M S v ϑ i k : ℂ) * (S - 1) i k) = Lm
  have hLy : ∀ i k, (clipVar_M S v ϑ i k : ℂ) * (S - 1) i k = Lm i k := fun i k => by rw [← hLd]
  simp only [hLy] at hJ ⊢
  generalize hgd : (fun z => entropyHL (1 + closeNew S p j (closePhase β z)) v (clipEntry S ϑ))
    = g at hHm
  have hgy : ∀ z, entropyHL (1 + closeNew S p j (closePhase β z)) v (clipEntry S ϑ) = g z :=
    fun z => by rw [← hgd]
  simp only [hgy] at hJ hHb ⊢
  generalize hfd : (fun z => clipF (1 + closeNew S p j (closePhase β z)) v ϑ) = f
  have hfy : ∀ z, clipF (1 + closeNew S p j (closePhase β z)) v ϑ = f z := fun z => by rw [← hfd]
  simp only [hfy] at hJ ⊢; have hF0 : clipF S v ϑ = entropyHL S v (clipEntry S ϑ) := rfl; rw [hF0]
  generalize entropyHL S v (clipEntry S ϑ) = H0 at hHS ⊢
  generalize hld : (fun z => 2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U z * closeC S p j i k).re) = l
  have hly : ∀ z, 2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * U z * closeC S p j i k).re = l z :=
    fun z => by rw [← hld]
  have hlm : Measurable l := by
    rw [← hld]
    have hc : Continuous fun u : ℂ =>
        2 * (∑ i, ∑ k, starRingEnd ℂ (Lm i k) * u * closeC S p j i k).re := by fun_prop
    exact hc.measurable.comp hUm
  have hlb : ∀ z, |l z| ≤ 2 * ∑ i, ∑ k, ‖Lm i k‖ * 2 * ‖closeC S p j i k‖ := by
    intro z; rw [← hly, abs_mul, abs_two]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hUle z) (norm_nonneg _))
      (norm_nonneg _)
  simp only [hly] at hJ ⊢; clear hly hld hfy hfd hgy hgd hLy hLd hUy hUd
  have hlI : Integrable (fun z => l z ^ 2) ν := by
    refine Integrable.of_bound (hlm.pow_const 2).aestronglyMeasurable
      ((2 * ∑ i, ∑ k, ‖Lm i k‖ * 2 * ‖closeC S p j i k‖) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hlb z) 2
  have hU2I : Integrable (fun z => ‖U z‖ ^ 2) ν := by
    refine Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable 4
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hUle z, norm_nonneg (U z)]
  have hgI : Integrable (fun z => (g z - H0) ^ 2) ν := by
    refine Integrable.of_bound ((hHm.sub measurable_const).pow_const 2).aestronglyMeasurable
      (K ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    constructor <;> linarith [(hHb z).1, (hHb z).2, hHS.1, hHS.2]
  have hpt : ∀ z, (f z - H0) ^ 2 ≤ 2 * (g z - H0) ^ 2 + 4 * l z ^ 2 +
      8 * (220 / ϑ ^ 2) ^ 2 * (Y ^ 2 * ‖U z‖ ^ 2 + (p * α * Z) ^ 2) := fun z => by
    have h := cv_sq_split (g := g z - H0) (hJ z)
    rw [show g z - H0 + (f z - g z) = f z - H0 by ring] at h
    linarith
  have hA : Integrable (fun z => 2 * (g z - H0) ^ 2 + 4 * l z ^ 2) ν :=
    (hgI.const_mul 2).add (hlI.const_mul 4)
  have hB0 : Integrable (fun z => Y ^ 2 * ‖U z‖ ^ 2 + (p * α * Z) ^ 2) ν :=
    (hU2I.const_mul _).add (integrable_const _)
  have hB : Integrable (fun z => 8 * (220 / ϑ ^ 2) ^ 2 * (Y ^ 2 * ‖U z‖ ^ 2 + (p * α * Z) ^ 2))
    ν := hB0.const_mul _
  have hint : ∫ z, (f z - H0) ^ 2 ∂ν ≤ ∫ z, (2 * (g z - H0) ^ 2 + 4 * l z ^ 2 +
      8 * (220 / ϑ ^ 2) ^ 2 * (Y ^ 2 * ‖U z‖ ^ 2 + (p * α * Z) ^ 2)) ∂ν :=
    integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg (f z - H0)) (hA.add hB)
      (ae_of_all _ hpt)
  rw [integral_add hA hB, integral_add (hgI.const_mul 2) (hlI.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (hU2I.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint
  have hc : 0 ≤ 8 * (220 / ϑ ^ 2) ^ 2 := by positivity
  have h1 : Y ^ 2 * ∫ z, ‖U z‖ ^ 2 ∂ν ≤ 2 * p * α * Y ^ 2 := by
    have := mul_le_mul_of_nonneg_left hU2 hY0
    have h2 : 2 * (p * closeRowSigma S p j) ≤ 2 * p * α := by nlinarith
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hc; linarith

end ClosureMatrix

/-! ### The sums over the closing sites -/

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `α_i P_{ik} = W_{ik}`. -/
private theorem cv_alpha_P (S : Matrix ι ι ℂ) (i k : ι) :
    scatAlpha S i * scatP S i k = scatW S i k := by
  unfold scatP; rcases (cve_alpha_nonneg S i).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact (le_antisymm (h ▸ cve_W_le_alpha S i k) (cve_W_nonneg S i k)).symm
  · field_simp

/-- `0 ≤ Σ_k P_{ik} x_k ≤ x_*` for `0 ≤ x ≤ x_*`. -/
private theorem cv_P_avg (S : Matrix ι ι ℂ) (i : ι) {x : ι → ℝ} {xs : ℝ}
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ xs) (hxs : 0 ≤ xs) :
    0 ≤ ∑ k, scatP S i k * x k ∧ ∑ k, scatP S i k * x k ≤ xs := by
  have hP : ∀ k, 0 ≤ scatP S i k := fun k => div_nonneg (cve_W_nonneg S i k) (cve_alpha_nonneg S i)
  have h1 : ∑ k, scatP S i k ≤ 1 := by
    unfold scatP; rw [← Finset.sum_div]; exact div_self_le_one _
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hP k) (hx k).1, ?_⟩
  calc ∑ k, scatP S i k * x k ≤ ∑ k, scatP S i k * xs :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k).2 (hP k)
    _ = (∑ k, scatP S i k) * xs := by rw [Finset.sum_mul]
    _ ≤ xs := mul_le_of_le_one_left hxs h1

/-- `0 ≤ Y_j ≤ 3 v_*` and `0 ≤ Z_j ≤ 3 v_*` for `0 ≤ v ≤ v_*`. -/
private theorem cv_YZ_le {S : Matrix ι ι ℂ} {v : ι → ι → ℝ} {vs : ℝ}
    (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs) (j : ι) :
    (0 ≤ clipVar_Y S v j ∧ clipVar_Y S v j ≤ 3 * vs) ∧
      (0 ≤ clipVar_Z S v j ∧ clipVar_Z S v j ≤ 3 * vs) := by
  have hr : ∀ i, 0 ≤ clipVar_row S v i ∧ clipVar_row S v i ≤ vs := fun i =>
    cv_P_avg S i (fun k => hv i k) hvs
  have hc : ∀ k, 0 ≤ clipVar_col S v k ∧ clipVar_col S v k ≤ vs := fun k =>
    cv_P_avg S k (fun i => hv i k) hvs
  have h1 := cv_P_avg S j (x := fun i => clipVar_row S v i + clipVar_col S v i) (xs := 2 * vs)
    (fun i => ⟨add_nonneg (hr i).1 (hc i).1, by linarith [(hr i).2, (hc i).2]⟩) (by linarith)
  have h2 := cv_P_avg S j (x := fun i => ∑ k, scatP S j k * v i k) (xs := vs)
    (fun i => cv_P_avg S j (fun k => hv i k) hvs) hvs
  have h3 := cv_P_avg S j (x := fun i => clipVar_row S v i) (xs := vs) hr hvs
  have e : ∑ i, ∑ k, scatP S j i * scatP S j k * v i k =
      ∑ i, scatP S j i * ∑ k, scatP S j k * v i k := by
    simp only [Finset.mul_sum, mul_assoc]
  unfold clipVar_Y clipVar_Z; rw [e]
  refine ⟨⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [(hr j).1, (hr j).2, (hc j).1, (hc j).2, h3.1, h3.2]

/-- `Σ_j α_j Y_j = 2 d(v) + T_v` and `Σ_j α_j Z_j = 3 d(v)` for symmetric `S`. -/
private theorem cv_YZ_sum {S : Matrix ι ι ℂ} (hsym : Sᵀ = S) (v : ι → ι → ℝ) :
    ∑ j, scatAlpha S j * clipVar_Y S v j = 2 * wEnergy S v + twoDraw S v ∧
      ∑ j, scatAlpha S j * clipVar_Z S v j = 3 * wEnergy S v := by
  have hr : ∑ i, scatAlpha S i * clipVar_row S v i = wEnergy S v := by
    unfold clipVar_row wEnergy; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, cv_alpha_P]
  have hc : ∑ i, scatAlpha S i * clipVar_col S v i = wEnergy S v := by
    unfold clipVar_col wEnergy; simp only [Finset.mul_sum, ← mul_assoc, cv_alpha_P]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [cve_W_symm hsym]
  have hW : ∀ x : ι → ℝ, ∑ j, scatAlpha S j * ∑ i, scatP S j i * x i =
      ∑ i, scatAlpha S i * x i := fun x => by
    simp only [Finset.mul_sum, ← mul_assoc, cv_alpha_P]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [← Finset.sum_mul]; unfold scatAlpha; congr 1
    exact Finset.sum_congr rfl fun k _ => cve_W_symm hsym i k
  unfold clipVar_Y clipVar_Z twoDraw; simp only [mul_add, Finset.sum_add_distrib, hW, hr, hc]
  constructor <;> ring

end Sums

/-- `Σ_{il} |M_{il} B_{il}|² ≤ ϑ⁻² v_* d(v)` for `0 ≤ v ≤ v_*`. -/
private theorem cv_Lm_sum {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ)
    {v : Site N → Site N → ℝ} {vs : ℝ} (hv : ∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) (hvs : 0 ≤ vs)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∑ i, ∑ l, ‖(clipVar_M S v ϑ i l : ℂ) * (S - 1) i l‖ ^ 2 ≤ ϑ⁻¹ ^ 2 * vs * wEnergy S v := by
  have hP : ∀ i k, 0 ≤ scatP S i k := fun i k =>
    div_nonneg (cve_W_nonneg S i k) (cve_alpha_nonneg S i)
  have hM : ∀ i l, |clipVar_M S v ϑ i l| ≤ ϑ⁻¹ * clipVar_row S v i := fun i l => by
    unfold clipVar_M clipVar_row; rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hu := cv_rowU_bounds S ‖siteVec N i - siteVec N k‖ i
    have hφ := cv_phi_bounds ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖
    have hh := cv_h_nonneg S i k
    have hd : 0 < ϑ + rowU S ‖siteVec N i - siteVec N k‖ i +
        wQ (scatW S) i k / (1 + wQ (scatW S) i k) := by linarith
    have h1 : 1 / (ϑ + rowU S ‖siteVec N i - siteVec N k‖ i +
        wQ (scatW S) i k / (1 + wQ (scatW S) i k)) ≤ ϑ⁻¹ := by
      rw [one_div]; exact inv_anti₀ hϑ (by linarith)
    have h2 : |phiR ‖siteVec N i - siteVec N k‖ ‖siteVec N i - siteVec N l‖ -
        rowU S ‖siteVec N i - siteVec N k‖ i| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hP i k) (hv i k).1),
      abs_of_pos (by positivity)]
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.2 hϑ.le)
    have h4 := mul_nonneg (hP i k) (hv i k).1; nlinarith
  unfold wEnergy; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  have hr := cv_P_avg S i (fun k => hv i k) hvs
  have e1 : ∀ l, ‖(clipVar_M S v ϑ i l : ℂ) * (S - 1) i l‖ ^ 2 =
      clipVar_M S v ϑ i l ^ 2 * scatW S i l := fun l => by
    unfold scatW; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [e1]
  have e2 : ∑ k, scatW S i k * v i k = scatAlpha S i * clipVar_row S v i := by
    unfold clipVar_row; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, cv_alpha_P]
  rw [e2]
  calc ∑ l, clipVar_M S v ϑ i l ^ 2 * scatW S i l
      ≤ ∑ l, (ϑ⁻¹ ^ 2 * vs * clipVar_row S v i) * scatW S i l := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (cve_W_nonneg S i l)
        have h := sq_le_sq' (abs_le.1 (hM i l)).1 (abs_le.1 (hM i l)).2
        have h5 : (ϑ⁻¹ * clipVar_row S v i) ^ 2 ≤ ϑ⁻¹ ^ 2 * vs * clipVar_row S v i := by
          have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.2 hr.1)
            (sq_nonneg ϑ⁻¹)
          calc (ϑ⁻¹ * clipVar_row S v i) ^ 2 = ϑ⁻¹ ^ 2 * (clipVar_row S v i * clipVar_row S v i) :=
                by ring
            _ ≤ ϑ⁻¹ ^ 2 * (vs * clipVar_row S v i) := h6
            _ = _ := by ring
        linarith
    _ = ϑ⁻¹ ^ 2 * vs * (scatAlpha S i * clipVar_row S v i) := by
        rw [← Finset.mul_sum]; unfold scatAlpha; ring

/-! ### The square rate of the clipped entropy at one state -/

section Clip

/-- `ℱ` and `ℋ` with the entries `Λ` are measurable in a parameter when the entries of the
state are. -/
private theorem cv_ent_meas {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α]
    {T : α → Matrix (Site N) (Site N) ℂ} (hT : ∀ i k, Measurable fun z => T z i k)
    (v : Site N → Site N → ℝ) (ϑ : ℝ) (S₀ : Matrix (Site N) (Site N) ℂ) :
    Measurable (fun z => clipF (T z) v ϑ) ∧
      Measurable (fun z => entropyHL (T z) v (clipEntry S₀ ϑ)) := by
  have hW : ∀ i k, Measurable fun z => scatW (T z) i k := fun i k => by
    unfold scatW; simp only [Matrix.sub_apply]
    exact ((hT i k).sub measurable_const).norm.pow_const 2
  have hA : ∀ i, Measurable fun z => scatAlpha (T z) i := fun i => by
    unfold scatAlpha; exact Finset.measurable_sum _ fun k _ => hW i k
  have hQ : ∀ i k, Measurable fun z => wQ (scatW (T z)) i k := fun i k => by
    unfold wQ wAlpha; exact (hW i k).div ((hA i).mul (hA k))
  have hU : ∀ R i, Measurable fun z => rowU (T z) R i := fun R i => by
    unfold rowU scatP; exact Finset.measurable_sum _ fun l _ => ((hW i l).div (hA i)).mul_const _
  constructor
  · unfold clipF entropyHL clipEntry clipLam
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    refine ((hW i k).mul_const _).mul ?_
    exact Real.measurable_log.comp (measurable_const.add (((hU _ i).add
      ((hQ i k).div (measurable_const.add (hQ i k)))).div_const _))
  · unfold entropyHL clipEntry clipLam
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => ?_
    refine ((hW i k).mul_const _).mul ?_
    exact Real.measurable_log.comp (measurable_const.add ((measurable_const.add
      ((hQ i k).div (measurable_const.add (hQ i k)))).div_const _))

/-- `0 ≤ ℋ ≤ 4 (log ϑ⁻¹ + log 3) Σ_{ik} v_{ik}` with the entries `Λ`, at a unitary state. -/
private theorem cv_ent_le {N : ℕ} [NeZero N] {T : Matrix (Site N) (Site N) ℂ}
    (hT : T ∈ unitaryGroup (Site N) ℂ) {v : Site N → Site N → ℝ} (hv : ∀ i k, 0 ≤ v i k)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑe : ϑ ≤ Real.exp (-1)) (S₀ : Matrix (Site N) (Site N) ℂ) :
    0 ≤ entropyHL T v (clipEntry S₀ ϑ) ∧
      entropyHL T v (clipEntry S₀ ϑ) ≤ 4 * (Real.log ϑ⁻¹ + Real.log 3) * ∑ i, ∑ k, v i k := by
  have hb := (clipLam_bounds hϑ hϑe).2.1
  have hL : ∀ i k, 0 ≤ clipEntry S₀ ϑ i k (wQ (scatW T) i k) ∧
      clipEntry S₀ ϑ i k (wQ (scatW T) i k) ≤ Real.log ϑ⁻¹ + Real.log 3 := fun i k =>
    hb _ _ (cv_rowU_bounds _ _ _).1 (cv_rowU_bounds _ _ _).2
      (div_nonneg (cve_W_nonneg T i k) (mul_nonneg (cve_alpha_nonneg T i) (cve_alpha_nonneg T k)))
  unfold entropyHL
  constructor
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (cve_W_nonneg T i k) (hv i k)) (hL i k).1
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hW4 : scatW T i k ≤ 4 := (cve_W_le_alpha T i k).trans (cve_alpha_le_four hT i)
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hW4 (hv i k)) (hL i k).2 (hL i k).1
      (mul_nonneg (by norm_num) (hv i k))
    linarith

set_option quotPrecheck false in
/-- The bound of one closure at `j` with closure parameter `p`: four times the mean square of the
linear part `2 Re Σ_{il} M_{il} B̄_{il} U c_{il}` plus
`8 (220 ϑ⁻²)² (2 p α_j Y_j² + (p α_j Z_j)²)`. -/
local notation "cvQ" e:max w:max A:max y:max v:max ϑ:max j:max p:max =>
  (4 * ∫ z, (2 * (∑ i, ∑ k, starRingEnd ℂ ((clipVar_M (Removal.state e w A y) v ϑ i k : ℂ) *
      (Removal.state e w A y - 1) i k) * closeU (closeB0 (Removal.state e w A y) p j)
        (closePhase (copyBeta (Removal.τ e) (Removal.ncp e)) z) *
      closeC (Removal.state e w A y) p j i k).re) ^ 2 ∂(Removal.shift e) +
    8 * (220 / ϑ ^ 2) ^ 2 * (2 * p * scatAlpha (Removal.state e w A y) j *
      clipVar_Y (Removal.state e w A y) v j ^ 2 +
      (p * scatAlpha (Removal.state e w A y) j * clipVar_Z (Removal.state e w A y) v j) ^ 2))

/-- The bound of one closure is nonnegative. -/
private theorem cv_Q_nonneg (e : Removal) (w : e.Ω) (A : Finset (Fin e.m)) (y : Fin e.m → ℝ)
    (v : Site e.N → Site e.N → ℝ) (ϑ : ℝ) (j : Site e.N) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ cvQ e w A y v ϑ j p := by
  have hα := cve_alpha_nonneg (e.state w A y) j
  have := integral_nonneg (μ := e.shift) fun z => sq_nonneg (2 * (∑ i, ∑ k,
    starRingEnd ℂ ((clipVar_M (e.state w A y) v ϑ i k : ℂ) * (e.state w A y - 1) i k) *
      closeU (closeB0 (e.state w A y) p j) (closePhase (copyBeta e.τ e.ncp) z) *
      closeC (e.state w A y) p j i k).re)
  exact add_nonneg (mul_nonneg (by norm_num) this) (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp) hα) (sq_nonneg _))
      (sq_nonneg _)))

/-- One closure: the mean squared jump of `ℱ` is at most twice that of `ℋ` with the entries
frozen at the state before the closure, plus the bound of one closure at the closing site. -/
private theorem cv_close_sq (e : Removal) [h : e.IsRegular] {c₀ : ℝ}
    (hU : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₀ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw e.χ Λ β.toNNReal ≤ 2 * closeAperture b)
    (hχ : IsShiftCutoff e.χ) (hrat : copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀)
    (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ < 1) (hncp : 0 < e.ncp) {w : e.Ω}
    (hw : ∀ x, 0 ≤ e.str w x) {A : Finset (Fin e.m)} {y : Fin e.m → ℝ}
    (hp : ∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (hϑe : ϑ ≤ Real.exp (-1)) {v : Site e.N → Site e.N → ℝ} (hv : ∀ i k, 0 ≤ v i k)
    {a : Fin e.m} (ha : a ∉ A) :
    ∫ z, (clipF (e.state w (insert a A) (Function.update y a z)) v ϑ -
        clipF (e.state w A y) v ϑ) ^ 2 ∂e.shift ≤
      2 * ∫ z, (entropyHL (e.state w (insert a A) (Function.update y a z)) v
          (clipEntry (e.state w A y) ϑ) -
        entropyHL (e.state w A y) v (clipEntry (e.state w A y) ϑ)) ^ 2 ∂e.shift +
      cvQ e w A y v ϑ (e.lab.symm a).1 (copyP e.τ (e.closed A) (e.lab.symm a).1) := by
  have hprob := e.shift_isProb hχ
  have hϑ1 : ϑ ≤ 1 := hϑe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hmz : Measurable fun z : ℝ => ((w, Function.update y a z) : e.Ω × (Fin e.m → ℝ)) :=
    measurable_const.prodMk (measurable_update (a := a) y)
  have hTm : ∀ i k, Measurable fun z => e.state w (insert a A) (Function.update y a z) i k :=
    fun i k => by
      have h2 := (e.state_measurable (insert a A) i k).comp hmz
      simpa only [Function.comp_def] using h2
  obtain ⟨hFm, hHm⟩ := cv_ent_meas hTm v ϑ (e.state w A y)
  have hTu := fun z => e.state_unitary hτ0 hτ1.le hw (insert a A) (Function.update y a z)
  have hHb := fun z => cv_ent_le (hTu z).1 hv hϑ hϑe (e.state w A y)
  rcases hc : e.lab.symm a with ⟨i, k₀⟩; change _ ≤ _ + cvQ e w A y v ϑ i (copyP e.τ (e.closed A) i)
  have hca : (i, k₀) ∉ e.closed A := by
    simp only [Removal.closed, Finset.mem_map_equiv, Equiv.symm_symm]
    rw [← hc, Equiv.apply_symm_apply]; exact ha
  have hins : e.closed (insert a A) = insert (i, k₀) (e.closed A) := by
    simp only [Removal.closed, Finset.map_insert, Equiv.coe_toEmbedding, hc]
  have hupd : ∀ z, (Function.update y a z) ∘ e.lab =
      Function.update (y ∘ e.lab) (i, k₀) z := fun z => by
    rw [Function.update_comp_equiv, hc]
  have hst : ∀ z, e.state w (insert a A) (Function.update y a z) =
      physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.E := fun z => by
    unfold Removal.state; rw [hins, hupd]
  have hP0 : 0 ≤ copyP e.τ (e.closed A) i := by
    have hb : 0 ≤ copyBeta e.τ e.ncp := div_nonneg (by linarith) (Nat.cast_nonneg _)
    exact div_nonneg hb (add_nonneg hτ0 (mul_nonneg hb (Nat.cast_nonneg _)))
  have hQ := cv_Q_nonneg e w A y v ϑ i hP0; simp only [hst] at hFm hHm hTu hHb ⊢
  -- a closure that leaves the state unchanged
  have hzero : (∀ z, physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
      (Function.update (y ∘ e.lab) (i, k₀) z) e.E = e.state w A y) →
      ∫ z, (clipF (physCopyState (e.ham w) (e.str w) e.τ (insert (i, k₀) (e.closed A))
        (Function.update (y ∘ e.lab) (i, k₀) z) e.E) v ϑ - clipF (e.state w A y) v ϑ) ^ 2 ∂e.shift ≤
      2 * ∫ z, (entropyHL (physCopyState (e.ham w) (e.str w) e.τ
          (insert (i, k₀) (e.closed A)) (Function.update (y ∘ e.lab) (i, k₀) z) e.E) v
          (clipEntry (e.state w A y) ϑ) -
        entropyHL (e.state w A y) v (clipEntry (e.state w A y) ϑ)) ^ 2 ∂e.shift +
      cvQ e w A y v ϑ i (copyP e.τ (e.closed A) i) := by
    intro heq
    simp only [heq, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, mul_zero, zero_add]
    exact hQ
  rcases (hw i).eq_or_lt with hσ0 | hσi
  · refine hzero fun z => ?_
    rw [cvi_state_zero e.τ k₀ hσ0.symm, cve_state_update e (w := w) hca y z]
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hn : (1 : ℝ) ≤ openCount (e.closed A) i := by
    have := cvp_openCount_self hca
    exact_mod_cast (show 1 ≤ openCount (e.closed A) i by omega)
  have ht : 0 < copyT e.τ (e.closed A) i := by
    unfold copyT; nlinarith
  by_cases hinv : IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab))
      (physAbsorb (e.str w) e.τ (e.closed A)) e.E 0).det
  swap
  · refine hzero fun z => ?_
    have hH : (e.ham w)ᵀ = e.ham w := h.symm w
    have hinv' : ¬ IsUnit (scatArg (physHam (e.ham w) (e.str w) (e.closed A)
        (Function.update (y ∘ e.lab) (i, k₀) z)) (physAbsorb (e.str w) e.τ (e.closed A))
        e.E 0).det := by
      have h : physHam (e.ham w) (e.str w) (e.closed A) (Function.update (y ∘ e.lab) (i, k₀) z) =
          physHam (e.ham w) (e.str w) (e.closed A) (y ∘ e.lab) :=
        cvi_physHam_congr _ _ fun c' hc' => by
          rw [Function.update_of_ne (fun h : c' = (i, k₀) => hca (h ▸ hc'))]
      rw [h]; exact hinv
    have h1 := cvi_singular_insert hH hw hτ0 hτ1.le k₀ hσi ht _ e.E hinv'
    have hS1 : e.state w A y = 1 := by
      unfold Removal.state physCopyState; exact cvi_scat_singular _ _ _ hinv
    rw [hS1]; exact cvi_scat_singular _ _ _ h1
  have hS := e.state_unitary hτ0 hτ1.le hw A y
  have haf := cve_after e hτ0 hτ1 hncp hw hinv hp hσi hca
  have hp0 : 0 < copyP e.τ (e.closed A) i := div_pos hβ ht
  by_cases hσ : closeRowSigma (e.state w A y) (copyP e.τ (e.closed A) i) i = 0
  · refine hzero fun z => ?_
    rw [(haf z).2, closeNew, cve_aggregate_zero_row (p := copyP e.τ (e.closed A) i) hS.2
      hp0.le (by linarith [hp i]) hσ]
    abel
  simp only [fun z => (haf z).2] at hFm hHm hTu hHb ⊢
  obtain ⟨hb0, -⟩ := cve_b0_lt hS.1 hS.2 hp0 (hp i) hσ
  have hΛ : 0 < e.Astar / e.sig := div_pos h.astar_pos h.sig_pos
  obtain ⟨hUb, hU2⟩ := hU _ _ hβ hΛ hrat _ hb0
  exact cv_jump (ν := e.shift) hS.1 hS.2 hp0 (hp i) hσ hβ (fun z => (hTu z).1)
    (fun z => (hTu z).2) hUb hU2 hϑ hϑ1 hv hHm hHb (cv_ent_le hS.1 hv hϑ hϑe (e.state w A y))

/-- The final count of the constants: `2·Cℓ²v_*(d + T) + 4C'ϑ⁻²v_*d +
8·220²ϑ⁻⁴(6v_*(2d + T) + (9/8)v_*d) ≤ C''ϑ⁻⁴v_*(d + T)` for `ℓ = 3 log ϑ⁻¹ ≤ 3ϑ⁻¹`. -/
private theorem cv_final {C₂ C₃ X L vs d T A1 A2 A3 : ℝ} (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hx : 1 ≤ X) (hL0 : 0 ≤ L) (hLx : L ≤ X) (hvs : 0 ≤ vs) (hd0 : 0 ≤ d) (hT0 : 0 ≤ T)
    (h1 : A1 ≤ C₃ * (3 * L) ^ 2 * vs * (d + T)) (h2 : A2 ≤ 4 * (C₂ * (X ^ 2 * vs * d)))
    (h3 : A3 ≤ 8 * (48400 * X ^ 4) * (6 * vs * (2 * d + T) + 3 / 8 * vs * (3 * d))) :
    2 * A1 + (A2 + A3) ≤ (18 * C₃ + 4 * C₂ + 5420800) * X ^ 4 * vs * (d + T) := by
  have hX1 : 1 ≤ X ^ 2 := one_le_pow₀ hx
  have hX2 : X ^ 2 ≤ X ^ 4 := by
    have := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ X ^ 2)
    calc X ^ 2 = X ^ 2 * 1 := by ring
      _ ≤ X ^ 2 * X ^ 2 := this
      _ = X ^ 4 := by ring
  have hLL : L ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hL0 hLx 2
  have hL2 : (3 * L) ^ 2 ≤ 9 * X ^ 4 := by
    have : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
    linarith
  have hP : 0 ≤ vs * (d + T) := by positivity
  have hP' : 0 ≤ vs * d := by positivity
  have hX4 : 0 ≤ X ^ 4 := by positivity
  have e1 := mul_le_mul_of_nonneg_right hL2 (mul_nonneg hC₃.le hP)
  have e2 := mul_le_mul_of_nonneg_right hX2 (mul_nonneg hC₂.le hP'); have hvT := mul_nonneg hvs hT0
  have e3 := mul_le_mul_of_nonneg_left (by linarith : vs * d ≤ vs * (d + T)) (mul_nonneg hC₂.le hX4)
  have e4 := mul_nonneg hX4 (mul_nonneg hvs hd0); have e5 := mul_nonneg hX4 (mul_nonneg hvs hT0)
  have e6 : C₃ * (3 * L) ^ 2 * vs * (d + T) = (3 * L) ^ 2 * (C₃ * (vs * (d + T))) := by ring
  have e7 : 4 * (C₂ * (X ^ 2 * vs * d)) = 4 * (X ^ 2 * (C₂ * (vs * d))) := by ring
  have e8 : (18 * C₃ + 4 * C₂ + 5420800) * X ^ 4 * vs * (d + T) =
      2 * (9 * X ^ 4 * (C₃ * (vs * (d + T)))) + 4 * (C₂ * X ^ 4 * (vs * (d + T))) +
        5420800 * (X ^ 4 * (vs * d)) + 5420800 * (X ^ 4 * (vs * T)) := by ring
  have e9 : 8 * (48400 * X ^ 4) * (6 * vs * (2 * d + T) + 3 / 8 * vs * (3 * d)) =
      5082000 * (X ^ 4 * (vs * d)) + 2323200 * (X ^ 4 * (vs * T)) := by ring
  rw [e6] at h1; rw [e7] at h2; rw [e9] at h3; rw [e8]; linarith

/-- The bound at one centre: for weights `0 ≤ v ≤ v_*` the squared jump rate of `ℱ` is at most
`C ϑ⁻⁴ v_* (d(v) + T_v)`. -/
private theorem cv_centre {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Removal), e.IsRegular → e.χ = χ → 0 ≤ e.τ →
      e.τ ≤ 1 → copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀ →
    ∀ (w : e.Ω), (∀ x, 0 ≤ e.str w x) → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      (∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) →
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ Real.exp (-1) → ∀ (vs : ℝ) (v : Site e.N → Site e.N → ℝ),
      (∀ i k, 0 ≤ v i k ∧ v i k ≤ vs) →
      clockSqRate (fun _ => e.shift) (fun A' y' _ => clipF (e.state w A' y') v ϑ) A y 0 ≤
        C * ϑ⁻¹ ^ 4 * vs * (wEnergy (e.state w A y) v + twoDraw (e.state w A y) v) := by
  obtain ⟨c₁, hc₁, hUm⟩ := close_U_moments hχ; obtain ⟨c₂, C₂, hc₂, hC₂, hlin⟩ := clock_linear hχ
  obtain ⟨c₃, C₃, hc₃, hC₃, hent⟩ := cve_entropy_var hχ
  refine ⟨min c₁ (min c₂ c₃), 18 * C₃ + 4 * C₂ + 5420800, lt_min hc₁ (lt_min hc₂ hc₃),
    by positivity, ?_⟩
  intro e he hχe hτ0 hτ1 hrat w hw A y hp ϑ hϑ hϑe vs v hv
  have hS := e.state_unitary hτ0 hτ1 hw A y; have hvs : 0 ≤ vs := ((hv 0 0).1).trans (hv 0 0).2
  have hv0 : ∀ i k, 0 ≤ v i k := fun i k => (hv i k).1
  have hϑ1 : ϑ ≤ 1 := hϑe.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hx : 1 ≤ ϑ⁻¹ := by rw [le_inv_comm₀ one_pos hϑ, inv_one]; exact hϑ1
  have hd0 : 0 ≤ wEnergy (e.state w A y) v := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (cve_W_nonneg _ i k) (hv0 i k)
  have hT0 : 0 ≤ twoDraw (e.state w A y) v := by
    unfold twoDraw; refine Finset.sum_nonneg fun j _ => mul_nonneg (cve_alpha_nonneg _ j) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (div_nonneg (cve_W_nonneg _ j i) (cve_alpha_nonneg _ j))
        (div_nonneg (cve_W_nonneg _ j k) (cve_alpha_nonneg _ j))) (hv0 i k)
  have hRHS : 0 ≤ (18 * C₃ + 4 * C₂ + 5420800) * ϑ⁻¹ ^ 4 * vs *
      (wEnergy (e.state w A y) v + twoDraw (e.state w A y) v) := by positivity
  by_cases hβ0 : copyBeta e.τ e.ncp = 0
  · exact (cv_gamma_zero e (hχe ▸ hχ) hβ0 w A y fun S' => clipF S' v ϑ).trans_le hRHS
  have hβ : 0 < copyBeta e.τ e.ncp :=
    lt_of_le_of_ne (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Ne.symm hβ0)
  have hncp : 0 < e.ncp := by
    rcases Nat.eq_zero_or_pos e.ncp with h | h
    · exfalso; apply hβ0; unfold copyBeta; rw [h]; simp
    · exact h
  have hτ1' : e.τ < 1 := by
    by_contra h
    apply hβ0; unfold copyBeta; rw [show e.τ = 1 by linarith]; simp
  have hΛ : 0 < e.Astar / e.sig := div_pos he.astar_pos he.sig_pos
  have hU' : ∀ β Λ : ℝ, 0 < β → 0 < Λ → β / Λ ≤ c₁ → ∀ b : ℂ, ‖b‖ < 1 →
      (∀ z : ℂ, ‖z‖ = 1 → ‖closeU b z‖ ≤ 1 + ‖b‖) ∧
      ∫ y, ‖closeU b (closePhase β y)‖ ^ 2 ∂shiftLaw e.χ Λ β.toNNReal ≤
        2 * closeAperture b := fun β Λ hβ hΛ hr b hb => by
    have h := hUm β Λ hβ hΛ hr b hb; rw [hχe]; exact ⟨h.1, h.2.2.2⟩
  have hcs := fun a (ha : a ∈ Aᶜ) => cv_close_sq e hU' (hχe ▸ hχ)
    (hrat.trans (min_le_left _ _)) hτ0 hτ1' hncp hw (y := y) hp hϑ hϑe hv0 (Finset.mem_compl.1 ha)
  -- the frozen part
  have hlog : 1 ≤ Real.log ϑ⁻¹ := by
    have h := inv_anti₀ hϑ hϑe; rw [Real.exp_neg, inv_inv] at h
    rw [Real.le_log_iff_exp_le (by positivity)]; exact h
  have hE := hent e he hχe hτ0 hτ1 (hrat.trans ((min_le_right _ _).trans (min_le_right _ _)))
    w hw A y hp (3 * Real.log ϑ⁻¹) vs v (clipEntry (e.state w A y) ϑ)
    hv fun i k => (clipLam_bounds hϑ hϑe).1 _ (cv_rowU_bounds _ _ _).1 (cv_rowU_bounds _ _ _).2
  -- the closure parameter fed to the linear bound: `p_j` where a piece is open, else `1/32`
  have hopen : ∀ j, 0 < openCount (e.closed A) j → 0 < copyT e.τ (e.closed A) j := by
    intro j hn; have hn1 : (1 : ℝ) ≤ openCount (e.closed A) j := by exact_mod_cast hn
    unfold copyT; nlinarith
  obtain ⟨q, hqo, hpp, hnp⟩ : ∃ q : Site e.N → ℝ,
      (∀ j, 0 < openCount (e.closed A) j → q j = copyP e.τ (e.closed A) j) ∧
      (∀ j, 0 < q j ∧ q j ≤ 1 / 32) ∧
      (∀ j, (openCount (e.closed A) j : ℝ) * q j ≤ 1) := by
    refine ⟨fun j => if 0 < openCount (e.closed A) j then copyP e.τ (e.closed A) j else 1 / 32,
      fun j hn => by simp only [hn, ite_true], fun j => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs with hn
      · exact ⟨div_pos hβ (hopen j hn), hp j⟩
      · norm_num
    · dsimp only
      split_ifs with hn
      · have ht := hopen j hn
        unfold copyP; rw [mul_div_assoc', div_le_one ht]; unfold copyT; nlinarith
      · rw [Nat.eq_zero_of_not_pos hn]; norm_num
  -- the linear part
  have hL2 := hlin (copyBeta e.τ e.ncp) (e.Astar / e.sig) hβ hΛ
    (hrat.trans ((min_le_right _ _).trans (min_le_left _ _))) (e.state w A y) hS.1 hS.2
    (fun j => openCount (e.closed A) j) q hpp hnp
    (fun i k => (clipVar_M (e.state w A y) v ϑ i k : ℂ) * (e.state w A y - 1) i k)
  have hsh : e.shift = shiftLaw χ (e.Astar / e.sig) (copyBeta e.τ e.ncp).toNNReal := by
    unfold Removal.shift; rw [hχe]
  rw [← hsh] at hL2; have hLm := cv_Lm_sum (e.state w A y) hv hvs hϑ
  -- the remainders
  have hK : ∀ j, (openCount (e.closed A) j : ℝ) * (8 * (220 / ϑ ^ 2) ^ 2 *
      (2 * q j * scatAlpha (e.state w A y) j * clipVar_Y (e.state w A y) v j ^ 2 + (q j *
          scatAlpha (e.state w A y) j * clipVar_Z (e.state w A y) v j) ^ 2)) ≤
      8 * (220 / ϑ ^ 2) ^ 2 * (6 * vs * (scatAlpha (e.state w A y) j *
        clipVar_Y (e.state w A y) v j) + 3 / 8 * vs * (scatAlpha (e.state w A y) j *
          clipVar_Z (e.state w A y) v j)) := by
    intro j; obtain ⟨⟨hY0, hY⟩, ⟨hZ0, hZ⟩⟩ := cv_YZ_le (S := e.state w A y) hv hvs j
    have hα0 := cve_alpha_nonneg (e.state w A y) j; have hα4 := cve_alpha_le_four hS.1 j
    have hn0 : (0 : ℝ) ≤ openCount (e.closed A) j := Nat.cast_nonneg _
    have hc : 0 ≤ 8 * (220 / ϑ ^ 2) ^ 2 := by positivity
    rw [← mul_assoc, mul_comm _ (8 * (220 / ϑ ^ 2) ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc; generalize clipVar_Y (e.state w A y) v j = Y at hY0 hY
    generalize clipVar_Z (e.state w A y) v j = Z at hZ0 hZ
    generalize scatAlpha (e.state w A y) j = α at hα0 hα4; have hnp' := hnp j; have hpp' := hpp j
    generalize q j = p' at hnp' hpp'; generalize (openCount (e.closed A) j : ℝ) = n at hn0 hnp'
    have h1 : n * (2 * p' * α * Y ^ 2) ≤ 2 * α * Y ^ 2 := by
      have := mul_le_mul_of_nonneg_right hnp' (by positivity : 0 ≤ 2 * α * Y ^ 2); nlinarith
    have h2 : n * (p' * α * Z) ^ 2 ≤ 1 / 32 * (α * Z) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_right hnp' (mul_nonneg hpp'.1.le (sq_nonneg (α * Z)))
      have h4 := mul_le_mul_of_nonneg_right hpp'.2 (sq_nonneg (α * Z)); nlinarith
    have h5 : α * Y ^ 2 ≤ 3 * vs * (α * Y) := by
      have := mul_le_mul_of_nonneg_left hY (mul_nonneg hα0 hY0); nlinarith
    have h6 : (α * Z) ^ 2 ≤ 12 * vs * (α * Z) := by
      have := mul_le_mul hα4 hZ hZ0 (by norm_num)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hα0 hZ0); nlinarith
    nlinarith
  obtain ⟨hYs, hZs⟩ := cv_YZ_sum hS.2 v
  have hsum : ∑ a ∈ Aᶜ, cvQ e w A y v ϑ (e.lab.symm a).1 (copyP e.τ (e.closed A) (e.lab.symm a).1) =
      ∑ j, (openCount (e.closed A) j : ℝ) * cvQ e w A y v ϑ j (q j) := by
    refine (cve_fiber_sum e A fun i => cvQ e w A y v ϑ i (copyP e.τ (e.closed A) i)).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rcases Nat.eq_zero_or_pos (openCount (e.closed A) j) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul, zero_mul]
    · rw [hqo j h0]
  unfold clockSqRate at hE ⊢
  calc ∑ a ∈ Aᶜ, ∫ z, (clipF (e.state w (insert a A) (Function.update y a z)) v ϑ -
        clipF (e.state w A y) v ϑ) ^ 2 ∂e.shift
      ≤ ∑ a ∈ Aᶜ, (2 * ∫ z, (entropyHL (e.state w (insert a A) (Function.update y a z)) v
          (clipEntry (e.state w A y) ϑ) -
          entropyHL (e.state w A y) v (clipEntry (e.state w A y) ϑ)) ^ 2 ∂e.shift +
        cvQ e w A y v ϑ (e.lab.symm a).1 (copyP e.τ (e.closed A) (e.lab.symm a).1)) :=
        Finset.sum_le_sum hcs
    _ = 2 * ∑ a ∈ Aᶜ, ∫ z, (entropyHL (e.state w (insert a A) (Function.update y a z)) v
          (clipEntry (e.state w A y) ϑ) -
          entropyHL (e.state w A y) v (clipEntry (e.state w A y) ϑ)) ^ 2 ∂e.shift +
        ∑ j, (openCount (e.closed A) j : ℝ) * cvQ e w A y v ϑ j (q j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    _ ≤ _ := by
        have hlin' : ∑ j, (openCount (e.closed A) j : ℝ) * (4 * ∫ z, (2 * (∑ i, ∑ k,
            starRingEnd ℂ ((clipVar_M (e.state w A y) v ϑ i k : ℂ) * (e.state w A y - 1) i k) *
              closeU (closeB0 (e.state w A y) (q j) j) (closePhase (copyBeta e.τ e.ncp) z) *
              closeC (e.state w A y) (q j) j i k).re) ^ 2 ∂e.shift) ≤
            4 * (C₂ * (ϑ⁻¹ ^ 2 * vs * wEnergy (e.state w A y) v)) := by
          calc _ = 4 * ∑ j, (openCount (e.closed A) j : ℝ) * ∫ z, (2 * (∑ i, ∑ k,
                starRingEnd ℂ ((clipVar_M (e.state w A y) v ϑ i k : ℂ) * (e.state w A y - 1) i k) *
                  closeU (closeB0 (e.state w A y) (q j) j) (closePhase (copyBeta e.τ e.ncp) z) *
                  closeC (e.state w A y) (q j) j i k).re) ^ 2 ∂e.shift := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hL2.trans (mul_le_mul_of_nonneg_left hLm hC₂.le))
                (by norm_num)
        have hK' := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hK j
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hYs,
          hZs] at hK'
        have hc2 : (220 / ϑ ^ 2) ^ 2 = 48400 * ϑ⁻¹ ^ 4 := by field_simp; norm_num
        rw [hc2] at hK'; rw [hc2]; have hL0 : 0 ≤ Real.log ϑ⁻¹ := by linarith
        have hLx : Real.log ϑ⁻¹ ≤ ϑ⁻¹ := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ϑ⁻¹)]
        refine le_trans (le_of_eq ?_) (cv_final hC₂ hC₃ hx hL0 hLx hvs hd0 hT0 hE hlin' hK')
        rw [← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring

end Clip

/-! ### The weights and the centre integral -/

/-- `(cos a − cos b)² + (sin a − sin b)² = (cos(a − b) − 1)² + sin²(a − b)`. -/
private theorem cv_chord_pair (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (Real.cos (a - b) - 1) ^ 2 + Real.sin (a - b) ^ 2 := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (1 - (Real.sin b ^ 2 + Real.cos b ^ 2)) * Real.sin_sq_add_cos_sq a

/-- `λ_R(z − a) = λ_R(z, a)` on the continuous torus. -/
private theorem cv_stageG_sub (N : ℕ) (R : ℝ) (z a : ℝ × ℝ) :
    stageG N R (z - a) = sphereLam N R z a := by
  have h : ‖chordVec N (z - a) - chordVec N 0‖ ^ 2 = ‖chordVec N z - chordVec N a‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, chordVec]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, Matrix.head_cons,
      Matrix.tail_cons]
    rw [show 2 * Real.pi * (z.1 - a.1) / N = 2 * Real.pi * z.1 / N - 2 * Real.pi * a.1 / N by
      ring, show 2 * Real.pi * (z.2 - a.2) / N = 2 * Real.pi * z.2 / N - 2 * Real.pi * a.2 / N by
      ring]
    linear_combination -((N : ℝ) / Real.pi) ^ 2 *
        cv_chord_pair (2 * Real.pi * z.1 / N) (2 * Real.pi * a.1 / N) -
      ((N : ℝ) / Real.pi) ^ 2 * cv_chord_pair (2 * Real.pi * z.2 / N) (2 * Real.pi * a.2 / N)
  unfold stageG sphereLam lamRaw; rw [h]

/-- `g = λ_{L₀} ∗ π` is a torus density with `‖g‖_∞ ≤ 64 L₀⁻²` for `0 < L₀ ≤ N`. -/
private theorem cv_clipG {N : ℕ} [NeZero N] {L₀ : ℝ} (hL : 0 < L₀) (hLN : L₀ ≤ N)
    {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] : TorusDensity N 64 L₀ (clipG N L₀ π) := by
  have hg := stageG_density N hL hLN
  have hb : ∀ z, ‖stageG N L₀ z‖ ≤ 64 / L₀ ^ 2 := fun z => by
    rw [Real.norm_of_nonneg (hg.nonneg z)]; exact hg.le z
  have hm2 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => stageG N L₀ (p.1 - p.2) :=
    hg.meas.comp (measurable_fst.sub measurable_snd)
  have hI : ∀ z, Integrable (fun a => stageG N L₀ (z - a)) π := fun z =>
    Integrable.of_bound (hg.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      _ (ae_of_all _ fun a => hb _)
  have hsub : torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
  have hfin : IsFiniteMeasure (volume.restrict (torusBox N)) :=
    isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top))
  refine ⟨hm2.stronglyMeasurable.integral_prod_right'.measurable,
    fun z => integral_nonneg fun a => hg.nonneg _, fun z => ?_, fun z => ?_, ?_⟩
  · calc ∫ a, stageG N L₀ (z - a) ∂π ≤ ∫ _a, 64 / L₀ ^ 2 ∂π :=
          integral_mono (hI z) (integrable_const _) fun a => hg.le _
      _ = 64 / L₀ ^ 2 := by simp
  · unfold clipG
    constructor <;> refine integral_congr_ae (ae_of_all _ fun a => ?_)
    · beta_reduce
      rw [show z + ((N : ℝ), 0) - a = z - a + ((N : ℝ), 0) by abel]; exact (hg.periodic _).1
    · beta_reduce
      rw [show z + (0, (N : ℝ)) - a = z - a + (0, (N : ℝ)) by abel]; exact (hg.periodic _).2
  · unfold clipG
    rw [integral_integral_swap (Integrable.of_bound hm2.aestronglyMeasurable (64 / L₀ ^ 2)
      (ae_of_all _ fun p => hb _))]
    simp_rw [cv_stageG_sub]; simp [sphereLam_integral N hL]

/-- The weights `v = clipV` at the kernel `g_i = G_{m+1}(·, i)`: `0 ≤ v ≤ 32Δ`,
`v_{ii} = 0`, and `∫_y v_{ik} ≤ r_{ik}²` with `v_{ik}` integrable in the centre. -/
private theorem cv_weights {N m : ℕ} [NeZero N] {L₀ : ℝ} {π : Measure (ℝ × ℝ)}
    [hπ : IsProbabilityMeasure π] (hmL : (2 : ℝ) ^ m ≤ L₀) (hLN : L₀ ≤ N) {β : ℝ}
    {b ψ : ℝ → ℝ} {s Δ : ℝ} (hψ : IsLogLip β ψ)
    (hΔ : ∀ r, 0 < r → ψ (Real.logb 2 r - b s) * min 1 (r / 2 ^ m) ≤ Δ) (yc : ℝ × ℝ) :
    let G : ℝ × ℝ → Site N → ℝ := fun yc i => gKer N (m + 1) (clipG N L₀ π) yc (siteEmb i)
    (∀ i k, 0 ≤ clipV ψ b G L₀ s yc i k ∧ clipV ψ b G L₀ s yc i k ≤ 32 * Δ) ∧
      (∀ i, clipV ψ b G L₀ s yc i i = 0) ∧
      (∀ i k, Integrable (fun y => clipV ψ b G L₀ s y i k) (volume.restrict (torusBox N)) ∧
        ∫ y in torusBox N, clipV ψ b G L₀ s y i k ≤ ‖siteVec N i - siteVec N k‖ ^ 2) := by
  intro G; have hR : (0 : ℝ) < 2 ^ m := by positivity
  have hK : IsSpreadKernel N 15 (2 ^ m) G :=
    isSpreadKernel_gKer (hmL.trans hLN) (cv_clipG (hR.trans_le hmL) hLN (π := π))
  obtain ⟨C₅, -, hspr⟩ := clipV_spread; have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hψ.pos x).le
  have hΔ0 : 0 ≤ Δ := le_trans (mul_nonneg (hψ0 _) (le_min zero_le_one
    (div_nonneg zero_le_one hR.le))) (hΔ 1 one_pos)
  refine ⟨fun i k => ?_, fun i => by simp [clipV, profU], fun i k => ?_⟩
  · unfold clipV profU
    split_ifs with h1 h2
    · refine ⟨mul_nonneg (hK.nonneg yc i) (mul_nonneg (sq_nonneg _) (hψ0 _)), ?_⟩
      generalize hr : ‖siteVec N i - siteVec N k‖ = r at h1 h2 ⊢; have hΔr := hΔ r h2
      by_cases hrm : r < 2 ^ m
      · rw [min_eq_right ((div_le_one hR).2 hrm.le)] at hΔr
        have hq : r / 2 ^ m * (r / 2 ^ m) ≤ r / 2 ^ m :=
          mul_le_of_le_one_left (by positivity) ((div_le_one hR).2 hrm.le)
        have hG := hK.le yc i
        have e : 15 / (2 ^ m) ^ 2 * (r ^ 2 * ψ (Real.logb 2 r - b s)) =
            15 * (r / 2 ^ m * (r / 2 ^ m) * ψ (Real.logb 2 r - b s)) := by
          field_simp
        have h3 := mul_le_mul_of_nonneg_right hG
          (mul_nonneg (sq_nonneg r) (hψ0 (Real.logb 2 r - b s)))
        have h4 := mul_le_mul_of_nonneg_right hq (hψ0 (Real.logb 2 r - b s))
        have h5 : 0 ≤ ψ (Real.logb 2 r - b s) * (r / 2 ^ m) := mul_nonneg (hψ0 _) (by positivity)
        nlinarith
      · rw [min_eq_left ((one_le_div hR).2 (not_lt.1 hrm)), mul_one] at hΔr
        have hc := hψ.pos (Real.logb 2 r - b s); have hc1 := hψ.le_one (Real.logb 2 r - b s)
        have h := (hspr N m L₀ π hπ hmL hLN (Real.log 2 / 4) (fun _ => ψ (Real.logb 2 r - b s))
          b s (ψ (Real.logb 2 r - b s)) (by positivity) le_rfl
          ⟨fun _ => hc, fun _ => hc1, fun u v => by
            simp only [sub_self, abs_zero]
            exact mul_nonneg (by have := Real.log_pos one_lt_two; positivity) (abs_nonneg _)⟩
          (fun t _ => mul_le_of_le_one_right hc.le (min_le_left _ _))).2.2.1 yc i k
        simp only [clipV, profU, hr, h1, h2, ite_true] at h; linarith
    · simp only [mul_zero]; exact ⟨le_rfl, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
  · have hGi : Integrable (fun y => G y i) (volume.restrict (torusBox N)) :=
      Integrable.of_integral_ne_zero (by rw [hK.mass i]; exact one_ne_zero)
    have hw : profU ψ (b s) ‖siteVec N i - siteVec N k‖ ≤ ‖siteVec N i - siteVec N k‖ ^ 2 := by
      unfold profU; split_ifs
      · exact mul_le_of_le_one_right (sq_nonneg _) (hψ.le_one _)
      · exact sq_nonneg _
    unfold clipV; split_ifs
    · refine ⟨hGi.mul_const _, ?_⟩
      rw [integral_mul_const, hK.mass i, one_mul]; exact hw
    · exact ⟨integrable_zero _ _ _, by simp⟩


/-- `Σ_{ik} P_{ji} P_{jk} r_{ik}² ≤ 4 Σ_i P_{ji} r_{ji}²`, from `r_{ik}² ≤ 2(r_{ji}² + r_{jk}²)`. -/
private theorem cv_tri {N : ℕ} [NeZero N] (S : Matrix (Site N) (Site N) ℂ) (j : Site N) :
    ∑ i, ∑ k, scatP S j i * scatP S j k * ‖siteVec N i - siteVec N k‖ ^ 2 ≤
      4 * ∑ i, scatP S j i * ‖siteVec N j - siteVec N i‖ ^ 2 := by
  have hP : ∀ k, 0 ≤ scatP S j k := fun k => div_nonneg (cve_W_nonneg S j k) (cve_alpha_nonneg S j)
  have hP1 := (cv_P_avg S j (x := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) zero_le_one).2
  simp only [mul_one] at hP1
  have htri : ∀ i k, ‖siteVec N i - siteVec N k‖ ^ 2 ≤
      2 * ‖siteVec N j - siteVec N i‖ ^ 2 + 2 * ‖siteVec N j - siteVec N k‖ ^ 2 := fun i k => by
    have h := norm_sub_le_norm_sub_add_norm_sub (siteVec N i) (siteVec N j) (siteVec N k)
    rw [norm_sub_rev (siteVec N i) (siteVec N j)] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖siteVec N j - siteVec N i‖ - ‖siteVec N j - siteVec N k‖)]
  have hA : 0 ≤ ∑ i, scatP S j i * ‖siteVec N j - siteVec N i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (sq_nonneg _)
  calc ∑ i, ∑ k, scatP S j i * scatP S j k * ‖siteVec N i - siteVec N k‖ ^ 2
      ≤ ∑ i, ∑ k, (2 * ((scatP S j i * ‖siteVec N j - siteVec N i‖ ^ 2) * scatP S j k) +
          2 * (scatP S j i * (scatP S j k * ‖siteVec N j - siteVec N k‖ ^ 2))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
          have := mul_le_mul_of_nonneg_left (htri i k) (mul_nonneg (hP i) (hP k)); linarith
    _ = 2 * ((∑ i, scatP S j i * ‖siteVec N j - siteVec N i‖ ^ 2) * ∑ k, scatP S j k) +
          2 * ((∑ i, scatP S j i) * ∑ k, scatP S j k * ‖siteVec N j - siteVec N k‖ ^ 2) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hP1 hA]

/-- The centre integral: `∫_y (d(v) + T_v) ≤ 5 d` when `∫_y v_{ik} ≤ r_{ik}²`. -/
private theorem cv_int {N : ℕ} [NeZero N] {S : Matrix (Site N) (Site N) ℂ}
    {V : ℝ × ℝ → Site N → Site N → ℝ}
    (hI : ∀ i k, Integrable (fun y => V y i k) (volume.restrict (torusBox N)))
    (hV : ∀ i k, ∫ y in torusBox N, V y i k ≤ ‖siteVec N i - siteVec N k‖ ^ 2) :
    Integrable (fun y => wEnergy S (V y) + twoDraw S (V y)) (volume.restrict (torusBox N)) ∧
      ∫ y in torusBox N, (wEnergy S (V y) + twoDraw S (V y)) ≤ 5 * transEnergy S := by
  have hIk : ∀ (c : Site N → Site N → ℝ) i, Integrable (fun y => ∑ k, c i k * V y i k)
      (volume.restrict (torusBox N)) := fun c i =>
    integrable_finsetSum _ fun k _ => (hI i k).const_mul _
  have hId : Integrable (fun y => wEnergy S (V y)) (volume.restrict (torusBox N)) :=
    integrable_finsetSum _ fun i _ => hIk (scatW S) i
  have hIT : ∀ j, Integrable (fun y => ∑ i, ∑ k, scatP S j i * scatP S j k * V y i k)
      (volume.restrict (torusBox N)) := fun j =>
    integrable_finsetSum _ fun i _ => hIk (fun i k => scatP S j i * scatP S j k) i
  have hIT' : Integrable (fun y => twoDraw S (V y)) (volume.restrict (torusBox N)) :=
    integrable_finsetSum _ fun j _ => (hIT j).const_mul _
  have hsk : ∀ (c : Site N → Site N → ℝ) i, (∀ k, 0 ≤ c i k) →
      ∫ y in torusBox N, ∑ k, c i k * V y i k ≤ ∑ k, c i k * ‖siteVec N i - siteVec N k‖ ^ 2 :=
    fun c i hc => by
      rw [integral_finsetSum _ fun k _ => (hI i k).const_mul _]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hV i k) (hc k)
  refine ⟨hId.add hIT', ?_⟩; rw [integral_add hId hIT']
  have hd : ∫ y in torusBox N, wEnergy S (V y) ≤ transEnergy S := by
    unfold wEnergy transEnergy; rw [integral_finsetSum _ fun i _ => hIk (scatW S) i]
    refine Finset.sum_le_sum fun i _ => (hsk (scatW S) i fun k => cve_W_nonneg S i k).trans ?_
    exact le_of_eq (Finset.sum_congr rfl fun k _ => by rw [siteVec_dist_sq]; rfl)
  have hT : ∫ y in torusBox N, twoDraw S (V y) ≤ 4 * transEnergy S := by
    unfold twoDraw; rw [integral_finsetSum _ fun j _ => (hIT j).const_mul _]
    calc ∑ j, ∫ y in torusBox N, scatAlpha S j * ∑ i, ∑ k, scatP S j i * scatP S j k * V y i k
        ≤ ∑ j, scatAlpha S j * (4 * ∑ i, scatP S j i * ‖siteVec N j - siteVec N i‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_; rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (cve_alpha_nonneg S j)
          rw [integral_finsetSum _ fun i _ => hIk (fun i k => scatP S j i * scatP S j k) i]
          refine le_trans (Finset.sum_le_sum fun i _ => hsk (fun i k => scatP S j i *
            scatP S j k) i fun k => mul_nonneg (div_nonneg (cve_W_nonneg S j i)
              (cve_alpha_nonneg S j)) (div_nonneg (cve_W_nonneg S j k) (cve_alpha_nonneg S j)))
            (cv_tri S j)
      _ = 4 * transEnergy S := by
          unfold transEnergy; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := cv_alpha_P S j i; unfold scatW at h; rw [siteVec_dist_sq, ← h]; ring
  linarith


/-- The square rate of the clipped entropy. -/
theorem clip_var {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ (e : Removal), e.IsRegular → e.χ = χ → 0 ≤ e.τ →
      e.τ ≤ 1 → copyBeta e.τ e.ncp / (e.Astar / e.sig) ≤ c₀ →
    ∀ (w : e.Ω), (∀ x, 0 ≤ e.str w x) → ∀ (A : Finset (Fin e.m)) (y : Fin e.m → ℝ),
      (∀ i, copyP e.τ (e.closed A) i ≤ 1 / 32) →
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ Real.exp (-1) →
    ∀ (m : ℕ) (L₀ : ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure π → (2 : ℝ) ^ m ≤ L₀ →
      L₀ ≤ e.N →
    ∀ (β : ℝ) (b ψ : ℝ → ℝ) (s Δ : ℝ), IsLogLip β ψ →
      (∀ r, 0 < r → ψ (Real.logb 2 r - b s) * min 1 (r / 2 ^ m) ≤ Δ) →
      let G : ℝ × ℝ → Site e.N → ℝ := fun yc i =>
        gKer e.N (m + 1) (clipG e.N L₀ π) yc (siteEmb i)
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ yc in torusBox e.N, clockSqRate (fun _ => e.shift)
          (fun A' y' _ => clipF (e.state w A' y') (clipV ψ b G L₀ s yc) ϑ) A y 0 ≤
        C * ϑ⁻¹ ^ 4 * Δ * (((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.state w A y)) := by
  obtain ⟨c₀, C, hc₀, hC, hcen⟩ := cv_centre hχ; refine ⟨c₀, 160 * C, hc₀, by positivity, ?_⟩
  intro e he hχe hτ0 hτ1 hrat w hw A y hp ϑ hϑ hϑe m L₀ π hπ hmL hLN β b ψ s Δ hψ hΔ G
  have hW := fun yc => cv_weights (π := π) hmL hLN hψ hΔ yc
  have hΔ0 : 0 ≤ Δ := le_trans (mul_nonneg (hψ.pos _).le (le_min zero_le_one
    (div_nonneg zero_le_one (by positivity)))) (hΔ 1 one_pos)
  have hpt : ∀ yc, clockSqRate (fun _ => e.shift)
      (fun A' y' _ => clipF (e.state w A' y') (clipV ψ b G L₀ s yc) ϑ) A y 0 ≤
      C * ϑ⁻¹ ^ 4 * (32 * Δ) * (wEnergy (e.state w A y) (clipV ψ b G L₀ s yc) +
        twoDraw (e.state w A y) (clipV ψ b G L₀ s yc)) := fun yc =>
    hcen e he hχe hτ0 hτ1 hrat w hw A y hp ϑ hϑ hϑe (32 * Δ) _ (hW yc).1
  obtain ⟨hI, hint⟩ := cv_int (S := e.state w A y) (V := fun yc => clipV ψ b G L₀ s yc)
    (fun i k => ((hW 0).2.2 i k).1) (fun i k => ((hW 0).2.2 i k).2)
  have hK0 : 0 ≤ C * ϑ⁻¹ ^ 4 * (32 * Δ) := by positivity
  have hN0 : (0 : ℝ) ≤ ((e.N : ℝ) ^ 2)⁻¹ := by positivity
  calc ((e.N : ℝ) ^ 2)⁻¹ * ∫ yc in torusBox e.N, clockSqRate (fun _ => e.shift)
        (fun A' y' _ => clipF (e.state w A' y') (clipV ψ b G L₀ s yc) ϑ) A y 0
      ≤ ((e.N : ℝ) ^ 2)⁻¹ * ∫ yc in torusBox e.N, C * ϑ⁻¹ ^ 4 * (32 * Δ) *
          (wEnergy (e.state w A y) (clipV ψ b G L₀ s yc) +
            twoDraw (e.state w A y) (clipV ψ b G L₀ s yc)) := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun yc => ?_)
          (hI.const_mul _) (ae_of_all _ hpt)) hN0
        exact Finset.sum_nonneg fun a _ => integral_nonneg fun z => sq_nonneg _
    _ ≤ ((e.N : ℝ) ^ 2)⁻¹ * (C * ϑ⁻¹ ^ 4 * (32 * Δ) * (5 * transEnergy (e.state w A y))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint hK0) hN0
    _ = 160 * C * ϑ⁻¹ ^ 4 * Δ * (((e.N : ℝ) ^ 2)⁻¹ * transEnergy (e.state w A y)) := by ring

end AndersonEdge
