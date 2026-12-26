module

public import AndersonEdge.Restart.Scale
public import AndersonEdge.Returns.FormConj

/-!
# Exponential decay of the physical kernels

§22.3 [sub:restart-5]: the decay (22.7) [eq:G40] of the kernel at a state with elapsed time `i`,
from the form bound (22.3) [eq:G29], and the same decay at the height of a unit-height kernel.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The decay of (22.7) [eq:G40] with one parameter `b`:
`|G(x, y)| ≤ e^b exp(−e^{−b}r(x, y))`, `r` the scaled distance. -/
def ExpKernel (h b : ℝ) (G : Matrix (Site l) (Site l) ℂ) : Prop :=
  ∀ x y, ‖G x y‖ ≤ Real.exp b * Real.exp (-(Real.exp (-b) * (h * torusDist x y)))

omit [NeZero l] in
/-- A kernel with size `A ≤ e^b` and slope `s ≥ e^{−b}` in the scaled distance has the decay with
parameter `b`. -/
private lemma decay_of_le {h b A s : ℝ} (hh : 0 ≤ h) (hA : A ≤ Real.exp b)
    (hs : Real.exp (-b) ≤ s) {G : Matrix (Site l) (Site l) ℂ}
    (hG : ∀ x y, ‖G x y‖ ≤ A * Real.exp (-(s * (h * torusDist x y)))) : ExpKernel h b G := by
  intro x y
  have hr : 0 ≤ h * (torusDist x y : ℝ) := by positivity
  refine (hG x y).trans (mul_le_mul hA (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right hs hr

/-- The decay weakens as the parameter grows. -/
theorem ExpKernel.mono {l : ℕ} [NeZero l] {h b b' : ℝ} (hh : 0 ≤ h) (hb : b ≤ b')
    {G : Matrix (Site l) (Site l) ℂ} (hG : ExpKernel h b G) : ExpKernel h b' G :=
  decay_of_le hh (Real.exp_le_exp.2 hb) (Real.exp_le_exp.2 (neg_le_neg hb)) hG

omit [NeZero l] in
/-- The two definitions of the torus distance agree. -/
private lemma decay_dist (x y : Site l) : torusDist x y = Anderson2D.torusDist x y := rfl

/-- The form bound of (22.3) [eq:G29] is monotone in the scale. -/
private lemma decay_form_mono {κ κ' : ℝ} (h : κ ≤ κ') {Z : Site l → ℝ} (hZ : PotForm κ Z) :
    PotForm κ' Z := fun f =>
  (hZ f).trans (add_le_add_right (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)

/-- The zero potential satisfies every form bound with a nonnegative scale. -/
private lemma decay_form_zero {κ : ℝ} (h : 0 ≤ κ) : PotForm κ (fun _ : Site l => 0) :=
  edgeDefs_potForm_of_le fun _ => by rwa [abs_zero]

omit [NeZero l] in
/-- The logarithmic factor of the kernel bound at the scale `mh²` is at most `17um`. -/
private lemma decay_log_le {u h E m : ℝ} (hs : RestartScale l u h E) (hm : 1 ≤ m) :
    1 + |Real.log (m * h ^ 2)| + 1 / ((l : ℝ) ^ 2 * (m * h ^ 2)) ≤ 17 * (u * m) := by
  obtain ⟨hu, ⟨h0, h1⟩, hside, hlog, -⟩ := hs
  have hm0 : 0 < m := by linarith
  have e : Real.log (m * h ^ 2) = Real.log m - 2 * Real.log (1 / h) := by
    rw [Real.log_mul hm0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have hm1 : 0 ≤ Real.log m := Real.log_nonneg hm
  have hm2 : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hm0
  have hh1 : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((one_le_div h0).2 h1)
  have a1 : |Real.log (m * h ^ 2)| ≤ m - 1 + (16 * u - 2) := by
    rw [e, abs_le]
    constructor <;> linarith
  have a2 : 1 / ((l : ℝ) ^ 2 * (m * h ^ 2)) ≤ 1 := by
    have h4 : 1 ≤ (h * l) ^ 2 := one_le_pow₀ (by linarith)
    have h5 : 1 ≤ (l : ℝ) ^ 2 * (m * h ^ 2) := by
      calc (1 : ℝ) ≤ (h * l) ^ 2 * m := one_le_mul_of_one_le_of_one_le h4 hm
        _ = (l : ℝ) ^ 2 * (m * h ^ 2) := by ring
    exact div_le_one_of_le₀ h5 (by linarith)
  have a3 : m ≤ u * m := le_mul_of_one_le_left hm0.le hu
  have a4 : u ≤ u * m := le_mul_of_one_le_right (by linarith) hm
  linarith

/-- The decay by real exponential conjugation with all constants collected in one summand `S` of
the parameter. The logarithms of `K`, `Λ`, `u` and `1/η` enter with the coefficients `2`, `2`, `1`
and `1`. -/
private lemma decay_collected : ∃ S : ℝ, 1 ≤ S ∧ ∀ (l : ℕ) [NeZero l] (u h E K Lam η : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → 1 ≤ K → 1 ≤ Lam → 0 < η → η ≤ 1 →
    PotForm (K * h ^ 2) Z → (∀ x, |(ζ x).re| ≤ Lam * h ^ 2) → (∀ x, η * h ^ 2 ≤ (ζ x).im) →
    IsUnit (fieldPencil (respHam Z) E 1 ζ).det ∧
      ∀ b, S + 2 * (Real.log K + Real.log Lam) + Real.log u + Real.log (1 / η) ≤ b →
        ExpKernel h b (unitG E ζ Z) := by
  obtain ⟨c, _, hc, -, H⟩ := formConj_kernel
  obtain ⟨c', C', hc', -, H'⟩ := formConj_kernel_sharp
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (min c c') 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max C' 1 := ⟨_, rfl⟩
  have c0 : 0 < c₀ := hc₀ ▸ lt_min (lt_min hc hc') one_pos
  have c1 : c₀ ≤ 1 := hc₀ ▸ min_le_right _ _
  have cc : c₀ ≤ c := hc₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have cc' : c₀ ≤ c' := hc₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have C1 : 1 ≤ C₁ := hC₁ ▸ le_max_right _ _
  have CC : C' ≤ C₁ := hC₁ ▸ le_max_left _ _
  have ci : 0 < 1 / c₀ := one_div_pos.2 c0
  refine ⟨17 * C₁ + 1 / c₀, by linarith, ?_⟩
  intro l _ u h E K Lam η Z ζ hs hK hΛ hη hη1 hZ hre him
  obtain ⟨hu, ⟨h0, h1⟩, -, -, hE, hE4⟩ := id hs
  have hu0 : 0 < u := by linarith
  have hK0 : 0 < K := by linarith
  have hΛ0 : 0 < Lam := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = K * Lam := ⟨_, rfl⟩
  have hKm : K ≤ m := hm ▸ le_mul_of_one_le_right hK0.le hΛ
  have hΛm : Lam ≤ m := hm ▸ le_mul_of_one_le_left hΛ0.le hK
  have hm1 : 1 ≤ m := hK.trans hKm
  have hm0 : 0 < m := by linarith
  have h2 : 0 < h ^ 2 := by positivity
  have hκ : 0 < m * h ^ 2 := by positivity
  have ha : 0 < η * h ^ 2 := by positivity
  have haκ : η * h ^ 2 ≤ m * h ^ 2 := mul_le_mul_of_nonneg_right (hη1.trans hm1) h2.le
  obtain ⟨q, hq⟩ : ∃ q, q = c₀ * (η / m) * h := ⟨_, rfl⟩
  have hηm : η / m ≤ 1 := div_le_one_of_le₀ (hη1.trans hm1) hm0.le
  have hηm0 : 0 < η / m := div_pos hη hm0
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq]
    exact (mul_le_of_le_one_left h0.le ((mul_le_of_le_one_left hηm0.le c1).trans hηm)).trans h1
  -- both smallness conditions on the slope, for the constant `c₀`
  have hsq : Real.sqrt (m * h ^ 2) ≤ m * h := by
    rw [Real.sqrt_le_left (by positivity), mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hm1 two_ne_zero) h2.le
  have s1 : q * Real.sqrt (m * h ^ 2) ≤ c₀ * (η * h ^ 2) := by
    calc q * Real.sqrt (m * h ^ 2) ≤ q * (m * h) := mul_le_mul_of_nonneg_left hsq hq0
      _ = c₀ * (η * h ^ 2) := by rw [hq]; field_simp
  have s2 : q * 1 * (m * h ^ 2) ≤ c₀ * (η * h ^ 2) := by
    calc q * 1 * (m * h ^ 2) = c₀ * (η * h ^ 2) * h := by rw [hq]; field_simp
      _ ≤ c₀ * (η * h ^ 2) := mul_le_of_le_one_right (by positivity) h1
  have w : ∀ {t}, c₀ ≤ t → c₀ * (η * h ^ 2) ≤ t * (η * h ^ 2) := fun ht =>
    mul_le_mul_of_nonneg_right ht ha.le
  have hEκ : 4 - m * h ^ 2 ≤ E := by
    have : h ^ 2 ≤ m * h ^ 2 := le_mul_of_one_le_left h2.le hm1
    linarith
  have hZ' : PotForm (m * h ^ 2) Z := decay_form_mono (mul_le_mul_of_nonneg_right hKm h2.le) hZ
  have hB : OpNormLe (0 : Matrix (Site l) (Site l) ℂ) (m * h ^ 2) := fun f => by
    simp only [zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  have hBs : RealSym (0 : Matrix (Site l) (Site l) ℂ) :=
    ⟨isHermitian_zero, fun _ _ => Complex.zero_im⟩
  have hre' : ∀ x, |(ζ x).re| ≤ m * h ^ 2 := fun x =>
    (hre x).trans (mul_le_mul_of_nonneg_right hΛm h2.le)
  have U := (H l (m * h ^ 2) (η * h ^ 2) q 1 E ha haκ hq0 hq1 le_rfl (s1.trans (w cc))
    (s2.trans (w cc)) hEκ hE4 Z (fun _ => 0) 0 hZ' (decay_form_zero hκ.le) hBs hB
    (fun _ _ _ => rfl) ζ hre' him).1
  have V := H' l (m * h ^ 2) (η * h ^ 2) q 1 E ha haκ hq0 hq1 le_rfl (s1.trans (w cc'))
    (s2.trans (w cc')) hEκ hE4 Z (fun _ => 0) 0 hZ' (decay_form_zero hκ.le) hBs hB
    (fun _ _ _ => rfl) ζ hre' him
  simp only [add_zero] at U V
  refine ⟨U, fun b hb => ?_⟩
  have lm : Real.log m = Real.log K + Real.log Lam := by rw [hm, Real.log_mul hK0.ne' hΛ0.ne']
  have lm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have lu0 : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [← lm] at hb
  have e1 : ∀ {t : ℝ}, 0 < t → Real.exp (Real.log t) = t := Real.exp_log
  have hηi : 0 < 1 / η := one_div_pos.2 hη
  refine decay_of_le (A := 17 * C₁ * (m ^ 2 * u * (1 / η))) (s := c₀ * (η / m)) h0.le ?_ ?_ ?_
  · calc 17 * C₁ * (m ^ 2 * u * (1 / η))
        ≤ Real.exp (17 * C₁) * (m ^ 2 * u * (1 / η)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (17 * C₁)]) (by positivity)
      _ = Real.exp (17 * C₁ + 2 * Real.log m + Real.log u + Real.log (1 / η)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add, e1 hu0, e1 hηi, two_mul, Real.exp_add,
            e1 hm0]
          ring
      _ ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
  · have k : 1 / c₀ * (m * (1 / η)) ≤ Real.exp b := by
      calc 1 / c₀ * (m * (1 / η)) ≤ Real.exp (1 / c₀) * (m * (1 / η)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 / c₀)])
              (by positivity)
        _ = Real.exp (1 / c₀ + Real.log m + Real.log (1 / η)) := by
            rw [Real.exp_add, Real.exp_add, e1 hm0, e1 hηi, mul_assoc]
        _ ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) k).trans (le_of_eq ?_)
    field_simp
  · intro x y
    have L0 : 0 ≤ 1 + |Real.log (m * h ^ 2)| + 1 / ((l : ℝ) ^ 2 * (m * h ^ 2)) := by positivity
    have r : m * h ^ 2 / (η * h ^ 2) = m * (1 / η) := by field_simp
    refine (V x y).trans (mul_le_mul ?_ (le_of_eq ?_) (Real.exp_pos _).le (by positivity))
    · calc C' * (m * h ^ 2 / (η * h ^ 2)) *
            (1 + |Real.log (m * h ^ 2)| + 1 / ((l : ℝ) ^ 2 * (m * h ^ 2)))
          ≤ C₁ * (m * h ^ 2 / (η * h ^ 2)) * (17 * (u * m)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right CC (by positivity)) (decay_log_le hs hm1) L0
              (by positivity)
        _ = 17 * C₁ * (m ^ 2 * u * (1 / η)) := by rw [r]; ring
    · rw [hq, mul_assoc, decay_dist]

/-- The decay by real exponential conjugation, as in the proof of (22.7) [eq:G40], for a spectral
term with `|Re ζ| ≤ Λh²` and `Im ζ ≥ ηh²`, `0 < η ≤ 1`. At `η = 1` this is the decay of a
unit-height kernel. -/
theorem restart_decay : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (u h E K Lam η : ℝ)
    (Z : Site l → ℝ) (ζ : Site l → ℂ), RestartScale l u h E → 1 ≤ K → 1 ≤ Lam → 0 < η → η ≤ 1 →
    PotForm (K * h ^ 2) Z → (∀ x, |(ζ x).re| ≤ Lam * h ^ 2) → (∀ x, η * h ^ 2 ≤ (ζ x).im) →
    IsUnit (fieldPencil (respHam Z) E 1 ζ).det ∧
      ExpKernel h (C * (1 + Real.log u + Real.log K + Real.log Lam + Real.log (1 / η)))
        (unitG E ζ Z) := by
  obtain ⟨S, hS, H⟩ := decay_collected
  refine ⟨S + 1, by linarith, ?_⟩
  intro l _ u h E K Lam η Z ζ hs hK hΛ hη hη1 hZ hre him
  obtain ⟨U, V⟩ := H l u h E K Lam η Z ζ hs hK hΛ hη hη1 hZ hre him
  refine ⟨U, V _ ?_⟩
  have a1 := Real.log_nonneg hs.size
  have a2 := Real.log_nonneg hK
  have a3 := Real.log_nonneg hΛ
  have a4 := Real.log_nonneg ((one_le_div hη).2 hη1)
  have := mul_nonneg (sub_nonneg.2 hS) (add_nonneg (add_nonneg (add_nonneg a1 a2) a3) a4)
  linarith

omit [NeZero l] in
/-- The pencil at variance `β` and field `ν` is the pencil at variance one and spectral term
`βν`. -/
private lemma decay_pencil (H : Matrix (Site l) (Site l) ℂ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil H E β ν = fieldPencil H E 1 (fun x => (β : ℂ) * ν x) := by
  have e : (β : ℂ) • diagonal ν = diagonal fun x => (β : ℂ) * ν x := by
    rw [← diagonal_smul]
    exact congrArg diagonal (funext fun x => by rw [Pi.smul_apply, smul_eq_mul])
  rw [fieldPencil, fieldPencil, e, Complex.ofReal_one, one_smul]

/-- The decay at the variance `β` with the coefficient one of `i` in the parameter. -/
private lemma decay_collected_native : ∃ S : ℝ, 1 ≤ S ∧ ∀ (l : ℕ) [NeZero l] (u h E K β i b₀ : ℝ)
    (Z : Site l → ℝ) (ν : Site l → ℂ), RestartScale l u h E → 1 ≤ K → 0 ≤ i → 0 ≤ b₀ →
    h ^ 2 * Real.exp (-i) / u ≤ β → β ≤ h ^ 2 → PotForm (K * h ^ 2) Z →
    (∀ x, |(ν x).re| ≤ Real.exp b₀) → (∀ x, Real.exp (-b₀) ≤ (ν x).im) →
    IsUnit (fieldPencil (respHam Z) E β ν).det ∧
      ∀ b, S + 2 * (Real.log K + b₀) + Real.log u + (i + b₀ + Real.log u) ≤ b →
        ExpKernel h b (fieldPencil (respHam Z) E β ν)⁻¹ := by
  obtain ⟨S, hS, H⟩ := decay_collected
  refine ⟨S, hS, ?_⟩
  intro l _ u h E K β i b₀ Z ν hs hK hi hb₀ hβ hβ' hZ hre him
  have hu0 : 0 < u := by linarith [hs.size]
  have h2 : 0 < h ^ 2 := pow_pos hs.mesh.1 2
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  obtain ⟨η, hη⟩ : ∃ η, η = Real.exp (-(i + b₀ + Real.log u)) := ⟨_, rfl⟩
  have lη : Real.log (1 / η) = i + b₀ + Real.log u := by
    rw [hη, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hη1 : η ≤ 1 := by
    rw [hη, Real.exp_le_one_iff]
    linarith [Real.log_nonneg hs.size]
  have eη : η * h ^ 2 = h ^ 2 * Real.exp (-i) / u * Real.exp (-b₀) := by
    rw [hη, show -(i + b₀ + Real.log u) = -i + -b₀ + -Real.log u by ring, Real.exp_add,
      Real.exp_add, Real.exp_neg (Real.log u), Real.exp_log hu0]
    ring
  have R := H l u h E K (Real.exp b₀) η Z (fun x => (β : ℂ) * ν x) hs hK (Real.one_le_exp hb₀)
    (hη ▸ Real.exp_pos _) hη1 hZ (fun x => by
      rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hβ0, mul_comm]
      exact mul_le_mul (hre x) hβ' hβ0.le (Real.exp_pos _).le) (fun x => by
      rw [Complex.im_ofReal_mul, eη]
      exact mul_le_mul hβ (him x) (Real.exp_pos _).le hβ0.le)
  rw [Real.log_exp, lη, unitG, ← decay_pencil] at R
  exact R

/-- (22.7) [eq:G40] at the variance `β` with `h²e^{−i}/u ≤ β ≤ h²`, if `|Re ν| ≤ e^{b₀}` and
`Im ν ≥ e^{−b₀}`: the parameter is `C(1 + i + b₀ + log u + log K)`. -/
theorem restart_decay_native : ∃ C : ℝ, 1 ≤ C ∧ ∀ (l : ℕ) [NeZero l] (u h E K β i b₀ : ℝ)
    (Z : Site l → ℝ) (ν : Site l → ℂ), RestartScale l u h E → 1 ≤ K → 0 ≤ i → 0 ≤ b₀ →
    h ^ 2 * Real.exp (-i) / u ≤ β → β ≤ h ^ 2 → PotForm (K * h ^ 2) Z →
    (∀ x, |(ν x).re| ≤ Real.exp b₀) → (∀ x, Real.exp (-b₀) ≤ (ν x).im) →
    IsUnit (fieldPencil (respHam Z) E β ν).det ∧
      ExpKernel h (C * (1 + i + b₀ + Real.log u + Real.log K))
        (fieldPencil (respHam Z) E β ν)⁻¹ := by
  obtain ⟨S, hS, H⟩ := decay_collected_native
  refine ⟨S + 2, by linarith, ?_⟩
  intro l _ u h E K β i b₀ Z ν hs hK hi hb₀ hβ hβ' hZ hre him
  obtain ⟨U, V⟩ := H l u h E K β i b₀ Z ν hs hK hi hb₀ hβ hβ' hZ hre him
  refine ⟨U, V _ ?_⟩
  have a1 := Real.log_nonneg hs.size
  have a2 := Real.log_nonneg hK
  have := mul_nonneg (sub_nonneg.2 hS) (add_nonneg (add_nonneg (add_nonneg hi hb₀) a1) a2)
  linarith

/-- (22.7) [eq:G40] with the constant `2` in the exponents, once `i` is a large multiple of
`1 + log u`: `|G_i(x, y)| ≤ e^{2i}exp(−e^{−2i}r(x, y))`. -/
theorem restart_decay_late (p : ℝ) (hp : 0 ≤ p) : ∃ C₂ : ℝ, 1 ≤ C₂ ∧
    ∀ (l : ℕ) [NeZero l] (u h E K β i b₀ : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ),
    RestartScale l u h E → 1 ≤ K → K ≤ u ^ p → C₂ * (1 + Real.log u) ≤ i → 0 ≤ b₀ → b₀ ≤ i / 8 →
    h ^ 2 * Real.exp (-i) / u ≤ β → β ≤ h ^ 2 → PotForm (K * h ^ 2) Z →
    (∀ x, |(ν x).re| ≤ Real.exp b₀) → (∀ x, Real.exp (-b₀) ≤ (ν x).im) →
    ExpKernel h (2 * i) (fieldPencil (respHam Z) E β ν)⁻¹ := by
  obtain ⟨S, hS, H⟩ := decay_collected_native
  refine ⟨2 * (S + 2 + 2 * p), by linarith, ?_⟩
  intro l _ u h E K β i b₀ Z ν hs hK hKu hi hb₀ hb hβ hβ' hZ hre him
  have hu0 : 0 < u := by linarith [hs.size]
  have a1 := Real.log_nonneg hs.size
  have a2 : Real.log K ≤ p * Real.log u := by
    rw [← Real.log_rpow hu0]
    exact Real.log_le_log (by linarith) hKu
  refine (H l u h E K β i b₀ Z ν hs hK (by linarith) hb₀ hβ hβ' hZ hre him).2 _ ?_
  have := mul_nonneg (show 0 ≤ S by linarith) a1
  linarith

end AndersonEdge
