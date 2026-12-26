module

public import AndersonEdge.Annular.Sobolev
public import AndersonEdge.Packet.Space
public import AndersonEdge.Returns.Elapsed

/-!
# Scales, local forms and point bounds on the physical torus

§22.1 [sub:restart-1]: the scale `h = e^{−X/2}`, `X = −log(uγ)` as in (15.4) [eq:dictionary], the
first Sobolev norm with mass `h²` per site, the point bound (22.1) [eq:G25], and the two local
bounds (22.2) [eq:G28] and (22.3) [eq:G29] of one potential as a record.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Grid
open AndersonEdge.Annular AndersonEdge.Packet

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The ranges of the size `u`, of the mesh `h` and of the energy `E` in §22.1 [sub:restart-1]. -/
structure RestartScale (l : ℕ) (u h E : ℝ) : Prop where
  /-- The size is at least one. -/
  size : 1 ≤ u
  /-- The mesh lies in `(0, 1]`; this is `γu ≤ 1`. -/
  mesh : 0 < h ∧ h ≤ 1
  /-- The scaled side `hL` is at least two. -/
  side : 2 ≤ h * l
  /-- `1 + log(1/h) ≤ 8u`. -/
  log_le : 1 + Real.log (1 / h) ≤ 8 * u
  /-- The energy lies within `h²` of the edge: `d/h² ≤ 1`. -/
  energy : 4 - h ^ 2 ≤ E ∧ E ≤ 4

/-- The resolvent `(A + diag(Z) − E − diag(ζ))⁻¹` with a spectral term `ζ` at each site; `ζ = ih²`
is the unit height of §22.1 [sub:restart-1]. -/
def unitG (E : ℝ) (ζ : Site l → ℂ) (Z : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  (fieldPencil (respHam Z) E 1 ζ)⁻¹

/-- The multiplication form `∑_{x ∈ S} Z_x f̄_x g_x` has norm at most `a` on `H¹`, the local form of
(22.2) [eq:G28]. -/
def FormOn (h : ℝ) (S : Finset (Site l)) (Z : Site l → ℝ) (a : ℝ) : Prop :=
  ∀ f g : Site l → ℂ, ‖∑ x ∈ S, star (f x) * ((Z x : ℝ) : ℂ) * g x‖ ≤
    a * (Real.sqrt (h1Sq h f) * Real.sqrt (h1Sq h g))

/-- The sum of the variances `v` on a rectangle of scaled side at most `r₀` is at most
`C_v(r₀ + δ)²/u`, before (22.2) [eq:G28]. -/
def PackVar (h u δ Cv : ℝ) (v : Site l → ℝ) : Prop :=
  ∀ (x : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l →
    ∑ y ∈ latBox x m₁ m₂, v y ≤ Cv * (h * max (m₁ : ℝ) m₂ + δ) ^ 2 / u

/-- The bounds (22.2) [eq:G28] and (22.3) [eq:G29] of one potential: the form on every rectangle of
scaled side at most `r₀` is at most `a(r₀ + δ)`, and `|∑ Z|f|²| ≤ ¼⟨f, (4 − A)f⟩ + Kh²‖f‖²`. -/
structure LocalGood (h a δ K : ℝ) (Z : Site l → ℝ) : Prop where
  /-- The form on every rectangle. -/
  box : ∀ (x : Site l) (m₁ m₂ : ℕ), 1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l →
    FormOn h (latBox x m₁ m₂) Z (a * (h * max (m₁ : ℝ) m₂ + δ))
  /-- The form on the torus. -/
  full : PotForm (K * h ^ 2) Z

/-- The parameters of §§17.1 and 22.1 [sub:restart-1] satisfy the ranges: for
`u = Md + (log M)/(4π)`, `γ = 1/(M(1 − e^{−T}))` and `h = e^{−X/2}` one has `h² = uγ`, and
`1/M ≤ γ = h²/u`. -/
theorem restartScale_edge {l : ℕ} {u M d T h : ℝ} (hu : 1 ≤ u) (hM : 1 ≤ M) (hd : 0 ≤ d)
    (hT : 1 ≤ T) (hud : u = M * d + Real.log M / (4 * Real.pi)) (hγ : edgeVar M T * u ≤ 1)
    (hh : h = Real.exp (-(edgeLog u (edgeVar M T) / 2))) (hl : 2 ≤ h * l) :
    RestartScale l u h (4 - d) ∧ edgeVar M T = h ^ 2 / u ∧ 1 / M ≤ h ^ 2 / u := by
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hden : 0 < M * (1 - Real.exp (-T)) := mul_pos hM0 (by linarith)
  have hden' : M * (1 - Real.exp (-T)) ≤ M := by
    have := mul_nonneg hM0.le (Real.exp_pos (-T)).le
    nlinarith
  have hγM : 1 / M ≤ edgeVar M T := one_div_le_one_div_of_le hden hden'
  have hγ0 : 0 < edgeVar M T := lt_of_lt_of_le (one_div_pos.2 hM0) hγM
  have huγ : 0 < u * edgeVar M T := mul_pos hu0 hγ0
  have huγ1 : u * edgeVar M T ≤ 1 := by rwa [mul_comm]
  have hh0 : 0 < h := hh ▸ Real.exp_pos _
  have hlogh : Real.log h = Real.log (u * edgeVar M T) / 2 := by
    rw [hh, Real.log_exp, edgeLog]
    ring
  have hsq : h ^ 2 = u * edgeVar M T := by
    rw [hh, ← Real.exp_natCast_mul, edgeLog,
      show ((2 : ℕ) : ℝ) * -(-Real.log (u * edgeVar M T) / 2) = Real.log (u * edgeVar M T) by
        push_cast; ring, Real.exp_log huγ]
  have hh1 : h ≤ 1 := by
    rw [hh, Real.exp_le_one_iff, edgeLog]
    have := Real.log_nonpos huγ.le huγ1
    linarith
  have hγh : edgeVar M T = h ^ 2 / u := by
    rw [hsq]
    field_simp
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hpi := Real.pi_pos
  have hlogM' : Real.log M = 4 * Real.pi * (u - M * d) := by
    rw [hud]
    field_simp
    ring
  have hlog : 1 + Real.log (1 / h) ≤ 8 * u := by
    have h1 : 1 / M ≤ u * edgeVar M T :=
      hγM.trans (le_mul_of_one_le_left hγ0.le hu)
    have h2 := Real.log_le_log (one_div_pos.2 hM0) h1
    rw [one_div, Real.log_inv] at h2
    have h3 : Real.log M ≤ 4 * Real.pi * u := by
      rw [hlogM']
      have := mul_nonneg hM0.le hd
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : Real.pi * u ≤ 3.15 * u :=
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hu0.le
    rw [one_div, Real.log_inv, hlogh]
    linarith
  have hdh : d ≤ h ^ 2 := by
    have h1 : M * d ≤ u := by
      have : 0 ≤ Real.log M / (4 * Real.pi) := div_nonneg hlogM (by positivity)
      linarith
    have h2 : d ≤ u * (1 / M) := by
      rw [mul_one_div, le_div_iff₀ hM0, mul_comm]
      exact h1
    rw [hsq]
    exact h2.trans (mul_le_mul_of_nonneg_left hγM hu0.le)
  refine ⟨⟨hu, ⟨hh0, hh1⟩, hl, hlog, by linarith, by linarith⟩, hγh, ?_⟩
  rw [← hγh]
  exact hγM

/-- The squared point value is at most `R⁻² Σ_k w(k)⁻¹` times `‖f‖₁²`, `R = hL`, `w` the periodic
weight; Fourier summation for (22.1) [eq:G25]. -/
private lemma scale_point_dual {h : ℝ} (hh : 0 < h) (f : Site l → ℂ) (x : Site l) :
    ‖f x‖ ^ 2 ≤ ((h * l) ^ 2)⁻¹ * (∑ k : Site l, (perW (h * l) k)⁻¹) * h1Sq h f := by
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hw : ∀ k : Site l, 0 < perW (h * l) k := fun k => by
    have : 0 ≤ gridSymbol k / (h * l) ^ 2 := by
      unfold gridSymbol
      positivity
    unfold perW
    linarith
  have hg : ∀ k : Site l, ‖gridHat (Pi.single x (1 : ℂ)) k‖ = ((l : ℝ) ^ 2)⁻¹ := fun k => by
    have e : ∑ y, star (Anderson2D.Fourier.phase l k y) * (Pi.single x (1 : ℂ) : Site l → ℂ) y =
        star (Anderson2D.Fourier.phase l k x) := by
      rw [Finset.sum_eq_single x]
      · rw [Pi.single_eq_same, mul_one]
      · intro y _ hy
        rw [Pi.single_eq_of_ne hy, mul_zero]
      · simp
    have hp : ‖Anderson2D.Fourier.phase l k x‖ = 1 := by
      simp [Anderson2D.Fourier.phase, ZMod.stdAddChar_apply]
    rw [gridHat, e, norm_mul, norm_star, hp, mul_one, norm_inv, norm_pow, Complex.norm_natCast]
  have hpair : ∑ y, star (f y) * (Pi.single x (1 : ℂ) : Site l → ℂ) y = star (f x) := by
    rw [Finset.sum_eq_single x]
    · rw [Pi.single_eq_same, mul_one]
    · intro y _ hy
      rw [Pi.single_eq_of_ne hy, mul_zero]
    · simp
  have hdual := wForm_duality hh hw f (Pi.single x (1 : ℂ))
  have hf : wForm (h * l) (perW (h * l)) f = h1Sq h f := wForm_periodic hh f
  set S := ∑ k : Site l, (perW (h * l) k)⁻¹ with hS
  have hgw : wForm (h * l) (fun k => (perW (h * l) k)⁻¹) (Pi.single x (1 : ℂ)) =
      h ^ 2 * ((l : ℝ) ^ 2)⁻¹ * S := by
    rw [wForm]
    simp only [hg]
    rw [← Finset.sum_mul, ← hS]
    field_simp
  rw [hpair, hf, hgw, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le,
    norm_star] at hdual
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => (inv_pos.2 (hw k)).le
  have hF : 0 ≤ h1Sq h f := by
    rw [← hf]
    exact mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _))
  have hsq := pow_le_pow_left₀ (by positivity) hdual 2
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt hF, Real.sq_sqrt (by positivity)] at hsq
  have h4 : (0 : ℝ) < h ^ 4 := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  calc h ^ 4 * ‖f x‖ ^ 2 = (h ^ 2 * ‖f x‖) ^ 2 := by ring
    _ ≤ h1Sq h f * (h ^ 2 * ((l : ℝ) ^ 2)⁻¹ * S) := hsq
    _ = h ^ 4 * (((h * l) ^ 2)⁻¹ * S * h1Sq h f) := by
        field_simp

/-- (22.1) [eq:G25]: `‖f‖_∞² ≤ C(1 + log(1/h))‖f‖₁²`, and `≤ Cu‖f‖₁²` in the ranges of
§22.1 [sub:restart-1]. -/
theorem restart_point_le : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * l → ∀ (f : Site l → ℂ) (x : Site l),
      ‖f x‖ ^ 2 ≤ C * (1 + Real.log (1 / h)) * h1Sq h f ∧
      ∀ u E : ℝ, RestartScale l u h E → ‖f x‖ ^ 2 ≤ C * u * h1Sq h f := by
  obtain ⟨A, hA, hcw⟩ := countWeight_periodic
  obtain ⟨Cs, hCs, hsum⟩ := sum_inv_le hA
  have h9 : 1 ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  set C₁ := Cs * (1 + Real.log 9) with hC₁
  have hC₁0 : 0 < C₁ := mul_pos hCs (by linarith)
  refine ⟨8 * C₁, by positivity, fun l _ h hh hh1 hR f x => ?_⟩
  have hF : 0 ≤ h1Sq h f := by
    unfold h1Sq gridEnergy
    positivity
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  have key : ‖f x‖ ^ 2 ≤ C₁ * (1 + Real.log (1 / h)) * h1Sq h f := by
    have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
    have h2 : (0 : ℝ) < h ^ 2 := by positivity
    have h21 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    have ht : (1 : ℝ) ≤ 9 / h ^ 2 := by
      rw [le_div_iff₀ h2]
      linarith
    have hw : ∀ k : Site l, perW (h * l) k ≤ 9 / h ^ 2 := fun k => by
      have hs : gridSymbol k ≤ 8 * (l : ℝ) ^ 2 := by
        unfold gridSymbol
        have h1 := Real.sin_sq_le_one (Real.pi * k.1.val / l)
        have h2 := Real.sin_sq_le_one (Real.pi * k.2.val / l)
        nlinarith [sq_nonneg (l : ℝ)]
      have h3 : gridSymbol k / (h * l) ^ 2 ≤ 8 / h ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) h2]
        calc gridSymbol k * h ^ 2 ≤ 8 * (l : ℝ) ^ 2 * h ^ 2 :=
              mul_le_mul_of_nonneg_right hs h2.le
          _ = 8 * (h * l) ^ 2 := by ring
      have h4 : (1 : ℝ) ≤ 1 / h ^ 2 := by
        rw [le_div_iff₀ h2]
        linarith
      have e : (9 : ℝ) / h ^ 2 = 1 / h ^ 2 + 8 / h ^ 2 := by ring
      unfold perW
      rw [e]
      exact add_le_add h4 h3
    have hS := hsum l (h * l) (perW (h * l)) hR (hcw l (h * l) hR) (9 / h ^ 2) ht
    rw [Finset.filter_true_of_mem fun k _ => hw k] at hS
    have hlt : 1 + Real.log (9 / h ^ 2) ≤ (1 + Real.log 9) * (1 + Real.log (1 / h)) := by
      rw [Real.log_div (by norm_num) h2.ne', Real.log_pow, one_div, Real.log_inv]
      rw [one_div, Real.log_inv] at hlog
      have := mul_le_mul_of_nonneg_right h9 hlog
      push_cast
      nlinarith
    refine (scale_point_dual hh f x).trans (mul_le_mul_of_nonneg_right ?_ hF)
    have hR2 : (0 : ℝ) < (h * l) ^ 2 := by positivity
    rw [inv_mul_le_iff₀ hR2]
    refine hS.trans ?_
    calc Cs * (h * l) ^ 2 * (1 + Real.log (9 / h ^ 2))
        ≤ Cs * (h * l) ^ 2 * ((1 + Real.log 9) * (1 + Real.log (1 / h))) :=
          mul_le_mul_of_nonneg_left hlt (by positivity)
      _ = (h * l) ^ 2 * (C₁ * (1 + Real.log (1 / h))) := by
          rw [hC₁]
          ring
  refine ⟨key.trans ?_, fun u E hs => key.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hF
  · refine mul_le_mul_of_nonneg_right ?_ hF
    calc C₁ * (1 + Real.log (1 / h)) ≤ C₁ * (8 * u) :=
          mul_le_mul_of_nonneg_left hs.log_le hC₁0.le
      _ = 8 * C₁ * u := by ring

/-- (22.1) [eq:G25] on a rectangle of bounded aspect: the squared distance to the mean is at most
`C(1 + log n)` times the energy of the rectangle. -/
theorem restart_point_box : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (a : Site l) (m₁ m₂ : ℕ),
    1 ≤ m₁ → 1 ≤ m₂ → m₁ ≤ l → m₂ ≤ l → m₁ ≤ 8 * m₂ → m₂ ≤ 8 * m₁ →
    ∀ f : Site l → ℝ, ∀ x ∈ latBox a m₁ m₂,
      (f x - (∑ y ∈ latBox a m₁ m₂, f y) / (m₁ * m₂)) ^ 2 ≤
        C * (1 + Real.log m₁) * gradOn (latBox a m₁ m₂) f := by
  obtain ⟨C, hC, hP⟩ := box_pinned_poincare
  refine ⟨C, hC, fun l _ a m₁ m₂ h1 h2 hl1 hl2 h12 h21 f x hx => ?_⟩
  have hcard : (latBox a m₁ m₂).card = m₁ * m₂ := by
    rw [latBox, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      Finset.card_range]
    intro p hp q hq hpq
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    simp only [Prod.mk.injEq, add_right_inj] at hpq
    have e1 := congrArg ZMod.val hpq.1
    have e2 := congrArg ZMod.val hpq.2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e1 e2
    exact Prod.ext e1 e2
  have hm : (0 : ℝ) < (m₁ : ℝ) * m₂ := by
    have a1 : (0 : ℝ) < m₁ := by exact_mod_cast h1
    have a2 : (0 : ℝ) < m₂ := by exact_mod_cast h2
    positivity
  have hg : gradOn (latBox a m₁ m₂) (fun y => f y - f x) = gradOn (latBox a m₁ m₂) f := by
    simp only [gradOn, sub_sub_sub_cancel_right]
  have hsum := hP l a m₁ m₂ h1 h2 hl1 hl2 h12 h21 (fun y => f y - f x) ⟨x, hx, sub_self _⟩
  rw [hg] at hsum
  have hcs := sq_sum_le_card_mul_sum_sq (s := latBox a m₁ m₂) (f := fun y => f y - f x)
  rw [hcard, Nat.cast_mul, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_mul] at hcs
  have e : f x - (∑ y ∈ latBox a m₁ m₂, f y) / ((m₁ : ℝ) * m₂) =
      -((∑ y ∈ latBox a m₁ m₂, f y) - (m₁ : ℝ) * m₂ * f x) / ((m₁ : ℝ) * m₂) := by
    have h1 : (m₁ : ℝ) ≠ 0 := left_ne_zero_of_mul hm.ne'
    have h2 : (m₂ : ℝ) ≠ 0 := right_ne_zero_of_mul hm.ne'
    field_simp
    ring
  rw [e, div_pow, neg_sq, div_le_iff₀ (by positivity)]
  refine (hcs.trans (mul_le_mul_of_nonneg_left hsum hm.le)).trans_eq ?_
  ring

/-- `Re⟨f, (4 − A)f⟩` is the sum of the squared bond differences, the energy in `‖f‖₁²` of
§22.1 [sub:restart-1]. -/
private lemma scale_form_energy (f : Site l → ℂ) :
    (star f ⬝ᵥ (((4 : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *ᵥ f)).re =
      gridEnergy f := by
  have hmul : ∀ x : Site l, (Anderson2D.hopping l *ᵥ f) x =
      f (x + (1, 0)) + f (x - (1, 0)) + f (x + (0, 1)) + f (x - (0, 1)) := fun x => by
    simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
  set c : Site l → Site l → ℝ := fun e x => (star (f x) * f (x + e)).re with hc
  have hshift : ∀ e : Site l, ∑ x, ‖f (x + e)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun e =>
    Equiv.sum_comp (Equiv.addRight e) (fun x => ‖f x‖ ^ 2)
  have hback : ∀ e : Site l, ∑ x, (star (f x) * f (x - e)).re = ∑ x, c e x := fun e => by
    rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => (star (f x) * f (x - e)).re)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hc, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hsq : ∀ e x : Site l, ‖f (x + e) - f x‖ ^ 2 =
      ‖f (x + e)‖ ^ 2 + ‖f x‖ ^ 2 - 2 * c e x := fun e x => by
    simp only [hc, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hE : gridEnergy f = 4 * (∑ x, ‖f x‖ ^ 2) -
      (2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x)) := by
    simp only [gridEnergy, hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hshift]
    ring
  have hA : ∑ x, (star (f x) * (Anderson2D.hopping l *ᵥ f) x).re =
      2 * (∑ x, c (1, 0) x) + 2 * (∑ x, c (0, 1) x) := by
    simp only [hmul, mul_add, Complex.add_re, Finset.sum_add_distrib, hback]
    simp only [hc]
    ring
  rw [hE, ← hA, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
  congr 1
  · simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp only [dotProduct, Pi.star_apply, Complex.re_sum]

/-- The parallelogram identity of `‖·‖₁` of §22.1 [sub:restart-1], for the polarization of
(22.3) [eq:G29]. -/
private lemma scale_h1_parallelogram (h : ℝ) (f g : Site l → ℂ) :
    h1Sq h (fun x => f x + g x) + h1Sq h (fun x => f x - g x) =
      2 * (h1Sq h f + h1Sq h g) := by
  have hp : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  have h0 : (∑ x, ‖f x + g x‖ ^ 2) + (∑ x, ‖f x - g x‖ ^ 2) =
      2 * ((∑ x, ‖f x‖ ^ 2) + (∑ x, ‖g x‖ ^ 2)) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => hp _ _
  have h1 : gridEnergy (fun x => f x + g x) + gridEnergy (fun x => f x - g x) =
      2 * (gridEnergy f + gridEnergy g) := by
    simp only [gridEnergy, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∀ v : Site l, f (x + v) + g (x + v) - (f x + g x) =
        (f (x + v) - f x) + (g (x + v) - g x) := fun v => by ring
    have e' : ∀ v : Site l, f (x + v) - g (x + v) - (f x - g x) =
        (f (x + v) - f x) - (g (x + v) - g x) := fun v => by ring
    rw [e, e, e', e']
    linear_combination hp (f (x + (1, 0)) - f x) (g (x + (1, 0)) - g x) +
      hp (f (x + (0, 1)) - f x) (g (x + (0, 1)) - g x)
  unfold h1Sq
  linear_combination h ^ 2 * h0 + h1

/-- `‖cf‖₁² = |c|²‖f‖₁²` for the norm of §22.1 [sub:restart-1]. -/
private lemma scale_h1_smul (h : ℝ) (c : ℂ) (f : Site l → ℂ) :
    h1Sq h (fun x => c * f x) = ‖c‖ ^ 2 * h1Sq h f := by
  simp only [h1Sq, gridEnergy, ← mul_sub, norm_mul, mul_pow, ← mul_add, ← Finset.mul_sum]
  ring

/-- The form of a potential on `H¹` from (22.3) [eq:G29]: `|∑ Z f̄g| ≤ CK‖f‖₁‖g‖₁`. -/
theorem restart_form_full : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h K : ℝ) (Z : Site l → ℝ),
    0 < h → 1 ≤ K → PotForm (K * h ^ 2) Z → FormOn h Finset.univ Z (C * K) := by
  refine ⟨1, one_pos, fun l _ h K Z hh hK hZ f g => ?_⟩
  rw [one_mul]
  have hK0 : 0 ≤ K := by linarith
  have h1nonneg : ∀ f : Site l → ℂ, 0 ≤ h1Sq h f := fun f => by
    unfold h1Sq gridEnergy
    positivity
  have hq : ∀ f : Site l → ℂ, |∑ x, Z x * ‖f x‖ ^ 2| ≤ K * h1Sq h f := fun f => by
    refine (hZ f).trans ?_
    rw [scale_form_energy, h1Sq]
    have hE : 0 ≤ gridEnergy f := by
      unfold gridEnergy
      positivity
    have := mul_le_mul_of_nonneg_right hK hE
    linarith
  have hzero : ∀ f : Site l → ℂ, h1Sq h f = 0 → ∀ x, f x = 0 := fun f hf x => by
    have hE : 0 ≤ gridEnergy f := by
      unfold gridEnergy
      positivity
    have hm : 0 ≤ h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by positivity
    have h0 : h ^ 2 * ∑ x, ‖f x‖ ^ 2 = 0 := by
      unfold h1Sq at hf
      linarith
    have h2 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 hh.ne')
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖f x‖).1 h2 x
      (Finset.mem_univ x)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  set b := ∑ x, star (f x) * ((Z x : ℝ) : ℂ) * g x with hb
  set A := h1Sq h f with hA
  set B := h1Sq h g with hB
  have hA0 : 0 ≤ A := h1nonneg f
  have hB0 : 0 ≤ B := h1nonneg g
  rcases hA0.eq_or_lt with hA1 | hA1
  · have : b = 0 := Finset.sum_eq_zero fun x _ => by
      rw [hzero f hA1.symm x, star_zero, zero_mul, zero_mul]
    rw [this, norm_zero]
    positivity
  rcases hB0.eq_or_lt with hB1 | hB1
  · have : b = 0 := Finset.sum_eq_zero fun x _ => by
      rw [hzero g hB1.symm x, mul_zero]
    rw [this, norm_zero]
    positivity
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * b = (‖b‖ : ℂ) := by
    refine ⟨Complex.exp (((-b.arg : ℝ) : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I b]
    rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
      Complex.exp_zero, mul_one]
  set p : Site l → ℂ := fun x => (Real.sqrt B : ℂ) * f x with hp
  set r : Site l → ℂ := fun x => (Real.sqrt A : ℂ) * c * g x with hr
  have hpr : (∑ x, Z x * ‖p x + r x‖ ^ 2) - (∑ x, Z x * ‖p x - r x‖ ^ 2) =
      4 * (Real.sqrt A * Real.sqrt B) * ‖b‖ := by
    have hterm : ∀ x, Z x * ‖p x + r x‖ ^ 2 - Z x * ‖p x - r x‖ ^ 2 =
        4 * (Real.sqrt A * Real.sqrt B) *
          (c * (star (f x) * ((Z x : ℝ) : ℂ) * g x)).re := fun x => by
      simp only [hp, hr, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum,
      ← Complex.re_sum, ← Finset.mul_sum, ← hb, hcb, Complex.ofReal_re]
  have hnp : h1Sq h p = B * A := by
    rw [hp, scale_h1_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hB0]
  have hnr : h1Sq h r = A * B := by
    rw [hr, scale_h1_smul, norm_mul, hc, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hA0]
  have hbound : 4 * (Real.sqrt A * Real.sqrt B) * ‖b‖ ≤ K * (4 * (A * B)) := by
    rw [← hpr]
    have h1 := (le_abs_self _).trans (hq fun x => p x + r x)
    have h2 := (neg_le_abs _).trans (hq fun x => p x - r x)
    have h3 := congrArg (K * ·) (scale_h1_parallelogram h p r)
    simp only [mul_add, hnp, hnr] at h3
    linarith
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA1
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB1
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (Real.sqrt A * Real.sqrt B) by positivity)
  refine hbound.trans_eq ?_
  have eA := Real.sq_sqrt hA0
  have eB := Real.sq_sqrt hB0
  linear_combination (-4 * K * B) * eA - 4 * K * (Real.sqrt A) ^ 2 * eB

end AndersonEdge
