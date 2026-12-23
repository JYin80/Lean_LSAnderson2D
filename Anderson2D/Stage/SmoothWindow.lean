module

public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ProcessE
public import Anderson2D.Stage.StartClean
public import Anderson2D.Stage.SmoothStep
public import Anderson2D.Stage.SmoothJump
public import Anderson2D.Stage.ScalarField
public import Anderson2D.Evol.LateSmooth
public import Anderson2D.Evol.Smooth

/-!
# The window of the smoothing step

The comparison of `Q` and `𝒫^♮` with the reference flow (13.1) [cl:reference] on a window across
joins: the clean and the stage steps of the window, the jumps at the joins, the martingale pieces
between joins, and the last line of (14.2) [wa:ordinary] at the end of a window (§14.1, the
smoothing paragraph).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- `‖f‖_{L²(c)} = (Σ c f²)^{1/2}`. -/
private theorem smo_norm_two (c : Site l → ℝ) (f : Site l → ℝ) :
    fieldNorm 2 c f = Real.sqrt (∑ x, c x * f x ^ 2) := by
  unfold fieldNorm
  rw [Real.sqrt_eq_rpow]
  norm_num [sq_abs]

/-- `‖f‖_{L¹(c)} = Σ c |f|`. -/
private theorem smo_norm_one (c : Site l → ℝ) (f : Site l → ℝ) :
    fieldNorm 1 c f = ∑ x, c x * |f x| := by
  unfold fieldNorm
  simp

/-- Minkowski's inequality for the weighted `L²` norm. -/
private theorem smo_mink {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (u v : Site l → ℝ) :
    Real.sqrt (∑ x, c x * (u x + v x) ^ 2) ≤
      Real.sqrt (∑ x, c x * u x ^ 2) + Real.sqrt (∑ x, c x * v x ^ 2) := by
  set A := ∑ x, c x * u x ^ 2 with hA
  set B := ∑ x, c x * v x ^ 2 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (sq_nonneg _)
  have hcs : ∑ x, c x * u x * v x ≤ Real.sqrt A * Real.sqrt B := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => Real.sqrt (c x) * u x)
      (fun x => Real.sqrt (c x) * v x)
    have e : ∀ w : Site l → ℝ, ∑ x, (Real.sqrt (c x) * w x) ^ 2 = ∑ x, c x * w x ^ 2 := fun w =>
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hc x)]
    rw [e u, e v] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
    have := Real.mul_self_sqrt (hc x)
    linear_combination (-(u x * v x)) * this
  have hsum : ∑ x, c x * (u x + v x) ^ 2 = A + B + 2 * ∑ x, c x * u x * v x := by
    rw [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  have hsA := Real.sq_sqrt hA0
  have hsB := Real.sq_sqrt hB0
  have h0 : 0 ≤ Real.sqrt A + Real.sqrt B := by positivity
  rw [Real.sqrt_le_left h0]
  nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]

/-- The last line of (14.2) [wa:ordinary] from a split `M = 𝒯 + ℛ` (§14.1, the form of
(13.5) [cl:smooth]): if `𝒯` is self-adjoint on `L²(c)` with `‖𝒯‖_{L²(c)→∞} ≤ C_t` and
`‖ℛ‖_{L²(c)} ≤ e`, then `‖Mf‖_{L²(c)} ≤ C_t‖f‖_{L¹(c)} + e‖f‖_{L²(c)}`. -/
theorem smooth_line_of_split {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M T R : Matrix (Site l) (Site l) ℝ} {Ct e : ℝ} (hCt : 0 ≤ Ct) (he : 0 ≤ e)
    (hMTR : ∀ a b, M a b = T a b + R a b)
    (hT : ∀ a b, c a * T a b = c b * T b a)
    (hTsup : ∀ (f : Site l → ℝ) a, |(T *ᵥ f) a| ≤ Ct * Real.sqrt (∑ b, c b * f b ^ 2))
    (hR : ∀ f : Site l → ℝ, ∑ a, c a * (R *ᵥ f) a ^ 2 ≤ e ^ 2 * ∑ a, c a * f a ^ 2)
    (f : Site l → ℝ) :
    fieldNorm 2 c (M *ᵥ f) ≤ Ct * fieldNorm 1 c f + e * fieldNorm 2 c f := by
  have hc0 : ∀ x, 0 ≤ c x := fun x => (hc x).le
  have hM : M = T + R := by
    ext a b
    exact hMTR a b
  rw [smo_norm_two, smo_norm_two, smo_norm_one, hM, add_mulVec]
  refine (smo_mink hc0 _ _).trans (add_le_add ?_ ?_)
  · -- the bounded part, by duality
    set g := T *ᵥ f with hg
    set N := Real.sqrt (∑ x, c x * g x ^ 2) with hN
    set F1 := ∑ x, c x * |f x| with hF1
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    have hF10 : 0 ≤ F1 := Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (abs_nonneg _)
    have hNsq : N ^ 2 = ∑ x, c x * g x ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (sq_nonneg _))
    have hdual : ∑ x, c x * g x ^ 2 = ∑ b, c b * f b * (T *ᵥ g) b := by
      have e1 : ∑ x, c x * g x ^ 2 = ∑ a, ∑ b, c a * g a * T a b * f b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have : g a = ∑ b, T a b * f b := rfl
        calc c a * g a ^ 2 = (c a * g a) * ∑ b, T a b * f b := by rw [← this]; ring
          _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by ring
      have e2 : ∑ b, c b * f b * (T *ᵥ g) b = ∑ b, ∑ a, c a * g a * T a b * f b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have : (T *ᵥ g) b = ∑ a, T b a * g a := rfl
        rw [this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h := hT a b
        linear_combination (-(f b * g a)) * h
      rw [e1, e2, Finset.sum_comm]
    have hle : N ^ 2 ≤ Ct * N * F1 := by
      rw [hNsq, hdual]
      calc ∑ b, c b * f b * (T *ᵥ g) b ≤ ∑ b, c b * |f b| * (Ct * N) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have h1 := hTsup g b
            have h2 : c b * f b * (T *ᵥ g) b ≤ c b * |f b| * |(T *ᵥ g) b| := by
              rw [mul_assoc, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (hc0 b)
              rw [← abs_mul]
              exact le_abs_self _
            exact h2.trans (mul_le_mul_of_nonneg_left h1
              (mul_nonneg (hc0 b) (abs_nonneg _)))
        _ = Ct * N * F1 := by
            rw [hF1, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · have : N * N ≤ (Ct * F1) * N := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  · -- the small part
    have h1 := hR f
    have hS0 : 0 ≤ ∑ a, c a * f a ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hc0 x) (sq_nonneg _)
    calc Real.sqrt (∑ a, c a * (R *ᵥ f) a ^ 2) ≤ Real.sqrt (e ^ 2 * ∑ a, c a * f a ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = e * Real.sqrt (∑ a, c a * f a ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg e), Real.sqrt_sq he]

section Comparison

open scoped Matrix.Norms.L2Operator

/-- The last line of (14.2) [wa:ordinary] at a state `d` from the comparison with an earlier
state `d_r` at flow distance `t` (§14.1, the smoothing paragraph, in the form of
(13.5) [cl:smooth]): if `𝒫^♮` and `Q` at `d` are within `η` of the reference flows (13.1) from
`d_r`, the lazy iterates at `d_r` obey (13.41) [cl:heat] beyond `J` with constant `C`, and
`2η + e^{−t}(4 + 2J) ≤ 𝔟^{−d/10⁴}`, then the line holds at `d` for every `C_P ≥ 16C`. -/
theorem smooth_line_of_comparison (d dr : RespData l) {t η C L0 CP 𝔟 : ℝ} (J : ℕ)
    (ht : 0 ≤ t) (hC : 0 < C) (hL0 : 0 ≤ L0) (hL0t : L0 ≤ Real.sqrt (Real.exp (-t)))
    (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (hrev : ∀ a b, d.mass a * d.P a b = d.mass b * d.P b a)
    (hmr : 0 < dr.m) (hβr : 0 < dr.β) (hyr : ∀ a, 0 < dr.y a)
    (hrevr : ∀ a b, dr.mass a * dr.P a b = dr.mass b * dr.P b a)
    (hPr1 : ‖pNat dr‖ ≤ 1) (hQr : ‖analyticQ dr.G dr.β‖ ≤ 1 / 2)
    (hθ : ∀ a, dr.mass a ≤ 4 * Real.exp t * d.mass a)
    (hheat : ∀ j : ℕ, J < j → ∀ f : Site l → ℝ,
      ∑ x, dr.mass x * ((lazyP (of dr.P) ^ j) *ᵥ f) x ^ 2 ≤
        (C * (j : ℝ) ^ (-(1 / 2 : ℝ)) + C * L0) ^ 2 * (∑ x, dr.mass x * |f x|) ^ 2)
    (hPk : ‖pNat d - refQ (pNat dr) t‖ ≤ η)
    (hQk : ‖analyticQ d.G d.β - refQ (analyticQ dr.G dr.β) t‖ ≤ η)
    (hCP : 16 * C ≤ CP)
    (htgt : 2 * η + Real.exp (-t) * (4 + 2 * J) ≤ 𝔟 ^ (-(dExp / 10000))) :
    SmoothLine d 𝔟 CP := by
  obtain ⟨T, R, e, hPTR, -, hT, -, hTsup, hR, he, hsum⟩ :=
    lateSmoothSteps_split d dr J ht hC hL0 hL0t hm hβ hy hrev hmr hβr hyr hrevr hPr1 hQr hθ
      hheat hPk hQk
  have hop : 0 ≤ opNorm (analyticQ d.G d.β) := Real.sInf_nonneg fun _ hs => hs.1
  have he' : e ≤ 𝔟 ^ (-(dExp / 10000)) := by linarith
  have hmass : ∀ x, 0 < d.mass x := fun x => by
    have : d.mass x = d.β / d.m * d.y x ^ 2 := rfl
    rw [this]
    have := hy x
    positivity
  intro f
  have h := smooth_line_of_split (M := pKer d) hmass (by positivity) he
    (fun a b => by simp only [pKer, of_apply]; exact hPTR a b) hT hTsup hR f
  have h1 : 0 ≤ fieldNorm 1 d.mass f := by
    rw [smo_norm_one]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hmass x).le (abs_nonneg _)
  have h2 : 0 ≤ fieldNorm 2 d.mass f := by
    rw [smo_norm_two]
    exact Real.sqrt_nonneg _
  calc fieldNorm 2 d.mass (pKer d *ᵥ f)
        ≤ 16 * C * fieldNorm 1 d.mass f + e * fieldNorm 2 d.mass f := h
    _ ≤ CP * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f :=
        add_le_add (mul_le_mul_of_nonneg_right hCP h1) (mul_le_mul_of_nonneg_right he' h2)

end Comparison

/-! ### The jumps of `Q` and `𝒫^♮` at a join -/

section Join

open scoped Matrix.Norms.L2Operator

/-- Conjugation by two real diagonals multiplies the counting operator bound by their sup
bounds. -/
private theorem smo_diag_op {A : Matrix (Site l) (Site l) ℂ} {a U W : ℝ} (u w : Site l → ℝ)
    (hA : OpNormLe A a) (hU : ∀ x, |u x| ≤ U) (hW : ∀ x, |w x| ≤ W) :
    OpNormLe (diagonal (fun x => (u x : ℂ)) * A * diagonal (fun x => (w x : ℂ))) (U * W * a) := by
  intro x
  set y : Site l → ℂ := fun c => (w c : ℂ) * x c with hy
  have e : (diagonal (fun x => (u x : ℂ)) * A * diagonal (fun x => (w x : ℂ))) *ᵥ x =
      fun b => (u b : ℂ) * (A *ᵥ y) b := by
    funext b
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
    congr 2
    funext c
    rw [mulVec_diagonal]
  rw [e]
  have h1 : ∑ b, ‖(u b : ℂ) * (A *ᵥ y) b‖ ^ 2 ≤ U ^ 2 * ∑ b, ‖(A *ᵥ y) b‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hU b) 2) (sq_nonneg _)
  have h3 : ∑ b, ‖y b‖ ^ 2 ≤ W ^ 2 * ∑ b, ‖x b‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hW b) 2) (sq_nonneg _)
  have h2 := hA y
  have hU2 : 0 ≤ U ^ 2 := sq_nonneg _
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg _
  calc ∑ b, ‖(u b : ℂ) * (A *ᵥ y) b‖ ^ 2 ≤ U ^ 2 * (a ^ 2 * ∑ b, ‖y b‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hU2)
    _ ≤ U ^ 2 * (a ^ 2 * (W ^ 2 * ∑ b, ‖x b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 ha2) hU2
    _ = (U * W * a) ^ 2 * ∑ b, ‖x b‖ ^ 2 := by ring

/-- A kernel bound on `L²(c)` with `c > 0` has a nonnegative constant. -/
private theorem smo_cfield_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : CFieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h fun _ => 1
  have hpos : 0 < cFieldNorm 2 c (fun _ => (1 : ℂ)) := by
    unfold cFieldNorm
    refine Real.rpow_pos_of_pos (Finset.sum_pos (fun x _ => by simp [hc x]) Finset.univ_nonempty) _
  have h0 : 0 ≤ cFieldNorm 2 c (M *ᵥ fun _ => 1) := by
    unfold cFieldNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x).le (Real.rpow_nonneg (norm_nonneg _) _)) _
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.1 hneg) hpos
  linarith

/-- A real kernel bound on `L²(c)` with `c > 0` has a nonnegative constant. -/
private theorem smo_field_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℝ} {t : ℝ} (h : FieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h fun _ => 1
  have hpos : 0 < fieldNorm 2 c (fun _ => (1 : ℝ)) := by
    unfold fieldNorm
    refine Real.rpow_pos_of_pos (Finset.sum_pos (fun x _ => by simp [hc x]) Finset.univ_nonempty) _
  have h0 : 0 ≤ fieldNorm 2 c (M *ᵥ fun _ => 1) := by
    unfold fieldNorm
    exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x).le (Real.rpow_nonneg (abs_nonneg _) _)) _
  by_contra hneg
  have := mul_neg_of_neg_of_pos (not_le.1 hneg) hpos
  linarith

/-- `‖𝒬′ − 𝒬‖_{L²(c)} ≤ t` is the counting bound `t` for `RQ′R⁻¹ − Q`, `R = diag(y/y′)`. -/
private theorem smo_cfield (d d' : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hy' : ∀ a, 0 < d'.y a) {t : ℝ}
    (h : CFieldOpLe 2 d.mass (d'.Qd - d.Qd) t) :
    OpNormLe (of fun a b => ((d.y a / d'.y a : ℝ) : ℂ) * analyticQ d'.G d'.β a b *
      ((d'.y b / d.y b : ℝ) : ℂ) - analyticQ d.G d.β a b) t := by
  intro x
  set M : Matrix (Site l) (Site l) ℂ := of fun a b => ((d.y a / d'.y a : ℝ) : ℂ) *
    analyticQ d'.G d'.β a b * ((d'.y b / d.y b : ℝ) : ℂ) - analyticQ d.G d.β a b with hM
  have hh : 0 < d.β / d.m := div_pos hβ hm
  have hnorm : ∀ g : Site l → ℂ, cFieldNorm 2 d.mass g =
      Real.sqrt (d.β / d.m * ∑ a, d.y a ^ 2 * ‖g a‖ ^ 2) := by
    intro g
    unfold cFieldNorm
    rw [Real.sqrt_eq_rpow, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change d.h * d.y a ^ 2 * _ = _
    simp only [RespData.h]
    ring
  set f : Site l → ℂ := fun b => x b / (d.y b : ℂ) with hf
  have hent : ∀ a, ((d'.Qd - d.Qd) *ᵥ f) a = (M *ᵥ x) a / (d.y a : ℂ) := by
    intro a
    simp only [mulVec, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy b).ne'
    have hya' : (d'.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy' a).ne'
    have hyb' : (d'.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy' b).ne'
    simp only [hM, hf, Matrix.sub_apply, of_apply, RespData.Qd, analyticQ]
    push_cast
    field_simp
  have h1 := h f
  rw [hnorm, hnorm] at h1
  have e1 : ∑ a, d.y a ^ 2 * ‖((d'.Qd - d.Qd) *ᵥ f) a‖ ^ 2 = ∑ a, ‖(M *ᵥ x) a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hent, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy a), div_pow]
    field_simp [(hy a).ne']
  have e2 : ∑ a, d.y a ^ 2 * ‖f a‖ ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hf, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hy a), div_pow]
    field_simp [(hy a).ne']
  rw [e1, e2] at h1
  have hA0 : 0 ≤ Real.sqrt (d.β / d.m * ∑ a, ‖(M *ᵥ x) a‖ ^ 2) := Real.sqrt_nonneg _
  have h2 := pow_le_pow_left₀ hA0 h1 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  have h3 : d.β / d.m * ∑ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ d.β / d.m * (t ^ 2 * ∑ a, ‖x a‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h3 hh

/-- The jump of `Q` at a join (§15, (15.3) [co:active] with the move of `y`): if `𝒬` moves by
`ξ` on `L²(c)`, `y` moves by the relative amount `T ≤ 1/2` and `‖Q‖ ≤ 1` before the jump,
then `Q` moves by at most `3ξ + 4T` in the counting operator norm. -/
private theorem smo_Q_jump (d d' : RespData l) (ξ T : ℝ) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ a, 0 < d.y a) (hT0 : 0 ≤ T) (hT1 : T ≤ 1 / 2)
    (hyT : ∀ a, |d'.y a - d.y a| ≤ T * d.y a) (hQ : ‖analyticQ d.G d.β‖ ≤ 1)
    (hJ : JumpActive d d' ξ) :
    ‖analyticQ d'.G d'.β - analyticQ d.G d.β‖ ≤ 3 * ξ + 4 * T := by
  obtain ⟨-, ⟨t₁, t₂, ht12, hQd, hP⟩, -⟩ := hJ
  have hc : ∀ x, 0 < d.mass x := fun x => by
    change 0 < d.h * d.y x ^ 2
    have := hy x
    have : 0 < d.h := div_pos hβ hm
    positivity
  have ht₁ := smo_cfield_nonneg hc hQd
  have ht₂ := smo_field_nonneg hc hP
  have hy' : ∀ a, 0 < d'.y a := fun a => by
    have := (abs_le.mp (hyT a)).1
    nlinarith [hy a]
  have hM := lateSmoothSteps_norm_le ht₁ (smo_cfield d d' hm hβ hy hy' hQd)
  set M : Matrix (Site l) (Site l) ℂ := of fun a b => ((d.y a / d'.y a : ℝ) : ℂ) *
    analyticQ d'.G d'.β a b * ((d'.y b / d.y b : ℝ) : ℂ) - analyticQ d.G d.β a b with hMdef
  set Q := analyticQ d.G d.β with hQdef
  set u : Site l → ℝ := fun a => d'.y a / d.y a with hu
  set v : Site l → ℝ := fun a => d.y a / d'.y a with hv
  have hu1 : ∀ a, |u a| ≤ 3 / 2 := fun a => by
    have h1 := abs_le.mp (hyT a)
    rw [hu, abs_of_pos (div_pos (hy' a) (hy a)), div_le_iff₀ (hy a)]
    nlinarith [hy a]
  have hv1 : ∀ a, |v a| ≤ 2 := fun a => by
    have h1 := abs_le.mp (hyT a)
    rw [hv, abs_of_pos (div_pos (hy a) (hy' a)), div_le_iff₀ (hy' a)]
    nlinarith [hy a]
  have hu2 : ∀ a, |u a - 1| ≤ T := fun a => by
    have e : u a - 1 = (d'.y a - d.y a) / d.y a := by
      rw [hu]; field_simp [(hy a).ne']
    rw [e, abs_div, abs_of_pos (hy a), div_le_iff₀ (hy a)]
    exact hyT a
  have hv2 : ∀ a, |v a - 1| ≤ 2 * T := fun a => by
    have e : v a - 1 = -(d'.y a - d.y a) / d'.y a := by
      rw [hv]; field_simp [(hy' a).ne']; ring
    rw [e, abs_div, abs_neg, abs_of_pos (hy' a), div_le_iff₀ (hy' a)]
    have h1 := abs_le.mp (hyT a)
    nlinarith [hyT a, hy a]
  have hsplit : analyticQ d'.G d'.β - Q =
      diagonal (fun a => (u a : ℂ)) * M * diagonal (fun a => (v a : ℂ)) +
        (diagonal (fun a => ((u a - 1 : ℝ) : ℂ)) * Q * diagonal (fun a => (v a : ℂ)) +
          diagonal (fun a => ((1 : ℝ) : ℂ)) * Q * diagonal (fun a => ((v a - 1 : ℝ) : ℂ))) := by
    ext a b
    have hya : (d.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy a).ne'
    have hyb : (d.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy b).ne'
    have hya' : (d'.y a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy' a).ne'
    have hyb' : (d'.y b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy' b).ne'
    simp only [hMdef, hu, hv, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal,
      of_apply]
    push_cast
    field_simp
    ring
  have h1 := lateSmoothSteps_norm_le (by positivity)
    (smo_diag_op u v ((lateSmoothSteps_opNormLe_iff ht₁).2 hM) hu1 hv1)
  have hQn := (lateSmoothSteps_opNormLe_iff (zero_le_one)).2 hQ
  have h2 := lateSmoothSteps_norm_le (by positivity)
    (smo_diag_op (fun a => u a - 1) v hQn hu2 hv1)
  have h3 := lateSmoothSteps_norm_le (by positivity)
    (smo_diag_op (fun _ => (1 : ℝ)) (fun a => v a - 1) hQn (fun _ => le_of_eq (abs_one)) hv2)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h1 (norm_add_le _ _)).trans ?_
  have h4 := add_le_add h2 h3
  nlinarith

end Join

/-! ### The frame of a node of the `ℰ`-process -/

/-- The square of a real vector is nonnegative. -/
private theorem smo_sq_nonneg (w : Site l → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The stopping index of a stage is at least `m` when the node condition holds at the first `m`
nodes of the stage. -/
private theorem smoothWindow_leStop {OK : ℕ → Prop} {k : ℕ → ℕ} {j m : ℕ} (hm : m ≤ k (j + 1) - k j)
    (h : ∀ r < m, OK (k j + r)) : m ≤ stageStop OK k j := by
  classical
  unfold stageStop
  split_ifs with h'
  · rw [Nat.le_find_iff]
    exact fun r hr hc => hc.2 (h r hr)
  · exact hm

/-! ### The reference operators of (13.1) along the grid -/

/-- `c₀ = β/𝔪` of the free reference is `Y³/𝔪²`. -/
theorem smoothWindow_c0 {E 𝔪 : ℝ} {m : ℂ} (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) :
    (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m = m.im ^ 3 / 𝔪 ^ 2 := by
  simp only [clData, remVar, neg_zero, Real.exp_zero]
  field_simp

/-- Under the field line with `Δ ≤ 1/2`, `|y − 1| ≤ Δ`. -/
theorem smoothWindow_y {m : ℂ} (hY : 0 < m.im) {d : RespData l} {Δ : ℝ}
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : |d.y x - 1| ≤ Δ := by
  have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
  rw [Complex.sub_im, h2] at h3
  exact h3.trans (h x)

/-! ### A node of the run of a stage -/

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state of the run of stage `r` is a positive solution at every successful node of the
stage, the incoming state of the next join included. -/
theorem smoothWindow_rootState (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (r i : ℕ) (hji : k r ≤ i)
    (hij : i ≤ k (r + 1)) (hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) :
    RootState (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i) := by
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hrs := stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω
  rcases hij.lt_or_eq with hlt | heq
  · rw [stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at hsome
    have hR : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i =
        stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by rw [stageRoot_eq_E, hE]
    have h1 := hrs.2 i ((hk.monotone (Nat.zero_le r)).trans hji) (by rw [hR]; exact hsome)
    rwa [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i,
      ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hlt] at h1
  · subst heq
    rw [stageRunE_eq_pre] at hsome
    have hP : stagePreRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω (r + 1) =
        stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) := by rw [stagePreRoot_eq_E, hE]
    have h1 := hrs.1 (r + 1) (by rw [hP]; exact hsome)
    rwa [← stagePreE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω (r + 1),
      ← stageRunDataE_eq_pre E 𝔪 𝔟 ρ m g ℰ k ω r] at h1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root just after a successful jump is `Y` times the field of the continued state of
Proposition 9 [co:jump]. -/
private theorem smoothWindow_post (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r : ℕ)
    (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome)
    (hjump : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)) :
    stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) = some (fun x => (m.im : ℂ) *
      (jumpState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟)).ν x) := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hroot
  have e : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r = stagePreOfE E 𝔪 m g ℰ k ω r (some ν) := by
    rw [stagePreE, hν]
  rw [e] at hjump ⊢
  rw [stageRunE, Nat.sub_self, baseRun, hν, stagePostE, Option.bind_some, ite_eq_left hjump]

/-- The jump changes the field by `yu` with `‖u‖_∞ ≤ t`. -/
private theorem smo_jump_nu (d : RespData l) (ℰ : Matrix (Site l) (Site l) ℝ) {t : ℝ}
    (h : JumpOk d ℰ t) (x : Site l) : ‖(jumpState d ℰ t).ν x - d.ν x‖ ≤ |d.y x| * t := by
  unfold jumpState
  rw [dite_eq_left h]
  change ‖d.ν x + (d.y x : ℂ) * h.exists.choose x - d.ν x‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.exists.choose_spec.1 x) (abs_nonneg _)


/-- The step of a node with its step ball: the base step from the root of the node returns the
continuation branch, which moves the root by at most `ρ/2`. -/
private theorem smo_branch {H0 : Matrix (Site l) (Site l) ℂ} {E γ V ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} (hRS : RealSym H0) (hγ : 0 < γ)
    (hV : (l : ℝ) ^ 2 ≤ V) (hβV : (remVar γ p.2)⁻¹ ≤ V)
    (hroot : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀)
    (hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3))
    (hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    ∀ q ∈ stepTestBound_U V ρ p,
      baseStep H0 E γ ρ q ν₀ = some (stepTestBound_nu H0 E γ ρ ν₀ q) ∧
        ∀ x, ‖stepTestBound_nu H0 E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2 := by
  obtain ⟨Cd, A, -, -, hbr⟩ := stb_branch_ex
  exact (hbr l H0 E γ V ρ p ν₀ hRS hγ hV hβV hroot hinv hcap hρ hρle).2.2.2.1

/-- The base Hamiltonian of a stage is real symmetric. -/
private theorem smo_realSym {Ω : Type*} (Y : ℝ) (ℰ : ℕ → Ω → Matrix (Site l) (Site l) ℝ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : Ω) (r : ℕ) : RealSym (stageBaseE Y ℰ ω r) := by
  have hS : ((∑ j' ∈ Finset.range r, ℰ j' ω)ᵀ) = ∑ j' ∈ Finset.range r, ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBaseE, hh.2]

/-- The data of a node of the run of stage `r` at which the ordinary conditions hold: the node
step, the node premises of the step expansion, the positive solution, `‖Q‖ ≤ 1/4`,
`|y − 1| ≤ Δ` and `J₀/𝔪 ≤ 𝔟^{−d/12}`. -/
theorem smoothWindow_bundle {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
    (h : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (r i : ℕ) (hji : k r ≤ i) (hij : i < k (r + 1)) (ht : gridTime g i ≤ 60 * Real.log 𝔪)
    (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (r + 1)
    let ν₀ := (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).getD 0
    let p := (gridX g γ i ω, gridTime g i)
    let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i
    (∀ q ∈ stepTestBound_U V ρ p,
      baseStep H0 E γ ρ q ν₀ = some (stepTestBound_nu H0 E γ ρ ν₀ q) ∧
        ∀ x, ‖stepTestBound_nu H0 E γ ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2) ∧
      (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome ∧ (remVar γ (gridTime g i))⁻¹ ≤ V ∧
      IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ ∧
      InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData H0 E γ m.im p ν₀).Lap *ᵥ f)) ∧
      RootState d ∧ OpNormLe (analyticQ d.G d.β) (1 / 4) ∧
      (∀ x, |d.y x - 1| ≤ C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) ∧
      d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) ∧ 0 ≤ d.J 0 / d.m := by
  intro γ H0 ν₀ p d
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have hγ : 0 < γ := one_div_pos.2 h𝔪0
  have ht0 : 0 ≤ gridTime g i := stb_time_nonneg g i
  obtain ⟨hβV, W, hW0, hW2, hgapW⟩ := h.hgap _ ht0 ht
  obtain ⟨hsome, hroot, hinv, hcap, hlap, hQ⟩ := stageRun_ordNode E 𝔪 𝔟 ρ CP Bs C ϑ V W m g
    ℰ k ω r i hs hk h𝔪0 hY h.h𝔟 hji hij h.hΔ h.hQ h.hcapV hW0 hW2 hgapW hord
  have hstep := smo_branch (H0 := H0) (E := E) (γ := γ) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (smo_realSym m.im ℰ hs ω (r + 1)) hγ h.hlV hβV hroot hinv hcap h.hρ h.hρV
  have hRSd : RootState d :=
    smoothWindow_rootState E 𝔪 𝔟 ρ m g ℰ k ω hs hk h𝔪0 hY h.h𝔟 r i hji hij.le hsome
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i hji hij
  have hO : scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m d (gridTime g i) := by
    rw [hdE]; exact hord.2
  have hm0 : 0 < d.m := hRSd.2.1
  have hJ0 : 0 ≤ d.J 0 := by
    have hmass := (field_markov d hRSd).2.2.2.2.1
    exact Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hO.2.2.2.2.2.1.trans hO.2.2.2.2.2.2.1
    linarith
  exact ⟨hstep, hsome, hβV, hroot, hinv, hcap, hlap, hRSd, hQ, fun x => smoothWindow_y hY hO.1 x,
    hε, div_nonneg hJ0 hm0.le⟩

/-! ### The path of the `ℰ`-process up to a node -/

/-- On the start event, the draw bounds of the tests and the joins, with the ordinary condition at
the nodes before `i'`: every run of a stage up to the stage of `i'` succeeds up to `i'`, and the
stopping index of each of these stages lies beyond `i'`. -/
theorem smoothWindow_path {E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V CP Bs : ℝ} {m : ℂ}
    (h : scalarField_Env l E 𝔪 𝔟 ρ C ϑ cg Cg B₀ V m) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    (N j s i' : ℕ) (hjN : j < N) (hkN : k N ≤ n)
    (hsw : gridTime g (k N) = 60 * Real.log 𝔪)
    (hstart : (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome)
    (hdraw : ∀ r ≤ j, ∀ i, k r ≤ i →
      i < k r + stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r → i < n →
      ∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)))
    (hjump : ∀ r ≤ j + 1, JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hstep : ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ)
    (hsj : s ≤ j + 1) (hlo : k s ≤ i') (hhi : i' ≤ k (s + 1)) (hlast : s = j + 1 → i' = k s)
    (hOrd : ∀ i, k 0 ≤ i → i < i' →
      scalarField_Ord E 𝔪 𝔟 CP Bs C ϑ m (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) (gridTime g i)) :
    i' ≤ n ∧ (∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪) ∧ ∀ r ≤ s,
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hi'j : i' ≤ k (j + 1) := by
    rcases hsj.lt_or_eq with h' | h'
    · exact hhi.trans (hk.monotone (by omega))
    · rw [hlast h', h']
  have hi'N : i' ≤ k N := hi'j.trans (hk.monotone (by omega))
  have htime : ∀ i ≤ i', gridTime g i ≤ 60 * Real.log 𝔪 := fun i hi =>
    hsw ▸ stb_time_mono g (hi.trans hi'N)
  refine ⟨hi'N.trans hkN, htime, ?_⟩
  -- one stage from the success at its first node
  have hstage : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome →
      (∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome) ∧
      (∀ i, k r ≤ i → i < min (k (r + 1)) i' → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) ∧
      min (k (r + 1)) i' - k r ≤ stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r := by
    intro r hr h0
    have hkr : k r ≤ i' := (hk.monotone hr).trans hlo
    have hkr1 : k r < k (r + 1) := hk (Nat.lt_add_one r)
    have hOK : ∀ i, k r ≤ i → i < min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome →
        stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i := by
      intro i hi hlt hsome
      refine ⟨?_, hOrd i ((hk.monotone (Nat.zero_le r)).trans hi) (by omega)⟩
      rwa [← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i hi (by omega)]
    have key : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        ∀ i₁, k r ≤ i₁ → i₁ ≤ i → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i₁).isSome := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _ i₁ h1 h2
        rw [le_antisymm h2 h1]
        exact h0
      | succ i hi ih =>
        intro hle i₁ h1 h2
        have ih' := ih (by omega)
        rcases h2.lt_or_eq with h2 | h2
        · exact ih' i₁ h1 (by omega)
        subst h2
        have hir : i < k (r + 1) := by omega
        have hii : i < i' := by omega
        have hrj : r ≤ j := by
          by_contra hrj
          have hrs : r = s := by omega
          have := hlast (by omega)
          rw [← hrs] at this
          omega
        have hord : ∀ i₂, k r ≤ i₂ → i₂ ≤ i → stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i₂ :=
          fun i₂ h3 h4 => hOK i₂ h3 (by omega) (ih' i₂ h3 h4)
        have hstop : i + 1 - k r ≤
            stageStop (stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω) k r :=
          smoothWindow_leStop (by omega) fun r' hr' => hord (k r + r') (by omega) (by omega)
        have hin : i < n := by omega
        have hd := hdraw r hrj i hi (by omega) hin
        have hbs := (smoothWindow_bundle h g ℰ k ω hs hk r i hi hir (htime i hii.le)
          (hord i hi le_rfl)).1
        have hmem : (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈
            stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i) := by
          change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            |gridTime g (i + 1) - gridTime g i| < _
          rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
          exact hstep i hin hd
        have h5 := (hbs _ hmem).1
        obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1 (ih' i hi le_rfl)
        rw [hν₀, Option.getD_some] at h5
        rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω r i hi, hν₀, Option.bind_some, h5]
        rfl
    have hsome : ∀ i, k r ≤ i → i ≤ min (k (r + 1)) i' →
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome :=
      fun i hi hle => key i hi hle i hi le_rfl
    refine ⟨hsome, fun i hi hlt => hOK i hi hlt (hsome i hi hlt.le), ?_⟩
    refine smoothWindow_leStop (by omega) fun r' hr' => ?_
    exact hOK (k r + r') (by omega) (by omega) (hsome _ (by omega) (by omega))
  -- the success at the first node of each stage
  have hfirst : ∀ r ≤ s, (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r (k r)).isSome := by
    intro r
    induction r with
    | zero =>
      intro _
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome := hstart
      rw [smoothWindow_post E 𝔪 𝔟 ρ m g ℰ k ω 0 hroot (hjump 0 (by omega))]
      rfl
    | succ r ih =>
      intro hr
      have h1 := (hstage r (by omega) (ih (by omega))).1
      have h2 : k (r + 1) ≤ i' := (hk.monotone hr).trans hlo
      have hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω (r + 1)).isSome := by
        rw [← stageRunE_eq_pre]
        exact h1 _ (hk.monotone (Nat.le_succ r)) (le_min le_rfl h2)
      rw [smoothWindow_post E 𝔪 𝔟 ρ m g ℰ k ω (r + 1) hroot (hjump (r + 1) (by omega))]
      rfl
  exact fun r hr => hstage r hr (hfirst r hr)

end Run

/-! ### The facts of the window and the smallness of the errors -/

/-- In the window the numerical facts of the nodes hold with `V = (4/c_g + 1)l²`. -/
theorem smoothWindow_env (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (B₀ Ab aρ C ϑ : ℝ)
    (hB₀ : 0 ≤ B₀) (hAb : 1 ≤ Ab) (haρ : 19 ≤ aρ) (hC : 0 < C) (hϑ : 0 < ϑ) :
    ∃ 𝔪₁ : ℝ, 2048 ≤ 𝔪₁ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    scalarField_Env l E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) C ϑ cg Cg B₀ ((4 / cg + 1) * (l : ℝ) ^ 2) m ∧
      𝔪 ≤ (l : ℝ) ^ 2 ∧ 𝔟 ≤ (l : ℝ) ^ 2 ∧ 𝔪 ^ (1 / Ab) ≤ 𝔟 ∧
      min aE 1 * Real.log 𝔪 / 16 ≤ m.im := by
  obtain ⟨𝔪f, h𝔪f, hframe⟩ := stb_frame aE haE B₀ Ab aρ C ϑ hAb haρ hC hϑ
  obtain ⟨𝔪v, -, hV⟩ := scV_window aE cg Cg haE hcg
  obtain ⟨𝔪u, -, hU⟩ := refU_window aE cg Cg 0 haE hcg (by norm_num)
  obtain ⟨𝔪e, -, henv⟩ := stb_env aE haE
  refine ⟨max (max 𝔪f 𝔪v) (max 𝔪u 𝔪e), h𝔪f.trans ((le_max_left _ _).trans (le_max_left _ _)),
    ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB E hE m hm hgapR
  have h𝔪f' : 𝔪f ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪2 : 2048 ≤ 𝔪 := h𝔪f.trans h𝔪f'
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  obtain ⟨h𝔟1, h𝔟low, hQ, hΔ, -, -, hY8, hYm, hl64, -⟩ :=
    hframe 𝔪 𝔟 h𝔪f' h𝔟0 h𝔪𝔟 l hl32 hlB E hE m hm
  have hY0 : 0 < m.im := by linarith
  obtain ⟨-, -, hYlog, -⟩ := henv 𝔪 (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪) l
    hl4 E hE m hm
  have hv := hV 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪) l hl32 E hE m hm hgapR
  obtain ⟨hU0le, hVs, hcapV, hVγ, hγV, hVY, hYV, hlV, hρV⟩ := hv
  have h13 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    calc 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one _
  have hfree : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h13 le_rfl m hm
  have hU1 : LoewnerLe offConst (stepTestBound_Uref (l := l) E 𝔪 m 0) :=
    (hU 𝔪 (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪) l hl4 E hE m hm hfree 0 le_rfl
      (by simp)).1
  have h64 : 𝔪 ≤ 𝔪 ^ 64 := le_self_pow₀ h𝔪1 (by norm_num)
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := h64.trans hl64
  have h𝔟L : 𝔟 ≤ (l : ℝ) ^ 2 := by
    have h2 : 2 * 𝔪 ≤ 𝔪 ^ 2 := by nlinarith
    have h3 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    linarith
  set V : ℝ := (4 / cg + 1) * (l : ℝ) ^ 2 with hVdef
  have hVpos : 0 < V := lt_of_lt_of_le h𝔪0 (h𝔪L.trans hlV)
  have hlcg : 0 ≤ 2 * (l : ℝ) ^ 2 / cg := by positivity
  have h2cg : 2 * (l : ℝ) ^ 2 / cg ≤ V := by
    have h1 : 2 * (l : ℝ) ^ 2 / cg ≤ 4 / cg * (l : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div]
      gcongr
      norm_num
    have h2 : 4 / cg * (l : ℝ) ^ 2 ≤ V := by
      rw [hVdef]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact h1.trans h2
  have hUV : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V • 1) := by
    intro f
    refine (hU0le f).trans ?_
    rw [smul_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h2cg (smo_sq_nonneg f)
  have hc0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1) := fun s hs0 =>
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_exp hs0))
  have hVs' : ∀ s : ℝ, 0 ≤ s → s ≤ 60 * Real.log 𝔪 →
      2 * (2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1)) ≤ V ∧
        (remVar (1 / 𝔪) s)⁻¹ ≤ V := by
    intro s hs0 hs
    have h1 := hVs s hs0 hs
    rwa [smoothWindow_c0 (l := l) (E := E) h𝔪0 hY0] at h1
  refine ⟨⟨h𝔪2, hY8, hYm, h𝔟1, hQ, hΔ, hcg, hm, hfree, hB₀, hlB, hcapV, hVγ, hγV, hVY, hYV, hlV,
    Real.rpow_pos_of_pos (lt_of_lt_of_le h𝔪0 h𝔪L) _, hρV aρ haρ, hU1, hUV,
    fun s hs0 hs => ?_, fun s hs0 hs => ?_⟩, h𝔪L, h𝔟L, h𝔟low, hYlog⟩
  · have h1 := (hVs' s hs0 hs).1
    linarith
  · obtain ⟨h1, h2⟩ := hVs' s hs0 hs
    refine ⟨h2, 2 * (l : ℝ) ^ 2 / cg + (m.im ^ 3 / 𝔪 ^ 2)⁻¹ * (Real.exp s - 1), ?_, h1, ?_⟩
    · have h3 : 0 < 2 * (l : ℝ) ^ 2 / cg := by
        have : (0 : ℝ) < (l : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
        positivity
      linarith [hc0 s hs0]
    · have h4 := refL_gap (l := l) 𝔪 E m cg Cg (2 * (l : ℝ) ^ 2 / cg) s h𝔪0 hY0 hcg hm hfree
        (by
          have : (0 : ℝ) < (l : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
          positivity) hs0 hU0le
      rw [← smoothWindow_c0 (l := l) (E := E) h𝔪0 hY0]
      exact h4

/-- The mesh bounds of a step with a good draw: `‖ΔZ‖ + Δs ≤ 2μ^{5/12}` and
`‖ΔZ‖³ + Δs^{3/2} ≤ 2μ^{1/4}Δs` for a mesh `≤ μ ≤ 1`. -/
private theorem smoothWindow_mesh {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i < n) (hd : ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) {μ : ℝ}
    (hμ : g.mesh ≤ μ) (hμ1 : μ ≤ 1) :
    ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ + (gridTime g (i + 1) - gridTime g i) ≤
        2 * μ ^ (5 / 12 : ℝ) ∧
      ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) ≤
        2 * μ ^ (1 / 4 : ℝ) * (gridTime g (i + 1) - gridTime g i) := by
  set τ := gridTime g (i + 1) - gridTime g i with hτ
  set v := g.stepVarN γ i with hv
  have hv0 : 0 < v := stb_stepVar_pos g hγ hi
  have hτ0 : 0 ≤ τ := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hvτ : v ≤ τ := by
    have h1 := (stb_stepVar g hγ.le i).2
    have h2 : remVar γ (gridTime g i) ≤ 1 := by
      unfold remVar
      have h3 : Real.exp (-gridTime g i) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
      calc γ * Real.exp (-gridTime g i) ≤ 1 * 1 :=
            mul_le_mul hγ1 h3 (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    calc v ≤ remVar γ (gridTime g i) * τ := h1
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right h2 hτ0
      _ = τ := one_mul _
  have hτpos : 0 < τ := lt_of_lt_of_le hv0 hvτ
  have hτμ : τ ≤ μ := (stb_step_le_mesh g i).trans hμ
  have hτ1 : τ ≤ 1 := hτμ.trans hμ1
  have hZ : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ τ ^ (5 / 12 : ℝ) := by
    have h1 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ≤ v ^ (5 / 12 : ℝ) := by
      rw [gridX_succ_sub g γ i hi ω]
      refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv0.le _)).2 fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hd y) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← hv, ← Real.rpow_add hv0]
      norm_num
    exact h1.trans (Real.rpow_le_rpow hv0.le hvτ (by norm_num))
  have hZ0 := norm_nonneg (gridX g γ (i + 1) ω - gridX g γ i ω)
  have h5 : τ ≤ τ ^ (5 / 12 : ℝ) := Real.self_le_rpow_of_le_one hτ0 hτ1 (by norm_num)
  have hμ5 : τ ^ (5 / 12 : ℝ) ≤ μ ^ (5 / 12 : ℝ) := Real.rpow_le_rpow hτ0 hτμ (by norm_num)
  refine ⟨by linarith, ?_⟩
  have h54 : ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ hZ0 hZ 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0]
    norm_num
  have h32 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hτpos hτ1 (by norm_num)
  have h6 : τ ^ (5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) * τ := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hτpos, Real.rpow_one]
  have h7 : τ ^ (1 / 4 : ℝ) * τ ≤ μ ^ (1 / 4 : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ0 hτμ (by norm_num)) hτ0
  linarith

/-- The three requirements on the mesh: with `P = L^{−(A₁+a_ρ+40)}` and `V = KL`, the step `2P`
lies in both correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
private theorem smo_powers {L K C₁ A₁ aρ : ℝ} (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁)
    (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ) (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L) :
    2 * L ^ (-(A₁ + aρ + 40)) <
        1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
      2 * L ^ (-(A₁ + aρ + 40)) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
      C₁ * (K * L) ^ A₁ * (2 * L ^ (-(A₁ + aρ + 40))) ≤ L ^ (-(3 : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (-(A₁ + aρ + 40)) = L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    ring_nf
  have hle1 : ∀ e : ℝ, e ≤ -1 → L ^ e ≤ L⁻¹ := fun e he => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL he
  have hKA : 0 < K ^ A₁ := Real.rpow_pos_of_pos hK _
  have hA : 0 < L ^ (-A₁) := Real.rpow_pos_of_pos hL0 _
  have hR : 0 < L ^ (-aρ) := Real.rpow_pos_of_pos hL0 _
  have h18 : 0 < L ^ (-(18 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hCK : 2 * C₁ * K ^ A₁ * L⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hL0]
    exact h2
  have hKm : (K * L) ^ (-18 : ℝ) = (K ^ 18)⁻¹ * L ^ (-(18 : ℝ)) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
    norm_num
  have hKm' : (K * L) ^ (-A₁) = (K ^ A₁)⁻¹ * L ^ (-A₁) := by
    rw [Real.mul_rpow hK.le hL0.le, Real.rpow_neg hK.le]
  refine ⟨?_, ?_, ?_⟩
  · have h3 : 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) < 3 / 4000 * (K ^ 18)⁻¹ := by
      have h4 : L ^ (-A₁) * L ^ (-(22 : ℝ)) ≤ L⁻¹ := by
        rw [← Real.rpow_add hL0]
        exact hle1 _ (by linarith)
      have h5 : 2 * L⁻¹ < 3 / 4000 * (K ^ 18)⁻¹ := by
        have h6 := inv_strictAnti₀ (by positivity) h1
        rw [mul_inv] at h6
        norm_num at h6 ⊢
        linarith
      linarith
    have h40 : L ^ (-(40 : ℝ)) = L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ)) := by
      rw [← Real.rpow_add hL0]
      norm_num
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos h18 hR)
    rw [hsplit, h40, hKm]
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * (L ^ (-(18 : ℝ)) * L ^ (-(22 : ℝ))))
        = 2 * (L ^ (-A₁) * L ^ (-(22 : ℝ))) * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := by ring
      _ < 3 / 4000 * (K ^ 18)⁻¹ * (L ^ (-(18 : ℝ)) * L ^ (-aρ)) := h7
      _ = 1 / (1000 * (4 / 3)) * ((K ^ 18)⁻¹ * L ^ (-(18 : ℝ))) * L ^ (-aρ) := by ring
  · have h3 : 2 * L ^ (-(40 : ℝ)) < 1 / C₁ * (K ^ A₁)⁻¹ := by
      have h4 : L ^ (-(40 : ℝ)) ≤ L⁻¹ := hle1 _ (by norm_num)
      have h5 : 2 * L⁻¹ < 1 / C₁ * (K ^ A₁)⁻¹ := by
        rw [one_div, ← mul_inv, ← one_div (C₁ * K ^ A₁), lt_div_iff₀ (mul_pos hC₁ hKA)]
        have e : 2 * L⁻¹ * (C₁ * K ^ A₁) = 2 * C₁ * K ^ A₁ * L⁻¹ := by ring
        rw [e]
        exact hCK
      linarith
    have h7 := mul_lt_mul_of_pos_right h3 (mul_pos hA hR)
    rw [hsplit, hKm']
    calc 2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ)))
        = 2 * L ^ (-(40 : ℝ)) * (L ^ (-A₁) * L ^ (-aρ)) := by ring
      _ < 1 / C₁ * (K ^ A₁)⁻¹ * (L ^ (-A₁) * L ^ (-aρ)) := h7
      _ = 1 / C₁ * ((K ^ A₁)⁻¹ * L ^ (-A₁)) * L ^ (-aρ) := by ring
  · have e1 : (K * L) ^ A₁ * L ^ (-A₁) = K ^ A₁ := by
      rw [Real.mul_rpow hK.le hL0.le, mul_assoc, ← Real.rpow_add hL0, add_neg_cancel,
        Real.rpow_zero, mul_one]
    have e2 : L ^ (-aρ) * L ^ (-(40 : ℝ)) = L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have h3 : L ^ (-aρ - 37) ≤ L⁻¹ := hle1 _ (by linarith)
    have h4 : 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hCK.le
    have h5 : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL0.le _
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    rw [one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [hsplit]
    calc C₁ * (K * L) ^ A₁ * (2 * (L ^ (-A₁) * L ^ (-aρ) * L ^ (-(40 : ℝ))))
        = 2 * C₁ * ((K * L) ^ A₁ * L ^ (-A₁)) * (L ^ (-aρ) * L ^ (-(40 : ℝ))) := by ring
      _ = 2 * C₁ * K ^ A₁ * L ^ (-aρ - 37) * L ^ (-(3 : ℝ)) := by rw [e1, e2]; ring

/-- The steps of a good draw on a mesh `≤ L^{−4(A₁+a_ρ+40)}`: the step lies in both
correction balls and the Itô remainder is at most `L^{−3}` per unit time. -/
theorem smoothWindow_steps {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) {𝔪 L K C₁ A₁ aρ : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hL : 1 ≤ L) (hK : 0 < K) (hC₁ : 0 < C₁) (hA₁ : 0 ≤ A₁) (haρ : 19 ≤ aρ)
    (h1 : 8000 / 3 * K ^ 18 < L) (h2 : 2 * C₁ * K ^ A₁ < L)
    (hmesh : g.mesh ≤ L ^ (-(4 * (A₁ + aρ + 40)))) :
    ∀ i < n, (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
          1 / (1000 * (4 / 3)) * (K * L) ^ (-18 : ℝ) * L ^ (-aρ) ∧
        ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
            (gridTime g (i + 1) - gridTime g i) < 1 / C₁ * (K * L) ^ (-A₁) * L ^ (-aρ) ∧
        C₁ * (K * L) ^ A₁ *
            (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
              (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
          L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i) := by
  intro i hi hd
  have hL0 : 0 < L := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hp1, hp2, hp3⟩ := smo_powers hL hK hC₁ hA₁ haρ h1 h2
  set μ : ℝ := L ^ (-(4 * (A₁ + aρ + 40))) with hμ
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hμ5 : μ ^ (5 / 12 : ℝ) ≤ L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hμ4 : μ ^ (1 / 4 : ℝ) = L ^ (-(A₁ + aρ + 40)) := by
    rw [hμ, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hγ : (0 : ℝ) < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪
  obtain ⟨h3, h4⟩ := smoothWindow_mesh g (1 / 𝔪) hγ hγ1 ω i hi hd hmesh hμ1
  rw [hμ4] at h4
  have h5 : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) ≤ 2 * L ^ (-(A₁ + aρ + 40)) :=
    h3.trans (by linarith)
  refine ⟨lt_of_le_of_lt h5 hp1, lt_of_le_of_lt h5 hp2, ?_⟩
  have hC0 : 0 ≤ C₁ * (K * L) ^ A₁ :=
    mul_nonneg hC₁.le (Real.rpow_nonneg (mul_nonneg hK.le hL0.le) _)
  refine (mul_le_mul_of_nonneg_left h4 hC0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp3 (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))

/-- The start event gives, at the first node of the first stage, the root of Proposition 7
[cl:out], the field bound and the two form bounds with `δ₀ = C_sY^{−.15}` against
`offConstInv` of the reference. -/
theorem smoothWindow_start {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 𝔟 ρ Ca Cs Bc : ℝ} {jmax : ℕ} {m : ℂ} (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (hk0 : k 0 ≤ n)
    (hst : ω ∈ startEvent (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bc jmax m g (k 0)) :
    (rootPath E (1 / 𝔪) ρ m g ω (k 0)).isSome ∧
      (∀ x, ‖(stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).ν x - m / (m.im : ℂ)‖ ≤
        Cs * m.im ^ (-(0.15 : ℝ))) ∧
      LoewnerLe ((1 - Cs * m.im ^ (-(0.15 : ℝ))) •
          offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0))))
        (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap ∧
      LoewnerLe (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0).Lap
        ((1 + Cs * m.im ^ (-(0.15 : ℝ))) •
          offConstInv (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g (k 0)))) := by
  have hmin : k 0 ≤ min (k 0) n := le_min le_rfl hk0
  have hst' : truncSpace (k 0) ω ∈
      ClGood' (l := l) (Ωs := truncΩ Ωs (k 0)) E 𝔪 𝔟 ρ Ca Cs Bc m (truncNodes g (k 0)) ∩
        startTests E 𝔪 𝔟 ρ jmax m (truncNodes g (k 0)) := hst
  have hLG := hst'.1.1.1 (k 0) hmin
  obtain ⟨hroot0, hbound, -, -, hlo, hhi, -⟩ := hLG
  dsimp only at hbound hlo hhi
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin] at hroot0
  rw [trunc_root E (1 / 𝔪) ρ m g (k 0) ω (k 0) hmin, trunc_X g (k 0) (1 / 𝔪) ω (k 0) hmin,
    trunc_time g (k 0) (k 0) hmin] at hbound hlo hhi
  have hPre0 : stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0 =
      clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
        ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) := by
    have e : stageBaseE (l := l) m.im ℰ ω 0 = hopping l := by
      simp [stageBaseE]
    change baseData (stageBaseE m.im ℰ ω 0) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0) = _
    rw [e]
    rfl
  refine ⟨hroot0, fun x => ?_, ?_, ?_⟩
  · have hop : ∀ M : Matrix (Site l) (Site l) ℂ, 0 ≤ opNorm M := fun M => by
      unfold opNorm
      exact Real.sInf_nonneg fun t ht => ht.1
    rw [hPre0]
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right (hop _)) hbound)
    exact le_ciSup (f := fun x => ‖(clData E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k 0) ω, gridTime g (k 0))
      ((rootPath E (1 / 𝔪) ρ m g ω (k 0)).getD 0)).ν x - m / (m.im : ℂ)‖)
      (Finite.bddAbove_range _) x
  · rw [hPre0]
    exact hlo
  · rw [hPre0]
    exact hhi

/-! ### The clean nodes before the first stage -/

section Clean

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Matrix.Norms.L2Operator

/-- The martingale increment `∑_y ΔZ_y∂_yX + (v/2)(wᵀHw − tr H)` of the tracked quantity `X` at
node `i` of the clean grid (§13.9, the grid form of (13.12) [cl:analytic]). -/
def smooth_inc (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (X : RespData l → Matrix (Site l) (Site l) ℂ)
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) : Matrix (Site l) (Site l) ℂ :=
  let F := comparisonNode_fn E (1 / 𝔪) m.im ρ X ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)
  let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i)
  let w : Site l → ℂ := fun y => (drawAt ω i y : ℂ)
  of fun a b => (∑ y, (((gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) y : ℝ) : ℂ) *
      comparisonStep_lin F p y a b) +
    ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
      (w ⬝ᵥ (comparisonStep_quad F p a b *ᵥ w) - (comparisonStep_quad F p a b).trace)

/-- The data of §13 at node `i` of the clean grid. -/
abbrev smooth_cl (E 𝔪 ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    RespData l :=
  clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One clean step of the comparison (§13.9, the proof of (13.5) [cl:smooth]): the entrywise
expansion with remainder `R` and the drift defect `D` give the step of `dX = (−X + X²)ds + dS`
up to `|Λ|R + ΔsD`. -/
private theorem smo_clean_step {E 𝔪 ρ R D : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {i : ℕ} {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hR : 0 ≤ R) (hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i)
    (hexp : ∀ a b,
      let F := comparisonNode_fn E (1 / 𝔪) m.im ρ X ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)
      let p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i)
      let H := comparisonStep_quad F p a b
      let w : Site l → ℂ := fun y => (drawAt ω i y : ℂ)
      ‖X (smooth_cl E 𝔪 ρ m g ω (i + 1)) a b - X (smooth_cl E 𝔪 ρ m g ω i) a b -
          ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) * genM (1 / 𝔪) F p a b -
          (∑ y, (((gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) y : ℝ) : ℂ) *
            comparisonStep_lin F p y a b) -
          ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) * (w ⬝ᵥ (H *ᵥ w) - H.trace)‖ ≤ R)
    (hdr : ‖genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im ρ X
        ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) -
      (-X (smooth_cl E 𝔪 ρ m g ω i) +
        X (smooth_cl E 𝔪 ρ m g ω i) * X (smooth_cl E 𝔪 ρ m g ω i))‖ ≤ D) :
    ‖X (smooth_cl E 𝔪 ρ m g ω (i + 1)) - X (smooth_cl E 𝔪 ρ m g ω i) -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-X (smooth_cl E 𝔪 ρ m g ω i) +
            X (smooth_cl E 𝔪 ρ m g ω i) * X (smooth_cl E 𝔪 ρ m g ω i)) -
        smooth_inc E 𝔪 ρ m g X ω i‖ ≤
      (Fintype.card (Site l) : ℝ) * R + (gridTime g (i + 1) - gridTime g i) * D := by
  set G := genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im ρ X
    ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)) (gridX g (1 / 𝔪) i ω, gridTime g i) with hG
  set Δs := gridTime g (i + 1) - gridTime g i with hΔs
  set X0 := X (smooth_cl E 𝔪 ρ m g ω i) with hX0
  have e : X (smooth_cl E 𝔪 ρ m g ω (i + 1)) - X0 - (Δs : ℂ) • (-X0 + X0 * X0) -
      smooth_inc E 𝔪 ρ m g X ω i =
      (X (smooth_cl E 𝔪 ρ m g ω (i + 1)) - X0 - (Δs : ℂ) • G - smooth_inc E 𝔪 ρ m g X ω i) +
        (Δs : ℂ) • (G - (-X0 + X0 * X0)) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine lateSmoothSteps_norm_le_entries hR fun a b => ?_
    have h := hexp a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smooth_inc, of_apply] at h ⊢
    convert h using 2
    ring
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΔ]
    exact mul_le_mul_of_nonneg_left hdr hΔ

/-- The quantity `X(clData)` along the continuation step is the observable of the primitive test
of §13.9 for `X = Q` and `X = 𝒫^♮`: `Q(Y⁻¹G, Y²β) = Q(G, β)` and `𝒫^♮ = β|G|²`. -/
private theorem smo_fn_prim (E γ ρ s : ℝ) (m : ℂ) (ν₀ : Site l → ℂ) (hY : 0 < m.im)
    (Z : Site l → ℝ) :
    comparisonNode_fn E γ m.im ρ (fun d => analyticQ d.G d.β) ν₀ (Z, s) =
        analyticQ (fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹
          (remVar γ s) ∧
      comparisonNode_fn E γ m.im ρ (fun d => pNat d) ν₀ (Z, s) =
        of fun a b => ((remVar γ s *
          ‖(fieldPencil (respHam Z) E (remVar γ s) (localRoot E γ ρ s ν₀ Z))⁻¹ a b‖ ^ 2 :
            ℝ) : ℂ) := by
  have hY0 : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  constructor
  · ext a b
    simp only [comparisonNode_fn, clData, analyticQ, of_apply, localRoot, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    field_simp
  · ext a b
    simp only [comparisonNode_fn, clData, pNat, of_apply, localRoot, Matrix.smul_apply,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
    rw [abs_of_pos hY]
    congr 1
    field_simp

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The clean martingale sums of `Q` and `𝒫^♮` over a window of good nodes `[a, b)` with
`s_a ≥ s₀/2` are at most `t + |Λ|τ` (§13.9, the primitive tests at tolerance `t` and the clean
chaos sums at level `τ`). -/
theorem smoothWindow_cleanSigma {E 𝔪 cg ρ t τ : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {a b : ℕ} (hY : 0 < m.im) (hbn : b ≤ n)
    (hgood : ∀ i, a ≤ i → i < b → comparisonStep_good E 𝔪 cg ρ m g ω i)
    (hprim : LatePrimTests E (1 / 𝔪) ρ t m g ω a b)
    {X : RespData l → Matrix (Site l) (Site l) ℂ}
    (hX : X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d)
    (hch : ∀ a' b' : Site l, ‖∑ i ∈ Finset.Ico a b, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
      ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E 𝔪 cg ρ m g X i a' b' ω *ᵥ fun y => (drawAt ω i y : ℂ)) -
        (comparisonStep_quadProc E 𝔪 cg ρ m g X i a' b' ω).trace)‖ ≤ τ) (hτ : 0 ≤ τ) :
    ‖∑ i ∈ Finset.Ico a b, smooth_inc E 𝔪 ρ m g X ω i‖ ≤ t + (Fintype.card (Site l) : ℝ) * τ := by
  set ν : ℕ → Site l → ℂ := fun k => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 with hν
  set Fp : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun i Z =>
    comparisonNode_fn E (1 / 𝔪) m.im ρ X (ν i) (Z, gridTime g i) with hFp
  set Ch : Matrix (Site l) (Site l) ℂ := of fun a' b' => ∑ i ∈ Finset.Ico a b,
    ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
      ((fun y => (drawAt ω i y : ℂ)) ⬝ᵥ
          (comparisonStep_quadProc E 𝔪 cg ρ m g X i a' b' ω *ᵥ fun y => (drawAt ω i y : ℂ)) -
        (comparisonStep_quadProc E 𝔪 cg ρ m g X i a' b' ω).trace) with hCh
  have hsplit : ∑ i ∈ Finset.Ico a b, smooth_inc E 𝔪 ρ m g X ω i =
      gridPrimitive g (1 / 𝔪) Fp ω a b + Ch := by
    ext a' b'
    simp only [gridPrimitive, hCh, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      of_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hai, hib⟩ := Finset.mem_Ico.1 hi
    have hin : i < n := lt_of_lt_of_le hib hbn
    have hg := hgood i hai hib
    simp only [smooth_inc, of_apply, comparisonStep_quadProc, hg, ↓reduceIte,
      gridX_succ_sub g (1 / 𝔪) i hin ω, comparisonStep_lin]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← lateSmoothSteps_opNorm_eq]
    obtain ⟨-, hQ, hP⟩ := hprim
    rcases hX with rfl | rfl
    · convert hQ using 3
      funext i Z
      exact (smo_fn_prim E (1 / 𝔪) ρ (gridTime g i) m (ν i) hY Z).1
    · convert hP using 3
      funext i Z
      exact (smo_fn_prim E (1 / 𝔪) ρ (gridTime g i) m (ν i) hY Z).2
  · exact lateSmoothSteps_norm_le_entries hτ fun a' b' => by
      simp only [hCh, of_apply]
      exact hch a' b'

end Clean

/-! ### The pieces of a window across joins -/

/-- A sum over `[r, e)` split at the joins `k_j ∈ (r, e)`, `j ≤ N`: if every piece with no join
inside has norm at most `τ`, the sum has norm at most `(c + 1)τ`, `c` the number of these
joins. -/
private theorem smo_cuts {M : Type*} [SeminormedAddCommGroup M] (inc : ℕ → M) (k : ℕ → ℕ)
    (hk : StrictMono k) (N r Eb : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpiece : ∀ a b, r ≤ a → a ≤ b → b ≤ Eb →
      (∀ j ≤ N, ¬ (a < k j ∧ k j < b)) → ‖∑ i ∈ Finset.Ico a b, inc i‖ ≤ τ) :
    ∀ e, r ≤ e → e ≤ Eb →
      ‖∑ i ∈ Finset.Ico r e, inc i‖ ≤
        (((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < e)).card + 1 : ℝ) * τ := by
  classical
  suffices H : ∀ c : ℕ, ∀ e, r ≤ e → e ≤ Eb →
      ((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < e)).card ≤ c →
      ‖∑ i ∈ Finset.Ico r e, inc i‖ ≤ ((c : ℝ) + 1) * τ from
    fun e hre heE => H _ e hre heE le_rfl
  intro c
  induction c with
  | zero =>
    intro e hre heE hc
    have h0 : (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < e) = ∅ :=
      Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    refine (hpiece r e le_rfl hre heE fun j hj hc' => ?_).trans (by simp)
    have : j ∈ (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < e) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc'⟩
    rw [h0] at this
    simp at this
  | succ c ih =>
    intro e hre heE hc
    set S := (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < e) with hS
    by_cases hne : S.Nonempty
    · set jm := S.max' hne with hjm
      have hjmS : jm ∈ S := S.max'_mem hne
      obtain ⟨hjmN, hr, he⟩ : jm < N + 1 ∧ r < k jm ∧ k jm < e := by
        have := Finset.mem_filter.1 hjmS
        exact ⟨Finset.mem_range.1 this.1, this.2.1, this.2.2⟩
      have hsplit := (Finset.sum_Ico_consecutive inc hr.le he.le).symm
      rw [hsplit]
      have hsub : (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < k jm) ⊆ S.erase jm := by
        intro j hj
        obtain ⟨hjN, hj1, hj2⟩ := Finset.mem_filter.1 hj
        refine Finset.mem_erase.2 ⟨fun h => by rw [h] at hj2; exact lt_irrefl _ hj2, ?_⟩
        exact Finset.mem_filter.2 ⟨hjN, hj1, hj2.trans he⟩
      have hcard : ((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < k jm)).card ≤ c := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hjmS] at h1
        omega
      have h1 := ih (k jm) hr.le (he.le.trans heE) hcard
      have h2 : ‖∑ i ∈ Finset.Ico (k jm) e, inc i‖ ≤ τ := by
        refine hpiece _ _ hr.le he.le heE fun j hj hc' => ?_
        have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hr.trans hc'.1,
          hc'.2⟩
        have := S.le_max' j hjS
        rw [← hjm] at this
        exact absurd (hk.monotone this) (not_le.2 hc'.1)
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      push_cast
      ring
    · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      refine (hpiece r e le_rfl hre heE fun j hj hc' => ?_).trans ?_
      · have : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc'⟩
        rw [h0] at this
        simp at this
      · have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
        nlinarith

/-- With stage lengths at least `1` there are at most `s_I − s_r + 1` joins in `(r, I]`. -/
private theorem smo_count {N : ℕ} (s : ℕ → ℝ) (hs : Monotone s) (k : ℕ → ℕ)
    (hlen : ∀ j < N, 1 ≤ s (k (j + 1)) - s (k j)) (r I : ℕ) (hrI : r ≤ I) :
    ((((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ I)).card : ℕ) : ℝ) ≤
      s I - s r + 1 := by
  classical
  set S := (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ I) with hS
  have hmono := hs hrI
  by_cases hne : S.Nonempty
  · set ja := S.min' hne
    set jb := S.max' hne
    have hja := Finset.mem_filter.1 (S.min'_mem hne)
    have hjb := Finset.mem_filter.1 (S.max'_mem hne)
    have hsub : S ⊆ Finset.Icc ja jb := fun j hj =>
      Finset.mem_Icc.2 ⟨S.min'_le j hj, S.le_max' j hj⟩
    have hcard : S.card ≤ jb + 1 - ja := (Finset.card_le_card hsub).trans (by simp)
    have hjab : ja ≤ jb := S.min'_le _ (S.max'_mem hne)
    have hjbN : jb ≤ N := by have := Finset.mem_range.1 hjb.1; omega
    have hgap : ∀ d, ja + d ≤ N → (d : ℝ) ≤ s (k (ja + d)) - s (k ja) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := hlen (ja + d) (by omega)
        have h2 := ih (by omega)
        rw [show ja + (d + 1) = ja + d + 1 by ring]
        push_cast
        linarith
    have h1 := hgap (jb - ja) (by omega)
    rw [show ja + (jb - ja) = jb by omega] at h1
    have h2 := hs hjb.2.2
    have h3 := hs hja.2.1.le
    have h4 : ((S.card : ℕ) : ℝ) ≤ ((jb - ja : ℕ) : ℝ) + 1 := by
      have : S.card ≤ (jb - ja) + 1 := by omega
      exact_mod_cast this
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, CharP.cast_eq_zero]
    linarith

/-- The jumps of a window `[r, r + K]` occur at the joins in `(r, r + K]`. -/
private theorem smo_jumps (k : ℕ → ℕ) (N r K : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ Finset.range K, (if r + i + 1 ∈ (Finset.range (N + 1)).image k then c else 0) ≤
      c * ((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ r + K)).card := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 : ((Finset.range K).filter (fun i => r + i + 1 ∈ (Finset.range (N + 1)).image k)).card =
      (((Finset.range K).filter (fun i => r + i + 1 ∈ (Finset.range (N + 1)).image k)).image
        (fun i => r + i + 1)).card :=
    (Finset.card_image_of_injective _ fun a b h => by simpa using h).symm
  have h2 : ((Finset.range K).filter (fun i => r + i + 1 ∈ (Finset.range (N + 1)).image k)).image
      (fun i => r + i + 1) ⊆
      ((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ r + K)).image k := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hiK, hj⟩ := Finset.mem_filter.1 hi
    obtain ⟨j, hjN, hjk⟩ := Finset.mem_image.1 hj
    have := Finset.mem_range.1 hiK
    exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hjN, by omega, by omega⟩, hjk⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  rw [h1]
  exact_mod_cast h3

open scoped Matrix.Norms.L2Operator in
/-- The flow comparison on a window `[r, r + K]` across joins (§13.9 and §14.1, the proof of
(13.5) [cl:smooth] along a stage): if each step of `X` is that of `dX = (−X + X²)ds + dS` up to
`Δs·κ` and a jump `ξ` at each join, the pieces of `S` between joins are at most `τ`, the steps
are at most `μ` and the stages have length at least `1`, then `X_{r+K}` is within
`(t + 2)τ + (3(t + 2)τt + κt + ξ(t + 1) + 6|Λ|²μt)e^{3t}` of the reference flow (13.1),
`t = s_{r+K} − s_r`. -/
private theorem smo_win {X inc : ℕ → Matrix (Site l) (Site l) ℂ} {s : ℕ → ℝ} {k : ℕ → ℕ}
    {N r K : ℕ} {τ κ ξ μ : ℝ} (hk : StrictMono k) (hs : ∀ i, s i ≤ s (i + 1))
    (hμ : ∀ i, s (i + 1) - s i ≤ μ) (hlen : ∀ j < N, 1 ≤ s (k (j + 1)) - s (k j))
    (hX : ∀ i ≤ K, ‖X (r + i)‖ ≤ 1)
    (hpiece : ∀ a b, r ≤ a → a ≤ b → b ≤ r + K → (∀ j ≤ N, ¬ (a < k j ∧ k j < b)) →
      ‖∑ i ∈ Finset.Ico a b, inc i‖ ≤ τ)
    (hstep : ∀ i < K, ‖X (r + i + 1) - X (r + i) - ((s (r + i + 1) - s (r + i) : ℝ) : ℂ) •
        (-X (r + i) + X (r + i) * X (r + i)) - inc (r + i)‖ ≤
      (s (r + i + 1) - s (r + i)) * κ +
        (if r + i + 1 ∈ (Finset.range (N + 1)).image k then ξ else 0))
    (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) :
    ‖X (r + K) - refQ (X r) (s (r + K) - s r)‖ ≤
      (s (r + K) - s r + 2) * τ + (3 * ((s (r + K) - s r + 2) * τ) * (s (r + K) - s r) +
        κ * (s (r + K) - s r) + ξ * (s (r + K) - s r + 1) +
        6 * (Fintype.card (Site l) : ℝ) ^ 2 * μ * (s (r + K) - s r)) *
        Real.exp (3 * (s (r + K) - s r)) := by
  classical
  have hmono : Monotone s := monotone_nat_of_le_succ hs
  set t := s (r + K) - s r with ht
  have ht0 : 0 ≤ t := sub_nonneg.2 (hmono (Nat.le_add_right r K))
  set S : ℕ → Matrix (Site l) (Site l) ℂ := fun i => ∑ i' ∈ Finset.Ico r i, inc i' with hSdef
  have hcnt := smo_count s hmono k hlen r (r + K) (Nat.le_add_right r K)
  have hS : ∀ i ≤ K, ‖S (r + i) - S r‖ ≤ (t + 2) * τ := by
    intro i hi
    have h0 : S r = 0 := by simp [hSdef]
    rw [h0, sub_zero]
    have h1 := smo_cuts inc k hk N r (r + K) hτ hpiece (r + i) (Nat.le_add_right r i)
      (by omega)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hτ)
    have hsub : (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < r + i) ⊆
        (Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ r + K) := fun j hj => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨h1, h2, by omega⟩
    have h2 : (((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j < r + i)).card : ℝ) ≤
        (((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ r + K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hw := lateSmoothSteps_window (S := S) (s := s)
    (ε := fun i => (s (r + i + 1) - s (r + i)) * κ +
      (if r + i + 1 ∈ (Finset.range (N + 1)).image k then ξ else 0)) hs hX hS (fun i hi => by
      have e : S (r + i + 1) - S (r + i) = inc (r + i) := by
        simp only [hSdef]
        rw [Finset.sum_Ico_succ_top (by omega), add_sub_cancel_left]
      rw [e]
      exact hstep i hi)
  refine hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  have htel : ∑ i ∈ Finset.range K, (s (r + i + 1) - s (r + i)) = t := by
    have h := Finset.sum_range_sub (fun i => s (r + i)) K
    simp only [add_zero] at h
    rw [ht, ← h]
    rfl
  have hΔ0 : ∀ i, 0 ≤ s (r + i + 1) - s (r + i) := fun i => sub_nonneg.2 (hs _)
  have hsq : ∑ i ∈ Finset.range K, (s (r + i + 1) - s (r + i)) ^ 2 ≤ μ * t := by
    rw [← htel, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hμ _) (hΔ0 i)
  have hJ := smo_jumps k N r K hξ
  have hsum : ∑ i ∈ Finset.range K, (3 * ((t + 2) * τ) * (s (r + i + 1) - s (r + i)) +
      ((s (r + i + 1) - s (r + i)) * κ +
        (if r + i + 1 ∈ (Finset.range (N + 1)).image k then ξ else 0)) +
      6 * (Fintype.card (Site l) : ℝ) ^ 2 * (s (r + i + 1) - s (r + i)) ^ 2) =
      3 * ((t + 2) * τ) * t + κ * t +
        (∑ i ∈ Finset.range K, (if r + i + 1 ∈ (Finset.range (N + 1)).image k then ξ else 0)) +
        6 * (Fintype.card (Site l) : ℝ) ^ 2 *
          ∑ i ∈ Finset.range K, (s (r + i + 1) - s (r + i)) ^ 2 := by
    rw [← htel, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  have hc2 : 0 ≤ 6 * (Fintype.card (Site l) : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsq hc2
  have h2 : ξ * (((Finset.range (N + 1)).filter (fun j => r < k j ∧ k j ≤ r + K)).card : ℝ) ≤
      ξ * (t + 1) := mul_le_mul_of_nonneg_left hcnt hξ
  nlinarith

/-! ### Numerical facts of the window -/

/-- Polylogarithmic growth against a power: `K(1 + log x)³ ≤ x^b` for large `x`. -/
theorem smoothWindow_poly (K b : ℝ) (hb : 0 < b) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → K * (1 + Real.log x) ^ 3 ≤ x ^ b := by
  set c : ℝ := max 1 K with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := c) (e := b / 3) zero_le_one
    zero_le_one (by linarith) (by positivity)
  refine ⟨M, hM1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hM1.trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h1 := hM x hx
  rw [one_mul, le_div_iff₀ (by linarith)] at h1
  have h2 : ((1 + Real.log x) * c) ^ 3 ≤ (x ^ (b / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (x ^ (b / 3)) ^ 3 = x ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hKc : K ≤ c ^ 3 := (le_max_right 1 K).trans (le_self_pow₀ hc1 (by norm_num))
  have h4 : K * (1 + Real.log x) ^ 3 ≤ c ^ 3 * (1 + Real.log x) ^ 3 :=
    mul_le_mul_of_nonneg_right hKc (by positivity)
  rw [mul_pow, h3] at h2
  linarith

/-- The target of the smoothing line on a window of length `t ∈ [w, w + 1]`,
`w = (d/5000) log 𝔟`: `2η + e^{−t}(4 + 2J) ≤ 𝔟^{−d/10⁴}` once `τ ≤ 2𝔟^{−d/100}`,
`κ ≤ K_κ(1 + log 𝔟)²𝔟^{−d/100}`, `ξ, μ ≤ 𝔟^{−d/100}` and `J ≤ K_J log 𝔟 + 1`, `d = 10⁻¹⁰`
(§14.1, the smoothing paragraph). -/
theorem smoothWindow_final (Kκ KJ : ℝ) (hKκ : 0 ≤ Kκ) (hKJ : 0 ≤ KJ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → ∀ t τ κ ξ μ J : ℝ,
    dExp / 5000 * Real.log x ≤ t → t ≤ dExp / 5000 * Real.log x + 1 →
    0 ≤ τ → τ ≤ 2 * x ^ (-(dExp / 100)) → 0 ≤ κ →
    κ ≤ Kκ * (1 + Real.log x) ^ 2 * x ^ (-(dExp / 100)) →
    0 ≤ ξ → ξ ≤ x ^ (-(dExp / 100)) → 0 ≤ μ → μ ≤ x ^ (-(dExp / 100)) → 0 ≤ J →
    J ≤ KJ * Real.log x + 1 →
    2 * ((t + 2) * τ + (3 * ((t + 2) * τ) * t + κ * t + ξ * (t + 1) + μ * t) *
        Real.exp (3 * t)) + Real.exp (-t) * (4 + 2 * J) ≤ x ^ (-(dExp / 10000)) := by
  have hd : (0 : ℝ) < dExp := by norm_num [dExp]
  set K₁ : ℝ := 6 + (21 + Kκ) * Real.exp 3 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨M₁, hM₁, h₁⟩ := smoothWindow_poly (4 * K₁) (dExp / 100 - 3 * (dExp / 5000) - dExp / 10000)
    (by norm_num [dExp])
  obtain ⟨M₂, hM₂, h₂⟩ := smoothWindow_poly (2 * (6 + 2 * KJ)) (dExp / 10000) (by norm_num [dExp])
  refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), ?_⟩
  intro x hx t τ κ ξ μ J ht1 ht2 hτ0 hτ hκ0 hκ hξ0 hξ hμ0 hμ hJ0 hJ
  have hx1 : 1 ≤ x := hM₁.trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := by linarith
  set lx := Real.log x with hlx
  have hl0 : 0 ≤ lx := Real.log_nonneg hx1
  set P : ℝ := 1 + lx with hP
  have hP1 : 1 ≤ P := by linarith
  have hw0 : 0 ≤ dExp / 5000 * lx := by positivity
  have hwl : dExp / 5000 * lx ≤ lx := by
    have : dExp / 5000 ≤ 1 := by norm_num [dExp]
    nlinarith
  have ht0 : 0 ≤ t := hw0.trans ht1
  have htP : t ≤ P := by linarith
  set a : ℝ := dExp / 100 with ha
  set xa := x ^ (-a) with hxa
  have hxa0 : 0 ≤ xa := Real.rpow_nonneg hx0.le _
  -- the exponential factors
  have hrp : ∀ c : ℝ, x ^ c = Real.exp (c * lx) := fun c => by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
  have he3 : Real.exp (3 * t) ≤ Real.exp 3 * x ^ (3 * (dExp / 5000)) := by
    rw [hrp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hem : Real.exp (-t) ≤ x ^ (-(dExp / 5000)) := by
    rw [hrp]
    exact Real.exp_le_exp.2 (by nlinarith)
  -- the size of `η`
  have hA : (t + 2) * τ ≤ 6 * P ^ 3 * xa := by
    have h1 : (t + 2) * τ ≤ (3 * P) * (2 * xa) :=
      mul_le_mul (by linarith) hτ hτ0 (by positivity)
    have h2 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
    nlinarith
  have hB : 3 * ((t + 2) * τ) * t + κ * t + ξ * (t + 1) + μ * t ≤ (21 + Kκ) * P ^ 3 * xa := by
    have h1 : (t + 2) * τ ≤ 3 * P * (2 * xa) := mul_le_mul (by linarith) hτ hτ0 (by positivity)
    have h2 : 3 * ((t + 2) * τ) * t ≤ 3 * (3 * P * (2 * xa)) * P :=
      mul_le_mul (by linarith) htP ht0 (by positivity)
    have h3 : κ * t ≤ Kκ * P ^ 2 * xa * P := mul_le_mul hκ htP ht0 (by positivity)
    have h4 : ξ * (t + 1) ≤ xa * (2 * P) := mul_le_mul hξ (by linarith) (by linarith) hxa0
    have h5 : μ * t ≤ xa * P := mul_le_mul hμ htP ht0 hxa0
    have hP2 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
    have hP22 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    have e1 : 3 * (3 * P * (2 * xa)) * P = 18 * P ^ 2 * xa := by ring
    have e2 : Kκ * P ^ 2 * xa * P = Kκ * P ^ 3 * xa := by ring
    have h6 : 18 * P ^ 2 * xa ≤ 18 * P ^ 3 * xa := by
      have := mul_le_mul_of_nonneg_right hP22 hxa0
      nlinarith
    have h7 : xa * (2 * P) + xa * P ≤ 3 * P ^ 3 * xa := by
      have := mul_le_mul_of_nonneg_right hP2 hxa0
      nlinarith
    nlinarith
  have hBe : (3 * ((t + 2) * τ) * t + κ * t + ξ * (t + 1) + μ * t) * Real.exp (3 * t) ≤
      (21 + Kκ) * P ^ 3 * xa * (Real.exp 3 * x ^ (3 * (dExp / 5000))) :=
    mul_le_mul hB he3 (Real.exp_pos _).le (by positivity)
  have hx3 : 1 ≤ x ^ (3 * (dExp / 5000)) := Real.one_le_rpow hx1 (by positivity)
  have hη : (t + 2) * τ + (3 * ((t + 2) * τ) * t + κ * t + ξ * (t + 1) + μ * t) *
      Real.exp (3 * t) ≤ K₁ * P ^ 3 * (xa * x ^ (3 * (dExp / 5000))) := by
    have h1 : 6 * P ^ 3 * xa ≤ 6 * P ^ 3 * (xa * x ^ (3 * (dExp / 5000))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hxa0 hx3) (by positivity)
    have e : (21 + Kκ) * P ^ 3 * xa * (Real.exp 3 * x ^ (3 * (dExp / 5000))) =
        (21 + Kκ) * Real.exp 3 * P ^ 3 * (xa * x ^ (3 * (dExp / 5000))) := by ring
    rw [e] at hBe
    calc _ ≤ 6 * P ^ 3 * (xa * x ^ (3 * (dExp / 5000))) +
          (21 + Kκ) * Real.exp 3 * P ^ 3 * (xa * x ^ (3 * (dExp / 5000))) := by linarith
      _ = K₁ * P ^ 3 * (xa * x ^ (3 * (dExp / 5000))) := by rw [hK₁]; ring
  -- the two smallness conditions
  have hP3 : (1 + Real.log x) ^ 3 = P ^ 3 := rfl
  have hc1 := h₁ x ((le_max_left _ _).trans hx)
  have hc2 := h₂ x ((le_max_right _ _).trans hx)
  rw [hP3] at hc1 hc2
  have ex1 : xa * x ^ (3 * (dExp / 5000)) * x ^ (dExp / 100 - 3 * (dExp / 5000) - dExp / 10000) =
      x ^ (-(dExp / 10000)) := by
    rw [hxa, ha, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1
    ring
  have ex2 : x ^ (-(dExp / 5000)) * x ^ (dExp / 10000) = x ^ (-(dExp / 10000)) := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have hpos1 : 0 ≤ xa * x ^ (3 * (dExp / 5000)) := by positivity
  have hpos2 : 0 ≤ x ^ (-(dExp / 5000)) := by positivity
  have hfirst : 2 * ((t + 2) * τ + (3 * ((t + 2) * τ) * t + κ * t + ξ * (t + 1) + μ * t) *
      Real.exp (3 * t)) ≤ x ^ (-(dExp / 10000)) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hc1 hpos1
    rw [ex1] at h1
    calc _ ≤ 2 * (K₁ * P ^ 3 * (xa * x ^ (3 * (dExp / 5000)))) := by linarith
      _ = xa * x ^ (3 * (dExp / 5000)) * (4 * K₁ * P ^ 3) / 2 := by ring
      _ ≤ x ^ (-(dExp / 10000)) / 2 := by linarith
  have hsecond : Real.exp (-t) * (4 + 2 * J) ≤ x ^ (-(dExp / 10000)) / 2 := by
    have hJ' : 4 + 2 * J ≤ (6 + 2 * KJ) * P ^ 3 := by
      have hP3' : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
      have h1 : 4 + 2 * J ≤ 6 + 2 * KJ * lx := by linarith
      have h2 : 2 * KJ * lx ≤ 2 * KJ * P := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : (6 + 2 * KJ) * P ≤ (6 + 2 * KJ) * P ^ 3 :=
        mul_le_mul_of_nonneg_left hP3' (by positivity)
      linarith
    have h1 : Real.exp (-t) * (4 + 2 * J) ≤ x ^ (-(dExp / 5000)) * ((6 + 2 * KJ) * P ^ 3) :=
      mul_le_mul hem hJ' (by linarith) hpos2
    have h2 := mul_le_mul_of_nonneg_left hc2 hpos2
    rw [ex2] at h2
    calc _ ≤ x ^ (-(dExp / 5000)) * ((6 + 2 * KJ) * P ^ 3) := h1
      _ = x ^ (-(dExp / 5000)) * (2 * (6 + 2 * KJ) * P ^ 3) / 2 := by ring
      _ ≤ x ^ (-(dExp / 10000)) / 2 := by linarith
  linarith

open scoped Matrix.Norms.L2Operator in
/-- The stage step of the window (§14.1, the smoothing paragraph): at a node `i` of stage `j`
with the ordinary condition, a good draw and a mesh `≤ L^{−4(A₁+a_ρ+40)}`, `L = l²`,
`V = (4/c_g + 1)L`, `ρ = L^{−a_ρ}`, the step of `O ∈ {Q, 𝒫^♮}` along the run is
`Δs(−X + X²)` plus the martingale part, up to `Δs(L^{−2} + C₂(1 + log l)√(𝔟^{−d/12}))`. -/
theorem smoothWindow_stageStep : ∃ C₁ A₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ ∀ Ab B₀ : ℝ, 1 ≤ Ab → 0 ≤ B₀ →
    ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 CP Bs C ϑ cg Cg aρ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (O : RespData l → Matrix (Site l) (Site l) ℂ),
    scalarField_Env l E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) C ϑ cg Cg B₀
      ((4 / cg + 1) * (l : ℝ) ^ 2) m → 19 ≤ aρ →
    8000 / 3 * (4 / cg + 1) ^ 18 < (l : ℝ) ^ 2 → 2 * C₁ * (4 / cg + 1) ^ A₁ < (l : ℝ) ^ 2 →
    g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (A₁ + aρ + 40))) → 𝔪 ≤ 𝔟 ^ Ab →
    (∀ j ω, (ℰ j ω).IsSymm) → StrictMono k → k j ≤ i → i < k (j + 1) → i < n →
    gridTime g i ≤ 60 * Real.log 𝔪 →
    (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
    stageOrdE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g ℰ k ω i →
    (O = (fun d => analyticQ d.G d.β) ∨ O = pNat) →
    ‖O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j (i + 1)) -
        O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j i) -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j i) +
            O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j i) *
              O (stageRunDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j i)) -
        smStepN E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω j O i‖ ≤
      (gridTime g (i + 1) - gridTime g i) *
        (((l : ℝ) ^ 2) ^ (-(2 : ℝ)) + C₂ * (1 + Real.log l) * Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hwin⟩ := smStep_window
  refine ⟨C₁, A₁, hC₁, hA₁, fun Ab B₀ hAb hB₀ => ?_⟩
  obtain ⟨C₂, hC₂, hw⟩ := hwin (Ab * (2 * B₀ + 64)) (by positivity)
  refine ⟨C₂, hC₂, ?_⟩
  intro l _ n Ωs _ E 𝔪 𝔟 CP Bs C ϑ cg Cg aρ m g ℰ k ω j i O h haρ hK1 hK2 hmesh h𝔪b hs hk
    hji hij hin ht hdraw hord hO
  set L : ℝ := (l : ℝ) ^ 2 with hL
  set ρ : ℝ := L ^ (-aρ) with hρ
  set V : ℝ := (4 / cg + 1) * L with hV
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hY : 0 < m.im := by linarith [h.hY8]
  have hcg := h.hcg
  have hK0 : 0 < 4 / cg + 1 := by positivity
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hL1 : 1 ≤ L := one_le_pow₀ hl1
  have hstep := smoothWindow_steps g ω (by linarith [h.h𝔪]) hL1 hK0 (by linarith) hA₁ haρ hK1 hK2
    hmesh i hin hdraw
  obtain ⟨hball, hsome, hβV, hroot, hinv, hcap, hlap, hRS, -, hy, hε, hε0⟩ :=
    smoothWindow_bundle h g ℰ k ω hs hk j i hji hij ht hord
  have hdE : stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij
  have hy' : ∀ x, 1 / 2 ≤ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).y x ∧
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).y x ≤ 3 / 2 := fun x => by
    have := abs_le.1 ((hy x).trans h.hΔ)
    constructor <;> linarith [this.1, this.2]
  have hPS : PolySize (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i) 𝔟 (Ab * (2 * B₀ + 64)) := by
    rw [← hdE]
    exact stb_poly _ rfl rfl hy' h.hY8 h.hYm (stb_time_nonneg g i) ht h.h𝔪 h.hlB h𝔪b h.h𝔟.le
      h.hB₀
  have hsi : gridTime g i ≤ gridTime g (i + 1) := stb_time_mono g (Nat.le_succ i)
  have hmain := hw l E 𝔪 𝔟 ρ CP Bs C ϑ V m g ℰ k ω j i 1 O hs hk hji (by omega) (by omega) h𝔪0
    hY h.h𝔟 h.hVγ h.hγV h.hVY h.hYV h.hlV h.hρ h.hρV h.hΔ h.hQ hO
    (fun i' hi' => by
      obtain rfl : i' = i := by
        have := Finset.mem_Ico.1 hi'
        omega
      refine ⟨hsome, hβV, hroot, hinv, hcap, hlap, hsi, ?_⟩
      have e : 1 / C₁ * V ^ (-A₁) * ρ = 1 / C₁ * ((4 / cg + 1) * L) ^ (-A₁) * L ^ (-aρ) := rfl
      rw [e]
      exact hstep.2.1)
    (fun i' hi' => by
      obtain rfl : i' = i := by
        have := Finset.mem_Ico.1 hi'
        omega
      exact ⟨hord, hPS⟩) 0 one_pos
  simp only [add_zero] at hmain
  have hS : (∑ i' ∈ Finset.Ico (k j) (i + 1), smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i') -
      ∑ i' ∈ Finset.Ico (k j) i, smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i' =
      smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i := by
    rw [Finset.sum_Ico_succ_top hji, add_sub_cancel_left]
  rw [hS] at hmain
  refine hmain.trans ?_
  have hcard : (Fintype.card (Site l) : ℝ) = L := typicalImproveSteps_card
  have hΔ0 : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 hsi
  have h3 := hstep.2.2
  have hLL : L * (L ^ (-(3 : ℝ)) * (gridTime g (i + 1) - gridTime g i)) =
      (gridTime g (i + 1) - gridTime g i) * L ^ (-(2 : ℝ)) := by
    have hL0 : 0 < L := by linarith
    rw [show (-(2 : ℝ)) = 1 + (-(3 : ℝ)) by norm_num, Real.rpow_add hL0, Real.rpow_one]
    ring
  have h4 : (Fintype.card (Site l) : ℝ) * (C₁ * V ^ A₁ *
      (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ))) ≤
      (gridTime g (i + 1) - gridTime g i) * L ^ (-(2 : ℝ)) := by
    rw [hcard, ← hLL]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : (gridTime g (i + 1) - gridTime g i) * (C₂ * (1 + Real.log l) *
      Real.sqrt ((stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).J 0 /
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).m)) ≤
      (gridTime g (i + 1) - gridTime g i) * (C₂ * (1 + Real.log l) *
        Real.sqrt (𝔟 ^ (-(dExp / 12)))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε) ?_) hΔ0
    have : 0 ≤ Real.log l := Real.log_nonneg hl1
    positivity
  linarith

open scoped Matrix.Norms.L2Operator in
/-- One clean step of the window (§13.9, the proof of (13.5) [cl:smooth] at a good node): with
the step in the ball of the grid expansions of `Q` and `𝒫^♮` and `ε = J₀/m ≤ ε₀ ≤ 1`, the step
of `X ∈ {Q, 𝒫^♮}` is `Δs(−X + X²)` plus the clean increment, up to
`|Λ|C₁V^{A₁}(‖ΔZ‖³ + Δs^{3/2}) + ΔsC₃(1 + log 𝔪)√ε₀`, `V = l²`. -/
theorem smoothWindow_cleanStep (aE cg Cg CL aρ : ℝ) (haE : 0 < aE) (hcg : 0 < cg)
    (hCL : 4 ≤ CL) (haρ : 19 ≤ aρ) :
    ∃ C₁ A₁ C₃ 𝔪₁ : ℝ, 1 ≤ C₁ ∧ 0 ≤ A₁ ∧ 0 < C₃ ∧ ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ 1 * Real.log 𝔪 →
    ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ) (ε₀ : ℝ), i < n →
    comparisonStep_good E 𝔪 cg (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i →
    ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
      1 / C₁ * ((l : ℝ) ^ 2) ^ (-A₁) →
    (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).J 0 /
      (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).m ≤ ε₀ → ε₀ ≤ 1 →
    ∀ X : RespData l → Matrix (Site l) (Site l) ℂ,
    (X = (fun d => analyticQ d.G d.β) ∨ X = fun d => pNat d) →
    ‖X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω (i + 1)) -
        X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) -
        ((gridTime g (i + 1) - gridTime g i : ℝ) : ℂ) •
          (-X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) +
            X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) *
              X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i)) -
        smooth_inc E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g X ω i‖ ≤
      (Fintype.card (Site l) : ℝ) * (C₁ * ((l : ℝ) ^ 2) ^ A₁ *
        (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ))) +
        (gridTime g (i + 1) - gridTime g i) * (C₃ * (1 + Real.log 𝔪) * Real.sqrt ε₀) := by
  obtain ⟨Cq, Aq, 𝔪q, hCq, hAq, hexpQ⟩ :=
    comparisonStep_expand aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨Cp, Ap, 𝔪p, hCp, hAp, hexpP⟩ :=
    lateSmoothSteps_pNatExpand aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨Cn, An, C₂, C₃, 𝔪n, hCn, hAn, hC₂, hC₃, hcaps⟩ :=
    lateSmoothSteps_nodeCaps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  refine ⟨max Cq Cp, max Aq Ap, C₃, max (max 𝔪q 𝔪p) (max 𝔪n (max 1 𝔪b)),
    hCq.trans (le_max_left _ _), hAq.trans (le_max_left _ _), hC₃, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ω i ε₀ hin hgood hball hε hε1 X hX
  have h𝔪1 : 1 ≤ 𝔪 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h𝔪
  have hfix := (hbranch 𝔪 (((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans h𝔪) l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) i ω, gridTime g i)
    ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0) (stb_time_nonneg g i)
    ((typicalImproveSteps_time g i).2.1.trans hT) hgood.2).2.1
  have hV1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  -- the ball of the expansion of each observable
  have hballX : ∀ C A : ℝ, C ≤ max Cq Cp → A ≤ max Aq Ap → 1 ≤ C →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ + (gridTime g (i + 1) - gridTime g i) <
        1 / C * ((l : ℝ) ^ 2) ^ (-A) := fun C A hC hA hC1 => by
    refine lt_of_lt_of_le hball (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact one_div_le_one_div_of_le (by linarith) hC
    · exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hR0 : 0 ≤ max Cq Cp * ((l : ℝ) ^ 2) ^ max Aq Ap *
      (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) := by
    have : 0 ≤ (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hΔ _
    have h1 : 0 ≤ max Cq Cp := le_trans zero_le_one (hCq.trans (le_max_left _ _))
    positivity
  have hRmono : ∀ C A : ℝ, C ≤ max Cq Cp → A ≤ max Aq Ap → 0 ≤ C →
      C * ((l : ℝ) ^ 2) ^ A * (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
        (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) ≤
      max Cq Cp * ((l : ℝ) ^ 2) ^ max Aq Ap *
        (‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
          (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ)) := fun C A hC hA hC0 => by
    have : 0 ≤ (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hΔ _
    have hM : 0 ≤ max Cq Cp := le_trans zero_le_one (hCq.trans (le_max_left _ _))
    refine mul_le_mul_of_nonneg_right (mul_le_mul hC
      (Real.rpow_le_rpow_of_exponent_le hV1 hA) (by positivity) hM) (by positivity)
  have hcap := (hcaps 𝔪 (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪) l hl hlC E hE m
    hm hgap n Ωs g hT ω i X hX).2.2.2 hgood (hε.trans hε1)
  have hDr : ‖genM (1 / 𝔪) (comparisonNode_fn E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ)) X
      ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0))
        (gridX g (1 / 𝔪) i ω, gridTime g i) -
      (-X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) +
        X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) *
          X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i))‖ ≤
      C₃ * (1 + Real.log 𝔪) * Real.sqrt ε₀ := by
    have hl0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
    have hFp : comparisonNode_fn E (1 / 𝔪) m.im (((l : ℝ) ^ 2) ^ (-aρ)) X
        ((rootPath E (1 / 𝔪) (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i).getD 0)
          (gridX g (1 / 𝔪) i ω, gridTime g i) =
          X (smooth_cl E 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) m g ω i) := by
      simp only [comparisonNode_fn]
      exact congrArg (fun ν => X (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i) ν))
        hfix
    rw [hFp] at hcap
    have h1 := (lateSmoothSteps_opNormLe_iff (by positivity)).1 hcap
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hε) (by positivity))
  refine smo_clean_step hR0 hΔ (fun a b => ?_) hDr
  rcases hX with rfl | rfl
  · have hQo : (fun d : RespData l => analyticQ d.G d.β) ∈ comparisonNode_obs (l := l) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have h := (hexpQ 𝔪 (((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪) l hl hlC E hE m hm
      hgap n Ωs g hT ω i hin hgood (hballX Cq Aq (le_max_left _ _) (le_max_left _ _) hCq)).2 _
      hQo a b
    exact h.trans (hRmono Cq Aq (le_max_left _ _) (le_max_left _ _) (by linarith))
  · have h := (hexpP 𝔪 (((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪) l hl hlC E hE m hm
      hgap n Ωs g hT ω i hin hgood (hballX Cp Ap (le_max_right _ _) (le_max_right _ _) hCp)).2
      a b
    exact h.trans (hRmono Cp Ap (le_max_right _ _) (le_max_right _ _) (by linarith))

/-! ### Bounds at the nodes and at the joins -/

section NodeBounds

open scoped Matrix.Norms.L2Operator

/-- Entrywise domination by a nonnegative real kernel bounds the Hilbert operator norm. -/
private theorem smo_dom {A : Matrix (Site l) (Site l) ℂ} (b : Site l → Site l → ℝ)
    (hb : ∀ a c, ‖A a c‖ ≤ b a c) : ‖A‖ ≤ ‖(of fun a c => (b a c : ℂ))‖ := by
  refine lateSmoothSteps_norm_le (norm_nonneg _) (fun x => ?_)
  set x' : Site l → ℂ := fun c => ((‖x c‖ : ℝ) : ℂ) with hx'
  have h1 : ∀ a, ‖(A *ᵥ x) a‖ ≤ ‖((of fun a c => (b a c : ℂ)) *ᵥ x') a‖ := by
    intro a
    have e : ((of fun a c => (b a c : ℂ)) *ᵥ x') a = ((∑ c, b a c * ‖x c‖ : ℝ) : ℂ) := by
      simp only [mulVec, dotProduct, of_apply, hx']
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(A *ᵥ x) a‖ = ‖∑ c, A a c * x c‖ := rfl
      _ ≤ ∑ c, ‖A a c‖ * ‖x c‖ := (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
      _ ≤ ∑ c, b a c * ‖x c‖ :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hb a c) (norm_nonneg _)
      _ ≤ _ := le_abs_self _
  have h2 := lateSmoothSteps_sum_le (of fun a c => (b a c : ℂ)) x'
  have hx2 : ∑ c, ‖x' c‖ ^ 2 = ∑ c, ‖x c‖ ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hx', Complex.norm_real, Real.norm_eq_abs, abs_norm]
  calc ∑ a, ‖(A *ᵥ x) a‖ ^ 2 ≤ ∑ a, ‖((of fun a c => (b a c : ℂ)) *ᵥ x') a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h1 a) 2
    _ ≤ _ := h2
    _ = _ := by rw [hx2]

/-- `‖Q‖ ≤ ‖𝒫^♮‖`, since `|Q_ab| = β|G_ab|² = 𝒫^♮_ab`. -/
theorem smoothWindow_QlePNat (d : RespData l) (hβ : 0 ≤ d.β) :
    ‖analyticQ d.G d.β‖ ≤ ‖pNat d‖ :=
  smo_dom (fun a c => d.β * ‖d.G a c‖ ^ 2) fun a c => by
    simp only [analyticQ, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hβ, norm_pow, le_refl]

/-- The node bounds of a positive solution: `‖𝒫^♮‖ ≤ 1` and `‖Q‖ ≤ 1`. -/
theorem smoothWindow_rootNorms (d : RespData l) (hd : RootState d) :
    ‖pNat d‖ ≤ 1 ∧ ‖analyticQ d.G d.β‖ ≤ 1 := by
  obtain ⟨hβ, hm, -, -, -, ⟨-, -, hy⟩, -⟩ := id hd
  obtain ⟨-, hrow, hrev, -⟩ := field_markov d hd
  have hP := lateSmoothSteps_pnat_le d hm hβ hy hrev hrow
  exact ⟨hP, (smoothWindow_QlePNat d hβ.le).trans hP⟩

end NodeBounds

section Steps

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Matrix.Norms.L2Operator

/-- A node step inside the step ball moves `y` by at most `ρ/(2Y)`. -/
theorem smoothWindow_stepY {E 𝔪 𝔟 ρ V : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {j i : ℕ} (hY : 0 < m.im) (hji : k j ≤ i)
    (hsome : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).isSome)
    (hball : ∀ q ∈ stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i),
      baseStep (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ q
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) =
        some (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) q) ∧
      ∀ x, ‖stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ
          ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0) q x -
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0 x‖ ≤ ρ / 2)
    (hq : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      (gridTime g (i + 1) - gridTime g i) < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ) :
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1)).isSome ∧
      ∀ x, |(stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1)).y x -
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).y x| ≤ ρ / 2 / m.im := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
  have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hmem : (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) ∈
      stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i) := by
    change ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
      |gridTime g (i + 1) - gridTime g i| < _
    rwa [abs_of_nonneg hΔ]
  obtain ⟨hstep, hmove⟩ := hball _ hmem
  have hrun : stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1) =
      some (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ
        ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0)
        (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1))) := by
    rw [stageRunE_succ E 𝔪 𝔟 ρ m g ℰ k ω j i hji, ← hstep, hν]
    rfl
  refine ⟨by rw [hrun]; rfl, fun x => ?_⟩
  have e : (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j (i + 1)).y x -
      (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).y x =
      (stepTestBound_nu (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) ρ
        ((stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0)
        (gridX g (1 / 𝔪) (i + 1) ω, gridTime g (i + 1)) x -
        (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0 x).im / m.im := by
    simp only [stageRunDataE, baseData, RespData.y, hrun, Option.getD_some, Complex.sub_im,
      Complex.div_ofReal_im]
    ring
  rw [e, abs_div, abs_of_pos hY]
  exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans (hmove x)) hY.le

/-- The join at `k_r` (§14.1, the last line of (14.2) across a join): the state after the jump
has `|y' − y| ≤ t_*y`, and `Q` and `𝒫^♮` move by at most `3ξ + 4t_*`. -/
theorem smoothWindow_join {E 𝔪 𝔟 ρ ξ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r : ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 0 < 𝔟) (hT : tStar 𝔟 ≤ 1 / 2) (hroot : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω r).isSome)
    (hRS : RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r))
    (hJ : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (ℰ r ω) (tStar 𝔟))
    (hA : JumpActive (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r) (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) ξ) :
    (∀ x, |(stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).y x - (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x| ≤
        tStar 𝔟 * (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).y x) ∧
      ‖analyticQ (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).G
          (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)).β -
        analyticQ (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).G (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r).β‖ ≤
        3 * ξ + 4 * tStar 𝔟 ∧
      ‖pNat (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r)) - pNat (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r)‖ ≤
        3 * ξ + 4 * tStar 𝔟 := by
  set d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω r with hd
  set d' := stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k r) with hd'
  have hT0 : 0 ≤ tStar 𝔟 := Real.rpow_nonneg h𝔟.le _
  obtain ⟨hβ, hm, -, -, -, ⟨-, -, hy⟩, -⟩ := id hRS
  obtain ⟨-, hrow, hrev, -⟩ := field_markov d hRS
  have hdd' : d' = stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r (k r) :=
    (stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r (k r) le_rfl (hk (Nat.lt_succ_self r))).symm
  have hν : ∀ x, d'.ν x = (jumpState d (ℰ r ω) (tStar 𝔟)).ν x := fun x => by
    rw [hdd']
    have : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    simp only [stageRunDataE, baseData, smoothWindow_post E 𝔪 𝔟 ρ m g ℰ k ω r hroot hJ,
      Option.getD_some]
    rw [mul_div_cancel_left₀ _ this]
  have hyT : ∀ x, |d'.y x - d.y x| ≤ tStar 𝔟 * d.y x := fun x => by
    have h1 := smo_jump_nu d (ℰ r ω) hJ x
    have hyx : |d.y x| = d.y x := abs_of_pos (hy x)
    rw [← hν x, hyx] at h1
    have h2 : |d'.y x - d.y x| ≤ ‖d'.ν x - d.ν x‖ := by
      have := Complex.abs_im_le_norm (d'.ν x - d.ν x)
      rw [Complex.sub_im] at this
      exact this
    linarith
  have hm' : 0 < d'.m := by
    rw [hdd']
    change 0 < 1 / (1 / 𝔪 * m.im)
    positivity
  have hβ' : 0 < d'.β := by
    rw [hdd']
    change 0 < m.im ^ 2 * (1 / 𝔪 * Real.exp (-gridTime g (k r)))
    positivity
  have hQ := (smoothWindow_rootNorms d hRS).2
  refine ⟨hyT, smo_Q_jump d d' ξ (tStar 𝔟) hm hβ hy hT0 hT hyT hQ hA, ?_⟩
  have h := pNat_jump_le d d' ξ (tStar 𝔟) hm hβ hm' hβ' hy hT0 hT hyT hrev hrow hA
  have hc : ∀ x, 0 < d.mass x := (field_markov d hRS).2.2.2.2.1
  obtain ⟨-, ⟨t₁, t₂, ht, h₁, h₂⟩, -⟩ := hA
  have := smo_cfield_nonneg hc h₁
  have := smo_field_nonneg hc h₂
  exact lateSmoothSteps_norm_le (by linarith) h

end Steps

open scoped Matrix.Norms.L2Operator in
/-- The smoothing line at the end of a window across joins (§14.1, the smoothing paragraph, in
the form of (13.5) [cl:smooth]): from the step bounds of `Q` and `𝒫^♮` along the window, the
node facts at its first node `r`, the heat bound (13.41) [cl:heat] there with
`J = ⌈C'' log 𝔪⌉` and the smallness of the resulting error, the last line of
(14.2) [wa:ordinary] holds at the last node for every `C_P ≥ 16C`. -/
theorem smoothWindow_line {W : ℕ → RespData l} {s : ℕ → ℝ} {k : ℕ → ℕ} {N r K : ℕ}
    {incQ incP : ℕ → Matrix (Site l) (Site l) ℂ} {τ κ ξ μ C C'' ℓ CP 𝔟 c₀ 𝔪 : ℝ}
    (hk : StrictMono k) (hs : ∀ i, s i ≤ s (i + 1)) (hμ : ∀ i, s (i + 1) - s i ≤ μ)
    (hlen : ∀ j < N, 1 ≤ s (k (j + 1)) - s (k j))
    (hXQ : ∀ i ≤ K, ‖analyticQ (W (r + i)).G (W (r + i)).β‖ ≤ 1)
    (hXP : ∀ i ≤ K, ‖pNat (W (r + i))‖ ≤ 1)
    (hpQ : ∀ a b, r ≤ a → a ≤ b → b ≤ r + K → (∀ j ≤ N, ¬ (a < k j ∧ k j < b)) →
      ‖∑ i ∈ Finset.Ico a b, incQ i‖ ≤ τ)
    (hpP : ∀ a b, r ≤ a → a ≤ b → b ≤ r + K → (∀ j ≤ N, ¬ (a < k j ∧ k j < b)) →
      ‖∑ i ∈ Finset.Ico a b, incP i‖ ≤ τ)
    (hsQ : ∀ i < K, ‖analyticQ (W (r + i + 1)).G (W (r + i + 1)).β -
        analyticQ (W (r + i)).G (W (r + i)).β - ((s (r + i + 1) - s (r + i) : ℝ) : ℂ) •
        (-analyticQ (W (r + i)).G (W (r + i)).β +
          analyticQ (W (r + i)).G (W (r + i)).β * analyticQ (W (r + i)).G (W (r + i)).β) -
        incQ (r + i)‖ ≤ (s (r + i + 1) - s (r + i)) * κ +
          (if r + i + 1 ∈ (Finset.range (N + 1)).image k then ξ else 0))
    (hsP : ∀ i < K, ‖pNat (W (r + i + 1)) - pNat (W (r + i)) -
        ((s (r + i + 1) - s (r + i) : ℝ) : ℂ) •
        (-pNat (W (r + i)) + pNat (W (r + i)) * pNat (W (r + i))) - incP (r + i)‖ ≤
        (s (r + i + 1) - s (r + i)) * κ +
          (if r + i + 1 ∈ (Finset.range (N + 1)).image k then ξ else 0))
    (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) (hc₀ : 0 ≤ c₀)
    (hmr : 0 < (W r).m) (hβr : 0 < (W r).β) (hyr : ∀ a, 0 < (W r).y a)
    (hrevr : ∀ a b, (W r).mass a * (W r).P a b = (W r).mass b * (W r).P b a)
    (hyr1 : ∀ a, (W r).y a ≤ 9 / 8)
    (hmassr : ∀ a, (W r).mass a = c₀ * Real.exp (-s r) * (W r).y a ^ 2)
    (hQr : ‖analyticQ (W r).G (W r).β‖ ≤ 1 / 2)
    (hm : 0 < (W (r + K)).m) (hβ : 0 < (W (r + K)).β) (hy : ∀ a, 9 / 16 ≤ (W (r + K)).y a)
    (hrev : ∀ a b, (W (r + K)).mass a * (W (r + K)).P a b =
      (W (r + K)).mass b * (W (r + K)).P b a)
    (hmass : ∀ a, (W (r + K)).mass a = c₀ * Real.exp (-s (r + K)) * (W (r + K)).y a ^ 2)
    (hheat : ∀ j : ℕ, C'' * Real.log 𝔪 ≤ j → ∀ f : Site l → ℝ,
      ∑ x, (W r).mass x * ((lazyP (of (W r).P) ^ j) *ᵥ f) x ^ 2 ≤
        (C * ((j : ℝ) ^ (-(1 / 2 : ℝ)) + C * ℓ / l)) ^ 2 * (∑ x, (W r).mass x * |f x|) ^ 2)
    (hC : 0 < C) (hℓ : 0 ≤ C * ℓ / l)
    (hL0t : C * ℓ / l ≤ Real.sqrt (Real.exp (-(s (r + K) - s r)))) (hCP : 16 * C ≤ CP)
    (hη : 2 * ((s (r + K) - s r + 2) * τ + (3 * ((s (r + K) - s r + 2) * τ) * (s (r + K) - s r) +
        κ * (s (r + K) - s r) + ξ * (s (r + K) - s r + 1) +
        6 * (Fintype.card (Site l) : ℝ) ^ 2 * μ * (s (r + K) - s r)) *
        Real.exp (3 * (s (r + K) - s r))) +
      Real.exp (-(s (r + K) - s r)) * (4 + 2 * (⌈C'' * Real.log 𝔪⌉₊ : ℝ)) ≤
        𝔟 ^ (-(dExp / 10000))) :
    SmoothLine (W (r + K)) 𝔟 CP := by
  have hmono : Monotone s := monotone_nat_of_le_succ hs
  have ht : 0 ≤ s (r + K) - s r := sub_nonneg.2 (hmono (Nat.le_add_right r K))
  have hwQ := smo_win (X := fun i => analyticQ (W i).G (W i).β) hk hs hμ hlen hXQ hpQ hsQ hτ hξ
  have hwP := smo_win (X := fun i => pNat (W i)) hk hs hμ hlen hXP hpP hsP hτ hξ
  have hPr1 : ‖pNat (W r)‖ ≤ 1 := by simpa using hXP 0 (Nat.zero_le _)
  refine smooth_line_of_comparison (W (r + K)) (W r) ⌈C'' * Real.log 𝔪⌉₊ ht hC hℓ hL0t hm hβ
    (fun a => lt_of_lt_of_le (by norm_num) (hy a)) hrev hmr hβr hyr hrevr hPr1 hQr
    (fun a => ?_) (fun j hj f => ?_) hwP hwQ hCP (by simpa only [neg_sub] using hη)
  · rw [hmassr a, hmass a]
    have e : Real.exp (s (r + K) - s r) * Real.exp (-s (r + K)) = Real.exp (-s r) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : (W r).y a ^ 2 ≤ 4 * (W (r + K)).y a ^ 2 := by
      have := hyr1 a
      have := hyr a
      have := hy a
      nlinarith
    calc c₀ * Real.exp (-s r) * (W r).y a ^ 2
        ≤ c₀ * Real.exp (-s r) * (4 * (W (r + K)).y a ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * Real.exp (s (r + K) - s r) * (c₀ * Real.exp (-s (r + K)) * (W (r + K)).y a ^ 2) := by
          rw [← e]; ring
  · have hJ : C'' * Real.log 𝔪 ≤ (j : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hj.le)
    have h := hheat j hJ f
    convert h using 3
    ring

section StagePieces

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

open scoped Matrix.Norms.L2Operator

/-- The stage martingale sums of `Q` and `𝒫^♮` over a window `[a, b)` of stage `j` before its
stop are at most `t + |Λ|τ` (the smoothing tests of stage `j`, §14.1). -/
theorem smoothWindow_stageSigma {E 𝔪 𝔟 ρ t τ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {OK : GridSpace (Site l) n Ωs → ℕ → Prop} {ω : GridSpace (Site l) n Ωs} {j a b : ℕ}
    (htest : StageTestOKE E 𝔪 𝔟 ρ m g ℰ k OK smObs smObs t τ ω j)
    (ha : k j ≤ a) (hab : a ≤ b) (hb : b ≤ k j + stageStop (OK ω) k j)
    {O : RespData l → Matrix (Site l) (Site l) ℂ}
    (hO : O = (fun d => analyticQ d.G d.β) ∨ O = pNat) (hτ : 0 ≤ τ) :
    ‖∑ i ∈ Finset.Ico a b, smStepN E 𝔪 𝔟 ρ m g ℰ k ω j O i‖ ≤
      t + (Fintype.card (Site l) : ℝ) * τ := by
  obtain ⟨-, hprim, hchi⟩ := htest
  have hmem : (fun (_ : RespData l) (d : RespData l) => O d) ∈ (smObs (l := l)) := by
    rcases hO with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [smStepN_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← lateSmoothSteps_opNorm_eq]
    exact hprim _ hmem a b ha hab hb
  · exact lateSmoothSteps_norm_le_entries hτ fun a' b' => by
      simp only [of_apply]
      exact hchi _ hmem a b ha hab hb a' b'

end StagePieces

end Anderson2D.Stage
