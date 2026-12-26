module

public import AndersonEdge.Restart.Scale

/-!
# The free kernel at high absorption

§33.5 [sub:hybrid-5]: the norm `‖f‖_τ² = ‖∇_hf‖²_{2,μ} + τ‖f‖²_{2,μ}`, `μ = h²#`, and the inverse of
`L_h + iτY` for a constant `Y` between `1/8` and `1/2`: the energy of a point column, its second
norm, and the decay with the rate `√τ`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The squared norm `‖f‖_τ² = ‖∇_hf‖²_{2,μ} + τ‖f‖²_{2,μ}` of §33.5 [sub:hybrid-5], with `μ = h²#`;
in dimension two the scaled gradient energy is the counting energy. -/
def tauSq (h τ : ℝ) (f : Site l → ℂ) : ℝ := gridEnergy f + τ * (h ^ 2 * ∑ x, ‖f x‖ ^ 2)

/-- The free kernel `(4 − A + ia)⁻¹` with the constant absorption `a = h²τY`,
§33.5 [sub:hybrid-5]. -/
def absKernel (l : ℕ) [NeZero l] (a : ℝ) : Matrix (Site l) (Site l) ℂ :=
  ((4 + (a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l)⁻¹

/-- The point evaluation (22.1) [eq:G25] in `‖·‖_τ` for `τ ≥ 1`: the scaled source `h^{−2}e_x` has
dual norm `O(√u)`, §33.5 [sub:hybrid-5]. -/
theorem tau_point : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E τ : ℝ), RestartScale l u h E →
    1 ≤ τ → ∀ (f : Site l → ℂ) (x : Site l), ‖f x‖ ^ 2 ≤ C * u * tauSq h τ f := by
  obtain ⟨C, hC, H⟩ := restart_point_le
  refine ⟨C, hC, fun l _ u h E τ hR hτ f x => ?_⟩
  have h1 := (H l h hR.mesh.1 hR.mesh.2 (le_trans one_le_two hR.side) f x).2 u E hR
  have hu : 0 ≤ u := zero_le_one.trans hR.size
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le hu))
  have h2 : 0 ≤ h ^ 2 * ∑ x, ‖f x‖ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hτ h2
  unfold AndersonEdge.Annular.h1Sq tauSq
  linarith

/-! ### The free inverse and its columns, §33.5 [sub:hybrid-5] -/

/-- The absorption `h²τY` is positive. -/
private lemma freeW_abs_pos {h τ Y : ℝ} (hh : 0 < h) (hτ : 1 ≤ τ) (hY : 1 / 8 ≤ Y) :
    0 < h ^ 2 * (τ * Y) :=
  mul_pos (pow_pos hh 2) (mul_pos (by linarith) (by linarith))

/-- `(Af)_y` is the sum of `f` over the four neighbours of `y`. -/
private lemma freeW_hop_mulVec (f : Site l → ℂ) (y : Site l) :
    (Anderson2D.hopping l *ᵥ f) y =
      f (y + (1, 0)) + f (y - (1, 0)) + f (y + (0, 1)) + f (y - (0, 1)) := by
  simp [Anderson2D.hopping, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- The adjacency matrix is symmetric. -/
private lemma freeW_hop_transpose : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
  ext x y
  have h1 : ∀ v : Site l, (x = y + v) ↔ (y = x - v) := fun v => by
    rw [eq_sub_iff_add_eq]
    exact eq_comm
  have h2 : ∀ v : Site l, (x = y - v) ↔ (y = x + v) := fun v => by
    rw [eq_sub_iff_add_eq]
    exact eq_comm
  simp only [transpose_apply, Anderson2D.hopping, of_apply, h1, h2]
  ring

/-- For `a ≠ 0` the inverse of `4 − A + ia` is minus the free kernel `(A − 4 − ia)⁻¹`. -/
private lemma freeW_inverse {a : ℝ} (ha : a ≠ 0) :
    ((4 + (a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) - Anderson2D.hopping l) *
        absKernel l a = 1 ∧
      absKernel l a = -Anderson2D.Fourier.freeKernel l (4 + (a : ℂ) * Complex.I) := by
  have h := Anderson2D.Fourier.hopping_sub_smul_mul_freeKernel (L := l) (4 + (a : ℂ) * Complex.I)
    (by simpa using ha)
  have h' : ((4 + (a : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) -
      Anderson2D.hopping l) * (-Anderson2D.Fourier.freeKernel l (4 + (a : ℂ) * Complex.I)) = 1 := by
    rw [← neg_sub (Anderson2D.hopping l), neg_mul_neg]
    exact h
  have e : absKernel l a = -Anderson2D.Fourier.freeKernel l (4 + (a : ℂ) * Complex.I) :=
    inv_eq_right_inv h'
  refine ⟨?_, e⟩
  rw [e]
  exact h'

/-- The equation of the column of the free inverse with the source at `s`. -/
private lemma freeW_column_eq {a : ℝ} (ha : a ≠ 0) (s y : Site l) :
    (4 + (a : ℂ) * Complex.I) * absKernel l a y s -
        (absKernel l a (y + (1, 0)) s + absKernel l a (y - (1, 0)) s +
          absKernel l a (y + (0, 1)) s + absKernel l a (y - (0, 1)) s) =
      if y = s then 1 else 0 := by
  have h := congrFun (congrFun (freeW_inverse (l := l) ha).1 y) s
  rw [sub_mul, Matrix.sub_apply, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at h
  have h4 : (Anderson2D.hopping l * absKernel l a) y s =
      (Anderson2D.hopping l *ᵥ fun z => absKernel l a z s) y := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  rw [h4, freeW_hop_mulVec] at h
  exact h

/-! ### The weighted forms, §33.5 [sub:hybrid-5] -/

/-- The two shifts keep the sum of the squares. -/
private lemma freeW_shift (g : Site l → ℂ) (v : Site l) :
    ∑ y, ‖g (y + v)‖ ^ 2 = ∑ y, ‖g y‖ ^ 2 :=
  Equiv.sum_comp (Equiv.addRight v) (fun y => ‖g y‖ ^ 2)

/-- The terms of the two opposite neighbours, gathered on the bonds in the direction `v`. -/
private lemma freeW_pair (φ : Site l → ℝ) (g : Site l → ℂ) (v : Site l) :
    (∑ y, star (g y) * (((Real.exp (φ y - φ (y + v)) : ℝ) : ℂ) * g (y + v))) +
      (∑ y, star (g y) * (((Real.exp (φ y - φ (y - v)) : ℝ) : ℂ) * g (y - v))) =
    ∑ y, (((Real.exp (-(φ (y + v) - φ y)) : ℝ) : ℂ) * (star (g y) * g (y + v)) +
      ((Real.exp (φ (y + v) - φ y) : ℝ) : ℂ) * star (star (g y) * g (y + v))) := by
  have h : ∑ y, star (g y) * (((Real.exp (φ y - φ (y - v)) : ℝ) : ℂ) * g (y - v)) =
      ∑ y, ((Real.exp (φ (y + v) - φ y) : ℝ) : ℂ) * star (star (g y) * g (y + v)) := by
    rw [← Equiv.sum_comp (Equiv.addRight v)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, star_mul', star_star]
    ring
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [neg_sub]
  ring

/-- The real and the imaginary part of one bond term, for a weight difference `d` with
`|d| ≤ q ≤ 1`. -/
private lemma freeW_bond {d q : ℝ} (hd : |d| ≤ q) (hq : q ≤ 1) (z w : ℂ) :
    (((Real.exp (-d) : ℝ) : ℂ) * (star z * w) +
        ((Real.exp d : ℝ) : ℂ) * star (star z * w)).re ≤
      ‖z‖ ^ 2 + ‖w‖ ^ 2 - ‖w - z‖ ^ 2 + q ^ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) ∧
    |(((Real.exp (-d) : ℝ) : ℂ) * (star z * w) +
        ((Real.exp d : ℝ) : ℂ) * star (star z * w)).im| ≤
      ‖w - z‖ ^ 2 / 2 + 8 * q ^ 2 * ‖z‖ ^ 2 := by
  have hq0 : 0 ≤ q := (abs_nonneg d).trans hd
  have hd1 : |d| ≤ 1 := hd.trans hq
  have e1 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le hd1)
  have e2 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -d) (by rwa [abs_neg]))
  have hdq : d ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg d) hd 2
  have hd2 : d ^ 2 ≤ |d| := by
    rw [← sq_abs d, sq]
    exact mul_le_of_le_one_left (abs_nonneg d) hd1
  have hcosh : 0 ≤ Real.exp d + Real.exp (-d) - 2 ∧
      Real.exp d + Real.exp (-d) - 2 ≤ 2 * q ^ 2 := by
    constructor
    · linarith [Real.add_one_le_exp d, Real.add_one_le_exp (-d)]
    · rw [neg_sq] at e2
      linarith [e1.2, e2.2]
  have hsinh : |Real.exp (-d) - Real.exp d| ≤ 4 * q := by
    rw [neg_sq] at e2
    have a1 := abs_le.1 hd
    have a2 : d ^ 2 ≤ q := hd2.trans hd
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, a1.1, a1.2]
  set p := star z * w with hp
  have hre : (((Real.exp (-d) : ℝ) : ℂ) * p + ((Real.exp d : ℝ) : ℂ) * star p).re =
      (Real.exp d + Real.exp (-d)) * p.re := by
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
    ring
  have him : (((Real.exp (-d) : ℝ) : ℂ) * p + ((Real.exp d : ℝ) : ℂ) * star p).im =
      (Real.exp (-d) - Real.exp d) * p.im := by
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.star_def, Complex.conj_im]
    ring
  have hsq : ‖w - z‖ ^ 2 = ‖w‖ ^ 2 + ‖z‖ ^ 2 - 2 * p.re := by
    simp only [hp, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hpim : |p.im| ≤ ‖z‖ * ‖w - z‖ := by
    have e : p.im = (star z * (w - z)).im := by
      simp only [hp, Complex.star_def, mul_sub, Complex.sub_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [e]
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star]
  have hpre : 2 * p.re ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
    linarith [sq_nonneg ‖w - z‖]
  constructor
  · rw [hre, hsq]
    have h1 := mul_le_mul_of_nonneg_left hpre
      (show (0 : ℝ) ≤ (Real.exp d + Real.exp (-d) - 2) / 2 by linarith [hcosh.1])
    have h2 := mul_le_mul_of_nonneg_right hcosh.2
      (show 0 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 by positivity)
    linarith
  · rw [him, abs_mul]
    refine (mul_le_mul hsinh hpim (abs_nonneg _) (by positivity)).trans ?_
    nlinarith [sq_nonneg (‖w - z‖ - 4 * q * ‖z‖)]

/-- The real and the imaginary form of the conjugated equation: if `g = e^φ f` with `f` the column
of the free inverse, `φ` of slope `q` per bond with `32q² ≤ a`, then
`⟨g, (4 − A)g⟩ + a‖g‖² ≤ (16/3)|g_s|`. -/
private lemma freeW_form {a q : ℝ} (ha : 0 ≤ a) (hq : q ≤ 1) (hqa : 32 * q ^ 2 ≤ a)
    (φ : Site l → ℝ) (s : Site l)
    (hφ : ∀ y v : Site l, v = (1, 0) ∨ v = (0, 1) → |φ (y + v) - φ y| ≤ q) (g : Site l → ℂ)
    (hg : ∀ y, (4 + (a : ℂ) * Complex.I) * g y -
        (((Real.exp (φ y - φ (y + (1, 0))) : ℝ) : ℂ) * g (y + (1, 0)) +
          ((Real.exp (φ y - φ (y - (1, 0))) : ℝ) : ℂ) * g (y - (1, 0)) +
          ((Real.exp (φ y - φ (y + (0, 1))) : ℝ) : ℂ) * g (y + (0, 1)) +
          ((Real.exp (φ y - φ (y - (0, 1))) : ℝ) : ℂ) * g (y - (0, 1))) =
      if y = s then 1 else 0) :
    gridEnergy g + a * ∑ y, ‖g y‖ ^ 2 ≤ 16 / 3 * ‖g s‖ := by
  set M := ∑ y, ‖g y‖ ^ 2 with hM
  set En := gridEnergy g with hEn
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEn0 : 0 ≤ En := by
    rw [hEn]
    unfold gridEnergy
    positivity
  set T : Site l → Site l → ℂ := fun v y =>
    ((Real.exp (-(φ (y + v) - φ y)) : ℝ) : ℂ) * (star (g y) * g (y + v)) +
      ((Real.exp (φ (y + v) - φ y) : ℝ) : ℂ) * star (star (g y) * g (y + v)) with hT
  have hpair : (4 + (a : ℂ) * Complex.I) * (M : ℂ) -
      ((∑ y, T (1, 0) y) + (∑ y, T (0, 1) y)) = star (g s) := by
    have h1 : ∑ y, star (g y) * ((4 + (a : ℂ) * Complex.I) * g y) =
        (4 + (a : ℂ) * Complex.I) * (M : ℂ) := by
      rw [hM, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
      ring
    have h2 : ∑ y, star (g y) * (if y = s then (1 : ℂ) else 0) = star (g s) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h3 := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) =>
      congrArg (star (g y) * ·) (hg y)
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h3
    rw [h1, h2, freeW_pair φ g (1, 0), add_assoc (∑ y, _), freeW_pair φ g (0, 1)] at h3
    exact h3
  have hb : ∀ v : Site l, v = (1, 0) ∨ v = (0, 1) → ∀ y,
      (T v y).re ≤ ‖g y‖ ^ 2 + ‖g (y + v)‖ ^ 2 - ‖g (y + v) - g y‖ ^ 2 +
          q ^ 2 * (‖g y‖ ^ 2 + ‖g (y + v)‖ ^ 2) ∧
        |(T v y).im| ≤ ‖g (y + v) - g y‖ ^ 2 / 2 + 8 * q ^ 2 * ‖g y‖ ^ 2 :=
    fun v hv y => freeW_bond (hφ y v hv) hq (g y) (g (y + v))
  have hre : (∑ y, (T (1, 0) y).re) + (∑ y, (T (0, 1) y).re) ≤ 4 * M - En + 4 * q ^ 2 * M := by
    refine (add_le_add (Finset.sum_le_sum fun y _ => (hb _ (Or.inl rfl) y).1)
      (Finset.sum_le_sum fun y _ => (hb _ (Or.inr rfl) y).1)).trans_eq ?_
    rw [hEn]
    unfold gridEnergy
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, freeW_shift,
      ← hM]
    ring
  have him : |(∑ y, (T (1, 0) y).im) + (∑ y, (T (0, 1) y).im)| ≤ En / 2 + 16 * q ^ 2 * M := by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => (hb _ (Or.inl rfl) y).2))
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => (hb _ (Or.inr rfl) y).2))).trans_eq ?_
    rw [hEn]
    unfold gridEnergy
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← hM]
    ring
  have eRe := congrArg Complex.re hpair
  have eIm := congrArg Complex.im hpair
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.re_sum,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.star_def, Complex.conj_re, mul_zero, mul_one, sub_zero, add_zero] at eRe
  simp only [Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.im_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.im_ofNat, Complex.re_ofNat, Complex.star_def, Complex.conj_im, mul_zero, mul_one,
    zero_add, add_zero, sub_zero] at eIm
  have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (g s))
  have h2 := (neg_le_abs _).trans (Complex.abs_im_le_norm (g s))
  have h3 := (abs_le.1 him).2
  have h4 := mul_le_mul_of_nonneg_right hqa hM0
  have h5 := mul_nonneg ha hM0
  linarith

/-- The weighted column of the free inverse, for a weight that vanishes at the source and has slope
`q` per bond with `32q² ≤ h²τY`: its norm `‖·‖_τ` and each of its values are `O(u)`. -/
private lemma freeW_weighted : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E τ Y q : ℝ),
    RestartScale l u h E → 1 ≤ τ → 1 / 8 ≤ Y → q ≤ 1 → 32 * q ^ 2 ≤ h ^ 2 * (τ * Y) →
    ∀ (φ : Site l → ℝ) (s : Site l), φ s = 0 →
    (∀ y v : Site l, v = (1, 0) ∨ v = (0, 1) → |φ (y + v) - φ y| ≤ q) →
    tauSq h τ (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * absKernel l (h ^ 2 * (τ * Y)) y s) ≤ C * u ∧
      ∀ y, Real.exp (φ y) * ‖absKernel l (h ^ 2 * (τ * Y)) y s‖ ≤ C * u := by
  obtain ⟨C, hC, hp⟩ := tau_point
  refine ⟨43 * 43 * C, by positivity, fun l _ u h E τ Y q hR hτ hY hq hqa φ s hφs hφ => ?_⟩
  have ha := freeW_abs_pos hR.mesh.1 hτ hY
  have hu : 0 ≤ u := zero_le_one.trans hR.size
  set a := h ^ 2 * (τ * Y) with haY
  set g : Site l → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * absKernel l a y s with hgdef
  have hg : ∀ y, (4 + (a : ℂ) * Complex.I) * g y -
        (((Real.exp (φ y - φ (y + (1, 0))) : ℝ) : ℂ) * g (y + (1, 0)) +
          ((Real.exp (φ y - φ (y - (1, 0))) : ℝ) : ℂ) * g (y - (1, 0)) +
          ((Real.exp (φ y - φ (y + (0, 1))) : ℝ) : ℂ) * g (y + (0, 1)) +
          ((Real.exp (φ y - φ (y - (0, 1))) : ℝ) : ℂ) * g (y - (0, 1))) =
      if y = s then 1 else 0 := fun y => by
    have key : ∀ z : Site l, ((Real.exp (φ y - φ z) : ℝ) : ℂ) * g z =
        ((Real.exp (φ y) : ℝ) : ℂ) * absKernel l a z s := fun z => by
      simp only [hgdef]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
    have e : ((Real.exp (φ y) : ℝ) : ℂ) * (if y = s then (1 : ℂ) else 0) =
        if y = s then 1 else 0 := by
      split_ifs with hy
      · rw [hy, hφs, Real.exp_zero, Complex.ofReal_one, one_mul]
      · rw [mul_zero]
    rw [key, key, key, key, ← e, ← freeW_column_eq ha.ne' s y]
    simp only [hgdef]
    ring
  have hform := freeW_form ha.le hq hqa φ s hφ g hg
  have hsum : 0 ≤ ∑ y, ‖g y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEn : 0 ≤ gridEnergy g := by
    unfold gridEnergy
    positivity
  have htau : tauSq h τ g ≤ 43 * ‖g s‖ := by
    have h1 : h ^ 2 * τ ≤ 8 * a := by
      have := mul_le_mul_of_nonneg_left hY (show 0 ≤ h ^ 2 * τ by positivity)
      rw [haY]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hsum
    have e : τ * (h ^ 2 * ∑ y, ‖g y‖ ^ 2) = h ^ 2 * τ * ∑ y, ‖g y‖ ^ 2 := by ring
    unfold tauSq
    rw [e]
    linarith [norm_nonneg (g s)]
  have hpt : ∀ y, ‖g y‖ ^ 2 ≤ C * u * (43 * ‖g s‖) := fun y =>
    (hp l u h E τ hR hτ g y).trans (mul_le_mul_of_nonneg_left htau (mul_nonneg hC.le hu))
  have hs : ‖g s‖ ≤ 43 * C * u := by
    rcases (norm_nonneg (g s)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_right ?_ h0
      calc ‖g s‖ * ‖g s‖ = ‖g s‖ ^ 2 := (sq _).symm
        _ ≤ C * u * (43 * ‖g s‖) := hpt s
        _ = 43 * C * u * ‖g s‖ := by ring
  refine ⟨?_, fun y => ?_⟩
  · calc tauSq h τ g ≤ 43 * ‖g s‖ := htau
      _ ≤ 43 * (43 * C * u) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = 43 * 43 * C * u := by ring
  · have h1 : ‖g y‖ ^ 2 ≤ (43 * C * u) ^ 2 := by
      refine (hpt y).trans ?_
      have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 43 * C * u by positivity)
      calc C * u * (43 * ‖g s‖) = 43 * C * u * ‖g s‖ := by ring
        _ ≤ 43 * C * u * (43 * C * u) := this
        _ = (43 * C * u) ^ 2 := (sq _).symm
    have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    have e : ‖g y‖ = Real.exp (φ y) * ‖absKernel l a y s‖ := by
      simp only [hgdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← e]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hu)
    exact mul_le_mul_of_nonneg_right (by norm_num) hC.le

/-- The free inverse exists and is symmetric, and a point column has `‖f₀‖_τ² ≤ Cu`, by the real and
the imaginary form, §33.5 [sub:hybrid-5]. -/
theorem absorb_energy : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E τ Y : ℝ),
    RestartScale l u h E → 1 ≤ τ → 1 / 8 ≤ Y → Y ≤ 1 / 2 →
      ((4 + ((h ^ 2 * (τ * Y) : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) -
        Anderson2D.hopping l) * absKernel l (h ^ 2 * (τ * Y)) = 1 ∧
      (absKernel l (h ^ 2 * (τ * Y)))ᵀ = absKernel l (h ^ 2 * (τ * Y)) ∧
      ∀ x : Site l, tauSq h τ (fun z => absKernel l (h ^ 2 * (τ * Y)) z x) ≤ C * u := by
  obtain ⟨C, hC, H⟩ := freeW_weighted
  refine ⟨C, hC, fun l _ u h E τ Y hR hτ hY _ => ?_⟩
  have ha := freeW_abs_pos hR.mesh.1 hτ hY
  refine ⟨(freeW_inverse ha.ne').1, ?_, fun x => ?_⟩
  · unfold absKernel
    rw [transpose_nonsing_inv, transpose_sub, transpose_smul, transpose_one, freeW_hop_transpose]
  · have h0 : 32 * (0 : ℝ) ^ 2 ≤ h ^ 2 * (τ * Y) := by
      rw [zero_pow two_ne_zero, mul_zero]
      exact ha.le
    have h1 := (H l u h E τ Y 0 hR hτ hY zero_le_one h0 (fun _ => 0) x rfl
      fun _ _ _ => by rw [sub_self, abs_zero]).1
    simpa only [Real.exp_zero, Complex.ofReal_one, one_mul] using h1

/-! ### The second norm of a column, §33.5 [sub:hybrid-5] -/

/-- The second norm of a column of the free kernel as a sum over the scaled Fourier grid. -/
private lemma freeW_fourier (a : ℝ) (x : Site l) :
    ∑ z, ‖Anderson2D.Fourier.freeKernel l (4 + (a : ℂ) * Complex.I) z x‖ ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ * ∑ k : Site l, ((gridSymbol k / (l : ℝ) ^ 2) ^ 2 + a ^ 2)⁻¹ := by
  set w : ℂ := 4 + (a : ℂ) * Complex.I with hw
  have h1 : ∑ z, ‖Anderson2D.Fourier.freeKernel l w z x‖ ^ 2 =
      ((l : ℝ) ^ 2)⁻¹ *
        ∑ k : Site l, ‖((Anderson2D.Fourier.dispersion l k : ℂ) - w)⁻¹‖ ^ 2 := by
    rw [← Anderson2D.Fourier.sum_norm_sq_fourier
      (fun k => ((Anderson2D.Fourier.dispersion l k : ℂ) - w)⁻¹) 0]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun z => ?_
    simp only [Anderson2D.Fourier.freeKernel, of_apply, Equiv.subLeft_apply, zero_sub, neg_sub]
  have hd : ∀ k : Site l,
      Anderson2D.Fourier.dispersion l k = 4 - gridSymbol k / (l : ℝ) ^ 2 := fun k => by
    have hs : ∀ j : ZMod l, 2 * Real.cos (Anderson2D.Fourier.freq l j) =
        2 - 4 * Real.sin (Real.pi * j.val / l) ^ 2 := fun j => by
      have e : Anderson2D.Fourier.freq l j = 2 * (Real.pi * j.val / l) := by
        unfold Anderson2D.Fourier.freq
        ring
      rw [e, Real.cos_two_mul']
      linear_combination 2 * Real.cos_sq_add_sin_sq (Real.pi * j.val / l)
    have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne l)
    unfold Anderson2D.Fourier.dispersion Anderson2D.Fourier.symbol gridSymbol
    simp only [hs]
    field_simp
    ring
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply, hd]
  congr 1
  simp only [hw, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The sum of `τ/(λ² + τ²Y²)` over the scaled Fourier grid of side `R ≥ 1` is `O(R²)`, by the
counting of the modes on dyadic levels. -/
private lemma freeW_count : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (R τ Y : ℝ), 1 ≤ R → 1 ≤ τ →
    1 / 8 ≤ Y → ∑ k : Site l, τ / ((gridSymbol k / R ^ 2) ^ 2 + (τ * Y) ^ 2) ≤ C * R ^ 2 := by
  obtain ⟨A, hA, hcw⟩ := AndersonEdge.Annular.countWeight_periodic
  refine ⟨1024 * A, by positivity, fun l _ R τ Y hR hτ hY => ?_⟩
  have hc := hcw l R hR
  have hτ0 : 0 < τ := by linarith
  set w : Site l → ℝ := AndersonEdge.Annular.perW R with hw
  have hex : ∀ k : Site l, ∃ n : ℕ, w k ≤ 2 ^ n * τ := fun k => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w k) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, hn.le.trans (le_mul_of_one_le_right (by positivity) hτ)⟩
  set lvl : Site l → ℕ := fun k => Nat.find (hex k) with hlvl
  set N := Finset.univ.sup lvl + 1 with hN
  have hterm : ∀ k : Site l, τ / ((gridSymbol k / R ^ 2) ^ 2 + (τ * Y) ^ 2) ≤
      ∑ n ∈ Finset.range N, if w k ≤ 2 ^ n * τ then 512 / (4 ^ n * τ) else 0 := fun k => by
    have hmem : lvl k ∈ Finset.range N :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k)))
    have hspec : w k ≤ 2 ^ lvl k * τ := Nat.find_spec (hex k)
    refine le_trans ?_ (Finset.single_le_sum (fun n _ => ?_) hmem)
    swap
    · split_ifs
      · positivity
      · exact le_rfl
    rw [ite_eq_left hspec]
    set μ := gridSymbol k / R ^ 2 with hμ
    have hwk : w k = 1 + μ := rfl
    have hD : τ ^ 2 + μ ^ 2 * 64 ≤ 64 * (μ ^ 2 + (τ * Y) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hY hτ0.le
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ τ * (1 / 8)) this 2
      linarith
    have hD0 : 0 < μ ^ 2 + (τ * Y) ^ 2 := by
      have := sq_nonneg μ
      have := pow_pos hτ0 2
      linarith
    rw [div_le_div_iff₀ hD0 (by positivity)]
    have key : (4 : ℝ) ^ lvl k * τ ^ 2 ≤ 512 * (μ ^ 2 + (τ * Y) ^ 2) := by
      rcases h : lvl k with _ | m
      · have := sq_nonneg μ
        rw [pow_zero, one_mul]
        linarith
      · have hmin : ¬ w k ≤ 2 ^ m * τ :=
          Nat.find_min (hex k) (show m < Nat.find (hex k) by
            change m < lvl k
            omega)
        have h1 : (2 ^ m * τ) ^ 2 ≤ (1 + μ) ^ 2 := by
          rw [← hwk]
          exact pow_le_pow_left₀ (by positivity) (not_le.1 hmin).le 2
        have h2 : (1 + μ) ^ 2 ≤ 2 * (τ ^ 2 + μ ^ 2) := by
          have := one_le_pow₀ hτ (n := 2)
          nlinarith [sq_nonneg (μ - 1)]
        have e : (4 : ℝ) ^ (m + 1) * τ ^ 2 = 4 * (2 ^ m * τ) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, pow_succ]
          norm_num
          ring
        rw [e]
        have := sq_nonneg μ
        linarith
    calc τ * (4 ^ lvl k * τ) = 4 ^ lvl k * τ ^ 2 := by ring
      _ ≤ 512 * (μ ^ 2 + (τ * Y) ^ 2) := key
  have hlevel : ∀ n : ℕ, (∑ k : Site l, if w k ≤ 2 ^ n * τ then 512 / (4 ^ n * τ) else 0) ≤
      512 * A * R ^ 2 * (1 / 2) ^ n := fun n => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 := hc.count (2 ^ n * τ) (by positivity)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    have e : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]
      norm_num
    rw [e, div_pow, one_pow]
    field_simp
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun n _ => hlevel n).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)).trans_eq ?_
  ring

/-- The second norm of a point column of the free inverse, §33.5 [sub:hybrid-5]: `√τ‖f₀‖_{2,μ} ≤ C`,
by summing `τ/(λ² + τ²Y²)` over the scaled Fourier grid, `λ ≥ c|ξ|²`. The bound does not contain the
size `u`. -/
theorem absorb_l2 : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (h τ Y : ℝ), 0 < h → h ≤ 1 →
    1 ≤ h * l → 1 ≤ τ → 1 / 8 ≤ Y → Y ≤ 1 / 2 → ∀ x : Site l,
      τ * (h ^ 2 * ∑ z, ‖absKernel l (h ^ 2 * (τ * Y)) z x‖ ^ 2) ≤ C := by
  obtain ⟨C, hC, H⟩ := freeW_count
  refine ⟨C, hC, fun l _ h τ Y hh _ hR hτ hY _ x => ?_⟩
  have ha := freeW_abs_pos hh hτ hY
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hR2 : 0 < (h * l) ^ 2 := by positivity
  rw [(freeW_inverse (l := l) ha.ne').2]
  simp only [Matrix.neg_apply, norm_neg]
  rw [freeW_fourier]
  have e : τ * (h ^ 2 * (((l : ℝ) ^ 2)⁻¹ *
        ∑ k : Site l, ((gridSymbol k / (l : ℝ) ^ 2) ^ 2 + (h ^ 2 * (τ * Y)) ^ 2)⁻¹)) =
      ((h * l) ^ 2)⁻¹ * ∑ k : Site l, τ / ((gridSymbol k / (h * l) ^ 2) ^ 2 + (τ * Y) ^ 2) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hD : (gridSymbol k / (l : ℝ) ^ 2) ^ 2 + (h ^ 2 * (τ * Y)) ^ 2 =
        h ^ 4 * ((gridSymbol k / (h * l) ^ 2) ^ 2 + (τ * Y) ^ 2) := by
      field_simp
    rw [hD, mul_inv, div_eq_mul_inv, mul_pow]
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left (H l (h * l) τ Y hR hτ hY) (inv_nonneg.2 hR2.le)).trans_eq ?_
  rw [mul_left_comm, inv_mul_cancel₀ hR2.ne', mul_one]

/-! ### The decay, §33.5 [sub:hybrid-5] -/

omit [NeZero l] in
/-- The cyclic norm changes by at most one under a shift of cyclic norm at most one. -/
private lemma freeW_cyc_step (t s : ZMod l) (hs : s.valMinAbs.natAbs ≤ 1) :
    (t + s).valMinAbs.natAbs ≤ t.valMinAbs.natAbs + 1 ∧
      t.valMinAbs.natAbs ≤ (t + s).valMinAbs.natAbs + 1 := by
  have h1 := (ZMod.natAbs_valMinAbs_add_le t s).trans (Int.natAbs_add_le _ _)
  have h2 := (ZMod.natAbs_valMinAbs_add_le (t + s) (-s)).trans (Int.natAbs_add_le _ _)
  rw [add_neg_cancel_right] at h2
  have h3 : (-s).valMinAbs.natAbs = s.valMinAbs.natAbs := ZMod.natAbs_valMinAbs_neg s
  omega

/-- The torus distance as the maximum of the cyclic norms of the difference. -/
private lemma freeW_dist_eq (x y : Site l) :
    torusDist x y = max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs := by
  have h : ∀ a b : ZMod l, cyclicDist a b = (a - b).valMinAbs.natAbs := fun a b => by
    rw [ZMod.valMinAbs_natAbs_eq_min, cyclicDist, ← neg_sub a b, ZMod.neg_val]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [torusDist, h, h]

/-- The weight `q d(·, z)` has slope `q` per bond. -/
private lemma freeW_weight_step {q : ℝ} (hq : 0 ≤ q) (z y v : Site l)
    (hv : v = (1, 0) ∨ v = (0, 1)) :
    |q * torusDist (y + v) z - q * torusDist y z| ≤ q := by
  have h1 : (1 : ZMod l).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod l).trans_le (Nat.mod_le _ _))
  have h0 : (0 : ZMod l).valMinAbs.natAbs ≤ 1 := by simp
  have hv' : v.1.valMinAbs.natAbs ≤ 1 ∧ v.2.valMinAbs.natAbs ≤ 1 := by
    rcases hv with rfl | rfl
    · exact ⟨h1, h0⟩
    · exact ⟨h0, h1⟩
  have a := freeW_cyc_step (y.1 - z.1) v.1 hv'.1
  have b := freeW_cyc_step (y.2 - z.2) v.2 hv'.2
  have h : torusDist (y + v) z ≤ torusDist y z + 1 ∧ torusDist y z ≤ torusDist (y + v) z + 1 := by
    have e1 : (y + v).1 - z.1 = y.1 - z.1 + v.1 := by
      rw [Prod.fst_add]
      abel
    have e2 : (y + v).2 - z.2 = y.2 - z.2 + v.2 := by
      rw [Prod.snd_add]
      abel
    rw [freeW_dist_eq, freeW_dist_eq, e1, e2]
    omega
  have c1 : (torusDist (y + v) z : ℝ) ≤ torusDist y z + 1 := by exact_mod_cast h.1
  have c2 : (torusDist y z : ℝ) ≤ torusDist (y + v) z + 1 := by exact_mod_cast h.2
  rw [← mul_sub, abs_mul, abs_of_nonneg hq]
  exact mul_le_of_le_one_right hq (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The decay of the free inverse, §33.5 [sub:hybrid-5]: by weighted form conjugation at the slope
`c√τ`, for `h√τ ≤ 1`, every entry is at most `Cu·e^{−c√τr}` at the scaled distance `r`; on the
diagonal this is the bound `Cu`. -/
theorem absorb_decay : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℕ) [NeZero l] (u h E τ Y : ℝ),
    RestartScale l u h E → 1 ≤ τ → h * Real.sqrt τ ≤ 1 → 1 / 8 ≤ Y → Y ≤ 1 / 2 →
      ∀ x z : Site l, ‖absKernel l (h ^ 2 * (τ * Y)) x z‖ ≤
        C * u * Real.exp (-(c * Real.sqrt τ * (h * torusDist x z))) := by
  obtain ⟨C, hC, H⟩ := freeW_weighted
  refine ⟨1 / 16, C, by norm_num, hC, fun l _ u h E τ Y hR hτ hsl hY _ x z => ?_⟩
  have hh := hR.mesh.1
  set q := h * Real.sqrt τ / 16 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq]
    linarith
  have hqa : 32 * q ^ 2 ≤ h ^ 2 * (τ * Y) := by
    have e : q ^ 2 = h ^ 2 * τ / 256 := by
      rw [hq, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      norm_num
    have := mul_le_mul_of_nonneg_left hY (show 0 ≤ h ^ 2 * τ by positivity)
    rw [e]
    linarith
  have hz : q * (torusDist z z : ℝ) = 0 := by
    rw [freeW_dist_eq]
    simp
  have h1 := (H l u h E τ Y q hR hτ hY hq1 hqa (fun y => q * torusDist y z) z hz
    fun y v hv => freeW_weight_step hq0 z y v hv).2 x
  have e : 1 / 16 * Real.sqrt τ * (h * torusDist x z) = q * torusDist x z := by
    rw [hq]
    ring
  rw [e, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

end AndersonEdge
