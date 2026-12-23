module

public import Anderson2D.Unif.LegWeights
public import Anderson2D.Unif.RestartEntry
public import Anderson2D.Flow.Entrance
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.BaseContinuation
public import Anderson2D.Return.TransferData
public import Anderson2D.SiteTest.Weights

/-!
# The warm entrance at the high order

The cutoff of §9.2.2 [sc-B19-4] for the warm entrance: from the range and the off-diagonal row
sums of the base matrix, the absorption bound and the low and high entrance data at order `k`,
the weight `d_{4k}` at the entrance time, with the initial constant `C_init` fixed before `k`,
gives (9.20) [eq-B19-19-705] at order `4k` and the incoming cell bounds at the orders `k, 4k`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Lists
open Anderson2D.Probe

noncomputable section

namespace Anderson2D.Unif

section WarmEntryCT

variable {l : ℕ} [NeZero l]

/-! ### The torus distance -/

omit [NeZero l] in
/-- The cyclic distance is symmetric. -/
private theorem warmEntry_cyc_comm (x y : ZMod l) : cyclicDist x y = cyclicDist y x :=
  min_comm _ _

omit [NeZero l] in
/-- The torus distance is symmetric. -/
private theorem warmEntry_dist_comm (x y : Site l) : torusDist x y = torusDist y x := by
  simp only [torusDist, warmEntry_cyc_comm x.1, warmEntry_cyc_comm x.2]

/-- The triangle inequality for the cyclic distance. -/
private theorem warmEntry_cyc_triangle (x y z : ZMod l) :
    cyclicDist x z ≤ cyclicDist x y + cyclicDist y z := by
  obtain ⟨a, ha⟩ : ∃ a, x - y = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, y - z = b := ⟨_, rfl⟩
  have h1 : x - z = a + b := by rw [← ha, ← hb]; ring
  have h2 : z - x = -a + -b := by rw [← ha, ← hb]; ring
  have h3 : y - x = -a := by rw [← ha]; ring
  have h4 : z - y = -b := by rw [← hb]; ring
  simp only [cyclicDist, h1, h2, h3, h4, ha, hb]
  have mixed : ∀ u v : ZMod l, min (u + v).val (-u + -v).val ≤ u.val + (-v).val := by
    intro u v
    rcases le_total (-v).val u.val with h | h
    · have e : u + v = u - -v := by ring
      exact (min_le_left _ _).trans (by rw [e, ZMod.val_sub h]; omega)
    · have e : -u + -v = -v - u := by ring
      exact (min_le_right _ _).trans (by rw [e, ZMod.val_sub h]; omega)
  have m1 := mixed a b
  have m2 := mixed b a
  rw [add_comm b a, add_comm (-b) (-a)] at m2
  have p := ZMod.val_add_le a b
  have q := ZMod.val_add_le (-a) (-b)
  omega

/-- The triangle inequality for the torus distance. -/
private theorem warmEntry_dist_triangle (x y z : Site l) :
    torusDist x z ≤ torusDist x y + torusDist y z :=
  max_le
    ((warmEntry_cyc_triangle x.1 y.1 z.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((warmEntry_cyc_triangle x.2 y.2 z.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- `dist(a, ·)` is `1`-Lipschitz: `|dist(a, z) − dist(a, x)| ≤ dist(x, z)`. -/
private theorem warmEntry_dist_lip (a x z : Site l) :
    |(torusDist a z : ℝ) - torusDist a x| ≤ torusDist x z := by
  have h1 : (torusDist a z : ℝ) ≤ torusDist a x + torusDist x z := by
    exact_mod_cast warmEntry_dist_triangle a x z
  have h2 : (torusDist a x : ℝ) ≤ torusDist a z + torusDist x z := by
    have := warmEntry_dist_triangle a z x
    rw [warmEntry_dist_comm z x] at this
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

omit [NeZero l] in
/-- The distance of a site to itself is `0`. -/
private theorem warmEntry_dist_self (a : Site l) : torusDist a a = 0 := by
  simp [torusDist, cyclicDist]

/-! ### The Combes–Thomas estimate -/

/-- The off-diagonal absolute values `|F_xz|`, `x ≠ z`. -/
def warmEntry_off (F : Matrix (Site l) (Site l) ℂ) (x z : Site l) : ℝ :=
  if x = z then 0 else ‖F x z‖

/-- Row sums of the off-diagonal absolute values are the sums over `z ≠ x`. -/
private theorem warmEntry_off_row (F : Matrix (Site l) (Site l) ℂ) (x : Site l) :
    ∑ z, warmEntry_off F x z = ∑ z ∈ Finset.univ.erase x, ‖F x z‖ := by
  rw [← Finset.sum_erase _ (by simp [warmEntry_off] : warmEntry_off F x x = 0)]
  refine Finset.sum_congr rfl fun z hz => ?_
  simp [warmEntry_off, (Finset.ne_of_mem_erase hz).symm]

/-- The Combes–Thomas estimate of §9.2.2 [sc-B19-4] in weighted `ℓ²` form: if
`-Im⟨v, Fv⟩ ≥ α‖v‖²`, the off-diagonal part of `F` has range and row sums at most `K`, and
`4ϑK² ≤ α`, `ϑK ≤ 1`, then a row `u` of `F⁻¹` at `a` has
`∑_x e^{2ϑ dist(a,x)}|u_x|² ≤ 4/α²`. -/
private theorem warmEntry_ct (F : Matrix (Site l) (Site l) ℂ) (u : Site l → ℂ) (a : Site l)
    {α ϑ K : ℝ} (hα : 0 < α) (hϑ : 0 ≤ ϑ) (hK : 0 ≤ K) (hϑK : ϑ * K ≤ 1)
    (hcost : 4 * (ϑ * K ^ 2) ≤ α)
    (habs : ∀ v : Site l → ℂ, α * ∑ x, ‖v x‖ ^ 2 ≤
      -(∑ x, ∑ z, v x * F x z * starRingEnd ℂ (v z)).im)
    (hsymm : ∀ x z, ‖F x z‖ = ‖F z x‖)
    (hrange : ∀ x z, x ≠ z → F x z ≠ 0 → (torusDist x z : ℝ) ≤ K)
    (hrow : ∀ x, ∑ z ∈ Finset.univ.erase x, ‖F x z‖ ≤ K)
    (hu : ∀ z, ∑ x, u x * F x z = if z = a then 1 else 0) :
    ∑ x, Real.exp (2 * ϑ * torusDist a x) * ‖u x‖ ^ 2 ≤ 4 / α ^ 2 := by
  set φ : Site l → ℝ := fun x => (torusDist a x : ℝ) with hφ
  set v : Site l → ℂ := fun x => (Real.exp (ϑ * φ x) : ℂ) * u x with hv
  set S := ∑ x, ‖v x‖ ^ 2 with hS
  set e : Site l → Site l → ℂ := fun x z => (Real.exp (ϑ * (φ z - φ x)) : ℂ) with he
  have hnv : ∀ x, ‖v x‖ ^ 2 = Real.exp (2 * ϑ * φ x) * ‖u x‖ ^ 2 := by
    intro x
    rw [hv]
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _),
      ← Real.exp_add]
    congr 2
    ring
  have hSeq : ∑ x, Real.exp (2 * ϑ * torusDist a x) * ‖u x‖ ^ 2 = S :=
    Finset.sum_congr rfl fun x _ => (hnv x).symm
  rw [hSeq]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => sq_nonneg _
  -- the identity `∑_{x,z} v_x F_xz conj(v_z) e^{ϑ(φ_z − φ_x)} = conj(v_a)`
  have hQ : ∑ x, ∑ z, v x * F x z * starRingEnd ℂ (v z) * e x z = starRingEnd ℂ (v a) := by
    have h1 : ∀ x z, v x * F x z * starRingEnd ℂ (v z) * e x z =
        u x * F x z * (starRingEnd ℂ (v z) * (Real.exp (ϑ * φ z) : ℂ)) := by
      intro x z
      have hexp : Real.exp (ϑ * φ x) * Real.exp (ϑ * (φ z - φ x)) = Real.exp (ϑ * φ z) := by
        rw [← Real.exp_add]; ring_nf
      calc v x * F x z * starRingEnd ℂ (v z) * e x z
          = u x * F x z * starRingEnd ℂ (v z) *
              ((Real.exp (ϑ * φ x) * Real.exp (ϑ * (φ z - φ x)) : ℝ) : ℂ) := by
            simp only [hv, he]; push_cast; ring
        _ = _ := by rw [hexp]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hu]
    simp [hφ, warmEntry_dist_self]
  -- split into the unperturbed form and the conjugation error
  set Q0 := ∑ x, ∑ z, v x * F x z * starRingEnd ℂ (v z) with hQ0
  set Q1 := ∑ x, ∑ z, v x * F x z * starRingEnd ℂ (v z) * (e x z - 1) with hQ1
  have hsplit : starRingEnd ℂ (v a) = Q0 + Q1 := by
    rw [← hQ, hQ0, hQ1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  -- the conjugation error
  have hterm : ∀ x z, ‖v x * F x z * starRingEnd ℂ (v z) * (e x z - 1)‖ ≤
      ϑ * K * (warmEntry_off F x z * (‖v x‖ ^ 2 + ‖v z‖ ^ 2)) := by
    intro x z
    have hoff0 : 0 ≤ warmEntry_off F x z := by
      unfold warmEntry_off; split_ifs <;> positivity
    have hrhs : 0 ≤ ϑ * K * (warmEntry_off F x z * (‖v x‖ ^ 2 + ‖v z‖ ^ 2)) := by positivity
    by_cases hxz : x = z
    · subst hxz
      rw [show e x x - 1 = 0 by simp [he], mul_zero, norm_zero]
      exact hrhs
    by_cases hF : F x z = 0
    · simp [hF, hrhs]
    have hd := hrange x z hxz hF
    have ht : |ϑ * (φ z - φ x)| ≤ ϑ * K := by
      rw [abs_mul, abs_of_nonneg hϑ]
      exact mul_le_mul_of_nonneg_left ((warmEntry_dist_lip a x z).trans hd) hϑ
    have he1 : ‖e x z - 1‖ ≤ 2 * (ϑ * K) := by
      have : e x z - 1 = ((Real.exp (ϑ * (φ z - φ x)) - 1 : ℝ) : ℂ) := by
        simp only [he]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact (Real.abs_exp_sub_one_le (ht.trans hϑK)).trans (by linarith)
    have hoff : warmEntry_off F x z = ‖F x z‖ := by simp [warmEntry_off, hxz]
    rw [hoff, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    have hvv : 2 * (‖v x‖ * ‖v z‖) ≤ ‖v x‖ ^ 2 + ‖v z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v x‖ - ‖v z‖)]
    have hϑK0 : 0 ≤ ϑ * K := mul_nonneg hϑ hK
    calc ‖v x‖ * ‖F x z‖ * ‖v z‖ * ‖e x z - 1‖
        ≤ ‖v x‖ * ‖F x z‖ * ‖v z‖ * (2 * (ϑ * K)) :=
          mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = ϑ * K * (‖F x z‖ * (2 * (‖v x‖ * ‖v z‖))) := by ring
      _ ≤ ϑ * K * (‖F x z‖ * (‖v x‖ ^ 2 + ‖v z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvv (norm_nonneg _)) hϑK0
  have hrowo : ∀ x, ∑ z, warmEntry_off F x z ≤ K := fun x => (warmEntry_off_row F x).trans_le
    (hrow x)
  have hcolo : ∀ z, ∑ x, warmEntry_off F x z ≤ K := by
    intro z
    have : ∑ x, warmEntry_off F x z = ∑ x, warmEntry_off F z x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold warmEntry_off
      by_cases h : x = z
      · simp [h]
      · simp [h, Ne.symm h, hsymm x z]
    rw [this]; exact hrowo z
  have hQ1b : ‖Q1‖ ≤ 2 * (ϑ * K ^ 2) * S := by
    have hϑK0 : 0 ≤ ϑ * K := mul_nonneg hϑ hK
    calc ‖Q1‖ ≤ ∑ x, ∑ z, ‖v x * F x z * starRingEnd ℂ (v z) * (e x z - 1)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
      _ ≤ ∑ x, ∑ z, ϑ * K * (warmEntry_off F x z * (‖v x‖ ^ 2 + ‖v z‖ ^ 2)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hterm x z
      _ = ϑ * K * ((∑ x, ∑ z, warmEntry_off F x z * ‖v x‖ ^ 2) +
            ∑ x, ∑ z, warmEntry_off F x z * ‖v z‖ ^ 2) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = ϑ * K * ((∑ x, ‖v x‖ ^ 2 * ∑ z, warmEntry_off F x z) +
            ∑ z, ‖v z‖ ^ 2 * ∑ x, warmEntry_off F x z) := by
          congr 2
          · exact Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ϑ * K * ((∑ x, ‖v x‖ ^ 2 * K) + ∑ z, ‖v z‖ ^ 2 * K) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hϑK0
          · exact Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hrowo x) (sq_nonneg _)
          · exact Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hcolo z) (sq_nonneg _)
      _ = 2 * (ϑ * K ^ 2) * S := by
          rw [← Finset.sum_mul, ← hS]
          ring
  -- the lower bound `(α/2)S ≤ |v_a|`
  have hlow : α / 2 * S ≤ ‖v a‖ := by
    have h1 : α * S ≤ -Q0.im := habs v
    have h2 : Q1.im ≤ ‖Q1‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 : -(starRingEnd ℂ (v a)).im ≤ ‖v a‖ := by
      refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
      rw [Complex.norm_conj]
    rw [hsplit, Complex.add_im] at h3
    have h4 : 4 * (ϑ * K ^ 2) * S ≤ α * S := mul_le_mul_of_nonneg_right hcost hS0
    linarith
  have hva : ‖v a‖ ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun x => ‖v x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ a)
  have hsq : (α / 2 * S) ^ 2 ≤ S :=
    (pow_le_pow_left₀ (by positivity) hlow 2).trans hva
  rw [le_div_iff₀ (by positivity)]
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · have : α ^ 2 * S / 4 * S ≤ 1 * S := by nlinarith
    have := le_of_mul_le_mul_right this hpos
    linarith


/-- The absorption of §9.2.2 [sc-B19-4]: for Hermitian `H` and `α ≤ β Im ν_x`,
`-Im ∑_{x,z} v_x (H − E − β diag ν)_{xz} conj(v_z) ≥ α ∑_x |v_x|²`. -/
private theorem warmEntry_absorb (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (E β α : ℝ) (ν : Site l → ℂ) (hα : ∀ x, α ≤ β * (ν x).im) (v : Site l → ℂ) :
    α * ∑ x, ‖v x‖ ^ 2 ≤
      -(∑ x, ∑ z, v x * fieldPencil H E β ν x z * starRingEnd ℂ (v z)).im := by
  have hP : (∑ x, ∑ z, v x * H x z * starRingEnd ℂ (v z)).im = 0 := by
    rw [← Complex.conj_eq_iff_im, map_sum]
    simp_rw [map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    have h := hH.apply x z
    rw [show starRingEnd ℂ (H z x) = H x z from h]
    ring
  have hF : ∀ x z, v x * fieldPencil H E β ν x z * starRingEnd ℂ (v z) =
      v x * H x z * starRingEnd ℂ (v z) -
        if x = z then ((E : ℂ) + β * ν x) * ((‖v x‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro x z
    by_cases h : x = z
    · subst h
      simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, smul_eq_mul, ite_true]
      push_cast
      rw [← Complex.mul_conj']
      ring
    · simp [fieldPencil, h, one_apply_ne h]
  simp_rw [hF, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Complex.sub_im, hP, Complex.im_sum]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, mul_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_neg]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := hα x
  have : 0 ≤ ‖v x‖ ^ 2 := sq_nonneg _
  nlinarith

/-- `‖(r : ℂ) z‖ = |r| ‖z‖`. -/
private theorem warmEntry_norm_ofReal_mul (r : ℝ) (z : ℂ) : ‖(r : ℂ) * z‖ = |r| * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ### Weighted norms -/

/-- `‖·‖_{4,c}` is monotone in the absolute values. -/
private theorem warmEntry_wNorm_mono (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (z z' : Site l → ℂ) (h : ∀ a, ‖z a‖ ≤ ‖z' a‖) : wNorm 4 c z ≤ wNorm 4 c z' := by
  unfold wNorm
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (h a) (by norm_num))
    (Real.rpow_nonneg (hc a).le _)

/-- `‖·‖_{4/3,c}` is nonnegative. -/
private theorem warmEntry_wNorm_nonneg (p : ℝ) (c : Site l → ℝ) (hc : ∀ a, 0 < c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Two Cauchy–Schwarz steps: `∑_y (∑_b T_yb s_b³)⁴ ≤ (∑_b s_b⁴)³` when the row and column sums
of `T²` are at most `1`. -/
private theorem warmEntry_young_poly (T : Site l → Site l → ℝ) (s : Site l → ℝ)
    (hrow : ∀ y, ∑ b, T y b ^ 2 ≤ 1) (hcol : ∀ b, ∑ y, T y b ^ 2 ≤ 1) :
    ∑ y, (∑ b, T y b * s b ^ 3) ^ 4 ≤ (∑ b, s b ^ 4) ^ 3 := by
  set Q4 := ∑ b, s b ^ 4 with hQ4
  have hQ40 : 0 ≤ Q4 := Finset.sum_nonneg fun b _ => by positivity
  have hy : ∀ y, (∑ b, T y b * s b ^ 3) ^ 4 ≤ (∑ b, T y b ^ 2 * s b ^ 4) * Q4 ^ 2 := by
    intro y
    have c1 : (∑ b, T y b * s b ^ 3) ^ 2 ≤ (∑ b, T y b ^ 2 * s b ^ 2) * Q4 := by
      calc (∑ b, T y b * s b ^ 3) ^ 2 = (∑ b, (T y b * s b) * s b ^ 2) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun b _ => by ring
        _ ≤ (∑ b, (T y b * s b) ^ 2) * ∑ b, (s b ^ 2) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ b, T y b ^ 2 * s b ^ 2) * Q4 := by
            rw [hQ4]
            congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring
    have c2 : (∑ b, T y b ^ 2 * s b ^ 2) ^ 2 ≤ ∑ b, T y b ^ 2 * s b ^ 4 := by
      calc (∑ b, T y b ^ 2 * s b ^ 2) ^ 2 = (∑ b, T y b * (T y b * s b ^ 2)) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun b _ => by ring
        _ ≤ (∑ b, T y b ^ 2) * ∑ b, (T y b * s b ^ 2) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 1 * ∑ b, T y b ^ 2 * s b ^ 4 := by
            refine mul_le_mul (hrow y) (le_of_eq (Finset.sum_congr rfl fun b _ => by ring))
              (Finset.sum_nonneg fun b _ => by positivity) zero_le_one
        _ = _ := one_mul _
    calc (∑ b, T y b * s b ^ 3) ^ 4 = ((∑ b, T y b * s b ^ 3) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ b, T y b ^ 2 * s b ^ 2) * Q4) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
      _ = (∑ b, T y b ^ 2 * s b ^ 2) ^ 2 * Q4 ^ 2 := by ring
      _ ≤ (∑ b, T y b ^ 2 * s b ^ 4) * Q4 ^ 2 :=
          mul_le_mul_of_nonneg_right c2 (sq_nonneg _)
  calc ∑ y, (∑ b, T y b * s b ^ 3) ^ 4 ≤ ∑ y, (∑ b, T y b ^ 2 * s b ^ 4) * Q4 ^ 2 :=
        Finset.sum_le_sum fun y _ => hy y
    _ = (∑ b, s b ^ 4 * ∑ y, T y b ^ 2) * Q4 ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (∑ b, s b ^ 4 * 1) * Q4 ^ 2 := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun b _ => ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (hcol b) (by positivity)
    _ = Q4 ^ 3 := by simp only [mul_one, ← hQ4]; ring

/-- The `4/3 → 4` bound in the weighted norms of (5.9): if `q⁴ = c`,
`|z_y| ≤ q_y ∑_b T_yb q_b |X_b|`, and the row and column sums of `T²` are at most `1`, then
`‖z‖_{4,c} ≤ ‖X‖_{4/3,c}`. -/
private theorem warmEntry_young (c q : Site l → ℝ) (hq : ∀ a, 0 < q a) (hqc : ∀ a, q a ^ 4 = c a)
    (z X : Site l → ℂ) (T : Site l → Site l → ℝ)
    (hrow : ∀ y, ∑ b, T y b ^ 2 ≤ 1) (hcol : ∀ b, ∑ y, T y b ^ 2 ≤ 1)
    (hz : ∀ y, ‖z y‖ ≤ q y * ∑ b, T y b * (q b * ‖X b‖)) :
    wNorm 4 c z ≤ wNorm (4 / 3) c X := by
  set s : Site l → ℝ := fun b => (q b * ‖X b‖) ^ (1 / 3 : ℝ) with hs
  have hqX : ∀ b, 0 ≤ q b * ‖X b‖ := fun b => mul_nonneg (hq b).le (norm_nonneg _)
  have hs3 : ∀ b, s b ^ 3 = q b * ‖X b‖ := by
    intro b
    rw [hs]
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hqX b)]
    norm_num
  have hs4 : ∀ b, c b ^ (1 - 4 / 3 / 2 : ℝ) * ‖X b‖ ^ (4 / 3 : ℝ) = s b ^ 4 := by
    intro b
    rw [hs]
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hqX b), Real.mul_rpow (hq b).le (norm_nonneg _),
      ← hqc b, ← Real.rpow_natCast, ← Real.rpow_mul (hq b).le]
    norm_num
  have hlhs : ∀ y, c y ^ (1 - 4 / 2 : ℝ) * ‖z y‖ ^ (4 : ℝ) = (‖z y‖ / q y) ^ 4 := by
    intro y
    rw [← hqc y, div_pow, show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_ofNat]
    field_simp
  have hzq : ∀ y, ‖z y‖ / q y ≤ ∑ b, T y b * s b ^ 3 := by
    intro y
    rw [div_le_iff₀ (hq y)]
    simp_rw [hs3]
    linarith [hz y]
  have hL : ∑ y, c y ^ (1 - 4 / 2 : ℝ) * ‖z y‖ ^ (4 : ℝ) ≤ (∑ b, s b ^ 4) ^ 3 := by
    simp_rw [hlhs]
    exact (Finset.sum_le_sum fun y _ =>
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hq y).le) (hzq y) 4).trans
        (warmEntry_young_poly T s hrow hcol)
  have hQ0 : 0 ≤ ∑ b, s b ^ 4 := Finset.sum_nonneg fun b _ => by positivity
  unfold wNorm
  simp_rw [hs4]
  calc (∑ y, c y ^ (1 - 4 / 2 : ℝ) * ‖z y‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
      ≤ ((∑ b, s b ^ 4) ^ 3) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => by rw [hlhs]; positivity) hL
          (by norm_num)
    _ = (∑ b, s b ^ 4) ^ (1 / (4 / 3) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0]
        norm_num

/-! ### Moments of a polynomial weight against an exponential -/

/-- `(At)^N e^{−bt} ≤ (NA/b)^N` for `t ≥ 0`, `A ≥ 0`, `b > 0`, `N ≥ 1`. -/
private theorem warmEntry_pow_exp (N : ℕ) (hN : 1 ≤ N) {A b t : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (ht : 0 ≤ t) : (A * t) ^ N * Real.exp (-(b * t)) ≤ (N * A / b) ^ N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : b * t / N ≤ Real.exp (b * t / N) := by
    linarith [Real.add_one_le_exp (b * t / N)]
  have h2 : (b * t / N) ^ N ≤ Real.exp (b * t) := by
    calc (b * t / N) ^ N ≤ Real.exp (b * t / N) ^ N :=
          pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp (b * t) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp
  have h3 : (A * t) ^ N = (N * A / b) ^ N * (b * t / N) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h3, mul_assoc]
  calc (N * A / b) ^ N * ((b * t / N) ^ N * Real.exp (-(b * t)))
      ≤ (N * A / b) ^ N * (Real.exp (b * t) * Real.exp (-(b * t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
    _ = (N * A / b) ^ N := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]


/-! ### The state data of (5.9) -/

/-- `|C_ab| = β √y_a |G_ab| √y_b` (5.9). -/
private theorem warmEntry_normC (d : RespData l) (hβ : 0 < d.β) (a b : Site l) :
    ‖d.C a b‖ = d.β * Real.sqrt (d.y a) * ‖d.G a b‖ * Real.sqrt (d.y b) := by
  simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `c_b D_ab² = β𝔪 |G_ab|⁴ / y_a²` (5.9). -/
private theorem warmEntry_massD (d : RespData l) (hβ : 0 < d.β) (hm : 0 < d.m)
    (hy : ∀ a, 0 < d.y a) (a b : Site l) :
    d.mass b * d.D a b ^ 2 = d.β * d.m * ‖d.G a b‖ ^ 4 / d.y a ^ 2 := by
  have ha := hy a
  have hb := hy b
  have hC : ‖d.C a b‖ ^ 2 = d.β ^ 2 * d.y a * d.y b * ‖d.G a b‖ ^ 2 := by
    rw [warmEntry_normC d hβ]
    have h1 := Real.sq_sqrt ha.le
    have h2 := Real.sq_sqrt hb.le
    calc _ = d.β ^ 2 * Real.sqrt (d.y a) ^ 2 * Real.sqrt (d.y b) ^ 2 * ‖d.G a b‖ ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  simp only [RespData.D, RespData.mass, RespData.h, hC]
  field_simp

/-- The scaled distance is symmetric. -/
private theorem warmEntry_rho_comm (d : RespData l) (a b : Site l) : d.rho a b = d.rho b a := by
  simp only [RespData.rho, warmEntry_dist_comm a b]

/-- `ρ_{yB} ≥ 0`. -/
private theorem warmEntry_rhoSet_nonneg (d : RespData l) (B : Finset (Site l)) (y : Site l) :
    0 ≤ rhoSet d B y := by
  unfold rhoSet
  split_ifs with h
  · exact Finset.le_inf' h _ fun b _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- `ρ_{yB} ≤ ρ_{yb}` for `b ∈ B`. -/
private theorem warmEntry_rhoSet_le (d : RespData l) {B : Finset (Site l)} {b : Site l}
    (hb : b ∈ B) (y : Site l) : rhoSet d B y ≤ d.rho y b := by
  unfold rhoSet
  rw [dite_eq_left_of_eq_true (eq_true ⟨b, hb⟩)]
  exact Finset.inf'_le _ hb

/-- Weighted row sums from the Combes–Thomas bound:
`∑_b (wρ_ab)^{2n} β𝔪 |G_ab|² ≤ β𝔪 B₀ (2n·w√h/(2ϑ))^{2n}`. -/
private theorem warmEntry_rowT (d : RespData l) (n : ℕ) (hn : 1 ≤ n) {w ϑ B₀ : ℝ}
    (hβ : 0 < d.β) (hm : 0 < d.m) (hw : 0 ≤ w) (hϑ : 0 < ϑ)
    (hrow : ∀ a, ∑ x, Real.exp (2 * ϑ * torusDist a x) * ‖d.G a x‖ ^ 2 ≤ B₀) (a : Site l) :
    ∑ b, (w * d.rho a b) ^ (2 * n) * (d.β * d.m) * ‖d.G a b‖ ^ 2 ≤
      d.β * d.m * B₀ * (((2 * n : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ)) ^ (2 * n) := by
  set P := (((2 * n : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ)) ^ (2 * n) with hP
  have hP0 : 0 ≤ P := pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hw (Real.sqrt_nonneg _))) (by positivity)) _
  have hβm : 0 ≤ d.β * d.m := by positivity
  have hterm : ∀ b, (w * d.rho a b) ^ (2 * n) * (d.β * d.m) * ‖d.G a b‖ ^ 2 ≤
      d.β * d.m * P * (Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2) := by
    intro b
    have hpe := warmEntry_pow_exp (2 * n) (by omega) (A := w * Real.sqrt d.h) (b := 2 * ϑ)
      (t := torusDist a b) (mul_nonneg hw (Real.sqrt_nonneg _)) (by positivity)
      (Nat.cast_nonneg _)
    have hr : w * d.rho a b = w * Real.sqrt d.h * torusDist a b := by
      simp only [RespData.rho]; ring
    calc (w * d.rho a b) ^ (2 * n) * (d.β * d.m) * ‖d.G a b‖ ^ 2
        = d.β * d.m * ((w * Real.sqrt d.h * torusDist a b) ^ (2 * n) *
            Real.exp (-(2 * ϑ * torusDist a b))) *
              (Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2) := by
          rw [hr, Real.exp_neg]
          field_simp
      _ ≤ d.β * d.m * P * (Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpe hβm) (by positivity)
  calc ∑ b, (w * d.rho a b) ^ (2 * n) * (d.β * d.m) * ‖d.G a b‖ ^ 2
      ≤ ∑ b, d.β * d.m * P * (Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = d.β * d.m * P * ∑ b, Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ d.β * d.m * P * B₀ := mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg hβm hP0)
    _ = d.β * d.m * B₀ * P := by ring

/-- The row bound behind (9.20) [eq-B19-19-705]:
`∑_b c_b (wρ_ab)^{2n} D_ab² ≤ β𝔪 y_a^{−2} B₀² (2n·w√h/(4ϑ))^{2n}`. -/
private theorem warmEntry_Jrow (d : RespData l) (n : ℕ) (hn : 1 ≤ n) {w ϑ B₀ : ℝ}
    (hβ : 0 < d.β) (hm : 0 < d.m) (hy : ∀ a, 0 < d.y a) (hw : 0 ≤ w) (hϑ : 0 < ϑ)
    (hrow : ∀ a, ∑ x, Real.exp (2 * ϑ * torusDist a x) * ‖d.G a x‖ ^ 2 ≤ B₀) (a : Site l) :
    ∑ b, d.mass b * (w * d.rho a b) ^ (2 * n) * d.D a b ^ 2 ≤
      d.β * d.m / d.y a ^ 2 * B₀ ^ 2 *
        (((2 * n : ℕ) : ℝ) * (w * Real.sqrt d.h) / (4 * ϑ)) ^ (2 * n) := by
  set P := (((2 * n : ℕ) : ℝ) * (w * Real.sqrt d.h) / (4 * ϑ)) ^ (2 * n) with hP
  have hP0 : 0 ≤ P := pow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hw (Real.sqrt_nonneg _))) (by positivity)) _
  have hc : 0 ≤ d.β * d.m / d.y a ^ 2 := by have := hy a; positivity
  have hB₀ : 0 ≤ B₀ := (Finset.sum_nonneg fun x _ => by positivity).trans (hrow a)
  have hterm : ∀ b, d.mass b * (w * d.rho a b) ^ (2 * n) * d.D a b ^ 2 ≤
      d.β * d.m / d.y a ^ 2 * (B₀ * P) *
        (Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2) := by
    intro b
    set r : ℝ := (torusDist a b : ℝ) with hr
    set g := ‖d.G a b‖ ^ 2 with hg
    have hg0 : 0 ≤ g := sq_nonneg _
    have hsingle : Real.exp (2 * ϑ * r) * g ≤ B₀ :=
      (Finset.single_le_sum (f := fun x => Real.exp (2 * ϑ * torusDist a x) * ‖d.G a x‖ ^ 2)
        (fun x _ => by positivity) (Finset.mem_univ b)).trans (hrow a)
    have hgB : g ≤ B₀ * Real.exp (-(2 * ϑ * r)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hpe := warmEntry_pow_exp (2 * n) (by omega) (A := w * Real.sqrt d.h) (b := 4 * ϑ)
      (t := r) (mul_nonneg hw (Real.sqrt_nonneg _)) (by positivity) (Nat.cast_nonneg _)
    have hwr : w * d.rho a b = w * Real.sqrt d.h * r := by
      simp only [RespData.rho, hr]; ring
    have hX0 : 0 ≤ (w * Real.sqrt d.h * r) ^ (2 * n) :=
      pow_nonneg (mul_nonneg (mul_nonneg hw (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) _
    have hinner : g * (w * Real.sqrt d.h * r) ^ (2 * n) * Real.exp (-(2 * ϑ * r)) ≤ B₀ * P := by
      calc g * (w * Real.sqrt d.h * r) ^ (2 * n) * Real.exp (-(2 * ϑ * r))
          ≤ B₀ * Real.exp (-(2 * ϑ * r)) * (w * Real.sqrt d.h * r) ^ (2 * n) *
              Real.exp (-(2 * ϑ * r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgB hX0) (Real.exp_pos _).le
        _ = B₀ * ((w * Real.sqrt d.h * r) ^ (2 * n) * Real.exp (-(4 * ϑ * r))) := by
            rw [mul_assoc B₀, mul_comm (Real.exp _) ((w * Real.sqrt d.h * r) ^ (2 * n)),
              mul_assoc, mul_assoc, ← Real.exp_add]
            congr 3
            ring
        _ ≤ B₀ * P := mul_le_mul_of_nonneg_left (by rw [mul_assoc 4 ϑ r] at hpe ⊢; exact hpe) hB₀
    calc d.mass b * (w * d.rho a b) ^ (2 * n) * d.D a b ^ 2
        = d.mass b * d.D a b ^ 2 * (w * d.rho a b) ^ (2 * n) := by ring
      _ = d.β * d.m / d.y a ^ 2 * (g * (w * Real.sqrt d.h * r) ^ (2 * n) *
            Real.exp (-(2 * ϑ * r))) * (Real.exp (2 * ϑ * r) * g) := by
          rw [warmEntry_massD d hβ hm hy a b, hwr, Real.exp_neg, hg]
          field_simp
      _ ≤ d.β * d.m / d.y a ^ 2 * (B₀ * P) * (Real.exp (2 * ϑ * r) * g) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hc) (by positivity)
  calc ∑ b, d.mass b * (w * d.rho a b) ^ (2 * n) * d.D a b ^ 2
      ≤ ∑ b, d.β * d.m / d.y a ^ 2 * (B₀ * P) *
          (Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = d.β * d.m / d.y a ^ 2 * (B₀ * P) *
          ∑ b, Real.exp (2 * ϑ * torusDist a b) * ‖d.G a b‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ d.β * d.m / d.y a ^ 2 * (B₀ * P) * B₀ :=
        mul_le_mul_of_nonneg_left (hrow a) (mul_nonneg hc (mul_nonneg hB₀ hP0))
    _ = d.β * d.m / d.y a ^ 2 * B₀ ^ 2 * P := by ring


/-- The incoming cell bound of §7.2.1 at a weight `w` and order `n`: from the Combes–Thomas row
sums, the symmetry of `G` and `β𝔪B₀(2n·w√h/(2ϑ))^{2n} ≤ 1`,
`‖(wρ_{·B})^n S P_B x‖_{4,c} ≤ ‖P_B x‖_{4/3,c}` for `S = C, C*`. -/
private theorem warmEntry_cells (d : RespData l) (n : ℕ) (hn : 1 ≤ n) {w ϑ B₀ : ℝ}
    (hβ : 0 < d.β) (hm : 0 < d.m) (hy : ∀ a, 0 < d.y a) (hw : 0 ≤ w) (hϑ : 0 < ϑ)
    (hrow : ∀ a, ∑ x, Real.exp (2 * ϑ * torusDist a x) * ‖d.G a x‖ ^ 2 ≤ B₀)
    (hsym : ∀ a b, d.G a b = d.G b a)
    (hsmall : d.β * d.m * B₀ * (((2 * n : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ)) ^ (2 * n) ≤ 1)
    (S : Matrix (Site l) (Site l) ℂ) (hS : S ∈ ({d.C, d.Cᴴ} : Set (Matrix (Site l) (Site l) ℂ)))
    (B : Finset (Site l)) (x : Site l → ℂ) :
    wNorm 4 d.mass (fun y => ((w * rhoSet d B y) ^ n : ℝ) * (S *ᵥ restrictTo B x) y) ≤
      wNorm (4 / 3) d.mass (restrictTo B x) := by
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
  set q : Site l → ℝ := fun a => Real.sqrt (Real.sqrt d.h * d.y a) with hq
  have hq0 : ∀ a, 0 < q a := fun a => Real.sqrt_pos.2 (mul_pos hsh (hy a))
  have hq2 : ∀ a, q a ^ 2 = Real.sqrt d.h * d.y a := fun a =>
    Real.sq_sqrt (mul_pos hsh (hy a)).le
  have hqc : ∀ a, q a ^ 4 = d.mass a := by
    intro a
    rw [show q a ^ 4 = (q a ^ 2) ^ 2 by ring, hq2, mul_pow, Real.sq_sqrt hh.le]
    rfl
  have hSn : ∀ y b, ‖S y b‖ = d.β * Real.sqrt (d.y y) * Real.sqrt (d.y b) * ‖d.G y b‖ := by
    intro y b
    rcases hS with rfl | hS
    · rw [warmEntry_normC d hβ]; ring
    · rw [Set.mem_singleton_iff] at hS
      subst hS
      rw [conjTranspose_apply, norm_star, warmEntry_normC d hβ, hsym b y]; ring
  have hβm : 0 ≤ d.β * d.m := by positivity
  have hkey : ∀ y b, d.β * Real.sqrt (d.y y) * Real.sqrt (d.y b) =
      q y * q b * Real.sqrt (d.β * d.m) := by
    intro y b
    have h1 : 0 ≤ d.β * Real.sqrt (d.y y) * Real.sqrt (d.y b) := by positivity
    have h2 : 0 ≤ q y * q b * Real.sqrt (d.β * d.m) :=
      mul_nonneg (mul_nonneg (hq0 y).le (hq0 b).le) (Real.sqrt_nonneg _)
    refine (pow_left_inj₀ h1 h2 two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hq2, hq2, Real.sq_sqrt (hy y).le,
      Real.sq_sqrt (hy b).le, Real.sq_sqrt hβm]
    have e1 : Real.sqrt d.h * d.y y * (Real.sqrt d.h * d.y b) * (d.β * d.m) =
        (Real.sqrt d.h * Real.sqrt d.h) * d.m * d.β * d.y y * d.y b := by ring
    rw [e1, Real.mul_self_sqrt hh.le, RespData.h]
    field_simp
  set T : Site l → Site l → ℝ := fun y b =>
    (w * d.rho y b) ^ n * Real.sqrt (d.β * d.m) * ‖d.G y b‖ with hT
  have hT2 : ∀ y b, T y b ^ 2 = (w * d.rho y b) ^ (2 * n) * (d.β * d.m) * ‖d.G y b‖ ^ 2 := by
    intro y b
    rw [hT]
    dsimp only
    rw [mul_pow, mul_pow, Real.sq_sqrt hβm, ← pow_mul, mul_comm n 2]
  have hrowT : ∀ y, ∑ b, T y b ^ 2 ≤ 1 := fun y => by
    simp_rw [hT2]
    exact (warmEntry_rowT d n hn hβ hm hw hϑ hrow y).trans hsmall
  have hcolT : ∀ b, ∑ y, T y b ^ 2 ≤ 1 := fun b => by
    have : ∀ y, T y b = T b y := fun y => by
      rw [hT]; dsimp only; rw [warmEntry_rho_comm d y b, hsym y b]
    simp_rw [this]
    exact hrowT b
  refine warmEntry_young d.mass q hq0 hqc _ _ T hrowT hcolT fun y => ?_
  have hW0 : 0 ≤ (w * rhoSet d B y) ^ n :=
    pow_nonneg (mul_nonneg hw (warmEntry_rhoSet_nonneg d B y)) _
  rw [warmEntry_norm_ofReal_mul, abs_of_nonneg hW0]
  simp only [mulVec, dotProduct]
  calc (w * rhoSet d B y) ^ n * ‖∑ b, S y b * restrictTo B x b‖
      ≤ (w * rhoSet d B y) ^ n * ∑ b, ‖S y b‖ * ‖restrictTo B x b‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hW0
        exact Finset.sum_le_sum fun b _ => (norm_mul _ _).le
    _ ≤ ∑ b, (w * d.rho y b) ^ n * (‖S y b‖ * ‖restrictTo B x b‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : b ∈ B
        · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (mul_nonneg hw (warmEntry_rhoSet_nonneg d B y))
            (mul_le_mul_of_nonneg_left (warmEntry_rhoSet_le d hb y) hw) n) (by positivity)
        · simp [restrictTo, hb]
    _ = q y * ∑ b, T y b * (q b * ‖restrictTo B x b‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hSn, hkey, hT]
        ring


/-! ### The pencil of the base matrix -/

omit [NeZero l] in
/-- A real symmetric `H₀` is symmetric: `H₀ x z = H₀ z x`. -/
private theorem warmEntry_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (x z : Site l) : H0 x z = H0 z x := by
  rw [← hH.1.apply x z]
  exact Complex.conj_eq_iff_im.2 (hH.2 z x)

omit [NeZero l] in
/-- `H₀ + diag Z` is Hermitian for a real symmetric `H₀`. -/
private theorem warmEntry_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) : (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- Off the diagonal the pencil `H₀ + diag Z − E − β diag ν` is `H₀`. -/
private theorem warmEntry_pencil_off (H0 : Matrix (Site l) (Site l) ℂ) (Z : Site l → ℝ)
    (E β : ℝ) (ν : Site l → ℂ) {x z : Site l} (h : x ≠ z) :
    fieldPencil (respHam' H0 Z) E β ν x z = H0 x z := by
  simp [fieldPencil, respHam', h, one_apply_ne h]

omit [NeZero l] in
/-- The pencil of a real symmetric `H₀` is symmetric. -/
private theorem warmEntry_pencil_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0)
    (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) (x z : Site l) :
    fieldPencil (respHam' H0 Z) E β ν x z = fieldPencil (respHam' H0 Z) E β ν z x := by
  by_cases h : x = z
  · rw [h]
  · rw [warmEntry_pencil_off H0 Z E β ν h, warmEntry_pencil_off H0 Z E β ν (Ne.symm h),
      warmEntry_symm hH]

/-- A positive imaginary part of the root field puts the state in the root domain, so the pencil
is invertible. -/
private theorem warmEntry_isUnit {H0 : Matrix (Site l) (Site l) ℂ} {E γ : ℝ}
    {p : (Site l → ℝ) × ℝ} (hy : ∀ a, 0 < (rootField' H0 E γ p a).im) :
    IsUnit (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p)).det := by
  by_cases h : p ∈ rootDomain' H0 E γ
  · have h' : ∃ ν q, IsGappedRoot (respHam' H0 p.1) E (remVar γ p.2) q ν := h
    obtain ⟨q, hq⟩ := h'.choose_spec
    have hν : rootField' H0 E γ p = h'.choose := by
      unfold rootField'
      exact dite_eq_left h
    rw [hν]
    exact hq.1.1
  · exfalso
    have h0 : rootField' H0 E γ p = 0 := by
      unfold rootField'
      exact dite_eq_right h
    have := hy 0
    rw [h0] at this
    simp at this

/-! ### Scalar thresholds -/

/-- `μ^j e^j (X/(μe))^N ≤ 1/μ` for `μ, e ≥ 1`, `0 ≤ X`, `X² ≤ μ`, `N ≥ 2(j + 1)`. -/
private theorem warmEntry_scalar {μ e X : ℝ} (j N : ℕ) (hμ : 1 ≤ μ) (he : 1 ≤ e) (hX : 0 ≤ X)
    (hXμ : X ^ 2 ≤ μ) (hjN : 2 * (j + 1) ≤ N) : μ ^ j * e ^ j * (X / (μ * e)) ^ N ≤ 1 / μ := by
  have hμ0 : 0 < μ := by linarith
  have he0 : 0 < e := by linarith
  set t := X / (μ * e) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 ≤ 1 / (μ * e ^ 2) := by
    rw [ht, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : X ^ 2 * (μ * e ^ 2) ≤ μ * (μ * e ^ 2) :=
      mul_le_mul_of_nonneg_right hXμ (by positivity)
    nlinarith
  have hμe2 : 1 ≤ μ * e ^ 2 := one_le_mul_of_one_le_of_one_le hμ (one_le_pow₀ he)
  have ht1 : t ≤ 1 := by
    have : t ^ 2 ≤ 1 := ht2.trans (by rw [div_le_one (by positivity)]; exact hμe2)
    nlinarith
  have h1 : t ^ N ≤ (t ^ 2) ^ (j + 1) := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one ht0 ht1 hjN
  have h2 : (t ^ 2) ^ (j + 1) ≤ (1 / (μ * e ^ 2)) ^ (j + 1) :=
    pow_le_pow_left₀ (sq_nonneg _) ht2 _
  calc μ ^ j * e ^ j * t ^ N ≤ μ ^ j * e ^ j * (1 / (μ * e ^ 2)) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 1 / μ * (1 / e ^ (j + 2)) := by
        rw [div_pow, one_pow, mul_pow, ← pow_mul, show 2 * (j + 1) = j + (j + 2) by ring,
          pow_add e j (j + 2), pow_succ μ j]
        field_simp
    _ ≤ 1 / μ * 1 := mul_le_mul_of_nonneg_left
          (by rw [div_le_one (by positivity)]; exact one_le_pow₀ he) (by positivity)
    _ = 1 / μ := mul_one _

end WarmEntryCT

/-- §9.2.2 [sc-B19-4]: the warm entrance at order `4k`. A Combes–Thomas bound for `H₀ + diag Z`
with weight `e^{−C′i}` gives, for `C_init` above `C′ + 2`, (9.20) at order `4k` and the
incoming cell bounds `C_in` at the entrance time `i`, for every schedule of the leg. -/
theorem warm_entry (aH cK qin εi Kf Cm ym ρ₀ e b B κm κp : ℝ) (low : Finset ℕ) (K : ℕ → ℝ)
    (hcK : 0 ≤ cK) (hεi : 0 ≤ εi) (hKf : 0 < Kf) (hqin : 0 ≤ qin ∧ qin < 1)
    (hlow : 0 ∈ low) :
    ∃ Cinit : ℝ, 2 ≤ Cinit ∧ ∀ (k : ℕ) (Ck : ℝ), 600 ≤ k → 0 ≤ Ck →
    ∃ Cin i₀ : ℝ, 0 < Cin ∧ ∀ (δk δn A0 Ap lamA lamOp : ℝ), 0 < δk → δk ≤ 1 → 0 < δn →
    δn ≤ 1 → ∀ (l : ℕ) [NeZero l] (m : ℂ) (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
      (p : (Site l → ℝ) × ℝ) (i : ℝ) (G : Spatial.CellGrid l),
      RealSym H0 → BaseMat H0 aH ((l : ℝ) ^ 2) → |E| ≤ 4 → 0 < γ →
      HopRange H0 ((1 / γ) ^ cK) → p.2 = i → Real.log (1 / γ) ≤ i → i₀ ≤ i →
      EntranceLow (stateData' H0 E γ p) i qin εi Kf Cm ym m ρ₀ e b B κm κp G low K →
      EntranceHigh (stateData' H0 E γ p) k Ck G →
      (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) i ^ (4 * (4 * k)) *
          (stateData' H0 E γ p).J (2 * (4 * k)) ≤ 1 / 10 ^ 12 ∧
        InitCells (legSched k δk δn Cinit i A0 Ap lamA lamOp) (stateData' H0 E γ p) i G
          Cin := by
  refine ⟨2 * cK + 4 + 2 * εi, by linarith, fun k Ck hk hCk => ?_⟩
  set κ : ℝ := max κp 1 with hκ
  have hκ1 : 1 ≤ κ := le_max_right _ _
  set X : ℝ := 4 * k * κ with hX
  have hX0 : 0 ≤ X := by positivity
  set M₀ : ℝ := 1 + 4 * Kf + X ^ 2 + 4 * Kf ^ 2 + 16 * Kf ^ 6 * 10 ^ 12 with hM₀
  have hA0 : 0 ≤ X ^ 2 := sq_nonneg _
  have hA1 : 0 ≤ 4 * Kf ^ 2 := by positivity
  have hA2 : 0 ≤ 16 * Kf ^ 6 * 10 ^ 12 := by positivity
  have hM₀1 : 1 ≤ M₀ := by linarith
  have h4k : 4 * k ≠ k := by omega
  refine ⟨Ck + 1, Real.log M₀, by linarith, fun δk δn A0 Ap lamA lamOp hδk hδk1 hδn hδn1 l _ m
    H0 E γ p i G hHs _ _ hγ hHop hp hlogγ hi₀ hLow hHigh => ?_⟩
  set Cinit := 2 * cK + 4 + 2 * εi with hCinit
  set d := stateData' H0 E γ p with hd
  obtain ⟨-, hyK, -, hComp, -, -⟩ := hLow
  obtain ⟨-, hCW⟩ := hHigh
  /- the scales `μ = e^i`, `e^{ε_i i}`, `e^{c_K i}` -/
  have hi0 : 0 ≤ i := le_trans (Real.log_nonneg hM₀1) hi₀
  set μ := Real.exp i with hμdef
  have hμ : M₀ ≤ μ := by
    rw [← Real.exp_log (by linarith : 0 < M₀)]
    exact Real.exp_le_exp.2 hi₀
  have hμ1 : 1 ≤ μ := le_trans hM₀1 hμ
  have hXμ : X ^ 2 ≤ μ := by linarith
  have hμ0 : 0 < μ := Real.exp_pos _
  set ee := Real.exp (εi * i) with hee
  have hee1 : 1 ≤ ee := Real.one_le_exp (mul_nonneg hεi hi0)
  set κ' := Real.exp (cK * i) with hκ'
  have hκ'1 : 1 ≤ κ' := Real.one_le_exp (mul_nonneg hcK hi0)
  set Λ := Kf * ee with hΛ
  have hΛ0 : 0 < Λ := by positivity
  /- the field and the mass scales -/
  have hy : ∀ a, 0 < d.y a := fun a => (hyK a).1
  have hyinv : ∀ a, 1 / d.y a ≤ Λ := fun a => by linarith [(hyK a).2, norm_nonneg (d.ν a)]
  have hγi : 1 / γ ≤ μ := (Real.log_le_iff_le_exp (by positivity)).1 hlogγ
  have hβeq : d.β = γ / μ := by
    simp only [hd, stateData', remVar, hp, hμdef, Real.exp_neg, div_eq_mul_inv]
  have hmeq : d.m = 1 / γ := rfl
  have hβ : 0 < d.β := by rw [hβeq]; positivity
  have hm : 0 < d.m := by rw [hmeq]; positivity
  have hβm : d.β * d.m = 1 / μ := by
    rw [hβeq, hmeq]; field_simp
  have hγlow : 1 / μ ≤ γ := by
    rw [div_le_iff₀ hμ0]; rw [div_le_iff₀ hγ] at hγi; linarith
  have hβlow : 1 / μ ^ 2 ≤ d.β := by
    rw [hβeq, show 1 / μ ^ 2 = (1 / μ) / μ by ring]
    exact div_le_div_of_nonneg_right hγlow hμ0.le
  /- the absorption `α = e^{−(2+ε_i)i}/K_f` -/
  set α := 1 / (μ ^ 2 * Λ) with hαdef
  have hα0 : 0 < α := by positivity
  have hα : ∀ x, α ≤ remVar γ p.2 * (rootField' H0 E γ p x).im := by
    intro x
    have hyx : 1 / Λ ≤ d.y x := by
      have := hyinv x
      rw [div_le_iff₀ (hy x)] at this
      rw [div_le_iff₀ hΛ0]; linarith
    calc α = 1 / μ ^ 2 * (1 / Λ) := by rw [hαdef]; field_simp
      _ ≤ d.β * d.y x := mul_le_mul hβlow hyx (by positivity) hβ.le
  /- the hopping range `K ≤ e^{c_K i}` and the conjugation weight `ϑ` -/
  set Kh := (1 / γ) ^ cK with hKh
  have hK0 : 0 ≤ Kh := Real.rpow_nonneg (by positivity) _
  have hKle : Kh ≤ κ' := by
    calc Kh ≤ μ ^ cK := Real.rpow_le_rpow (by positivity) hγi hcK
      _ = κ' := by rw [hμdef, hκ', ← Real.exp_mul, mul_comm]
  set ϑ := 1 / (κ' ^ 2 * μ ^ 3 * ee) with hϑdef
  have hϑ : 0 < ϑ := by positivity
  have hϑK : ϑ * Kh ≤ 1 := by
    calc ϑ * Kh ≤ ϑ * κ' := mul_le_mul_of_nonneg_left hKle hϑ.le
      _ = 1 / (κ' * μ ^ 3 * ee) := by rw [hϑdef]; field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [one_le_pow₀ (n := 3) hμ1, mul_le_mul hκ'1 (one_le_pow₀ (n := 3) hμ1)
            zero_le_one (by positivity)]
  have hcost : 4 * (ϑ * Kh ^ 2) ≤ α := by
    have h1 : Kh ^ 2 ≤ κ' ^ 2 := pow_le_pow_left₀ hK0 hKle 2
    have h4 : 4 * Kf ≤ μ := by linarith
    calc 4 * (ϑ * Kh ^ 2) ≤ 4 * (ϑ * κ' ^ 2) := by gcongr
      _ = 4 / (μ ^ 3 * ee) := by rw [hϑdef]; field_simp
      _ ≤ α := by
          rw [hαdef, hΛ, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 < μ ^ 2 * ee := by positivity
          nlinarith
  /- the pencil, its inverse and the Combes–Thomas rows -/
  set F := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) (rootField' H0 E γ p) with hF
  have hunit : IsUnit F.det := warmEntry_isUnit hy
  have hGF : d.G * F = 1 := nonsing_inv_mul F hunit
  have hFs : ∀ x z, F x z = F z x := warmEntry_pencil_symm hHs p.1 E _ _
  have hGs : ∀ a b, d.G a b = d.G b a := by
    have hFT : Fᵀ = F := by ext x z; exact hFs z x
    intro a b
    have := congrArg (fun M => M a b) (transpose_nonsing_inv F)
    simp only [transpose_apply, hFT] at this
    exact this.symm
  set B₀ := 4 / α ^ 2 with hB₀
  have hrowCT : ∀ a, ∑ x, Real.exp (2 * ϑ * torusDist a x) * ‖d.G a x‖ ^ 2 ≤ B₀ := by
    intro a
    refine warmEntry_ct F (fun x => d.G a x) a hα0 hϑ.le hK0 hϑK hcost
      (warmEntry_absorb _ (warmEntry_herm hHs p.1) E _ α _ hα) (fun x z => by rw [hFs])
      (fun x z hxz hFxz => ?_) (fun x => ?_) (fun z => ?_)
    · by_contra hlt
      apply hFxz
      rw [hF, warmEntry_pencil_off H0 p.1 E _ _ hxz]
      exact hHop.1 x z (lt_of_not_ge hlt)
    · calc ∑ z ∈ Finset.univ.erase x, ‖F x z‖ = ∑ z ∈ Finset.univ.erase x, ‖H0 x z‖ :=
            Finset.sum_congr rfl fun z hz => by
              rw [hF, warmEntry_pencil_off H0 p.1 E _ _ (Finset.ne_of_mem_erase hz).symm]
        _ ≤ Kh := hHop.2 x
    · have := congrArg (fun M => M a z) hGF
      simp only [Matrix.mul_apply, Matrix.one_apply] at this
      rw [this]
      by_cases h : z = a
      · simp [h]
      · simp [h, Ne.symm h]
  /- the weight `d_{4k}(i) ≤ e^{−C_init i}` and `√h ≤ κ₊` -/
  set w := dWeight δn Cinit i i with hwdef
  have hw0 : 0 < w := lt_min hδn (Real.exp_pos _)
  have hwle : w ≤ 1 / (κ' ^ 2 * μ ^ 4 * ee ^ 2) := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [sub_self, zero_div, add_zero, Real.exp_neg, one_div]
    congr 1
    simp only [hCinit, hκ', hμdef, hee, pow_succ, pow_zero, one_mul, ← Real.exp_add]
    congr 1
    ring
  have hh : 0 < d.h := div_pos hβ hm
  have hsh : Real.sqrt d.h ≤ κ := by
    obtain ⟨a, len, hlen, -, -, -, hlenκ⟩ := hComp.1 (G.cx 0)
    have hsh0 : 0 < Real.sqrt d.h := Real.sqrt_pos.2 hh
    have h1 : (1 : ℝ) ≤ κp * (1 / Real.sqrt d.h) := by
      have : (1 : ℝ) ≤ len := by exact_mod_cast hlen
      exact this.trans hlenκ
    rw [mul_one_div, le_div_iff₀ hsh0, one_mul] at h1
    exact h1.trans (le_max_left _ _)
  have hΨ : w * Real.sqrt d.h / ϑ ≤ κ / (μ * ee) := by
    calc w * Real.sqrt d.h / ϑ ≤ 1 / (κ' ^ 2 * μ ^ 4 * ee ^ 2) * κ / ϑ := by
          gcongr
      _ = κ / (μ * ee) := by rw [hϑdef]; field_simp
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hB₀eq : B₀ = 4 * μ ^ 4 * Λ ^ 2 := by rw [hB₀, hαdef]; field_simp
  constructor
  /- (9.20) at order `4k` -/
  · have hdw : (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) i = w := by
      simp [legSched, h4k, hwdef]
    rw [hdw]
    unfold RespData.J
    rw [Real.mul_iSup_of_nonneg (pow_nonneg hw0.le _)]
    refine ciSup_le fun a => ?_
    have hterm : ∀ b, w ^ (4 * (4 * k)) * (d.mass b * d.rho a b ^ (2 * (2 * (4 * k))) *
        d.D a b ^ 2) = d.mass b * (w * d.rho a b) ^ (2 * (8 * k)) * d.D a b ^ 2 := by
      intro b
      rw [mul_pow, show 4 * (4 * k) = 2 * (8 * k) by ring,
        show 2 * (2 * (4 * k)) = 2 * (8 * k) by ring]
      ring
    rw [Finset.mul_sum]
    simp_rw [hterm]
    refine (warmEntry_Jrow d (8 * k) (by omega) hβ hm hy hw0.le hϑ hrowCT a).trans ?_
    have hY : ((2 * (8 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (4 * ϑ) ≤ X / (μ * ee) := by
      have : ((2 * (8 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (4 * ϑ) =
          (4 * k) * (w * Real.sqrt d.h / ϑ) := by
        push_cast; field_simp; ring
      rw [this, hX, mul_div_assoc (4 * (k : ℝ)) κ]
      exact mul_le_mul_of_nonneg_left hΨ (by positivity)
    have hY0 : 0 ≤ ((2 * (8 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (4 * ϑ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hw0.le (Real.sqrt_nonneg _)))
        (by positivity)
    have hyA : d.β * d.m / d.y a ^ 2 ≤ 1 / μ * Λ ^ 2 := by
      rw [hβm, div_eq_mul_one_div (1 / μ), ← _root_.one_div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := hy a; positivity) (hyinv a) 2) (by positivity)
    have hyA0 : 0 ≤ d.β * d.m / d.y a ^ 2 := by have := hy a; positivity
    calc d.β * d.m / d.y a ^ 2 * B₀ ^ 2 *
          (((2 * (8 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (4 * ϑ)) ^ (2 * (8 * k))
        ≤ 1 / μ * Λ ^ 2 * B₀ ^ 2 * (X / (μ * ee)) ^ (2 * (8 * k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hyA (sq_nonneg _))
            (pow_le_pow_left₀ hY0 hY _) (pow_nonneg hY0 _) (by positivity)
      _ = 16 * Kf ^ 6 * (μ ^ 7 * ee ^ 6 * (X / (μ * ee)) ^ (2 * (8 * k))) := by
          rw [hB₀eq, hΛ]; field_simp; ring
      _ ≤ 16 * Kf ^ 6 * (μ ^ 7 * ee ^ 7 * (X / (μ * ee)) ^ (2 * (8 * k))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hee1 (by norm_num)) (by positivity))
            (pow_nonneg (by positivity) _)) (by positivity)
      _ ≤ 16 * Kf ^ 6 * (1 / μ) :=
          mul_le_mul_of_nonneg_left (warmEntry_scalar 7 _ hμ1 hee1 hX0 hXμ (by omega))
            (by positivity)
      _ ≤ 1 / 10 ^ 12 := by
          rw [mul_one_div, div_le_div_iff₀ hμ0 (by norm_num)]
          linarith
  /- the incoming cell bounds -/
  · intro S hS I x
    have hCWx := hCW S hS I x
    have hW43 := warmEntry_wNorm_nonneg (4 / 3) d.mass hmass (restrictTo (cellSet G I) x)
    have hρ0 : ∀ y, 0 ≤ rhoSet d (cellSet G I) y := warmEntry_rhoSet_nonneg d _
    refine ⟨?_, fun mm hmm => ?_⟩
    · refine (warmEntry_wNorm_mono d.mass hmass _ _ fun y => ?_).trans (hCWx.trans ?_)
      · rw [warmEntry_norm_ofReal_mul, abs_of_nonneg (pow_nonneg (by linarith [hρ0 y]) _)]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [hρ0 y]))
      · exact mul_le_mul_of_nonneg_right (by linarith) hW43
    have hmm' : mm = k ∨ mm = 4 * k := by simpa [legSched] using hmm
    rcases hmm' with h | h
    · rw [h]
      have hdw : (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw k i = δk := by simp [legSched]
      rw [hdw]
      refine (warmEntry_wNorm_mono d.mass hmass _ _ fun y => ?_).trans (hCWx.trans ?_)
      · rw [warmEntry_norm_ofReal_mul, warmEntry_norm_ofReal_mul,
          abs_of_nonneg (pow_nonneg (mul_nonneg hδk.le (hρ0 y)) _),
          abs_of_nonneg (pow_nonneg (by linarith [hρ0 y]) _)]
        refine mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hδk.le (hρ0 y)) ?_ _) (norm_nonneg _)
        have := mul_le_mul_of_nonneg_right hδk1 (hρ0 y)
        linarith
      · exact mul_le_mul_of_nonneg_right (by linarith) hW43
    · rw [h]
      have hdw : (legSched k δk δn Cinit i A0 Ap lamA lamOp).dw (4 * k) i = w := by
        simp [legSched, h4k, hwdef]
      rw [hdw]
      refine (warmEntry_cells d (4 * k) (by omega) hβ hm hy hw0.le hϑ hrowCT hGs ?_ S hS _
        x).trans (le_mul_of_one_le_left hW43 (by linarith))
      have hY : ((2 * (4 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ) ≤ X / (μ * ee) := by
        have : ((2 * (4 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ) =
            (4 * k) * (w * Real.sqrt d.h / ϑ) := by
          push_cast; field_simp
        rw [this, hX, mul_div_assoc (4 * (k : ℝ)) κ]
        exact mul_le_mul_of_nonneg_left hΨ (by positivity)
      have hY0 : 0 ≤ ((2 * (4 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hw0.le (Real.sqrt_nonneg _)))
          (by positivity)
      calc d.β * d.m * B₀ *
            (((2 * (4 * k) : ℕ) : ℝ) * (w * Real.sqrt d.h) / (2 * ϑ)) ^ (2 * (4 * k))
          ≤ d.β * d.m * B₀ * (X / (μ * ee)) ^ (2 * (4 * k)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0 hY _)
              (by rw [hβm, hB₀eq]; positivity)
        _ = 4 * Kf ^ 2 * (μ ^ 3 * ee ^ 2 * (X / (μ * ee)) ^ (2 * (4 * k))) := by
            rw [hβm, hB₀eq, hΛ]; field_simp
        _ ≤ 4 * Kf ^ 2 * (μ ^ 3 * ee ^ 3 * (X / (μ * ee)) ^ (2 * (4 * k))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hee1 (by norm_num)) (by positivity))
              (pow_nonneg (by positivity) _)) (by positivity)
        _ ≤ 4 * Kf ^ 2 * (1 / μ) :=
            mul_le_mul_of_nonneg_left (warmEntry_scalar 3 _ hμ1 hee1 hX0 hXμ (by omega))
              (by positivity)
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one hμ0]
            linarith

end Anderson2D.Unif
