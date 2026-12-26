module

public import AndersonEdge.Chart.Form

/-!
# The extension operator of a chart

§41.2 [inw:35.2]: the real homogeneous extension `A⁻¹B_∂` of the native Dirichlet pencil of a
square with a point shift: the positivity of the inverse, the row sums of the extension, its norm
from `∞` to `∞` and the norm of its transpose from `1` to `1`, and the diagonal of the inverse.
-/

@[expose] public section

open Matrix
open AndersonEdge.Chart

noncomputable section

namespace AndersonEdge

/-- A positive definite real matrix with nonpositive entries off the diagonal has an entrywise
nonnegative inverse, §41.2 [inw:35.2]. -/
theorem ext_inv_nonneg {σ : Type*} [Fintype σ] [DecidableEq σ] {A : Matrix σ σ ℝ}
    (hA : A.PosDef) (hoff : ∀ x z, x ≠ z → A x z ≤ 0) : IsUnit A.det ∧ ∀ x z, 0 ≤ A⁻¹ x z := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  refine ⟨hdet, fun x z => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : σ → ℝ, w = A⁻¹ *ᵥ Pi.single z 1 := ⟨_, rfl⟩
  have hwz : w x = A⁻¹ x z := by simp [hw]
  have hAw : A *ᵥ w = Pi.single z 1 := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  obtain ⟨m, hm⟩ : ∃ m : σ → ℝ, m = fun i => max (-w i) 0 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : σ → ℝ, p = fun i => max (w i) 0 := ⟨_, rfl⟩
  have hm0 : ∀ i, 0 ≤ m i := fun i => by rw [hm]; exact le_max_right _ _
  have hp0 : ∀ i, 0 ≤ p i := fun i => by rw [hp]; exact le_max_right _ _
  have hwpm : w = p - m := by
    funext i
    simp only [Pi.sub_apply, hm, hp]
    rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  have hmp : ∀ i, m i * p i = 0 := by
    intro i
    simp only [hm, hp]
    rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, mul_zero]
    · rw [max_eq_right (neg_nonpos.2 h), zero_mul]
  have h1 : 0 ≤ m ⬝ᵥ (A *ᵥ w) := by
    rw [hAw, dotProduct_single, mul_one]
    exact hm0 z
  have h2 : m ⬝ᵥ (A *ᵥ p) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [mul_left_comm, hmp i, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hm0 i)
        (mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (hp0 j))
  have h3 : m ⬝ᵥ (A *ᵥ m) ≤ 0 := by
    have e : A *ᵥ m = A *ᵥ p - A *ᵥ w := by
      rw [← mulVec_sub, hwpm, sub_sub_cancel]
    rw [e, dotProduct_sub]
    linarith
  have hzero : m = 0 := by
    by_contra h
    have := hA.dotProduct_mulVec_pos h
    rw [star_trivial] at this
    linarith
  have h4 : m x = 0 := by rw [hzero, Pi.zero_apply]
  have h5 : -w x ≤ m x := by rw [hm]; exact le_max_left _ _
  rw [← hwz]
  linarith

/-- The row sums of the extension, §41.2 [inw:35.2]: if `A1 + b = B1`, `A⁻¹ ≥ 0` and `B ≥ 0`
entrywise, the row of `|A⁻¹B|` at `x` sums to `1 + (A⁻¹b)(x)`. -/
theorem ext_rowSum {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] {A : Matrix σ σ ℝ}
    {B : Matrix σ β ℝ} {b : σ → ℝ} (hA : IsUnit A.det) (hpos : ∀ x z, 0 ≤ A⁻¹ x z)
    (hB : ∀ x e, 0 ≤ B x e) (h1 : A *ᵥ 1 + b = B *ᵥ 1) (x : σ) :
    ∑ e, |(A⁻¹ * B) x e| = 1 + (A⁻¹ *ᵥ b) x := by
  have hnn : ∀ e, 0 ≤ (A⁻¹ * B) x e := fun e => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hpos x z) (hB z e)
  have h2 : (A⁻¹ * B) *ᵥ 1 = 1 + A⁻¹ *ᵥ b := by
    rw [← mulVec_mulVec, ← h1, mulVec_add, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  have h3 : ((A⁻¹ * B) *ᵥ 1) x = ∑ e, (A⁻¹ * B) x e := by
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [Finset.sum_congr rfl fun e _ => abs_of_nonneg (hnn e), ← h3, h2, Pi.add_apply, Pi.one_apply]

/-- The number of `z` in `Fin n` just below `a`, §41.2 [inw:35.2]. -/
private lemma ext_pred_sum {n : ℕ} (a : Fin n) :
    ∑ z : Fin n, (if a.val = z.val + 1 then (1 : ℝ) else 0) = 1 - if a.val = 0 then 1 else 0 := by
  by_cases ha : a.val = 0
  · rw [ite_eq_left ha, sub_self]
    exact Finset.sum_eq_zero fun z _ => ite_eq_right (by omega)
  · rw [ite_eq_right ha, sub_zero, Finset.sum_eq_single (⟨a.val - 1, by omega⟩ : Fin n)]
    · exact ite_eq_left (show a.val = a.val - 1 + 1 by omega)
    · intro b _ hb
      exact ite_eq_right fun h => hb (Fin.ext (show b.val = a.val - 1 by omega))
    · simp

/-- The number of `z` in `Fin n` just above `a`, §41.2 [inw:35.2]. -/
private lemma ext_succ_sum {n : ℕ} (a : Fin n) :
    ∑ z : Fin n, (if z.val = a.val + 1 then (1 : ℝ) else 0) =
      1 - if a.val + 1 = n then 1 else 0 := by
  by_cases ha : a.val + 1 = n
  · rw [ite_eq_left ha, sub_self]
    exact Finset.sum_eq_zero fun z _ => ite_eq_right (by omega)
  · rw [ite_eq_right ha, sub_zero, Finset.sum_eq_single (⟨a.val + 1, by omega⟩ : Fin n)]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right fun h => hb (Fin.ext h)
    · simp

/-- The entries of `L₀` as the diagonal `4` minus the four neighbour indicators,
§41.2 [inw:35.2]. -/
private lemma ext_dirKin_apply (n : ℕ) (x z : Sq n) :
    dirKin ℝ n x z = (if x = z then 4 else 0) -
      ((if x.1.val = z.1.val + 1 then (if x.2 = z.2 then 1 else 0) else 0) +
        (if z.1.val = x.1.val + 1 then (if x.2 = z.2 then 1 else 0) else 0) +
        (if x.1 = z.1 then (if x.2.val = z.2.val + 1 then 1 else 0) else 0) +
        (if x.1 = z.1 then (if z.2.val = x.2.val + 1 then 1 else 0) else 0)) := by
  simp only [dirKin, of_apply]
  by_cases h : x = z
  · subst h
    simp
  · have h' : ¬ (x.1.val = z.1.val ∧ x.2.val = z.2.val) := fun h' =>
      h (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))
    rw [ite_eq_right h, ite_eq_right h, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- The row sum of `L₀` counts the sides of the square at the site, §41.2 [inw:35.2]. -/
private lemma ext_dirKin_row (n : ℕ) (x : Sq n) :
    ∑ z, dirKin ℝ n x z = (if x.1.val = 0 then 1 else 0) + (if x.1.val + 1 = n then 1 else 0) +
      (if x.2.val = 0 then 1 else 0) + (if x.2.val + 1 = n then 1 else 0) := by
  simp only [ext_dirKin_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [ext_pred_sum, ext_succ_sum, ext_pred_sum, ext_succ_sum]
  ring

/-- The row sum of `B_∂` counts the sides of the square at the site, §41.2 [inw:35.2]. -/
private lemma ext_bdry_row (n : ℕ) (x : Sq n) :
    ∑ e, bdry ℝ n x e = (if x.1.val = 0 then 1 else 0) + (if x.1.val + 1 = n then 1 else 0) +
      (if x.2.val = 0 then 1 else 0) + (if x.2.val + 1 = n then 1 else 0) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [bdry, ite_and]

/-- The boundary columns of a square count the missing neighbours of a site, `L₀1 = B_∂1`,
§41.2 [inw:35.2]. -/
theorem dirKin_one (n : ℕ) : dirKin ℝ n *ᵥ 1 = bdry ℝ n *ᵥ 1 := by
  funext x
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [ext_dirKin_row, ext_bdry_row]

/-- `L₀` is symmetric, §41.2 [inw:35.2]. -/
private lemma ext_dirKin_transpose (n : ℕ) : (dirKin ℝ n)ᵀ = dirKin ℝ n := by
  ext x z
  simp only [transpose_apply, dirKin, of_apply, eq_comm (a := z), abs_sub_comm (z.1.val : ℤ),
    abs_sub_comm (z.2.val : ℤ)]

/-- The kinetic form at a real vector is the real quadratic form of `L₀`, §41.2 [inw:35.2]. -/
private lemma ext_kinForm (n : ℕ) (g : Sq n → ℝ) :
    kinForm (cvec g) = g ⬝ᵥ (dirKin ℝ n *ᵥ g) := by
  have e : ∀ x z : Sq n, dirKin ℂ n x z = (dirKin ℝ n x z : ℂ) := by
    intro x z
    simp only [dirKin, of_apply]
    split_ifs <;> norm_num
  have h : star (cvec g) ⬝ᵥ (dirKin ℂ n *ᵥ cvec g) =
      ((g ⬝ᵥ (dirKin ℝ n *ᵥ g) : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, cvec, e, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [kinForm, h, Complex.ofReal_re]

/-- Cauchy–Schwarz for a symmetric real matrix with a nonnegative quadratic form,
§41.2 [inw:35.2]. -/
private lemma ext_form_cs {σ : Type*} [Fintype σ] {L : Matrix σ σ ℝ} (hL : Lᵀ = L)
    (h0 : ∀ g : σ → ℝ, 0 ≤ g ⬝ᵥ (L *ᵥ g)) (g h : σ → ℝ) :
    (g ⬝ᵥ (L *ᵥ h)) ^ 2 ≤ (g ⬝ᵥ (L *ᵥ g)) * (h ⬝ᵥ (L *ᵥ h)) := by
  have e : h ⬝ᵥ (L *ᵥ g) = g ⬝ᵥ (L *ᵥ h) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hL, dotProduct_comm]
  have hq : ∀ t : ℝ, 0 ≤ (h ⬝ᵥ (L *ᵥ h)) * (t * t) + 2 * (g ⬝ᵥ (L *ᵥ h)) * t +
      g ⬝ᵥ (L *ᵥ g) := by
    intro t
    have := h0 (g + t • h)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, e] at this
    linarith
  have := discrim_le_zero hq
  unfold discrim at this
  nlinarith

/-- **The extension in a chart**, §41.2 [inw:35.2]: at a real field with the form bound `1/4` and
a point shift `y` at the site `o` with `C|y|(1 + log n) ≤ 1/4`, the pencil `A = L₀ − diag(b)`,
`b = d + X/√M − y1_o`, is invertible with an entrywise nonnegative inverse,
`A⁻¹(x, x) ≤ C(1 + log n)`, the row of `|A⁻¹B_∂|` at `x` sums to `1 + (A⁻¹b)(x)`, and
`(A⁻¹b)(x)² ≤ 2A⁻¹(x, x)·bᵀL₀⁻¹b`. -/
theorem chart_ext : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (M d y : ℝ) (X : Sq n → ℝ) (o : Sq n), 0 < n →
    0 < M → FormLe M d n (cvec X) (1 / 4) → C * |y| * (1 + Real.log n) ≤ 1 / 4 →
    let A := chartPencil M d n X + y • pointProj ℝ o
    let b : Sq n → ℝ := fun x => d + X x / √M - if x = o then y else 0
    IsUnit A.det ∧ (∀ x z, 0 ≤ A⁻¹ x z) ∧ ∀ x, A⁻¹ x x ≤ C * (1 + Real.log n) ∧
      ∑ e, |(A⁻¹ * bdry ℝ n) x e| = 1 + (A⁻¹ *ᵥ b) x ∧
      (A⁻¹ *ᵥ b) x ^ 2 ≤ 2 * A⁻¹ x x * (b ⬝ᵥ ((dirKin ℝ n)⁻¹ *ᵥ b)) := by
  obtain ⟨C₁, hC₁, H⟩ := dirKin_inverse
  refine ⟨4 * C₁, by positivity, fun n M d y X o hn _ hf hy => ?_⟩
  intro A b
  obtain ⟨hLu, hcoer, hdiag⟩ := H n hn
  have hlog : 0 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  have hLsym := ext_dirKin_transpose n
  have hA : A = dirKin ℝ n - diagonal b := by
    ext x z
    simp only [A, b, chartPencil, pointProj, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, diagonal_apply, single_apply, RCLike.ofReal_real_eq_id, id_eq,
      smul_eq_mul]
    by_cases h : x = z
    · subst h
      by_cases ho : x = o
      · subst ho
        simp only [and_self, ite_true]
        ring
      · have ho' : ¬ (o = x ∧ o = x) := fun h => ho h.1.symm
        simp only [ite_eq_right ho, ite_eq_right ho', ite_true]
        ring
    · have ho' : ¬ (o = x ∧ o = z) := fun h' => h (h'.1.symm.trans h'.2)
      simp only [ite_eq_right h, ite_eq_right ho', mul_zero, add_zero]
  have hK : ∀ g : Sq n → ℝ, ∑ i, g i ^ 2 ≤ C₁ * n ^ 2 * (g ⬝ᵥ (dirKin ℝ n *ᵥ g)) := by
    intro g
    have h := hcoer (cvec g)
    rw [ext_kinForm, vlen, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    simpa only [cvec, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have hc : 0 < C₁ * (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h0 : ∀ g : Sq n → ℝ, 0 ≤ g ⬝ᵥ (dirKin ℝ n *ᵥ g) := fun g =>
    nonneg_of_mul_nonneg_right
      ((Finset.sum_nonneg fun i _ => sq_nonneg (g i)).trans (hK g)) hc
  have hpt : ∀ (g : Sq n → ℝ) (s : Sq n),
      g s ^ 2 ≤ C₁ * (1 + Real.log n) * (g ⬝ᵥ (dirKin ℝ n *ᵥ g)) := by
    intro g s
    obtain ⟨h, hh⟩ : ∃ h : Sq n → ℝ, h = (dirKin ℝ n)⁻¹ *ᵥ Pi.single s 1 := ⟨_, rfl⟩
    have hLh : dirKin ℝ n *ᵥ h = Pi.single s 1 := by
      rw [hh, mulVec_mulVec, mul_nonsing_inv _ hLu, one_mulVec]
    have hhs : h s = (dirKin ℝ n)⁻¹ s s := by simp [hh]
    have hcs := ext_form_cs hLsym h0 g h
    rw [hLh, dotProduct_single, mul_one, dotProduct_single, mul_one, hhs] at hcs
    refine hcs.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hdiag s).1 (h0 g)
  have hform : ∀ g : Sq n → ℝ,
      |∑ x, (d + X x / √M) * g x ^ 2| ≤ 1 / 4 * (g ⬝ᵥ (dirKin ℝ n *ᵥ g)) := by
    intro g
    have h := hf (cvec g) (cvec g)
    have e : ∑ x, star (cvec g x) * ((d : ℂ) + cvec X x / (√M : ℂ)) * cvec g x =
        ((∑ x, (d + X x / √M) * g x ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [cvec, Complex.star_def, Complex.conj_ofReal]
      ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs, ext_kinForm, Real.mul_self_sqrt (h0 g)] at h
  have hlow : ∀ g : Sq n → ℝ, 1 / 2 * (g ⬝ᵥ (dirKin ℝ n *ᵥ g)) ≤ g ⬝ᵥ (A *ᵥ g) := by
    intro g
    have hb : g ⬝ᵥ (diagonal b *ᵥ g) = (∑ x, (d + X x / √M) * g x ^ 2) - y * g o ^ 2 := by
      have hy' : ∑ x, (if x = o then y else 0) * g x ^ 2 = y * g o ^ 2 := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← hy', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mulVec_diagonal]
      simp only [b]
      ring
    have h1 : |y * g o ^ 2| ≤ 1 / 16 * (g ⬝ᵥ (dirKin ℝ n *ᵥ g)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (g o))]
      refine (mul_le_mul_of_nonneg_left (hpt g o) (abs_nonneg y)).trans ?_
      have h2 := mul_le_mul_of_nonneg_right hy (h0 g)
      linarith
    have h3 := le_abs_self (∑ x, (d + X x / √M) * g x ^ 2)
    have h4 := neg_le_abs (y * g o ^ 2)
    have h5 := hform g
    have h6 := h0 g
    rw [hA, sub_mulVec, dotProduct_sub, hb]
    linarith
  have hAsym : Aᵀ = A := by rw [hA, transpose_sub, hLsym, diagonal_transpose]
  have hpd : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hAsym]) fun g hg => ?_
    rw [star_trivial]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    have h1 : 0 < ∑ x, g x ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have h2 : 0 < g ⬝ᵥ (dirKin ℝ n *ᵥ g) := pos_of_mul_pos_right (h1.trans_le (hK g)) hc.le
    have h3 := hlow g
    linarith
  have hoff : ∀ x z, x ≠ z → A x z ≤ 0 := fun x z h => by
    rw [hA, Matrix.sub_apply, diagonal_apply_ne _ h, sub_zero]
    simp only [dirKin, of_apply, ite_eq_right h]
    split_ifs <;> norm_num
  obtain ⟨hu, hpos⟩ := ext_inv_nonneg hpd hoff
  refine ⟨hu, hpos, fun x => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : Sq n → ℝ, g = A⁻¹ *ᵥ Pi.single x 1 := ⟨_, rfl⟩
  have hAg : A *ᵥ g = Pi.single x 1 := by
    rw [hg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hgx : g x = A⁻¹ x x := by simp [hg]
  have hgAg : g ⬝ᵥ (A *ᵥ g) = g x := by rw [hAg, dotProduct_single, mul_one]
  have hlowg := hlow g
  rw [hgAg] at hlowg
  refine ⟨?_, ?_, ?_⟩
  · rw [← hgx]
    have h1 := hpt g x
    have h2 : 0 ≤ g x := hgx ▸ hpos x x
    have h3 : g x ^ 2 ≤ 2 * C₁ * (1 + Real.log n) * g x := by
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left hlowg (mul_nonneg hC₁.le hlog)
      linarith
    have h4 : 0 ≤ C₁ * (1 + Real.log n) := mul_nonneg hC₁.le hlog
    rcases h2.eq_or_lt with h5 | h5
    · rw [← h5]
      linarith
    · have h6 : g x ≤ 2 * C₁ * (1 + Real.log n) :=
        le_of_mul_le_mul_right ((sq (g x)).symm.le.trans h3) h5
      linarith
  · have h1 : A *ᵥ 1 + b = bdry ℝ n *ᵥ 1 := by
      rw [hA, sub_mulVec, dirKin_one]
      funext z
      simp only [Pi.add_apply, Pi.sub_apply, mulVec_diagonal, Pi.one_apply, mul_one, sub_add_cancel]
    have hB : ∀ (z : Sq n) (e : Bd n), 0 ≤ bdry ℝ n z e := fun z e => by
      simp only [bdry, of_apply]
      split_ifs <;> norm_num
    exact ext_rowSum hu hpos hB h1 x
  · have hinv : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAsym]
    have e1 : (A⁻¹ *ᵥ b) x = g ⬝ᵥ b := by
      have h1 : (fun z => A⁻¹ x z) = g := by
        funext z
        have h2 : g z = A⁻¹ z x := by simp [hg]
        rw [h2, ← Matrix.transpose_apply A⁻¹ x z, hinv]
      exact congrArg (fun v => v ⬝ᵥ b) h1
    obtain ⟨h, hh⟩ : ∃ h : Sq n → ℝ, h = (dirKin ℝ n)⁻¹ *ᵥ b := ⟨_, rfl⟩
    have hLh : dirKin ℝ n *ᵥ h = b := by
      rw [hh, mulVec_mulVec, mul_nonsing_inv _ hLu, one_mulVec]
    have hcs := ext_form_cs hLsym h0 g h
    have hhh := h0 h
    rw [hLh, dotProduct_comm h b] at hcs hhh
    rw [e1, ← hh, ← hgx]
    refine hcs.trans (mul_le_mul_of_nonneg_right ?_ hhh)
    linarith

end AndersonEdge
