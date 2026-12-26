module

public import AndersonEdge.Removal.Caps
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Transmission across a retained annulus

Lemma 30 [lem:strip] for two systems on the torus of side `N` units with `q` sites per unit, and
(57.2) [eq:C30], (57.3) [eq:C31] for a tile law. The screen of the time-zero law is a premise; it
is taken in units of `q` sites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace AndersonEdge

open Anderson2D.Transmission Anderson2D.Variation Anderson2D.Sampling

section Algebra

variable {A : Type*} [CStarAlgebra A]

/-- `1 - α⁻² Q* Q` is a contraction with a gap when `‖Q‖, ‖Q⁻¹‖ ≤ α`. -/
private theorem strip_gap [Nontrivial A] {Q Qi : A} (h : Qi * Q = 1) {α : ℝ} (hα : 1 ≤ α)
    (h1 : ‖Q‖ ≤ α) (h2 : ‖Qi‖ ≤ α) :
    ‖1 - ((α ^ 2)⁻¹ : ℝ) • (star Q * Q)‖ ≤ 1 - (α ^ 4)⁻¹ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hα0 : 0 < α := by linarith
  have e1 : star Q * Q ≤ algebraMap ℝ A (α ^ 2) :=
    (CStarAlgebra.star_mul_le_algebraMap_norm_sq Q).trans
      (algebraMap_mono A (pow_le_pow_left₀ (norm_nonneg _) h1 2))
  have e2 : star Qi * Qi ≤ algebraMap ℝ A (α ^ 2) :=
    (CStarAlgebra.star_mul_le_algebraMap_norm_sq Qi).trans
      (algebraMap_mono A (pow_le_pow_left₀ (norm_nonneg _) h2 2))
  have e3 : (1 : A) ≤ (α ^ 2) • (star Q * Q) := by
    have h3 := star_left_conjugate_le_conjugate e2 Q
    have h4 : star Q * (star Qi * Qi) * Q = 1 := by
      have : star Q * (star Qi * Qi) * Q = star (Qi * Q) * (Qi * Q) := by
        rw [star_mul]; noncomm_ring
      rw [this, h, star_one, one_mul]
    rw [h4, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one] at h3
    exact h3
  have hle1 : (α ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hα)
  have hnn : (0 : A) ≤ 1 - ((α ^ 2)⁻¹ : ℝ) • (star Q * Q) := by
    rw [sub_nonneg]
    have := smul_le_smul_of_nonneg_left e1 (inv_nonneg.2 (sq_nonneg α))
    rwa [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      at this
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by linarith) hnn, Algebra.algebraMap_eq_smul_one,
    sub_smul, one_smul]
  refine sub_le_sub_left ?_ _
  have := smul_le_smul_of_nonneg_left e3 (inv_nonneg.2 (pow_nonneg hα0.le 4))
  rw [smul_smul] at this
  convert this using 2
  field_simp

/-- `α ‖M‖ ≤ 1` when `α M* M + N* N` has norm at most `‖M‖`. -/
private theorem strip_passive_alg {M N Y : A} {α : ℝ} (hα : 0 < α)
    (h : α • (star M * M) + star N * N = Y) (hY : ‖Y‖ ≤ ‖M‖) : ‖M‖ ≤ 1 / α := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 : (0 : A) ≤ α • (star M * M) := smul_nonneg hα.le (star_mul_self_nonneg M)
  have h2 : α • (star M * M) ≤ Y := by
    rw [← h]
    exact le_add_of_nonneg_right (star_mul_self_nonneg N)
  have h3 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg h2 h1).trans hY
  rw [norm_smul, Real.norm_of_nonneg hα.le, CStarRing.norm_star_mul_self] at h3
  rw [le_div_iff₀ hα]
  rcases (norm_nonneg M).eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- A polynomial in `Qb`, `Qb*` close to the inverse of `Q`. -/
private theorem strip_poly {Q Qi Qb : A} (h : Qi * Q = 1) (h' : Q * Qi = 1) {α ε : ℝ}
    (hα : 1 ≤ α) (h1 : ‖Q‖ ≤ α) (h2 : ‖Qi‖ ≤ α) (h3 : ‖Qb - Q‖ ≤ α * ε) (hε : 0 ≤ ε)
    (hε1 : 6 * ε ≤ (α ^ 4)⁻¹) (n : ℕ) :
    let S := 1 - ((α ^ 2)⁻¹ : ℝ) • (star Qb * Qb)
    let P := ((α ^ 2)⁻¹ : ℝ) • ((∑ k ∈ Finset.range n, S ^ k) * star Qb)
    ‖P‖ ≤ 2 * n ∧
      ‖Qi - P‖ ≤ (1 - (α ^ 4)⁻¹ / 2) ^ n * α + 2 * n * α ^ 2 * ε := by
  intro S P
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : ∀ x : A, ‖x‖ = 0 := fun x => by rw [Subsingleton.elim x 0, norm_zero]
    have hle1 : (α ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hα)
    rw [h0, h0]
    have : 0 ≤ 1 - (α ^ 4)⁻¹ / 2 := by linarith
    constructor <;> positivity
  have hα0 : 0 < α := by linarith
  have hle1 : (α ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hα)
  have hp : 0 < (α ^ 4)⁻¹ := by positivity
  have hQb : ‖Qb‖ ≤ 2 * α := by
    have := norm_add_le (Qb - Q) Q
    rw [sub_add_cancel] at this
    nlinarith
  have hS : ‖S‖ ≤ 1 - (α ^ 4)⁻¹ / 2 := by
    have e : S = (1 - ((α ^ 2)⁻¹ : ℝ) • (star Q * Q)) -
        ((α ^ 2)⁻¹ : ℝ) • (star (Qb - Q) * Qb + star Q * (Qb - Q)) := by
      have : star Qb * Qb = star Q * Q + (star (Qb - Q) * Qb + star Q * (Qb - Q)) := by
        rw [star_sub]; noncomm_ring
      simp only [S]
      rw [this, smul_add, sub_add_eq_sub_sub]
    have e2 : ‖star (Qb - Q) * Qb + star Q * (Qb - Q)‖ ≤ α ^ 2 * (3 * ε) := by
      refine (norm_add_le _ _).trans ?_
      have a1 := norm_mul_le (star (Qb - Q)) Qb
      have a2 := norm_mul_le (star Q) (Qb - Q)
      rw [norm_star] at a1 a2
      have a3 : ‖Qb - Q‖ * ‖Qb‖ ≤ (α * ε) * (2 * α) :=
        mul_le_mul h3 hQb (norm_nonneg _) (by positivity)
      have a4 : ‖Q‖ * ‖Qb - Q‖ ≤ α * (α * ε) := mul_le_mul h1 h3 (norm_nonneg _) hα0.le
      nlinarith
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have e3 := strip_gap h hα h1 h2
    have e4 : ‖((α ^ 2)⁻¹ : ℝ) • (star (Qb - Q) * Qb + star Q * (Qb - Q))‖ ≤ 3 * ε := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact e2
    linarith
  have hS1 : ‖S‖ ≤ 1 := by linarith
  have hP : ‖P‖ ≤ 2 * n := by
    have e1 : ‖∑ k ∈ Finset.range n, S ^ k‖ ≤ n := by
      refine (norm_sum_le_of_le (Finset.range n) (f := fun k => S ^ k) (n := fun _ => (1 : ℝ))
        fun k _ => ?_).trans (by simp)
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · exact (norm_pow_le' S hk).trans (pow_le_one₀ (norm_nonneg _) hS1)
    simp only [P]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    have : ‖∑ k ∈ Finset.range n, S ^ k‖ * ‖Qb‖ ≤ n * (2 * α) :=
      mul_le_mul e1 hQb (norm_nonneg _) (Nat.cast_nonneg _)
    refine this.trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn hα0.le, mul_nonneg (mul_nonneg hn hα0.le) (sub_nonneg.2 hα)]
  refine ⟨hP, ?_⟩
  have e1 : P * Qb = 1 - S ^ n := by
    have : ((α ^ 2)⁻¹ : ℝ) • (star Qb * Qb) = 1 - S := by simp only [S]; abel
    simp only [P]
    rw [smul_mul_assoc, mul_assoc, ← mul_smul_comm, this, geom_sum_mul_neg]
  have e2 : Qi - P = S ^ n * Qi + P * (Qb - Q) * Qi := by
    have : P * Qb * Qi = (1 - S ^ n) * Qi := by rw [e1]
    calc Qi - P = Qi - P * (Q * Qi) := by rw [h', mul_one]
      _ = S ^ n * Qi + (1 - S ^ n) * Qi - P * (Q * Qi) := by noncomm_ring
      _ = _ := by rw [← this]; noncomm_ring
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_mul_le _ _).trans (mul_le_mul ?_ h2 (norm_nonneg _) (by
      apply pow_nonneg; linarith))
    rcases Nat.eq_zero_or_pos n with hk | hk
    · subst hk; simp
    · exact (norm_pow_le' S hk).trans (pow_le_pow_left₀ (norm_nonneg _) hS n)
  · refine (norm_mul_le _ _).trans ?_
    calc ‖P * (Qb - Q)‖ * ‖Qi‖ ≤ (2 * n * (α * ε)) * α :=
          mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hP h3 (norm_nonneg _) (by positivity)))
            h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

end Algebra

open Classical in
/-- The block of a matrix with rows in `X` and columns in `Y`, zero elsewhere. -/
def cutBlock {ι : Type*} (X Y : Set ι) (G : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y => if x ∈ X ∧ y ∈ Y then G x y else 0

/-- The annulus `r₁ ≤ dist ≤ r₂` about `x₀` is retained: off the contacts of the first system the
two systems agree there, and at a contact the second has an added real term at most `Y` and a
strength in `[σ e^{-T}/2, σ]`. -/
def Retained {l : ℕ} (q : ℕ) (x₀ : Site l) (r₁ r₂ σ T Y : ℝ) (v₀ a₀ v a : Site l → ℝ) : Prop :=
  ∀ x, r₁ ≤ (Anderson2D.torusDist x₀ x : ℝ) / q → (Anderson2D.torusDist x₀ x : ℝ) / q ≤ r₂ →
    (a₀ x = 0 ∧ v x = v₀ x ∧ a x = 0) ∨
      (a₀ x = σ ∧ |v x - v₀ x| ≤ Y ∧ σ * Real.exp (-T) / 2 ≤ a x ∧ a x ≤ σ)

/-! ### Matrices of finite range -/

section Range

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}

omit [Fintype ι] in
private theorem strip_band_diag [DecidableEq ι] {r : ℝ} (hr : 0 ≤ r) (w : ι → ℂ) (x y : ι)
    (h : r < |d x - d y|) : diagonal w x y = 0 := by
  refine diagonal_apply_ne _ fun e => ?_
  subst e
  rw [sub_self, abs_zero] at h
  exact absurd h (not_lt.2 hr)

private theorem strip_band_mul {r r' : ℝ} {M M' : Matrix ι ι ℂ}
    (h : ∀ x y, r < |d x - d y| → M x y = 0) (h' : ∀ x y, r' < |d x - d y| → M' x y = 0) (x y : ι)
    (hxy : r + r' < |d x - d y|) : (M * M') x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h1 : r < |d x - d z|
  · rw [h x z h1, zero_mul]
  · rw [h' z y ?_, mul_zero]
    have := abs_sub_le (d x) (d z) (d y)
    linarith

private theorem strip_band_pow [DecidableEq ι] {r : ℝ} {M : Matrix ι ι ℂ}
    (h : ∀ x y, r < |d x - d y| → M x y = 0) (k : ℕ) (x y : ι) (hxy : k * r < |d x - d y|) :
    (M ^ k) x y = 0 := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, ← diagonal_one]
    exact strip_band_diag (r := 0) le_rfl _ x y (by simpa only [Nat.cast_zero, zero_mul] using hxy)
  | succ k ih =>
    rw [pow_succ]
    refine strip_band_mul (r := k * r) (r' := r) ih h x y ?_
    push_cast at hxy
    linarith

/-- The polynomial of `strip_poly` has finite range. -/
private theorem strip_band_poly [DecidableEq ι] {r : ℝ} (hr : 0 ≤ r) {Q : Matrix ι ι ℂ}
    (h : ∀ x y, r < |d x - d y| → Q x y = 0) (c : ℝ) (n : ℕ) (x y : ι)
    (hxy : 2 * n * r < |d x - d y|) :
    (c • ((∑ k ∈ Finset.range n, (1 - c • (star Q * Q)) ^ k) * star Q)) x y = 0 := by
  have hs : ∀ x y, r < |d x - d y| → star Q x y = 0 := fun x y hxy => by
    rw [Matrix.star_apply, h y x (by rwa [abs_sub_comm]), star_zero]
  have hS : ∀ x y, 2 * r < |d x - d y| → (1 - c • (star Q * Q)) x y = 0 := fun x y hxy => by
    rw [Matrix.sub_apply, Matrix.smul_apply, strip_band_mul hs h x y (by linarith), smul_zero,
      sub_zero, ← diagonal_one]
    exact strip_band_diag (by linarith) _ x y hxy
  rw [Matrix.smul_apply, Finset.sum_mul, Matrix.sum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk => ?_)
  refine strip_band_mul (r := k * (2 * r)) (r' := r) (strip_band_pow hS k) hs x y ?_
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
  nlinarith

end Range

/-! ### Site projections -/

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem strip_norm_diag_le (w : ι → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖w x‖ ≤ c) :
    ‖(diagonal w : Matrix ι ι ℂ)‖ ≤ c := by
  rw [l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hc).2 h

open Classical in
private theorem strip_proj_norm (S : Set ι) :
    ‖(diagonal fun x => if x ∈ S then (1 : ℂ) else 0)‖ ≤ 1 :=
  strip_norm_diag_le _ zero_le_one fun x => by split_ifs <;> simp

open Classical in
private theorem strip_cutBlock_eq (X Y : Set ι) (G : Matrix ι ι ℂ) :
    cutBlock X Y G = (diagonal fun x => if x ∈ X then (1 : ℂ) else 0) * G *
      diagonal fun x => if x ∈ Y then (1 : ℂ) else 0 := by
  ext x y
  rw [mul_diagonal, diagonal_mul]
  unfold cutBlock
  rw [Matrix.of_apply]
  by_cases h1 : x ∈ X <;> by_cases h2 : y ∈ Y <;> simp [h1, h2]

private theorem strip_cutBlock_le (X Y : Set ι) (G : Matrix ι ι ℂ) : ‖cutBlock X Y G‖ ≤ ‖G‖ := by
  classical
  rw [strip_cutBlock_eq]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (strip_proj_norm Y)).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (strip_proj_norm X))))

omit [Fintype ι] [DecidableEq ι] in
private theorem strip_cutBlock_sub (X Y : Set ι) (G G' : Matrix ι ι ℂ) :
    cutBlock X Y (G - G') = cutBlock X Y G - cutBlock X Y G' := by
  ext x y
  simp only [cutBlock, Matrix.of_apply, Matrix.sub_apply]
  split_ifs
  exacts [rfl, (sub_zero 0).symm]

omit [Fintype ι] [DecidableEq ι] in
private theorem strip_cutBlock_zero {X Y : Set ι} {G : Matrix ι ι ℂ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, G x y = 0) : cutBlock X Y G = 0 := by
  ext x y
  unfold cutBlock
  rw [Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h1
  exacts [h x h1.1 y h1.2, rfl]

/-- An entry is bounded by the norm. -/
private theorem strip_entry_le (M : Matrix ι ι ℂ) (x y : ι) : ‖M x y‖ ≤ ‖M‖ := by
  have h := l2_opNorm_mulVec M (WithLp.toLp 2 (Pi.single y (1 : ℂ)))
  have h1 : ‖(WithLp.toLp 2 (Pi.single y (1 : ℂ)) : EuclideanSpace ℂ ι)‖ = 1 := by
    simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 := EuclideanSpace.norm_eq (WithLp.toLp 2 (M *ᵥ (Pi.single y (1 : ℂ))))
  have h3 := PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ (Pi.single y (1 : ℂ)))) x
  simpa using h3

private theorem strip_entry_cut {X Y : Set ι} {G : Matrix ι ι ℂ} {x y : ι} (hx : x ∈ X)
    (hy : y ∈ Y) : ‖G x y‖ ≤ ‖cutBlock X Y G‖ := by
  have h := strip_entry_le (cutBlock X Y G) x y
  unfold cutBlock at h
  rwa [Matrix.of_apply, ite_eq_left ⟨hx, hy⟩] at h

open Classical in
/-- The commutator of the hopping with the projection onto `S`. -/
private theorem strip_comm_apply (h : Matrix ι ι ℂ) (S : Set ι) (x y : ι) :
    (h * (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) -
      (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * h) x y =
      if (x ∈ S ↔ y ∈ S) then 0 else if y ∈ S then h x y else - h x y := by
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
  by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> simp [h1, h2]

open Classical in
private theorem strip_comm_norm {h : Matrix ι ι ℂ} (hh : ‖h‖ ≤ 4) (S : Set ι) :
    ‖h * (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) -
      (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * h‖ ≤ 8 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := (norm_mul_le h (diagonal fun x => if x ∈ S then (1 : ℂ) else 0)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (strip_proj_norm S))
  have h2 := (norm_mul_le (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) h).trans
    (mul_le_of_le_one_left (norm_nonneg _) (strip_proj_norm S))
  linarith

open Classical in
/-- Two pencils that agree on `S`: `χ G' = G [h, χ] G' + G χ`. -/
private theorem strip_cut_identity {h : Matrix ι ι ℂ} {z z' : ι → ℂ} {G G' : Matrix ι ι ℂ}
    (hG : G * (h + diagonal z) = 1) (hG' : (h + diagonal z') * G' = 1) (S : Set ι)
    (hz : ∀ x ∈ S, z x = z' x) :
    (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * G' =
      G * (h * (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) -
        (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * h) * G' +
      G * diagonal fun x => if x ∈ S then (1 : ℂ) else 0 := by
  set χ : Matrix ι ι ℂ := diagonal fun x => if x ∈ S then (1 : ℂ) else 0
  have e : diagonal z * χ = χ * diagonal z' := by
    simp only [χ, diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [hx, hz]
  have e2 : (h + diagonal z) * χ = (h * χ - χ * h) + χ * (h + diagonal z') := by
    rw [add_mul, mul_add, e]
    abel
  calc χ * G' = G * (h + diagonal z) * χ * G' := by rw [hG, Matrix.one_mul]
    _ = G * ((h + diagonal z) * χ) * G' := by rw [Matrix.mul_assoc G]
    _ = G * (h * χ - χ * h) * G' + G * χ * ((h + diagonal z') * G') := by
      rw [e2]; noncomm_ring
    _ = _ := by rw [hG', Matrix.mul_one]

/-- One cut: the block from `T` to `S` of the inverse is bounded by the block from `T` to the rows
next to the cut. -/
private theorem strip_one_cut {h : Matrix ι ι ℂ} (hh : ‖h‖ ≤ 4) {z z' : ι → ℂ}
    {G G' : Matrix ι ι ℂ} (hG : G * (h + diagonal z) = 1) (hG' : (h + diagonal z') * G' = 1)
    {S T L R X : Set ι} (hz : ∀ x ∈ S, z x = z' x) (hST : ∀ x ∈ S, x ∉ T) (hX : X ⊆ S)
    (hLR : ∀ x y, h x y ≠ 0 → ¬(x ∈ S ↔ y ∈ S) → x ∈ L ∧ y ∈ R) :
    ‖cutBlock X T G'‖ ≤ ‖cutBlock X L G‖ * 8 * ‖cutBlock R T G'‖ := by
  classical
  have e : cutBlock X T G' = cutBlock X L G *
      (h * (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) -
        (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * h) * cutBlock R T G' := by
    have h1 := strip_cut_identity hG hG' S hz
    set K := h * (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) -
        (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * h with hK
    have hKe : (diagonal fun x => if x ∈ L then (1 : ℂ) else 0) * K *
        (diagonal fun x => if x ∈ R then (1 : ℂ) else 0) = K := by
      ext x y
      rw [mul_diagonal, diagonal_mul, hK, strip_comm_apply]
      by_cases hS : (x ∈ S ↔ y ∈ S)
      · simp [hS]
      · by_cases hxy : h x y = 0
        · simp [hxy]
        · obtain ⟨a, b⟩ := hLR x y hxy hS
          simp [a, b]
    have hXS : (diagonal fun x => if x ∈ X then (1 : ℂ) else 0) *
        (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) =
          diagonal fun x => if x ∈ X then (1 : ℂ) else 0 := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext x
      by_cases hx : x ∈ X
      · simp [hx, hX hx]
      · simp [hx]
    have hSTe : (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) *
        (diagonal fun x => if x ∈ T then (1 : ℂ) else 0) = 0 := by
      rw [diagonal_mul_diagonal, ← diagonal_zero]
      congr 1
      funext x
      by_cases hx : x ∈ S
      · simp [hST x hx]
      · simp [hx]
    rw [strip_cutBlock_eq X T, strip_cutBlock_eq X L, strip_cutBlock_eq R T]
    calc _ = (diagonal fun x => if x ∈ X then (1 : ℂ) else 0) *
          ((diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * G') *
            (diagonal fun x => if x ∈ T then (1 : ℂ) else 0) := by
          rw [← Matrix.mul_assoc, hXS]
      _ = (diagonal fun x => if x ∈ X then (1 : ℂ) else 0) * (G * K * G') *
            (diagonal fun x => if x ∈ T then (1 : ℂ) else 0) := by
          rw [h1, mul_add, add_mul, Matrix.mul_assoc _ (G * diagonal _),
            Matrix.mul_assoc G (diagonal _),
            hSTe, Matrix.mul_zero, Matrix.mul_zero, add_zero]
      _ = (diagonal fun x => if x ∈ X then (1 : ℂ) else 0) * (G *
            ((diagonal fun x => if x ∈ L then (1 : ℂ) else 0) * K *
              (diagonal fun x => if x ∈ R then (1 : ℂ) else 0)) * G') *
            (diagonal fun x => if x ∈ T then (1 : ℂ) else 0) := by rw [hKe]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (strip_comm_norm hh S) (norm_nonneg _))

/-- The inverse of the first system with the changes in the annulus is close to a matrix of finite
range. -/
private theorem strip_core {A₀ G₀ X Gb : Matrix ι ι ℂ} {w : ι → ℂ} {Z : Set ι} {d : ι → ℝ}
    {α B ε r : ℝ} (hG₀ : G₀ * A₀ = 1) (hX : (A₀ + diagonal w) * X = 1) (hw : ∀ x ∉ Z, w x = 0)
    (hα : 1 ≤ α) (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε1 : 6 * ε ≤ (α ^ 4)⁻¹) (hr : 0 ≤ r)
    (hwα : ‖(diagonal w : Matrix ι ι ℂ)‖ ≤ α)
    (h1 : 1 + ‖(diagonal w : Matrix ι ι ℂ)‖ * ‖cutBlock Z Z G₀‖ ≤ α)
    (h2 : 1 + ‖(diagonal w : Matrix ι ι ℂ)‖ * ‖cutBlock Z Z X‖ ≤ α)
    (hGB : ‖G₀‖ ≤ B) (hGb : ‖Gb - G₀‖ ≤ ε) (hband : ∀ x y, r < |d x - d y| → Gb x y = 0) {n : ℕ}
    (hn : 1 ≤ n) : ∃ Xb : Matrix ι ι ℂ, (∀ x y, (2 * n + 2) * r < |d x - d y| → Xb x y = 0) ∧
      ‖X - Xb‖ ≤ 10 * n * α ^ 3 * B ^ 2 * ε + 2 * α ^ 2 * B ^ 2 * (1 - (α ^ 4)⁻¹ / 2) ^ n := by
  classical
  set P : Matrix ι ι ℂ := diagonal fun x => if x ∈ Z then (1 : ℂ) else 0 with hP
  set W : Matrix ι ι ℂ := diagonal w with hW
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hα0 : 0 < α := by linarith
  have hWP : W * P = W := by
    rw [hW, hP, diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : x ∈ Z <;> simp [hx, hw]
  have hPW : P * W = W := by
    rw [hW, hP, diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : x ∈ Z <;> simp [hx, hw]
  have hres : G₀ - X = G₀ * W * X := by
    have : G₀ * (A₀ + W) * X = G₀ := by rw [Matrix.mul_assoc, hX, Matrix.mul_one]
    calc G₀ - X = G₀ * (A₀ + W) * X - (G₀ * A₀) * X := by rw [this, hG₀, Matrix.one_mul]
      _ = _ := by noncomm_ring
  have hres' : G₀ - X = X * W * G₀ := by
    have hX' : X * (A₀ + W) = 1 := mul_eq_one_comm.1 hX
    have hG₀' : A₀ * G₀ = 1 := mul_eq_one_comm.1 hG₀
    calc G₀ - X = X * (A₀ + W) * G₀ - X * (A₀ * G₀) := by
          rw [hX', hG₀', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by noncomm_ring
  set Q := 1 + W * (P * G₀ * P) with hQ
  set Qi := 1 - W * (P * X * P) with hQi
  set Qb := 1 + W * (P * Gb * P) with hQb
  have hQQ : Q * Qi = 1 := by
    have e1 : W * (P * G₀ * P) * (W * (P * X * P)) = W * P * (G₀ * W * X) * P := by
      calc _ = W * P * G₀ * (P * W) * P * X * P := by simp only [Matrix.mul_assoc]
        _ = W * P * G₀ * W * (P * X * P) := by rw [hPW]; simp only [Matrix.mul_assoc]
        _ = W * P * G₀ * (W * P) * X * P := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWP]; simp only [Matrix.mul_assoc]
    calc Q * Qi = 1 + W * (P * G₀ * P) - W * (P * X * P) -
          W * (P * G₀ * P) * (W * (P * X * P)) := by rw [hQ, hQi]; noncomm_ring
      _ = 1 + W * P * (G₀ - X) * P - W * P * (G₀ * W * X) * P := by rw [e1]; noncomm_ring
      _ = 1 := by rw [hres]; abel
  have hQQ' : Qi * Q = 1 := mul_eq_one_comm.1 hQQ
  have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← diagonal_one]
    exact strip_norm_diag_le _ zero_le_one fun x => by simp
  have hPN : ‖P‖ ≤ 1 := strip_proj_norm Z
  have hQn : ‖Q‖ ≤ α := by
    refine (norm_add_le _ _).trans (le_trans (add_le_add hone ?_) h1)
    rw [strip_cutBlock_eq]
    exact norm_mul_le _ _
  have hQin : ‖Qi‖ ≤ α := by
    refine (norm_sub_le _ _).trans (le_trans (add_le_add hone ?_) h2)
    rw [strip_cutBlock_eq]
    exact norm_mul_le _ _
  have hdiff : ‖Qb - Q‖ ≤ α * ε := by
    have e : Qb - Q = W * (P * (Gb - G₀) * P) := by rw [hQ, hQb]; noncomm_ring
    rw [e]
    refine (norm_mul_le _ _).trans (mul_le_mul hwα ?_ (norm_nonneg _) hα0.le)
    refine le_trans ?_ hGb
    rw [hP, ← strip_cutBlock_eq]
    exact strip_cutBlock_le _ _ _
  have hpoly := strip_poly hQQ' hQQ hα hQn hQin hdiff hε hε1 n
  set Pn := ((α ^ 2)⁻¹ : ℝ) • ((∑ k ∈ Finset.range n,
    (1 - ((α ^ 2)⁻¹ : ℝ) • (star Qb * Qb)) ^ k) * star Qb) with hPn
  obtain ⟨hp1, hp2⟩ := hpoly
  set θ := (1 - (α ^ 4)⁻¹ / 2) ^ n with hθ
  have hα4 : (α ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hα)
  have hθ0 : 0 ≤ θ := pow_nonneg (by linarith) n
  have hεs : ε ≤ 1 := by linarith
  have hXe : X = G₀ - G₀ * Qi * W * G₀ := by
    have e1 : G₀ * (W * (P * X * P)) * W * G₀ = G₀ * W * (X * W * G₀) := by
      calc _ = G₀ * (W * P) * X * (P * W) * G₀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWP, hPW]; simp only [Matrix.mul_assoc]
    have e2 : G₀ * Qi * W * G₀ = G₀ * W * X := by
      calc _ = G₀ * W * G₀ - G₀ * (W * (P * X * P)) * W * G₀ := by rw [hQi]; noncomm_ring
        _ = G₀ * W * G₀ - G₀ * W * (G₀ - X) := by rw [e1, ← hres']
        _ = _ := by noncomm_ring
    rw [e2, ← hres]
    abel
  have hbW : ∀ x y, 0 < |d x - d y| → W x y = 0 := strip_band_diag le_rfl w
  have hbP : ∀ x y, 0 < |d x - d y| → P x y = 0 := strip_band_diag le_rfl _
  have hbQb : ∀ x y, r < |d x - d y| → Qb x y = 0 := by
    intro x y hxy
    rw [hQb, Matrix.add_apply, ← diagonal_one, strip_band_diag hr _ x y hxy, zero_add]
    exact strip_band_mul hbW (strip_band_mul (strip_band_mul hbP hband) hbP) x y (by linarith)
  refine ⟨Gb - Gb * Pn * W * Gb, fun x y hxy => ?_, ?_⟩
  · have hnr : 0 ≤ (n : ℝ) * r := by positivity
    rw [Matrix.sub_apply, hband x y (by nlinarith), zero_sub, neg_eq_zero]
    refine strip_band_mul (r := r + 2 * n * r + 0) (r' := r)
      (strip_band_mul (strip_band_mul hband (strip_band_poly hr hbQb _ n)) hbW) hband x y ?_
    linarith
  · have hGbn : ‖Gb‖ ≤ 2 * B := by
      have := norm_add_le (Gb - G₀) G₀
      rw [sub_add_cancel] at this
      linarith
    have hB0 : 0 < B := by linarith
    have hGb' : ‖G₀ - Gb‖ ≤ ε := by rwa [norm_sub_rev]
    have e : X - (Gb - Gb * Pn * W * Gb) = (G₀ - Gb) - ((G₀ - Gb) * Qi * W * G₀ +
        Gb * (Qi - Pn) * W * G₀ + Gb * Pn * W * (G₀ - Gb)) := by
      conv_lhs => rw [hXe]
      noncomm_ring
    have t1 : ‖(G₀ - Gb) * Qi * W * G₀‖ ≤ ε * α * α * B :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul hGb' hQin (norm_nonneg _) hε)) hwα (norm_nonneg _)
          (by positivity))) hGB (norm_nonneg _) (by positivity))
    have t2 : ‖Gb * (Qi - Pn) * W * G₀‖ ≤ 2 * B * (θ * α + 2 * n * α ^ 2 * ε) * α * B :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul hGbn hp2 (norm_nonneg _) (by positivity))) hwα
          (norm_nonneg _) (by positivity))) hGB (norm_nonneg _) (by positivity))
    have t3 : ‖Gb * Pn * W * (G₀ - Gb)‖ ≤ 2 * B * (2 * n) * α * ε :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul hGbn hp1 (norm_nonneg _) (by positivity))) hwα
          (norm_nonneg _) (by positivity))) hGb' (norm_nonneg _) (by positivity))
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add hGb' ((norm_add₃_le).trans
      (add_le_add (add_le_add t1 t2) t3))).trans ?_)
    -- the four products are at most `n α³ B² ε`
    have a1 : 1 ≤ n * α ^ 3 * B ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hα))
        (one_le_pow₀ hB)
    have a2 : α ^ 2 * B ≤ n * α ^ 3 * B ^ 2 := by
      have : 1 ≤ n * α * B :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hα) hB
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ α ^ 2 * B)]
    have a3 : n * α * B ≤ n * α ^ 3 * B ^ 2 := by
      have : 1 ≤ α ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hα) hB
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ n * α * B)]
    nlinarith [mul_le_mul_of_nonneg_right a1 hε, mul_le_mul_of_nonneg_right a2 hε,
      mul_le_mul_of_nonneg_right a3 hε]

/-- The two cuts of §58.3 in an annulus of half-width `v` about the middle. -/
private theorem strip_two_cuts {h : Matrix ι ι ℂ} (hh : ‖h‖ ≤ 4) {z z' : ι → ℂ}
    {G X Xb : Matrix ι ι ℂ} {d : ι → ℝ} (hhop : ∀ x y, h x y ≠ 0 → |d x - d y| ≤ 1)
    (hG : G * (h + diagonal z') = 1) (hX : X * (h + diagonal z) = 1) {mid v ρ δ B : ℝ}
    (hv : 2 ≤ v) (hz : ∀ x, |d x - mid| ≤ v → z x = z' x) (hρ : ρ + 3 < v)
    (hb : ∀ x y, ρ < |d x - d y| → Xb x y = 0) (hδ : ‖X - Xb‖ ≤ δ) (hB : ‖G‖ ≤ B) {S T : Set ι}
    (hST : ∀ x ∈ S, x ∉ T) (hT : ∀ x ∈ T, v < |d x - mid|)
    (hS : ∀ x y, |d x - d y| ≤ 1 → ¬(x ∈ S ↔ y ∈ S) → |d y - mid| ≤ 2) :
    ‖cutBlock S T G‖ ≤ 64 * B ^ 2 * δ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hG' : (h + diagonal z') * G = 1 := mul_eq_one_comm.1 hG
  have h1 : ‖cutBlock {x | |d x - mid| ≤ 2} T G‖ ≤ δ * 8 * B := by
    refine (strip_one_cut hh hX hG' (S := {x | |d x - mid| ≤ v}) (T := T)
      (L := {x | v - 1 ≤ |d x - mid|}) (R := Set.univ) (X := {x | |d x - mid| ≤ 2}) hz
      (fun x hx hxT => absurd (hT x hxT) (not_lt.2 hx)) (fun x hx => le_trans hx hv)
      fun x y hxy hn => ⟨?_, Set.mem_univ y⟩).trans ?_
    · have h2 := hhop x y hxy
      simp only [Set.mem_ofPred_eq] at hn ⊢
      have h3 := abs_sub_abs_le_abs_sub (d y - mid) (d x - mid)
      rw [show d y - mid - (d x - mid) = -(d x - d y) by ring, abs_neg] at h3
      by_contra hc
      push Not at hc
      exact hn ⟨fun _ => by linarith, fun _ => by linarith⟩
    · refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by norm_num))
        ((strip_cutBlock_le _ _ _).trans hB) (norm_nonneg _) (by positivity)
      have h2 : cutBlock {x | |d x - mid| ≤ 2} {x | v - 1 ≤ |d x - mid|} X =
          cutBlock {x | |d x - mid| ≤ 2} {x | v - 1 ≤ |d x - mid|} (X - Xb) := by
        rw [strip_cutBlock_sub, strip_cutBlock_zero (G := Xb) (fun x hx y hy => hb x y ?_),
          sub_zero]
        simp only [Set.mem_ofPred_eq] at hx hy
        have h3 := abs_sub_abs_le_abs_sub (d y - mid) (d x - mid)
        rw [show d y - mid - (d x - mid) = -(d x - d y) by ring, abs_neg] at h3
        linarith
      rw [h2]
      exact (strip_cutBlock_le _ _ _).trans hδ
  refine (strip_one_cut hh hG hG' (S := S) (T := T) (L := Set.univ)
    (R := {x | |d x - mid| ≤ 2}) (X := S) (fun _ _ => rfl) hST subset_rfl
    fun x y hxy hn => ⟨Set.mem_univ x, hS x y (hhop x y hxy) hn⟩).trans ?_
  calc _ ≤ B * 8 * (δ * 8 * B) := mul_le_mul (mul_le_mul_of_nonneg_right
        ((strip_cutBlock_le _ _ _).trans hB) (by norm_num)) h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Cut

/-! ### The torus -/

section Torus

variable {l : ℕ} [NeZero l]

private theorem strip_cyclicDist (x y : ZMod l) :
    Anderson2D.cyclicDist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, Anderson2D.cyclicDist, ← neg_sub x y, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem strip_cyclicDist_triangle (x y z : ZMod l) :
    Anderson2D.cyclicDist x z ≤ Anderson2D.cyclicDist x y + Anderson2D.cyclicDist y z := by
  rw [strip_cyclicDist, strip_cyclicDist, strip_cyclicDist, ← sub_add_sub_cancel x y z]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

omit [NeZero l] in
private theorem strip_torusDist_comm (x y : Site l) :
    Anderson2D.torusDist x y = Anderson2D.torusDist y x := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, min_comm]

private theorem strip_torusDist_triangle (x y z : Site l) :
    Anderson2D.torusDist x z ≤ Anderson2D.torusDist x y + Anderson2D.torusDist y z := by
  have h1 := strip_cyclicDist_triangle x.1 y.1 z.1
  have h2 := strip_cyclicDist_triangle x.2 y.2 z.2
  simp only [Anderson2D.torusDist]
  omega

/-- The distance to a point changes by at most the distance of the two arguments. -/
private theorem strip_dist_sub (x₀ x y : Site l) (q : ℕ) :
    |(Anderson2D.torusDist x₀ x : ℝ) / q - (Anderson2D.torusDist x₀ y : ℝ) / q| ≤
      (Anderson2D.torusDist x y : ℝ) / q := by
  have h1 : (Anderson2D.torusDist x₀ x : ℝ) ≤
      Anderson2D.torusDist x₀ y + Anderson2D.torusDist x y := by
    rw [strip_torusDist_comm x y]
    exact_mod_cast strip_torusDist_triangle x₀ y x
  have h2 : (Anderson2D.torusDist x₀ y : ℝ) ≤
      Anderson2D.torusDist x₀ x + Anderson2D.torusDist x y :=
    by exact_mod_cast strip_torusDist_triangle x₀ x y
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

private theorem strip_hop_dist {x y : Site l} (h : Anderson2D.hopping l x y ≠ 0) :
    Anderson2D.torusDist x y ≤ 1 := by
  have h1 : (1 : ZMod l).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_le _ _
  have key : ∀ x' : ZMod l, Anderson2D.cyclicDist x' x' = 0 ∧
      Anderson2D.cyclicDist x' (x' + 1) ≤ 1 ∧ Anderson2D.cyclicDist x' (x' - 1) ≤ 1 := fun x' => by
    refine ⟨by simp [Anderson2D.cyclicDist], ?_, ?_⟩
    · refine (min_le_right _ _).trans ?_
      rwa [add_sub_cancel_left]
    · refine (min_le_left _ _).trans ?_
      rwa [sub_sub_cancel]
  have h2 : y = x + (1, 0) ∨ y = x - (1, 0) ∨ y = x + (0, 1) ∨ y = x - (0, 1) := by
    by_contra hc
    push Not at hc
    apply h
    simp [Anderson2D.hopping, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  have a := key x.1
  have b := key x.2
  rcases h2 with h2 | h2 | h2 | h2 <;> subst h2 <;>
    simp only [Anderson2D.torusDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      add_zero, sub_zero] <;> omega

private theorem strip_hop_norm : ‖Anderson2D.hopping l‖ ≤ 4 := by
  have key : ∀ e : Site l, ‖(Matrix.of fun x y : Site l => if y = x + e then (1 : ℂ) else 0)‖ ≤ 1 :=
    by
    intro e
    set M : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y => if y = x + e then (1 : ℂ) else 0
    have h1 : M * star M = 1 := by
      ext x z
      rw [Matrix.mul_apply, Finset.sum_eq_single (x + e)]
      · by_cases h : x = z
        · subst h; simp [M]
        · simp [M, h]
      · intro y _ hy
        simp [M, hy]
      · simp
    have h2 : ‖M‖ * ‖M‖ ≤ 1 := by
      rw [← CStarRing.norm_self_mul_star, h1, ← diagonal_one]
      exact strip_norm_diag_le _ zero_le_one fun x => by simp
    nlinarith [norm_nonneg M]
  have e : Anderson2D.hopping l =
      (Matrix.of fun x y : Site l => if y = x + (1, 0) then (1 : ℂ) else 0)
      + (Matrix.of fun x y : Site l => if y = x + -(1, 0) then (1 : ℂ) else 0)
      + (Matrix.of fun x y : Site l => if y = x + (0, 1) then (1 : ℂ) else 0)
      + (Matrix.of fun x y : Site l => if y = x + -(0, 1) then (1 : ℂ) else 0) := by
    ext x y
    simp only [Anderson2D.hopping, Matrix.of_apply, Matrix.add_apply, sub_eq_add_neg]
  rw [e]
  refine norm_add₄_le.trans ?_
  linarith [key (1, 0), key (-(1, 0)), key (0, 1), key (-(0, 1))]

private theorem strip_ham_symm (v : Site l → ℝ) : (torusHam l v)ᵀ = torusHam l v := by
  have h : ∀ x y e : Site l, x = y + e ↔ y = x - e := fun x y e => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have h' : ∀ x y e : Site l, x = y - e ↔ y = x + e := fun x y e => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have hop : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
    ext x y
    simp only [Matrix.transpose_apply, Anderson2D.hopping, Matrix.of_apply]
    simp only [h y x, h' y x]
    ring
  unfold torusHam
  rw [Matrix.transpose_add, ← Matrix.transpose_map, hop, Matrix.diagonal_transpose]

/-- The pencil is the hopping plus a diagonal matrix. -/
private theorem strip_arg_eq (v a : Site l → ℝ) (E : ℝ) :
    scatArg (torusHam l v) a E 0 = Anderson2D.hopping l +
      diagonal fun x => ((v x - E : ℝ) : ℂ) - Complex.I * (a x : ℂ) := by
  have hre : ∀ x y : Site l, (((Anderson2D.hopping l x y).re : ℝ) : ℂ) = Anderson2D.hopping l x y :=
    fun x y => by
    simp only [Anderson2D.hopping, Matrix.of_apply]
    split_ifs <;> simp
  ext x y
  by_cases h : x = y
  · subst h
    simp [scatArg, torusHam, hre]
    ring
  · simp [scatArg, torusHam, hre, h]

omit [NeZero l] in
private theorem strip_arg_star {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H) (a : Site l → ℝ)
    (E : ℝ) : star (scatArg H a E 0) = scatArg H a E 0 +
      (2 * Complex.I) • diagonal fun x => ((a x : ℝ) : ℂ) := by
  ext i j
  have hs : H j i = H i j := congrFun (congrFun hH i) j
  by_cases h : i = j
  · subst h
    simp [scatArg]
    ring
  · simp [scatArg, h, Ne.symm h, hs]

/-- A real symmetric pencil with nonnegative strengths, at least `α` on `S`: the block of the
inverse on `S` has norm at most `1/α`. -/
private theorem strip_passive {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H) {a : Site l → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {S : Set (Site l)} {α : ℝ} (hα : 0 < α) (haS : ∀ x ∈ S, α ≤ a x)
    (hu : IsUnit (scatArg H a E 0).det) : ‖cutBlock S S (scatArg H a E 0)⁻¹‖ ≤ 1 / α := by
  classical
  set A := scatArg H a E 0 with hA
  set G := A⁻¹ with hG
  have h1 : A * G = 1 := Matrix.mul_nonsing_inv _ hu
  set D : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((a x : ℝ) : ℂ) with hD
  have hst : star A = A + (2 * Complex.I) • D := strip_arg_star hH a E
  have hkey : G - star G = (2 * Complex.I) • (star G * D * G) := by
    have h2 : star G * star A = 1 := by rw [← star_mul, h1, star_one]
    calc G - star G = star G * star A * G - star G * (A * G) := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      _ = star G * (star A - A) * G := by noncomm_ring
      _ = _ := by rw [hst, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
  set P : Matrix (Site l) (Site l) ℂ := diagonal fun x => if x ∈ S then (1 : ℂ) else 0 with hP
  have hPs : star P = P := by
    rw [hP, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hPP : P * P = P := by
    rw [hP, diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  set F : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => ((Real.sqrt (a x - if x ∈ S then α else 0) : ℝ) : ℂ) with hF
  have hFs : star F * F = D - α • P := by
    rw [hF, hD, hP, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_smul, diagonal_sub]
    congr 1
    funext x
    have h0 : 0 ≤ a x - if x ∈ S then α else 0 := by
      split_ifs with hx
      · linarith [haS x hx]
      · linarith [ha x]
    have h3 := Real.mul_self_sqrt h0
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Pi.smul_apply]
    rw [← Complex.ofReal_mul, h3]
    by_cases hx : x ∈ S <;> simp [hx]
  have hM : cutBlock S S G = P * G * P := strip_cutBlock_eq S S G
  rw [hM]
  refine strip_passive_alg (N := F * G * P)
    (Y := (2 * Complex.I)⁻¹ • (P * G * P - star (P * G * P)))
    hα ?_ ?_
  · have h3 : P * G * P - star (P * G * P) = (2 * Complex.I) • (P * (star G * D * G) * P) := by
      calc _ = P * (G - star G) * P := by
            rw [star_mul, star_mul, hPs]; noncomm_ring
        _ = _ := by rw [hkey, Matrix.mul_smul, Matrix.smul_mul]
    have hI : (2 * Complex.I) ≠ 0 := by simp
    rw [h3, smul_smul, inv_mul_cancel₀ hI, one_smul]
    have h4 : star (P * G * P) * (P * G * P) = P * star G * P * G * P := by
      calc _ = P * star G * (P * P) * G * P := by
            rw [star_mul, star_mul, hPs]; noncomm_ring
        _ = _ := by rw [hPP]
    have h5 : star (F * G * P) * (F * G * P) = P * star G * (star F * F) * G * P := by
      rw [star_mul, star_mul, hPs]; noncomm_ring
    rw [h4, h5, hFs, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    abel
  · rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    have := norm_sub_le (P * G * P) (star (P * G * P))
    rw [norm_star] at this
    linarith

/-- Changes at sites of positive strength keep a pencil invertible. -/
private theorem strip_unit_change {v₀ a₀ v a : Site l → ℝ} (E : ℝ) (ha : ∀ x, 0 ≤ a x)
    (h : ∀ x, 0 < a x ∨ (v x = v₀ x ∧ a x = a₀ x))
    (hu : IsUnit (scatArg (torusHam l v₀) a₀ E 0).det) :
    IsUnit (scatArg (torusHam l v) a E 0).det := by
  rw [isUnit_iff_ne_zero] at hu ⊢
  intro hdet
  obtain ⟨u, hu0, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hu
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, ?_⟩
  have h1 : star u ⬝ᵥ (star (scatArg (torusHam l v) a E 0) *ᵥ u) = 0 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hAu]
    simp
  rw [strip_arg_star (strip_ham_symm v), Matrix.add_mulVec, hAu, zero_add, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_zero] at h1
  have h2 := h1.resolve_left (by simp)
  have h3 : star u ⬝ᵥ (diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ u) =
      ((∑ x, a x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  rw [h3, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (ha x) (sq_nonneg _)] at h2
  have h4 : ∀ x, u x = 0 ∨ (v x = v₀ x ∧ a x = a₀ x) := fun x => by
    refine (h x).imp (fun hx => ?_) id
    simpa [hx.ne'] using h2 x (Finset.mem_univ x)
  rw [strip_arg_eq, Matrix.add_mulVec] at hAu ⊢
  rw [← hAu]
  congr 1
  funext x
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  rcases h4 x with hx | ⟨hx, hx'⟩
  · rw [hx, mul_zero, mul_zero]
  · rw [hx, hx']

end Torus

/-! ### Transmission across a retained annulus -/

/-- The operator norm of a matrix with entries at most `η` is at most the number of rows times
`η`. -/
private theorem strip_norm_entries {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    {η : ℝ} (hη : 0 ≤ η) (h : ∀ x y, ‖M x y‖ ≤ η) : ‖M‖ ≤ Fintype.card ι * η := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hn : (0 : ℝ) ≤ Fintype.card ι * η := by positivity
  rw [← Real.sqrt_sq hn, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ i : ι, ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M v) i‖ ^ 2 ≤
      Fintype.card ι * η ^ 2 * ∑ j, ‖v j‖ ^ 2 := fun i => by
    rw [Matrix.ofLp_toEuclideanCLM]
    have h2 : ‖∑ j, M i j * v j‖ ≤ ∑ j, η * ‖v j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    simp
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Lemma 30 [lem:strip] with explicit constants: `α` bounds the matrices of the changed contacts,
`B` the two inverses, `η` the distant entries, and `n` is the degree of the polynomial. -/
private theorem strip_det {l : ℕ} [NeZero l] (q : ℕ) [NeZero q] {E σ T Y r₁ r₂ r α B η : ℝ}
    {x₀ : Site l} {v₀ a₀ v a : Site l → ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (hα : 1 + 2 * Real.exp T * (Y + 1) / σ ≤ α) (hB1 : 1 ≤ B) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hη1 : 6 * ((l : ℝ) ^ 2 * η) ≤ (α ^ 4)⁻¹) {n : ℕ} (hn : 1 ≤ n)
    (hw : (2 * n + 2) * r + 3 < 3 * (r₂ - r₁) / 8) (ha₀ : ∀ x, 0 ≤ a₀ x)
    (hu₀ : IsUnit (scatArg (torusHam l v₀) a₀ E 0).det)
    (hG₀ : ‖scatResolvent (torusHam l v₀) a₀ E 0‖ ≤ B)
    (hent : ∀ x y, r ≤ (Anderson2D.torusDist x y : ℝ) / q →
      ‖scatResolvent (torusHam l v₀) a₀ E 0 x y‖ ≤ η)
    (hret : Retained q x₀ r₁ r₂ σ T Y v₀ a₀ v a)
    (hu : IsUnit (scatArg (torusHam l v) a E 0).det)
    (hG : ‖scatResolvent (torusHam l v) a E 0‖ ≤ B) :
    let G := scatResolvent (torusHam l v) a E 0
    let d := fun x => (Anderson2D.torusDist x₀ x : ℝ) / q
    let δ := 10 * n * α ^ 3 * B ^ 2 * ((l : ℝ) ^ 2 * η) +
      2 * α ^ 2 * B ^ 2 * (1 - (α ^ 4)⁻¹ / 2) ^ n
    ‖cutBlock {x | (r₁ + r₂) / 2 - 1 ≤ d x} {y | d y ≤ r₁} G‖ ≤ 64 * B ^ 2 * δ ∧
      ‖cutBlock {x | d x ≤ (r₁ + r₂) / 2 + 1} {y | r₂ ≤ d y} G‖ ≤ 64 * B ^ 2 * δ := by
  classical
  intro G d δ
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hd1 : ∀ x y, Anderson2D.hopping l x y ≠ 0 → |d x - d y| ≤ 1 := fun x y h => by
    refine (strip_dist_sub x₀ x y q).trans ?_
    rw [div_le_one (by linarith)]
    have : (Anderson2D.torusDist x y : ℝ) ≤ 1 := by exact_mod_cast strip_hop_dist h
    linarith
  have hexp : 1 ≤ Real.exp T := Real.one_le_exp hT
  have hκ1 : Y + 1 ≤ 2 * Real.exp T * (Y + 1) / σ := by
    rw [le_div_iff₀ hσ]
    nlinarith [mul_le_mul_of_nonneg_left hσ1 (by linarith : 0 ≤ Y + 1),
      mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ Y + 1)]
  have hα1 : 1 ≤ α := by linarith
  -- the first system with the strengths and real terms of the second one in the annulus
  set Ann : Set (Site l) := {x | r₁ ≤ d x ∧ d x ≤ r₂} with hAnn
  set vt : Site l → ℝ := fun x => if x ∈ Ann then v x else v₀ x with hvt
  set At : Site l → ℝ := fun x => if x ∈ Ann then a x else a₀ x with hat
  have hτ : 0 < σ * Real.exp (-T) / 2 := by positivity
  have hAt0 : ∀ x, 0 ≤ At x := fun x => by
    by_cases hx : x ∈ Ann
    · simp only [hat, ite_eq_left hx]
      rcases hret x hx.1 hx.2 with h | h
      · exact h.2.2.ge
      · exact hτ.le.trans h.2.2.1
    · simp only [hat, ite_eq_right hx]
      exact ha₀ x
  have hchg : ∀ x, 0 < At x ∨ (vt x = v₀ x ∧ At x = a₀ x) := fun x => by
    by_cases hx : x ∈ Ann
    · simp only [hat, hvt, ite_eq_left hx]
      rcases hret x hx.1 hx.2 with h | h
      · exact Or.inr ⟨h.2.1, h.2.2.trans h.1.symm⟩
      · exact Or.inl (hτ.trans_le h.2.2.1)
    · simp only [hat, hvt, ite_eq_right hx]
      exact Or.inr ⟨trivial, trivial⟩
  have hut := strip_unit_change E hAt0 hchg hu₀
  set Z : Set (Site l) := {x | x ∈ Ann ∧ a₀ x = σ} with hZ
  set w : Site l → ℂ := fun x => ((vt x - v₀ x : ℝ) : ℂ) - Complex.I * ((At x - a₀ x : ℝ) : ℂ)
    with hwdef
  have hwZ : ∀ x ∉ Z, w x = 0 := fun x hx => by
    have h1 : vt x = v₀ x ∧ At x = a₀ x := by
      by_cases hA : x ∈ Ann
      · simp only [hat, hvt, ite_eq_left hA]
        rcases hret x hA.1 hA.2 with h | h
        · exact ⟨h.2.1, h.2.2.trans h.1.symm⟩
        · exact absurd ⟨hA, h.1⟩ hx
      · simp only [hat, hvt, ite_eq_right hA]
        exact ⟨trivial, trivial⟩
    simp [hwdef, h1.1, h1.2]
  have hwn : ‖(diagonal w : Matrix (Site l) (Site l) ℂ)‖ ≤ Y + 1 := by
    refine strip_norm_diag_le _ (by linarith) fun x => ?_
    by_cases hx : x ∈ Z
    · have h := (hret x hx.1.1 hx.1.2).resolve_left fun h => hσ.ne' (hx.2.symm.trans h.1)
      have e1 : vt x = v x := by simp only [hvt, ite_eq_left hx.1]
      have e2 : At x = a x := by simp only [hat, ite_eq_left hx.1]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs, e1]
        exact h.2.1
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, e2, hx.2,
          abs_sub_comm, abs_of_nonneg (by linarith [h.2.2.2])]
        linarith [hτ.trans_le h.2.2.1]
    · rw [hwZ x hx, norm_zero]
      linarith
  set A₀ := scatArg (torusHam l v₀) a₀ E 0 with hA₀
  have hAtE : scatArg (torusHam l vt) At E 0 = A₀ + diagonal w := by
    rw [hA₀, strip_arg_eq, strip_arg_eq, add_assoc, diagonal_add]
    congr 2
    funext x
    simp only [hwdef]
    push_cast
    ring
  set X := (scatArg (torusHam l vt) At E 0)⁻¹ with hX
  have hXu : (A₀ + diagonal w) * X = 1 := by
    rw [← hAtE]
    exact Matrix.mul_nonsing_inv _ hut
  have hC₀ : ‖cutBlock Z Z A₀⁻¹‖ ≤ 1 / σ :=
    strip_passive (strip_ham_symm v₀) ha₀ E hσ (fun x hx => hx.2.ge) hu₀
  have hCt : ‖cutBlock Z Z X‖ ≤ 1 / (σ * Real.exp (-T) / 2) :=
    strip_passive (strip_ham_symm vt) hAt0 E hτ (fun x hx => by
      have h := (hret x hx.1.1 hx.1.2).resolve_left fun h => hσ.ne' (hx.2.symm.trans h.1)
      simp only [hat, ite_eq_left hx.1]
      exact h.2.2.1) hut
  have hCt' : 1 / (σ * Real.exp (-T) / 2) = 2 * Real.exp T / σ := by
    rw [Real.exp_neg]
    field_simp
  set Gb : Matrix (Site l) (Site l) ℂ := Matrix.of fun x y =>
    if (Anderson2D.torusDist x y : ℝ) / q < r then A₀⁻¹ x y else 0 with hGb
  have hGbn : ‖Gb - A₀⁻¹‖ ≤ (l : ℝ) ^ 2 * η := by
    have hc : ((Fintype.card (Site l) : ℕ) : ℝ) = (l : ℝ) ^ 2 := by
      rw [show Fintype.card (Site l) = l * l by simp]
      push_cast
      ring
    rw [← hc]
    refine strip_norm_entries hη fun x y => ?_
    rw [Matrix.sub_apply, hGb, Matrix.of_apply]
    split_ifs with h
    · rw [sub_self, norm_zero]
      exact hη
    · rw [zero_sub, norm_neg]
      exact hent x y (not_lt.1 h)
  have hGbb : ∀ x y, r < |d x - d y| → Gb x y = 0 := fun x y h => by
    rw [hGb, Matrix.of_apply, ite_eq_right]
    exact not_lt.2 (h.le.trans (strip_dist_sub x₀ x y q))
  have hY1 : 0 ≤ Y + 1 := by linarith
  obtain ⟨Xb, hXb, hδ⟩ := strip_core (A₀ := A₀) (G₀ := A₀⁻¹) (Gb := Gb) (d := d) (r := r)
    (Matrix.nonsing_inv_mul _ hu₀) hXu hwZ hα1 hB1 (by positivity) hη1 hr (by linarith)
    (by
      refine le_trans (add_le_add_right ((mul_le_mul hwn hC₀ (norm_nonneg _) hY1).trans ?_) 1) hα
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hσ.le
      nlinarith)
    (by
      refine le_trans (add_le_add_right ((mul_le_mul hwn hCt (norm_nonneg _) hY1).trans_eq ?_) 1) hα
      rw [hCt']
      ring) hG₀ hGbn hGbb hn
  have hwpos : 3 < 3 * (r₂ - r₁) / 8 := by
    have : 0 ≤ (2 * (n : ℝ) + 2) * r := by positivity
    linarith
  have hGA : G * (Anderson2D.hopping l +
      diagonal fun x => ((v x - E : ℝ) : ℂ) - Complex.I * (a x : ℂ)) = 1 := by
    rw [← strip_arg_eq]
    exact Matrix.nonsing_inv_mul _ hu
  have hXA : X * (Anderson2D.hopping l +
      diagonal fun x => ((vt x - E : ℝ) : ℂ) - Complex.I * (At x : ℂ)) = 1 := by
    rw [← strip_arg_eq]
    exact Matrix.nonsing_inv_mul _ hut
  have hz : ∀ x, |d x - (r₁ + r₂) / 2| ≤ 3 * (r₂ - r₁) / 8 →
      ((vt x - E : ℝ) : ℂ) - Complex.I * (At x : ℂ) =
        ((v x - E : ℝ) : ℂ) - Complex.I * (a x : ℂ) := fun x hx => by
    rw [abs_le] at hx
    have hxA : x ∈ Ann := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [hvt, hat, ite_eq_left hxA]
  have hw3 : (2 * (n : ℝ) + 2) * r + 3 < 3 * (r₂ - r₁) / 8 := hw
  constructor
  · refine strip_two_cuts strip_hop_norm hd1 hGA hXA (by linarith) hz hw3 hXb hδ hG ?_ ?_ ?_
    · intro x hx hx'
      simp only [Set.mem_ofPred_eq] at hx hx'
      linarith
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      rw [lt_abs]
      right
      linarith
    · intro x y hxy hn
      simp only [Set.mem_ofPred_eq] at hn
      rw [abs_le] at hxy ⊢
      by_cases h1 : (r₁ + r₂) / 2 - 1 ≤ d y
      · have h2 : ¬ ((r₁ + r₂) / 2 - 1 ≤ d x) := fun h => hn ⟨fun _ => h1, fun _ => h⟩
        push Not at h2
        constructor <;> linarith [hxy.1, hxy.2]
      · have h2 : (r₁ + r₂) / 2 - 1 ≤ d x := by
          by_contra h
          exact hn ⟨fun h' => absurd h' h, fun h' => absurd h' h1⟩
        push Not at h1
        constructor <;> linarith [hxy.1, hxy.2]
  · refine strip_two_cuts strip_hop_norm hd1 hGA hXA (by linarith) hz hw3 hXb hδ hG ?_ ?_ ?_
    · intro x hx hx'
      simp only [Set.mem_ofPred_eq] at hx hx'
      linarith
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      rw [lt_abs]
      left
      linarith
    · intro x y hxy hn
      simp only [Set.mem_ofPred_eq] at hn
      rw [abs_le] at hxy ⊢
      by_cases h1 : d y ≤ (r₁ + r₂) / 2 + 1
      · have h2 : ¬ (d x ≤ (r₁ + r₂) / 2 + 1) := fun h => hn ⟨fun _ => h1, fun _ => h⟩
        push Not at h2
        constructor <;> linarith [hxy.1, hxy.2]
      · have h2 : d x ≤ (r₁ + r₂) / 2 + 1 := by
          by_contra h
          exact hn ⟨fun h' => absurd h' h, fun h' => absurd h' h1⟩
        push Not at h1
        constructor <;> linarith [hxy.1, hxy.2]

/-- The thresholds of Lemma 30 [lem:strip] in the side. -/
private theorem strip_threshold (β Ds : ℝ) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    let x := (N : ℝ)
    let n := ⌊x ^ (1 / 4 : ℝ)⌋₊
    1 ≤ n ∧ (2 * n + 2) * x ^ (1 / 20 : ℝ) + 3 < 3 * (x ^ (1 / 3 : ℝ) / 10) / 8 ∧
      6 * x ^ (-(20 : ℝ)) ≤ ((2 * x ^ (1 / 100 : ℝ)) ^ 4)⁻¹ ∧
      64 * 10 * 8 * 2 * x ^ (-(20 : ℝ)) ≤ 1 ∧
      64 * 2 * 4 * 2 * (x ^ (4 * β + Ds + 1 / 50) *
        (1 - ((2 * x ^ (1 / 100 : ℝ)) ^ 4)⁻¹ / 2) ^ n) ≤ 1 := by
  have hx : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 400 ≤ x ^ (1 / 30 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h4 : ∀ᶠ x : ℝ in Filter.atTop, 10240 ≤ x ^ (1 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h5 : ∀ᶠ x : ℝ in Filter.atTop,
      (x ^ (1 / 5 : ℝ)) ^ (5 * (4 * β + Ds + 1 / 50)) * Real.exp (-(1 / 64) * x ^ (1 / 5 : ℝ)) ≤
        1 / 1024 :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 * (4 * β + Ds + 1 / 50)) (1 / 64)
      (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5))).eventually_le_const
        (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (hx.eventually (h1.and (h2.and (h3.and (h4.and h5)))))
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ N ((le_max_left _ _).trans hN)
  intro x n
  have hx0 : 0 < x := lt_of_lt_of_le one_pos h1
  have hn1 : (n : ℝ) ≤ x ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hn2 : x ^ (1 / 4 : ℝ) - 1 < n := by linarith [Nat.lt_floor_add_one (x ^ (1 / 4 : ℝ))]
  have e4 : (2 * x ^ (1 / 100 : ℝ)) ^ 4 = 16 * x ^ (1 / 25 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 100 : ℝ)), ← Real.rpow_mul hx0.le]
    norm_num
  have hx20 : x ^ (-(20 : ℝ)) ≤ 1 / 10240 * x ^ (-(1 / 25) : ℝ) := by
    have e : x ^ (-(20 : ℝ)) = x ^ (-(1 / 25) : ℝ) * (x ^ (-(1 : ℝ)) * x ^ (-(474 / 25) : ℝ)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1
      norm_num
    have a1 : x ^ (-(1 : ℝ)) ≤ 1 / 10240 := by
      rw [Real.rpow_neg hx0.le, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    have a2 : x ^ (-(474 / 25) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    rw [e, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ 1 / 10240 * 1 := mul_le_mul a1 a2 (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hx25 : x ^ (-(1 / 25) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.floor_pos.2 (by linarith)).ne'
  · have e1 : x ^ (1 / 4 : ℝ) * x ^ (1 / 20 : ℝ) = x ^ (3 / 10 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have e2 : x ^ (3 / 10 : ℝ) * x ^ (1 / 30 : ℝ) = x ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have b1 : 1 ≤ x ^ (1 / 20 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have b2 : 1 ≤ x ^ (3 / 10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have b3 : (2 * (n : ℝ) + 2) * x ^ (1 / 20 : ℝ) ≤ 4 * x ^ (3 / 10 : ℝ) := by
      rw [← e1]
      nlinarith
    rw [← e2]
    nlinarith
  · rw [e4, mul_inv, ← Real.rpow_neg hx0.le]
    have : (0 : ℝ) < x ^ (-(1 / 25) : ℝ) := by positivity
    linarith
  · linarith
  · rw [e4]
    have hθ : (1 - (16 * x ^ (1 / 25 : ℝ))⁻¹ / 2) ^ n ≤
        Real.exp (-(1 / 64) * x ^ (1 / 5 : ℝ)) := by
      have c1 : 1 - (16 * x ^ (1 / 25 : ℝ))⁻¹ / 2 ≤
          Real.exp (-((16 * x ^ (1 / 25 : ℝ))⁻¹ / 2)) := by
        have := Real.add_one_le_exp (-((16 * x ^ (1 / 25 : ℝ))⁻¹ / 2))
        linarith
      have c0 : 0 ≤ 1 - (16 * x ^ (1 / 25 : ℝ))⁻¹ / 2 := by
        have : (16 * x ^ (1 / 25 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
          have := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 25)
          linarith)
        linarith
      refine (pow_le_pow_left₀ c0 c1 n).trans ?_
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_inv, ← Real.rpow_neg hx0.le]
      have c2 : x ^ (1 / 4 : ℝ) / 2 ≤ n := by linarith
      have c3 : x ^ (1 / 4 : ℝ) * x ^ (-(1 / 25) : ℝ) = x ^ (1 / 5 : ℝ) * x ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      have c4 : 1 ≤ x ^ (1 / 100 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      have c5 : 0 < x ^ (1 / 5 : ℝ) := by positivity
      have c6 : 0 < x ^ (-(1 / 25) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right c2 c6.le, mul_le_mul_of_nonneg_left c4 c5.le]
    have e5 : (x ^ (1 / 5 : ℝ)) ^ (5 * (4 * β + Ds + 1 / 50)) = x ^ (4 * β + Ds + 1 / 50) := by
      rw [← Real.rpow_mul hx0.le]
      congr 1
      ring
    rw [e5] at h5
    have := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ x ^ (4 * β + Ds + 1 / 50))
    have h5' : x ^ (4 * β + Ds + 1 / 50) * Real.exp (-(1 / 64) * x ^ (1 / 5 : ℝ)) ≤ 1 / 1024 := h5
    linarith

/-- Lemma 30 [lem:strip], (58.1) [eq:C41]. The first system has inverse at most `N^β` and entries at
most `N^{-D₁}` at distance `N^{1/20}`. The second one agrees with it on the annulus in the sense of
`Retained`, is arbitrary elsewhere, and has inverse at most `N^β`. The strength `σ` of a retained
contact is at most one. The inverse of the second system is at most `N^{-D_s}` between either
component and the other side of the middle, the rows next to the middle included. -/
theorem strip_norm (β a Ds D₁ : ℝ) (hβ : 0 ≤ β) (ha : 0 ≤ a) (hDs : 0 ≤ Ds)
    (hD₁ : 4 * β + 2 * (1 + a) + Ds + 21 ≤ D₁) :
    ∃ N₀ : ℕ, ∀ (N q : ℕ) [NeZero N] [NeZero q], N₀ ≤ N → (q : ℝ) ≤ (N : ℝ) ^ a →
    ∀ (E σ T Y r₁ r₂ : ℝ) (x₀ : Site (N * q)) (v₀ a₀ v a' : Site (N * q) → ℝ),
      0 < σ → σ ≤ 1 → 0 ≤ T → 0 ≤ Y → 2 * Real.exp T * (Y + 1) / σ ≤ (N : ℝ) ^ (1 / 100 : ℝ) →
      (N : ℝ) ^ (1 / 3 : ℝ) / 10 ≤ r₂ - r₁ → (∀ x, 0 ≤ a₀ x) →
      IsUnit (scatArg (torusHam (N * q) v₀) a₀ E 0).det →
      ‖scatResolvent (torusHam (N * q) v₀) a₀ E 0‖ ≤ (N : ℝ) ^ β →
      (∀ x y, (N : ℝ) ^ (1 / 20 : ℝ) ≤ (Anderson2D.torusDist x y : ℝ) / q →
        ‖scatResolvent (torusHam (N * q) v₀) a₀ E 0 x y‖ ≤ (N : ℝ) ^ (-D₁)) →
      Retained q x₀ r₁ r₂ σ T Y v₀ a₀ v a' →
      ‖scatResolvent (torusHam (N * q) v) a' E 0‖ ≤ (N : ℝ) ^ β →
      let G := scatResolvent (torusHam (N * q) v) a' E 0
      let d := fun x => (Anderson2D.torusDist x₀ x : ℝ) / q
      ‖cutBlock {x | (r₁ + r₂) / 2 - 1 ≤ d x} {y | d y ≤ r₁} G‖ ≤ (N : ℝ) ^ (-Ds) ∧
        ‖cutBlock {x | d x ≤ (r₁ + r₂) / 2 + 1} {y | r₂ ≤ d y} G‖ ≤ (N : ℝ) ^ (-Ds) := by
  obtain ⟨N₀, hN₀1, hN₀⟩ := strip_threshold β Ds
  refine ⟨N₀, fun N q _ _ hN hq E σ T Y r₁ r₂ x₀ v₀ a₀ v a' hσ hσ1 hT hY hκ hw ha₀ hu₀ hG₀ hent
    hret hG => ?_⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := hN₀ N hN
  intro G d
  set x := (N : ℝ) with hx
  set n := ⌊x ^ (1 / 4 : ℝ)⌋₊
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact_mod_cast hN₀1.trans hN
  have hx0 : 0 < x := by linarith
  by_cases hu : IsUnit (scatArg (torusHam (N * q) v) a' E 0).det
  swap
  · have hG0 : G = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hu
    have h0 : ∀ S T : Set (Site (N * q)), cutBlock S T
        (0 : Matrix (Site (N * q)) (Site (N * q)) ℂ) = 0 :=
      fun S T => strip_cutBlock_zero fun _ _ _ _ => rfl
    rw [hG0, h0, h0, norm_zero]
    constructor <;> positivity
  have hlη : (((N * q : ℕ) : ℝ)) ^ 2 * x ^ (-D₁) ≤ x ^ (-(4 * β + Ds + 21)) := by
    have h1 : ((N * q : ℕ) : ℝ) ≤ x ^ (1 + a) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
      push_cast
      exact mul_le_mul_of_nonneg_left hq hx0.le
    calc _ ≤ (x ^ (1 + a)) ^ 2 * x ^ (-D₁) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2) (by positivity)
      _ = x ^ (2 * (1 + a) - D₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hω1 : 1 ≤ x ^ (1 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hB1 : 1 ≤ x ^ β := Real.one_le_rpow hx1 hβ
  have hdet := strip_det q (α := 2 * x ^ (1 / 100 : ℝ)) (n := n) hσ hσ1 hT hY (by linarith) hB1
    (by positivity : 0 ≤ x ^ (-D₁)) (by positivity) ?_ t1 (by linarith) ha₀ hu₀ hG₀ hent hret hu hG
  swap
  · refine le_trans (mul_le_mul_of_nonneg_left (hlη.trans ?_) (by norm_num)) t3
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hfin : 64 * (x ^ β) ^ 2 * (10 * n * (2 * x ^ (1 / 100 : ℝ)) ^ 3 * (x ^ β) ^ 2 *
      (((N * q : ℕ) : ℝ) ^ 2 * x ^ (-D₁)) + 2 * (2 * x ^ (1 / 100 : ℝ)) ^ 2 * (x ^ β) ^ 2 *
        (1 - ((2 * x ^ (1 / 100 : ℝ)) ^ 4)⁻¹ / 2) ^ n) ≤ x ^ (-Ds) := by
    set θ := (1 - ((2 * x ^ (1 / 100 : ℝ)) ^ 4)⁻¹ / 2) ^ n
    have hn1 : (n : ℝ) ≤ x ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have e1 : (x ^ β) ^ 2 * (x ^ β) ^ 2 = x ^ (4 * β) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    have e2 : (x ^ (1 / 100 : ℝ)) ^ 3 = x ^ (3 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    have e3 : (x ^ (1 / 100 : ℝ)) ^ 2 = x ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    have p1 : 64 * (x ^ β) ^ 2 * (10 * n * (2 * x ^ (1 / 100 : ℝ)) ^ 3 * (x ^ β) ^ 2 *
        (((N * q : ℕ) : ℝ) ^ 2 * x ^ (-D₁))) ≤ x ^ (-Ds) / 2 := by
      calc _ = 64 * 10 * 8 * (n * x ^ (3 / 100 : ℝ) * x ^ (4 * β) *
            (((N * q : ℕ) : ℝ) ^ 2 * x ^ (-D₁))) := by
            rw [mul_pow, e2, ← e1]
            ring
        _ ≤ 64 * 10 * 8 * (x ^ (1 / 4 : ℝ) * x ^ (3 / 100 : ℝ) * x ^ (4 * β) *
            x ^ (-(4 * β + Ds + 21))) := by
            gcongr
        _ = 64 * 10 * 8 * (x ^ (-Ds) * x ^ (-(518 / 25) : ℝ)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0,
              ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ 64 * 10 * 8 * (x ^ (-Ds) * x ^ (-(20 : ℝ))) := by
            have := Real.rpow_le_rpow_of_exponent_le hx1
              (by norm_num : (-(518 / 25) : ℝ) ≤ -(20 : ℝ))
            gcongr
        _ ≤ _ := by
            have : 0 < x ^ (-Ds) := by positivity
            nlinarith
    have p2 : 64 * (x ^ β) ^ 2 * (2 * (2 * x ^ (1 / 100 : ℝ)) ^ 2 * (x ^ β) ^ 2 * θ) ≤
        x ^ (-Ds) / 2 := by
      calc _ = 64 * 2 * 4 * (x ^ (4 * β) * x ^ (1 / 50 : ℝ) * θ) := by
            rw [mul_pow, e3, ← e1]
            ring
        _ = x ^ (-Ds) * (64 * 2 * 4 * (x ^ (4 * β + Ds + 1 / 50) * θ)) := by
            have : x ^ (4 * β) * x ^ (1 / 50 : ℝ) = x ^ (-Ds) * x ^ (4 * β + Ds + 1 / 50) := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
              congr 1
              ring
            rw [this]
            ring
        _ ≤ x ^ (-Ds) * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    rw [mul_add]
    linarith
  exact ⟨hdet.1.trans hfin, hdet.2.trans hfin⟩

/-! ### Measurability, averages and singular pencils -/

section Prob

private theorem strip_meas_det {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (hM : ∀ i j, Measurable fun w => M w i j) :
    Measurable fun w => (M w).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

private theorem strip_meas_res {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l]
    (v a : α → Site l → ℝ) (E : ℝ) (hv : ∀ x, Measurable fun w => v w x)
    (ha : ∀ x, Measurable fun w => a w x) (x y : Site l) :
    Measurable fun w => scatResolvent (torusHam l (v w)) (a w) E 0 x y := by
  have hA : ∀ i j, Measurable fun w => scatArg (torusHam l (v w)) (a w) E 0 i j := fun i j => by
    simp only [strip_arg_eq, Matrix.add_apply]
    refine measurable_const.add ?_
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      exact (Complex.measurable_ofReal.comp ((hv i).sub measurable_const)).sub
        ((Complex.measurable_ofReal.comp (ha i)).const_mul _)
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact measurable_const
  simp only [scatResolvent_eq, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine (strip_meas_det _ hA).inv.mul (strip_meas_det _ fun i j => ?_)
  by_cases h : i = y
  · simp only [Matrix.updateRow_apply, ite_eq_left h]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, ite_eq_right h]
    exact hA i j

/-- A bounded function that is small off a set of small measure has a small mean. -/
private theorem strip_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {η M ρ : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hf : ∀ w, f w ≤ M) {B : Set α} (hB : μ.real B ≤ ρ) (h : ∀ w ∉ B, f w ≤ η) :
    ∫ w, f w ∂μ ≤ η + M * ρ := by
  have hρ : 0 ≤ ρ := measureReal_nonneg.trans hB
  by_cases hi : Integrable f μ
  · set B' := toMeasurable μ B
    have hm : MeasurableSet B' := measurableSet_toMeasurable μ B
    have hg : Integrable (fun w => η + B'.indicator (fun _ => M) w) μ :=
      (integrable_const _).add ((integrable_const _).indicator hm)
    refine (integral_mono hi hg fun w => ?_).trans ?_
    · by_cases hw : w ∈ B'
      · simp only [Set.indicator_of_mem hw]
        linarith [hf w]
      · simp only [Set.indicator_of_notMem hw, add_zero]
        exact h w fun hw' => hw (subset_toMeasurable μ B hw')
    · rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
        integral_indicator_const _ hm]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have : μ.real B' = μ.real B := by
        simp only [Measure.real, B', measure_toMeasurable]
      rw [this, mul_comm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hM)
  · rw [integral_undef hi]
    positivity

/-- The measure of a preimage is at most the measure under the law of the image. -/
private theorem strip_preimage_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν] {f : α → β} (hf : Measurable f)
    (h : μ.map f = ν) (S : Set β) : μ.real (f ⁻¹' S) ≤ ν.real S := by
  refine ENNReal.toReal_mono (measure_ne_top ν S) ?_
  rw [← h]
  exact Measure.le_map_apply hf.aemeasurable S

/-- A set all of whose sections have measure at most `c` has measure at most `c`. -/
private theorem strip_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [SFinite ν] {S : Set (α × β)}
    (hS : MeasurableSet S) {c : ℝ≥0∞} (h : ∀ x, ν (Prod.mk x ⁻¹' S) ≤ c) : μ.prod ν S ≤ c := by
  rw [Measure.prod_apply hS]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- A singular pencil has a large inverse after a small strength is added at every site. -/
private theorem strip_singular {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H)
    {a : Site l → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) {L : ℝ} (hL : 0 < L)
    (h : ¬ IsUnit (scatArg H a E 0).det) :
    L < ‖scatResolvent H (a + fun _ => (2 * L)⁻¹) E 0‖ := by
  have hε : 0 < (2 * L)⁻¹ := by positivity
  have hA : scatArg H (a + fun _ => (2 * L)⁻¹) E 0 = scatArg H a E (2 * L)⁻¹ := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [scatArg]
      ring
    · simp [scatArg, hxy]
  have hu := scatArg_isUnit hH ha E hε
  rw [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨u, hu0, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  set M : Matrix (Site l) (Site l) ℂ := vecMulVec u (star u) with hM
  have hM0 : M ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, u x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu0 (funext hc)
    intro h0
    have := congrFun (congrFun h0 x) x
    simp [hM, vecMulVec_apply, hx] at this
  have h1 : scatArg H a E (2 * L)⁻¹ = scatArg H a E 0 - (Complex.I * ((2 * L)⁻¹ : ℝ)) • 1 := by
    simp [scatArg]
  have h2 : scatArg H a E 0 * M = 0 := by
    rw [hM, Matrix.mul_vecMulVec, hAu, zero_vecMulVec]
  rw [scatResolvent_eq, hA]
  set G := (scatArg H a E (2 * L)⁻¹)⁻¹
  have h3 : M = -(Complex.I * ((2 * L)⁻¹ : ℝ)) • (G * M) := by
    calc M = G * (scatArg H a E (2 * L)⁻¹ * M) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by
        rw [h1, Matrix.sub_mul, h2, zero_sub, Matrix.smul_mul, Matrix.one_mul, ← neg_smul,
          Matrix.mul_smul]
  have h4 : ‖M‖ ≤ (2 * L)⁻¹ * (‖G‖ * ‖M‖) := by
    conv_lhs => rw [h3]
    rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hε.le
  have h5 : 0 < ‖M‖ := norm_pos_iff.2 hM0
  have h6 : 1 ≤ (2 * L)⁻¹ * ‖G‖ := by
    rw [← mul_assoc] at h4
    by_contra hc
    push Not at hc
    nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h6
  linarith

/-- The probability that a pencil is singular or has inverse above `L`, from the bound on the
inverse with every constant strength added. -/
private theorem strip_bad_cap {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {l : ℕ} [NeZero l] (v a : α → Site l → ℝ) (E : ℝ)
    (ha : ∀ w x, 0 ≤ a w x) {L ρ : ℝ} (hL : 0 < L)
    (h : ∀ c : ℝ, 0 ≤ c →
      μ.real {w | L < ‖scatResolvent (torusHam l (v w)) (a w + fun _ => c) E 0‖} ≤ ρ) :
    μ.real {w | ¬ (IsUnit (scatArg (torusHam l (v w)) (a w) E 0).det ∧
      ‖scatResolvent (torusHam l (v w)) (a w) E 0‖ ≤ L)} ≤ 2 * ρ := by
  have hsub : {w | ¬ (IsUnit (scatArg (torusHam l (v w)) (a w) E 0).det ∧
      ‖scatResolvent (torusHam l (v w)) (a w) E 0‖ ≤ L)} ⊆
      {w | L < ‖scatResolvent (torusHam l (v w)) (a w + fun _ => (2 * L)⁻¹) E 0‖} ∪
        {w | L < ‖scatResolvent (torusHam l (v w)) (a w + fun _ => 0) E 0‖} := fun w hw => by
    by_cases hu : IsUnit (scatArg (torusHam l (v w)) (a w) E 0).det
    · right
      have h0 : (a w + fun _ => (0 : ℝ)) = a w := by funext x; simp
      change L < ‖scatResolvent (torusHam l (v w)) (a w + fun _ => 0) E 0‖
      rw [h0]
      by_contra hc
      exact hw ⟨hu, not_lt.1 hc⟩
    · left
      exact strip_singular (strip_ham_symm _) (ha w) E hL hu
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [h (2 * L)⁻¹ (by positivity), h 0 le_rfl]

/-- The distant entries of an inverse are bounded by those of the inverse with two added unit
probes. -/
private theorem strip_probe_entry {l : ℕ} [NeZero l] {v a : Site l → ℝ} (ha : ∀ x, 0 ≤ a x)
    (E : ℝ) {x y : Site l} (hxy : x ≠ y) {B : ℝ} (hB1 : 1 ≤ B)
    (hu : IsUnit (scatArg (torusHam l v) a E 0).det)
    (hB : ‖scatResolvent (torusHam l v) a E 0‖ ≤ B) :
    ‖scatResolvent (torusHam l v) a E 0 x y‖ ≤ 5 * B ^ 2 *
      ‖scatResolvent (torusHam l v) (a + Pi.single x 1 + Pi.single y 1) E 0 x y‖ := by
  have hs : ∀ z w : Site l, 0 ≤ (Pi.single z (1 : ℝ) : Site l → ℝ) w := fun z w => by
    by_cases h : w = z
    · subst h; simp
    · simp [h]
  have hu' : IsUnit (scatArg (torusHam l v) (a + Pi.single x 1 + Pi.single y 1) E 0).det := by
    refine strip_unit_change (v₀ := v) (a₀ := a) E
      (fun z => add_nonneg (add_nonneg (ha z) (hs x z)) (hs y z)) (fun z => ?_) hu
    by_cases h1 : z = x
    · subst h1
      left
      simp only [Pi.add_apply, Pi.single_eq_same]
      linarith [ha z, hs y z]
    · by_cases h2 : z = y
      · subst h2
        left
        simp only [Pi.add_apply, Pi.single_eq_same]
        linarith [ha z, hs x z]
      · right
        simp [h1, h2]
  have hdiag : scatArg (torusHam l v) (a + Pi.single x 1 + Pi.single y 1) E 0 =
      scatArg (torusHam l v) a E 0 - Complex.I • (Matrix.single x x 1 + Matrix.single y y 1) := by
    rw [strip_arg_eq, strip_arg_eq]
    ext i j
    by_cases h : i = j
    · subst h
      by_cases h1 : i = x
      · subst h1
        simp [hxy, Ne.symm hxy]
        ring
      · by_cases h2 : i = y
        · subst h2
          simp [h1, Ne.symm h1]
          ring
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · have h1 : ∀ c : ℂ, Matrix.single x x c i j = 0 := fun c => by
        rw [Matrix.single_apply, ite_eq_right]
        exact fun h' => h (h'.1.symm.trans h'.2)
      have h2 : ∀ c : ℂ, Matrix.single y y c i j = 0 := fun c => by
        rw [Matrix.single_apply, ite_eq_right]
        exact fun h' => h (h'.1.symm.trans h'.2)
      simp [h, h1, h2]
  rw [scatResolvent_eq] at hB ⊢
  rw [scatResolvent_eq]
  set A := scatArg (torusHam l v) a E 0
  set A' := scatArg (torusHam l v) (a + Pi.single x 1 + Pi.single y 1) E 0
  have hres : A'⁻¹ = A⁻¹ + Complex.I • (A'⁻¹ * (Matrix.single x x 1 + Matrix.single y y 1) *
      A⁻¹) := by
    have h1 : A'⁻¹ * A' = 1 := Matrix.nonsing_inv_mul _ hu'
    have h2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    calc A'⁻¹ = A'⁻¹ * (A * A⁻¹) := by rw [h2, Matrix.mul_one]
      _ = A'⁻¹ * (A' + Complex.I • (Matrix.single x x 1 + Matrix.single y y 1)) * A⁻¹ := by
        rw [hdiag, sub_add_cancel, Matrix.mul_assoc]
      _ = _ := by
        rw [Matrix.mul_add, Matrix.add_mul, h1, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hent : ∀ w, A'⁻¹ x w = A⁻¹ x w + Complex.I * (A'⁻¹ x x * A⁻¹ x w + A'⁻¹ x y * A⁻¹ y w) :=
    fun w => by
    conv_lhs => rw [hres]
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply]
    congr 2
    rw [← Finset.sum_subset (Finset.subset_univ {x, y}) fun z _ hz => ?_, Finset.sum_pair hxy]
    · simp [Matrix.add_mul, Matrix.single_mul_apply_of_ne, hxy, Ne.symm hxy]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [Matrix.add_mul, Matrix.single_mul_apply_of_ne, hz.1, hz.2]
  have hx := hent x
  have hy := hent y
  have key : A⁻¹ x y = A'⁻¹ x y * ((1 - Complex.I * A⁻¹ y y) * (1 - Complex.I * A⁻¹ x x) +
      A⁻¹ y x * A⁻¹ x y) := by
    linear_combination (-(Complex.I * A⁻¹ x y)) * hx - (1 - Complex.I * A⁻¹ x x) * hy +
      (-(A'⁻¹ x y * A⁻¹ y x * A⁻¹ x y)) * Complex.I_mul_I
  have hb : ∀ z w, ‖A⁻¹ z w‖ ≤ B := fun z w => (strip_entry_le _ z w).trans hB
  have h1 : ∀ z, ‖1 - Complex.I * A⁻¹ z z‖ ≤ 2 * B := fun z => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, one_mul]
    linarith [hb z z]
  conv_lhs => rw [key]
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul, norm_mul]
  have h2 := mul_le_mul (h1 y) (h1 x) (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul (hb y x) (hb x y) (norm_nonneg _) (by positivity)
  nlinarith

/-- A scattering entry off the diagonal. -/
private theorem strip_scat_entry {l : ℕ} [NeZero l] (H : Matrix (Site l) (Site l) ℝ)
    (a : Site l → ℝ) (E : ℝ) (x y : Site l) : scatMatrix H a E 0 x y =
      (if x = y then 1 else 0) + 2 * Complex.I * (((Real.sqrt (a x) : ℝ) : ℂ) *
        scatResolvent H a E 0 x y * ((Real.sqrt (a y) : ℝ) : ℂ)) := by
  simp only [scatMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul, Matrix.one_apply]

/-- The scattering matrix has entries at most one, also when the pencil is singular. -/
private theorem strip_scat_le {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℝ} (hH : Hᵀ = H)
    {a : Site l → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (x y : Site l) :
    ‖scatMatrix H a E 0 x y‖ ≤ 1 := by
  by_cases hu : IsUnit (scatArg H a E 0).det
  · exact entry_norm_bound_of_unitary (scatMatrix_mem_unitaryGroup hH ha E hu) x y
  · have hG : scatResolvent H a E 0 = 0 := by
      rw [scatResolvent_eq]
      exact Matrix.nonsing_inv_apply_not_isUnit _ hu
    rw [strip_scat_entry, hG]
    split_ifs <;> simp

end Prob

/-! ### Clocks and shifts of one tile -/

section OneTile

private theorem strip_piece_neg {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (A : ℝ) (b : ℝ≥0) :
    (shiftLaw χ A b).map Neg.neg = shiftLaw χ A b := by
  obtain ⟨C, hC⟩ := hχ.2.1
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (χ (y / A)) :=
    ENNReal.measurable_ofReal.comp (hC.continuous.measurable.comp (measurable_id.div_const A))
  have hwd : ∀ (μ : Measure ℝ) (g : ℝ → ℝ≥0∞), Measurable g →
      (μ.withDensity fun x => g (-x)).map Neg.neg = (μ.map Neg.neg).withDensity g := by
    intro μ g hg
    ext S hS
    rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS),
      withDensity_apply _ hS, setLIntegral_map hS hg measurable_neg]
  have hc : (cauchyMeasure 0 b).map Neg.neg = cauchyMeasure 0 b := by
    by_cases hb : b = 0
    · subst hb
      rw [cauchyMeasure_zero_scale, Measure.map_dirac' measurable_neg, neg_zero]
    · rw [cauchyMeasure_of_scale_ne_zero 0 hb]
      have h : cauchyPDF 0 b = fun x => cauchyPDF 0 b (-x) := by
        funext x
        simp [cauchyPDF, cauchyPDFReal]
      conv_lhs => rw [h]
      rw [hwd volume _ (measurable_cauchyPDF 0 b),
        (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
  have hw : (fun y => ENNReal.ofReal (χ (y / A))) = fun y => ENNReal.ofReal (χ (-y / A)) := by
    funext y
    rw [neg_div, hχ.1]
  have hmap : ((cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A))).map Neg.neg
      = (cauchyMeasure 0 b).withDensity fun y => ENNReal.ofReal (χ (y / A)) := by
    conv_lhs => rw [hw]
    rw [hwd _ (fun y => ENNReal.ofReal (χ (y / A))) hm, hc]
  unfold shiftLaw
  simp only
  rw [Measure.map_smul _ measurable_neg.aemeasurable, hmap]

/-- Every partial sum of the shifts of one contact has at most twice the tail of the full sum. -/
private theorem strip_partial_tail {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) {A σ τ R : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hA : 4 * σ ≤ A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR : 0 ≤ R)
    (F : Finset (Option (Fin n))) :
    (Measure.pi fun k : Option (Fin n) => shiftLaw χ A
      (k.elim (σ * τ) fun _ => σ * copyBeta τ n).toNNReal).real {u | R < |∑ k ∈ F, u k|} ≤
      4 * Real.exp (-(R / A) + 0.51 * σ / A) := by
  have hp := fun c => masked_shift_prob hχ A c
  set b : Option (Fin n) → ℝ≥0 := fun k =>
    (k.elim (σ * τ) fun _ => σ * copyBeta τ n).toNNReal with hb
  set ρ := Measure.pi fun k : Option (Fin n) => shiftLaw χ A (b k) with hρ
  have : IsProbabilityMeasure ρ := by infer_instance
  have htail := totalShift_tail hχ hσ hA hτ hτ1 hn hR
  have hS : MeasurableSet {y : ℝ | R < |y|} := measurableSet_lt measurable_const measurable_norm
  have hsm : Measurable fun u : Option (Fin n) → ℝ => ∑ k, u k := by fun_prop
  have h1 : ρ.real {u | R < |∑ k, u k|} ≤ 2 * Real.exp (-(R / A) + 0.51 * σ / A) := by
    refine le_trans (le_of_eq ?_) htail
    unfold totalShift
    rw [map_measureReal_apply hsm hS]
    rfl
  -- the sign change off `F`
  set g : (Option (Fin n) → ℝ) → Option (Fin n) → ℝ := fun u k => if k ∈ F then u k else -u k
    with hg
  have hgm : Measurable g := Measurable.of_eval fun k => by
    by_cases hk : k ∈ F
    · simp only [hg, ite_eq_left hk]
      exact measurable_pi_apply k
    · simp only [hg, ite_eq_right hk]
      exact (measurable_pi_apply k).neg
  have hgp : ρ.map g = ρ := by
    refine (measurePreserving_pi (fun k => shiftLaw χ A (b k)) (fun k => shiftLaw χ A (b k))
      (f := fun k y => if k ∈ F then y else -y) fun k => ?_).map_eq
    by_cases hk : k ∈ F
    · simp only [ite_eq_left hk]
      exact MeasurePreserving.id _
    · simp only [ite_eq_right hk]
      exact ⟨measurable_neg, strip_piece_neg hχ A _⟩
  have hsub : {u : Option (Fin n) → ℝ | R < |∑ k ∈ F, u k|} ⊆
      {u | R < |∑ k, u k|} ∪ g ⁻¹' {u | R < |∑ k, u k|} := fun u hu => by
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_lt] at hc
    have h2 : (∑ k, u k) + ∑ k, g u k = 2 * ∑ k ∈ F, u k := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not
        Finset.univ (· ∈ F)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter fun k => k ∉ F), add_zero,
        Finset.filter_univ_mem]
      · exact Finset.sum_congr rfl fun k hk => by simp only [hg, ite_eq_left hk]; ring
      · intro k hk
        simp only [hg, ite_eq_right (Finset.mem_filter.1 hk).2]
        ring
    have h3 := abs_add_le (∑ k, u k) (∑ k, g u k)
    rw [h2, abs_mul, abs_two] at h3
    have h4 : R < |∑ k ∈ F, u k| := hu
    linarith [hc.1, hc.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [strip_preimage_le hgm hgp {u | R < |∑ k, u k|}]

private theorem strip_exp_tail {θ : ℝ} (hθ : 0 ≤ θ) :
    (expMeasure 1).real {y | θ < y} = Real.exp (-θ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := cdf_eq_real (expMeasure 1) θ
  rw [cdf_expMeasure_eq one_pos, ite_eq_left hθ, one_mul] at h
  have h1 : {y : ℝ | θ < y} = (Set.Iic θ)ᶜ := by
    ext y
    simp
  rw [h1, probReal_compl_eq_one_sub measurableSet_Iic, ← h]
  ring

/-- At least half the expected number of clocks survive a fixed time. -/
private theorem strip_clocks {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n => expMeasure 1).real
      {κ | ((Finset.univ.filter fun k => θ < κ k).card : ℝ) < n * Real.exp (-θ) / 2} ≤
      4 * Real.exp (2 * θ) / n := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set S : Set ℝ := {y | θ < y} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_id
  set f : ℝ → ℝ := S.indicator fun _ => 1 with hf
  have hfm : Measurable f := measurable_const.indicator hSm
  have hf1 : ∀ y, ‖f y‖ ≤ 1 := fun y => by
    by_cases hy : y ∈ S
    · simp [hf, Set.indicator_of_mem hy]
    · simp [hf, Set.indicator_of_notMem hy]
  have hL : MemLp f 2 (expMeasure 1) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf1)
  set μ := Measure.pi fun _ : Fin n => expMeasure 1 with hμ
  set X : (Fin n → ℝ) → ℝ := ∑ k, fun κ => f (κ k) with hX
  have hLk : ∀ k : Fin n, MemLp (fun κ : Fin n → ℝ => f (κ k)) 2 μ := fun k =>
    MemLp.of_bound (hfm.comp (measurable_pi_apply k)).aestronglyMeasurable 1
      (ae_of_all _ fun κ => hf1 _)
  have hXL : MemLp X 2 μ := memLp_finsetSum' _ fun k _ => hLk k
  have hcard : ∀ κ, X κ = ((Finset.univ.filter fun k => θ < κ k).card : ℝ) := fun κ => by
    rw [hX, Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : θ < κ k
    · rw [hf, Set.indicator_of_mem (show κ k ∈ S from h), ite_eq_left h, Nat.cast_one]
    · rw [hf, Set.indicator_of_notMem (show κ k ∉ S from h), ite_eq_right h, Nat.cast_zero]
  have hmean : ∫ κ, X κ ∂μ = n * Real.exp (-θ) := by
    have h1 : ∀ k : Fin n, ∫ κ, f (κ k) ∂μ = Real.exp (-θ) := fun k => by
      rw [← strip_exp_tail hθ, ← hS]
      have h3 : ∫ κ, f (κ k) ∂μ = ∫ y, f y ∂expMeasure 1 := by
        rw [← (measurePreserving_eval (fun _ : Fin n => expMeasure 1) k).map_eq,
          integral_map (measurable_pi_apply k).aemeasurable hfm.aestronglyMeasurable]
      rw [h3, hf, integral_indicator_const _ hSm, smul_eq_mul, mul_one]
    simp only [hX, Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (hLk k).integrable one_le_two]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar : Var[X; μ] ≤ n := by
    rw [hX, hμ, variance_sum_pi fun _ => hL]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
    refine (variance_le_expectation_sq hfm.aestronglyMeasurable).trans ?_
    have h1 : ∫ y, (f ^ 2) y ∂expMeasure 1 ≤ ∫ _, (1 : ℝ) ∂expMeasure 1 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun y => ?_)
      have := hf1 y
      rw [Real.norm_eq_abs] at this
      exact (sq_le_one_iff_abs_le_one _).2 this
    simpa using h1
  have hc : 0 < n * Real.exp (-θ) / 2 := by positivity
  have hcheb := meas_ge_le_variance_div_sq hXL hc
  have hsub : {κ : Fin n → ℝ | ((Finset.univ.filter fun k => θ < κ k).card : ℝ) <
      n * Real.exp (-θ) / 2} ⊆ {κ | n * Real.exp (-θ) / 2 ≤ |X κ - ∫ x, X x ∂μ|} := fun κ hκ => by
    simp only [Set.mem_ofPred_eq] at hκ ⊢
    rw [hmean, hcard, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have h1 : μ.real {κ : Fin n → ℝ | ((Finset.univ.filter fun k => θ < κ k).card : ℝ) <
      n * Real.exp (-θ) / 2} ≤ Var[X; μ] / (n * Real.exp (-θ) / 2) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      ((measure_mono hsub).trans hcheb)
  refine h1.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq ?_)
  have h2 : Real.exp (2 * θ) * Real.exp (-θ) ^ 2 = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    simp
  have h3 : Real.exp (-θ) ≠ 0 := (Real.exp_pos _).ne'
  generalize Real.exp (2 * θ) = u at h2 ⊢
  generalize Real.exp (-θ) = v at h2 h3 ⊢
  field_simp
  linear_combination (-4) * h2

variable {b q n : ℕ} [NeZero b] [NeZero q] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ} {t : Tile b q}
  {ν : Measure ℝ}

private theorem strip_full_prob (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    IsProbabilityMeasure (fullTile χ s A τ t ν n) := by
  have := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun c => masked_shift_prob hχ A c
  unfold fullTile
  infer_instance

/-- Without the second alternative no tile has the status `2`. -/
private theorem strip_status (h : t.IsTileLaw s) (hp : s.p' = 0) :
    (t.law s ν) {w | w.1 = 2} = 0 := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have hS : {w : t.Sample | w.1 = 2} = {(2 : Fin 3)} ×ˢ Set.univ := by
    ext w
    simp
  have hd : ∀ i : Fin 3, i ≠ 2 → Measure.dirac i {(2 : Fin 3)} = 0 := fun i hi => by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem (by simpa)]
  have : IsProbabilityMeasure t.present := ⟨h.mass⟩
  have : IsFiniteMeasure ((tileGauss (b * q)).withDensity (t.absent s ν)) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_)
    refine (lintegral_mono fun x => (tsub_le_self : t.absent s ν x ≤ 1)).trans ?_
    simp
  have : IsFiniteMeasure (ENNReal.ofReal s.p • t.present) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [hS, Tile.law, hp, ENNReal.ofReal_zero, zero_smul, Measure.prod_zero, add_zero,
    add_apply, Measure.prod_prod, Measure.prod_prod, hd 1 (by decide), hd 0 (by decide)]
  simp

/-- Outside a small set the shift of one tile at a fixed time is at most `R`, at least half the
expected number of pieces survive, and the tile has no contact of the second alternative. -/
private theorem strip_tile_bad (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hp : s.p' = 0) (hA : 4 * s.p ≤ A)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR0 : 0 ≤ s.R) {θ : ℝ} (hθ : 0 ≤ θ) :
    (fullTile χ s A τ t ν n).real {ω | ω.1.1 = 2 ∨
      s.R < |∑ k, if ω.2.1 k ≤ θ then ω.2.2 (some k) else 0| ∨
      ((Finset.univ.filter fun k => θ < ω.2.1 k).card : ℝ) < n * Real.exp (-θ) / 2} ≤
      4 * Real.exp (-(s.R / A) + 0.51 * s.p / A) + 4 * Real.exp (2 * θ) / n := by
  have hprob := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun c => masked_shift_prob hχ A c
  have hprob' := strip_full_prob (A := A) (τ := τ) (n := n) hχ h hν hR
  set μ := fullTile χ s A τ t ν n with hμ
  set c := 4 * Real.exp (-(s.R / A) + 0.51 * s.p / A) with hc
  have h1 : μ.real {ω | ω.1.1 = 2} = 0 := by
    have : {ω : FullSample t n | ω.1.1 = 2} = {w : t.Sample | w.1 = 2} ×ˢ Set.univ := by
      ext ω
      simp
    rw [hμ, fullTile, Measure.real, this, Measure.prod_prod, strip_status h hp, zero_mul,
      ENNReal.toReal_zero]
  have hk : ∀ k, Measurable fun ω : FullSample t n => ω.2.1 k := fun k =>
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hu : ∀ k, Measurable fun ω : FullSample t n => ω.2.2 k := fun k =>
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hSm : MeasurableSet {ω : FullSample t n |
      s.R < |∑ k, if ω.2.1 k ≤ θ then ω.2.2 (some k) else 0|} :=
    measurableSet_lt measurable_const (Measurable.norm (Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_le (hk k) measurable_const) (hu _) measurable_const))
  have h2 : μ.real {ω | s.R < |∑ k, if ω.2.1 k ≤ θ then ω.2.2 (some k) else 0|} ≤ c := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine strip_prod_le hSm fun w => ?_
    refine strip_prod_le (measurable_prodMk_left hSm) fun κ => ?_
    have hF := strip_partial_tail hχ h.p_pos hA hτ hτ1 hn hR0
      ((Finset.univ.filter fun k : Fin n => κ k ≤ θ).map Function.Embedding.some)
    rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)] at hF
    refine le_trans (le_of_eq ?_) hF
    congr 1
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.sum_map, Finset.sum_filter,
      Function.Embedding.some_apply]
  have h3 : μ.real {ω | ((Finset.univ.filter fun k => θ < ω.2.1 k).card : ℝ) <
      n * Real.exp (-θ) / 2} ≤ 4 * Real.exp (2 * θ) / n := by
    have hm : μ.map (fun ω => ω.2.1) = Measure.pi fun _ : Fin n => expMeasure 1 := by
      have e : (fun ω : FullSample t n => ω.2.1) = Prod.fst ∘ Prod.snd := rfl
      rw [e, ← Measure.map_map measurable_fst measurable_snd, hμ, fullTile, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    exact (strip_preimage_le (measurable_fst.comp measurable_snd) hm _).trans (strip_clocks hθ hn)
  have hsub : {ω : FullSample t n | ω.1.1 = 2 ∨
      s.R < |∑ k, if ω.2.1 k ≤ θ then ω.2.2 (some k) else 0| ∨
      ((Finset.univ.filter fun k => θ < ω.2.1 k).card : ℝ) < n * Real.exp (-θ) / 2} ⊆
      {ω | ω.1.1 = 2} ∪ ({ω | s.R < |∑ k, if ω.2.1 k ≤ θ then ω.2.2 (some k) else 0|} ∪
        {ω | ((Finset.univ.filter fun k => θ < ω.2.1 k).card : ℝ) < n * Real.exp (-θ) / 2}) :=
    fun ω hω => hω
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add le_rfl (measureReal_union_le _ _)).trans ?_
  rw [h1, zero_add]
  exact add_le_add h2 h3

end OneTile

/-! ### Samples of the full law -/

section Sample

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The samples to which Lemma 30 [lem:strip] applies at the time `T`: the time-zero inverse exists,
has norm at most `B` and entries at most `η` at distance `ℓ` units; no tile has a contact of the
second alternative; the shifts of the pieces closed by `T` sum to at most `R`; and at least half the
expected number of pieces survives. -/
structure strip_Good (s : TileScale) (t : Tile b q) (m : ℕ) [NeZero m] (T B ℓ η : ℝ)
    (ω : Site m → FullSample t n) : Prop where
  /-- The time-zero pencil is invertible. -/
  unit : IsUnit (scatArg (torusHam (b * m * q) (gluePot b q m s.M fun c => (ω c).1.2.2))
    (atCentres b q m (startStr s fun c => (ω c).1)) s.E 0).det
  /-- The bound (51.3) [eq:P78] on its inverse. -/
  norm : ‖scatResolvent (torusHam (b * m * q) (gluePot b q m s.M fun c => (ω c).1.2.2))
    (atCentres b q m (startStr s fun c => (ω c).1)) s.E 0‖ ≤ B
  /-- The distant entries (58.2) [eq:C42]. -/
  entry : ∀ x y : Site (b * m * q), ℓ ≤ unitDist x y →
    ‖scatResolvent (torusHam (b * m * q) (gluePot b q m s.M fun c => (ω c).1.2.2))
      (atCentres b q m (startStr s fun c => (ω c).1)) s.E 0 x y‖ ≤ η
  /-- No contact of the second alternative. -/
  status : ∀ c, (ω c).1.1 ≠ 2
  /-- The shifts of the pieces closed by the time `T`. -/
  shift : ∀ c, |∑ k, if (ω c).2.1 k ≤ T then (ω c).2.2 (some k) else 0| ≤ s.R
  /-- The surviving pieces. -/
  pieces : ∀ c, n * Real.exp (-T) / 2 ≤ ((Finset.univ.filter fun k => T < (ω c).2.1 k).card : ℝ)

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem strip_unitDist (x y : Site (b * m * q)) :
    unitDist x y = (Anderson2D.torusDist x y : ℝ) / q := rfl

private theorem strip_unitDist_sub (i x y : Site (b * m * q)) :
    |unitDist i x - unitDist i y| ≤ unitDist x y := by
  simp only [strip_unitDist]
  exact strip_dist_sub i x y q

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem strip_unitDist_self (x : Site (b * m * q)) : unitDist x x = 0 := by
  simp [strip_unitDist, Anderson2D.torusDist, Anderson2D.cyclicDist]

private theorem strip_of_pos (x : Site (b * m * q))
    (h : tilePos b q m x = tileCtr b q) : x = centreSite b q m (tileOf b q m x) := by
  have hc : b / 2 * q < b * q := Nat.mul_lt_mul_of_pos_right
    (Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two) (Nat.pos_of_neZero q)
  have key : ∀ u : ZMod (b * m * q),
      Fin.ofNat (b * q) u.val = Fin.ofNat (b * q) (b / 2 * q) →
      u = (((((u.val / (b * q) : ℕ) : ZMod m).val * (b * q) + b / 2 * q : ℕ)) :
        ZMod (b * m * q)) := fun u hu => by
    have h1 := congrArg Fin.val hu
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hc] at h1
    have h2 : u.val / (b * q) < m :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    rw [ZMod.val_natCast_of_lt h2, ← h1, Nat.div_add_mod', ZMod.natCast_zmod_val]
  exact Prod.ext (key _ (congrArg Prod.fst h)) (key _ (congrArg Prod.snd h))

/-- A site is at most `b` units from the centre of its tile. -/
private theorem strip_centre_dist (x : Site (b * m * q)) :
    unitDist x (centreSite b q m (tileOf b q m x)) ≤ b := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hc : b / 2 * q < b * q := Nat.mul_lt_mul_of_pos_right
    (Nat.div_lt_self (Nat.pos_of_neZero b) one_lt_two) (Nat.pos_of_neZero q)
  have hcast : ∀ u v : ℕ, u ≤ v → v ≤ u + b * q →
      Anderson2D.cyclicDist (u : ZMod (b * m * q)) (v : ZMod (b * m * q)) ≤ b * q ∧
      Anderson2D.cyclicDist (v : ZMod (b * m * q)) (u : ZMod (b * m * q)) ≤ b * q := by
    intro u v huv hv
    have h1 : ((v : ZMod (b * m * q)) - (u : ZMod (b * m * q))).val ≤ b * q := by
      rw [← Nat.cast_sub huv, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    exact ⟨(min_le_right _ _).trans h1, (min_le_left _ _).trans h1⟩
  have key : ∀ u : ZMod (b * m * q), Anderson2D.cyclicDist u
      (((((u.val / (b * q) : ℕ) : ZMod m).val * (b * q) + b / 2 * q : ℕ)) : ZMod (b * m * q)) ≤
        b * q := fun u => by
    have h2 : u.val / (b * q) < m :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt u) (by ring))
    rw [ZMod.val_natCast_of_lt h2]
    have h3 := Nat.div_add_mod' u.val (b * q)
    have h4 : u.val % (b * q) < b * q := Nat.mod_lt _ (by omega)
    set k := u.val / (b * q) * (b * q)
    have h5 : u = (u.val : ZMod (b * m * q)) := (ZMod.natCast_zmod_val u).symm
    rcases le_total u.val (k + b / 2 * q) with h | h
    · conv_lhs => rw [h5]
      exact (hcast _ _ h (by omega)).1
    · conv_lhs => rw [h5]
      exact (hcast _ _ h (by omega)).2
  have h : Anderson2D.torusDist x (centreSite b q m (tileOf b q m x)) ≤ b * q :=
    max_le (key x.1) (key x.2)
  rw [strip_unitDist, div_le_iff₀ hq]
  exact_mod_cast h

/-- `Retained` for a mask that keeps the tiles of the annulus at the time `T`. -/
private theorem strip_retained {T B ℓ η : ℝ} {ω : Site m → FullSample t n}
    (hω : strip_Good s t m T B ℓ η ω) (hp : 0 < s.p) (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hn : 1 ≤ n) {spec : Site (b * m * q) → ℝ} {Q : Finset (Site m)} {θ : Site m → ℝ}
    {i : Site (b * m * q)} {r₁ r₂ : ℝ}
    (hQ : ∀ c, r₁ ≤ unitDist i (centreSite b q m c) → unitDist i (centreSite b q m c) ≤ r₂ →
      c ∈ Q ∧ θ c = T)
    (hspec : ∀ x, r₁ ≤ unitDist i x → unitDist i x ≤ r₂ → spec x = 0) :
    Retained q i r₁ r₂ s.p T s.R (gluePot b q m s.M fun c => (ω c).1.2.2)
      (atCentres b q m (startStr s fun c => (ω c).1))
      (gluePot b q m s.M (fun c => (ω c).1.2.2) +
        atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c))
      (atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec) := by
  intro x hx1 hx2
  rw [← strip_unitDist] at hx1 hx2
  have hsp := hspec x hx1 hx2
  simp only [Pi.add_apply, hsp, add_zero]
  by_cases hx : tilePos b q m x = tileCtr b q
  · have hxc := strip_of_pos x hx
    set c := tileOf b q m x with hc
    obtain ⟨hcQ, hcT⟩ := hQ c (hxc ▸ hx1) (hxc ▸ hx2)
    have hat : ∀ f : Site m → ℝ, atCentres b q m f x = f c := fun f => by
      unfold atCentres
      rw [ite_eq_left hx]
    simp only [hat, hcQ, hcT, decide_true]
    by_cases h1 : (ω c).1.1 = 1
    · right
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      set N := ((Finset.univ.filter fun k => T < (ω c).2.1 k).card : ℝ) with hN
      have hN1 : n * Real.exp (-T) / 2 ≤ N := hω.pieces c
      have hN2 : N ≤ n := by
        rw [hN]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hs0 : startStr s (fun c => (ω c).1) c = s.p := by
        unfold startStr
        rw [ite_eq_left h1]
      have hs1 : fullShift true T (ω c) =
          ∑ k, if (ω c).2.1 k ≤ T then (ω c).2.2 (some k) else 0 := by
        unfold fullShift
        rw [ite_eq_left h1, ite_eq_left rfl]
      have hs2 : fullStr s τ true T (ω c) = s.p * (τ + (1 - τ) * (N / n)) := by
        unfold fullStr copyBeta
        rw [ite_eq_left h1, ite_eq_left rfl]
        ring
      have he1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have he0 := Real.exp_pos (-T)
      have hr1 : Real.exp (-T) / 2 ≤ N / n := by
        rw [le_div_iff₀ hn0]
        linarith
      have hr2 : N / n ≤ 1 := (div_le_one hn0).2 hN2
      have hτ' : 0 ≤ 1 - τ := by linarith
      refine ⟨hs0, ?_, ?_, ?_⟩
      · rw [hs1, add_sub_cancel_left]
        exact hω.shift c
      · rw [hs2, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        nlinarith [mul_le_mul_of_nonneg_left hr1 hτ']
      · rw [hs2]
        refine mul_le_of_le_one_right hp.le ?_
        nlinarith [mul_le_mul_of_nonneg_left hr2 hτ']
    · left
      have h2 := hω.status c
      have h0 : startStr s (fun c => (ω c).1) c = 0 := by
        unfold startStr
        rw [ite_eq_right h1, ite_eq_right h2]
      have h3 : fullShift true T (ω c) = 0 := by
        unfold fullShift
        rw [ite_eq_right h1]
      have h4 : fullStr s τ true T (ω c) = 0 := by
        unfold fullStr
        rw [ite_eq_right h1, ite_eq_right h2]
      exact ⟨h0, by rw [h3, add_zero], h4⟩
  · left
    have hat : ∀ f : Site m → ℝ, atCentres b q m f x = 0 := fun f => by
      unfold atCentres
      rw [ite_eq_right hx]
    simp only [hat, add_zero, and_self]

private theorem strip_fullStr_nonneg (h : t.IsTileLaw s) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (kept : Bool)
    (θ : ℝ) (ω : FullSample t n) : 0 ≤ fullStr s τ kept θ ω := by
  unfold fullStr copyBeta
  split_ifs
  · refine mul_nonneg h.p_pos.le (add_nonneg hτ (mul_nonneg ?_ (Nat.cast_nonneg _)))
    exact div_nonneg (sub_nonneg.2 hτ1) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact h.late_nonneg.2
  · exact le_rfl

private theorem strip_fullStr_le (h : t.IsTileLaw s) (hτ1 : τ ≤ 1) (kept : Bool)
    (θ : ℝ) {ω : FullSample t n} (hω : ω.1.1 ≠ 2) : fullStr s τ kept θ ω ≤ s.p := by
  unfold fullStr copyBeta
  rw [ite_eq_right hω]
  split_ifs
  · refine mul_le_of_le_one_right h.p_pos.le ?_
    set N := ((Finset.univ.filter fun k => θ < ω.2.1 k).card : ℝ) with hN
    have hN2 : N ≤ n := by
      rw [hN]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have h1 : (1 - τ) / n * N ≤ 1 - τ := by
      rw [div_mul_eq_mul_div]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by linarith)
        (mul_le_mul_of_nonneg_left hN2 (by linarith))
    linarith
  · exact h.p_pos.le
  · exact h.p_pos.le

omit [NeZero m] in
private theorem strip_atCentres_nonneg {f : Site m → ℝ} (hf : ∀ c, 0 ≤ f c)
    (x : Site (b * m * q)) : 0 ≤ atCentres b q m f x := by
  unfold atCentres
  split_ifs
  exacts [hf _, le_rfl]

omit [NeZero m] in
private theorem strip_startStr_nonneg (h : t.IsTileLaw s) (w : Site m → t.Sample) (c : Site m) :
    0 ≤ startStr s w c := by
  unfold startStr
  split_ifs
  exacts [h.p_pos.le, h.late_nonneg.2, le_rfl]

/-- The probability of a mark is at most one half, since the input density has mass one. -/
private theorem strip_p_le (h : t.IsTileLaw s) : s.p ≤ 1 / 2 := by
  have := h.prior
  have : IsProbabilityMeasure (tileGauss (b * q)) := by unfold tileGauss; infer_instance
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s.Λ := by
    rw [← h.mass, Tile.present, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono h.sup_dens).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have h2 : 1 ≤ s.Λ := by
    rw [← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff h.dens_nonneg.1).1 h1
  have h3 := mul_nonneg h.late_nonneg.1 h.dens_nonneg.2
  nlinarith [h.small, h.p_pos]

/-! ### Exceptional samples -/

/-- The law at time zero is the law of the first components. -/
private theorem strip_start_law (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) :
    (fullLaw χ s A τ t ν m n).map (fun ω c => (ω c).1) = startLaw s t ν m := by
  have := t.law_isProbability h hν hR
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have := fun c => masked_shift_prob hχ A c
  have h1 : (fullTile χ s A τ t ν n).map Prod.fst = t.law s ν := by
    rw [fullTile, Measure.map_fst_prod, measure_univ, one_smul]
  unfold fullLaw startLaw
  have h2 : IsProbabilityMeasure (fullTile χ s A τ t ν n) := strip_full_prob hχ h hν hR
  have h3 : ∀ _ : Site m, SigmaFinite ((fullTile χ s A τ t ν n).map Prod.fst) := fun _ => by
    rw [h1]
    infer_instance
  refine (Measure.pi_map_pi (μ := fun _ : Site m => fullTile χ s A τ t ν n)
    (f := fun _ => Prod.fst) fun _ => measurable_fst.aemeasurable).trans ?_
  simp only [h1]

omit [NeZero m] in
private theorem strip_meas_glue {Ω : Type*} [MeasurableSpace Ω] (M : ℝ)
    (f : Ω → Site m → TileField (b * q)) (hf : ∀ c, Measurable fun w => f w c)
    (x : Site (b * m * q)) : Measurable fun w => gluePot b q m M (f w) x :=
  ((measurable_pi_apply (tilePos b q m x)).comp (hf (tileOf b q m x))).div_const _

/-- The second moment of a distant entry with unit probes bounds the probability that the entry
without probes is large. -/
private theorem strip_entry_prob (h : t.IsTileLaw s) (hν : IsProbabilityMeasure ν)
    (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) {x y : Site (b * m * q)} (hxy : x ≠ y) {ρ κ : ℝ} (hκ : 0 < κ)
    (hρ : ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ ρ) :
    (startLaw s t ν m).real {w | κ ≤ ‖startProbe s t m x y w x y‖} ≤ ρ / κ ^ 2 := by
  have := t.law_isProbability h hν hR
  have hP : IsProbabilityMeasure (startLaw s t ν m) := by unfold startLaw; infer_instance
  have hs : ∀ z w : Site (b * m * q), 0 ≤ (Pi.single z (1 : ℝ) : Site (b * m * q) → ℝ) w :=
    fun z w => by
    by_cases h : w = z
    · subst h; simp
    · simp [h]
  have hstm : ∀ c, Measurable fun w : Site m → t.Sample => startStr s w c := fun c => by
    have hc : ∀ i : Fin 3, MeasurableSet {w : Site m → t.Sample | (w c).1 = i} := fun i =>
      (measurable_fst.comp (measurable_pi_apply c)) (measurableSet_singleton i)
    unfold startStr
    exact Measurable.ite (hc 1) measurable_const
      (Measurable.ite (hc 2) measurable_const measurable_const)
  have hm : Measurable fun w => startProbe s t m x y w x y := by
    unfold startProbe startHam
    refine strip_meas_res (fun w : Site m → t.Sample => gluePot b q m s.M fun c => (w c).2.2)
      (fun w => atCentres b q m (startStr s w) + Pi.single x 1 + Pi.single y 1) s.E
      (strip_meas_glue _ _ fun c => measurable_snd.comp (measurable_snd.comp
        (measurable_pi_apply c))) (fun z => ?_) x y
    exact ((masked_meas_atCentres _ hstm z).add measurable_const).add measurable_const
  have hle : ∀ w, ‖startProbe s t m x y w x y‖ ≤ 1 := fun w => by
    set a : Site (b * m * q) → ℝ := atCentres b q m (startStr s w) + Pi.single x 1 + Pi.single y 1
      with ha
    have h0 := strip_atCentres_nonneg (b := b) (q := q) (strip_startStr_nonneg h w)
    have ha0 : ∀ z, 0 ≤ a z := fun z => add_nonneg (add_nonneg (h0 z) (hs x z)) (hs y z)
    have hax : 1 ≤ Real.sqrt (a x) := Real.one_le_sqrt.2 (by
      simp only [ha, Pi.add_apply, Pi.single_eq_same]
      linarith [h0 x, hs y x])
    have hay : 1 ≤ Real.sqrt (a y) := Real.one_le_sqrt.2 (by
      simp only [ha, Pi.add_apply, Pi.single_eq_same]
      linarith [h0 y, hs x y])
    have h1 := strip_scat_le (strip_ham_symm (gluePot b q m s.M fun c => (w c).2.2)) ha0 s.E x y
    rw [strip_scat_entry, ite_eq_right hxy, zero_add] at h1
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h2 : ‖startProbe s t m x y w x y‖ ≤ Real.sqrt (a x) * ‖startProbe s t m x y w x y‖ *
        Real.sqrt (a y) := by
      have h3 := norm_nonneg (startProbe s t m x y w x y)
      calc _ ≤ Real.sqrt (a x) * ‖startProbe s t m x y w x y‖ := le_mul_of_one_le_left h3 hax
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hay
    have h4 : 2 * (Real.sqrt (a x) * ‖startProbe s t m x y w x y‖ * Real.sqrt (a y)) ≤ 1 := h1
    linarith [norm_nonneg (startProbe s t m x y w x y)]
  have hint : Integrable (fun w => ‖startProbe s t m x y w x y‖ ^ 2) (startLaw s t ν m) :=
    masked_integrable (hm.norm.pow_const 2) (C := 1) fun w => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hle w)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := startLaw s t ν m)
    (ae_of_all _ fun w => sq_nonneg ‖startProbe s t m x y w x y‖) hint (κ ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun w hw => ?_) (sq_nonneg κ))
    (hmk.trans hρ)
  exact pow_le_pow_left₀ hκ.le hw 2

/-- The probability of the samples to which Lemma 30 [lem:strip] does not apply (§58.4). -/
private theorem strip_bad_prob (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hp : s.p' = 0) (hA : 4 * s.p ≤ A)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n) (hR0 : 0 ≤ s.R) {T B ℓ η ρ C₁ : ℝ} (hT : 0 ≤ T)
    (hB : 1 ≤ B) (hℓ : 0 < ℓ) (hη : 0 < η) (hρ0 : 0 ≤ ρ)
    (hC₁ : ∀ spec : Site (b * m * q) → ℝ, (∀ x, 0 ≤ spec x) →
      (startLaw s t ν m).real {w | B < ‖scatResolvent (startHam s t m w)
        (atCentres b q m (startStr s w) + spec) s.E 0‖} ≤ C₁)
    (hρ : ∀ x y : Site (b * m * q), ℓ ≤ unitDist x y →
      ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ ρ) :
    (fullLaw χ s A τ t ν m n).real {ω | ¬ strip_Good s t m T B ℓ η ω} ≤
      2 * C₁ + ((b * m * q : ℕ) : ℝ) ^ 4 * (25 * B ^ 4 * ρ / η ^ 2) +
        (m : ℝ) ^ 2 * (4 * Real.exp (-(s.R / A) + 0.51 * s.p / A) + 4 * Real.exp (2 * T) / n) := by
  classical
  have hlawp := t.law_isProbability h hν hR
  have hP : IsProbabilityMeasure (startLaw s t ν m) := by unfold startLaw; infer_instance
  have hfull : IsProbabilityMeasure (fullTile χ s A τ t ν n) := strip_full_prob hχ h hν hR
  have hF : IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by unfold fullLaw; infer_instance
  set μ := fullLaw χ s A τ t ν m n with hμ
  have hmap := strip_start_law (A := A) (τ := τ) (m := m) (n := n) hχ h hν hR
  have hfst : Measurable fun (ω : Site m → FullSample t n) c => (ω c).1 :=
    Measurable.of_eval fun c => measurable_fst.comp (measurable_pi_apply c)
  set Cap : Set (Site m → t.Sample) := {w | ¬ (IsUnit (scatArg (torusHam (b * m * q)
      (gluePot b q m s.M fun c => (w c).2.2)) (atCentres b q m (startStr s w)) s.E 0).det ∧
    ‖scatResolvent (torusHam (b * m * q) (gluePot b q m s.M fun c => (w c).2.2))
      (atCentres b q m (startStr s w)) s.E 0‖ ≤ B)} with hCap
  set Ent : Site (b * m * q) × Site (b * m * q) → Set (Site m → t.Sample) := fun z =>
    if ℓ ≤ unitDist z.1 z.2 then {w | η / (5 * B ^ 2) ≤ ‖startProbe s t m z.1 z.2 w z.1 z.2‖}
    else ∅ with hEnt
  set Til : Site m → Set (Site m → FullSample t n) := fun c => Function.eval c ⁻¹'
    {ω : FullSample t n | ω.1.1 = 2 ∨
      s.R < |∑ k, if ω.2.1 k ≤ T then ω.2.2 (some k) else 0| ∨
      ((Finset.univ.filter fun k => T < ω.2.1 k).card : ℝ) < n * Real.exp (-T) / 2} with hTil
  have hsub : {ω : Site m → FullSample t n | ¬ strip_Good s t m T B ℓ η ω} ⊆
      ((fun ω c => (ω c).1) ⁻¹' (Cap ∪ ⋃ z ∈ Finset.univ, Ent z)) ∪ ⋃ c ∈ Finset.univ, Til c := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, not_or, not_exists] at hc
    obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
    have hc1' := not_not.1 hc1
    have hT' : ∀ c, (ω c).1.1 ≠ 2 ∧
        |∑ k, if (ω c).2.1 k ≤ T then (ω c).2.2 (some k) else 0| ≤ s.R ∧
        n * Real.exp (-T) / 2 ≤ ((Finset.univ.filter fun k => T < (ω c).2.1 k).card : ℝ) :=
      fun c => by
      have h1 := hc3 c (Finset.mem_univ c)
      simp only [hTil, Set.mem_preimage, Set.mem_ofPred_eq, Function.eval, not_or, not_lt] at h1
      exact h1
    refine hω ⟨hc1'.1, hc1'.2, fun x y hxy => ?_, fun c => (hT' c).1, fun c => (hT' c).2.1,
      fun c => (hT' c).2.2⟩
    have hne : x ≠ y := fun e => by
      rw [e, strip_unitDist_self] at hxy
      linarith
    have h1 := hc2 (x, y) (Finset.mem_univ _)
    simp only [hEnt, ite_eq_left hxy, Set.mem_ofPred_eq, not_le] at h1
    have h2 := strip_probe_entry (strip_atCentres_nonneg (b := b) (q := q)
      (strip_startStr_nonneg h fun c => (ω c).1)) s.E hne hB hc1'.1 hc1'.2
    refine h2.trans ?_
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [mul_comm]
    exact h1.le
  have hcapP : (startLaw s t ν m).real Cap ≤ 2 * C₁ :=
    strip_bad_cap (fun w : Site m → t.Sample => gluePot b q m s.M fun c => (w c).2.2)
      (fun w => atCentres b q m (startStr s w)) s.E
      (fun w => strip_atCentres_nonneg (strip_startStr_nonneg h w)) (by linarith)
      fun c hc => hC₁ (fun _ => c) fun _ => hc
  have hentP : ∀ z, (startLaw s t ν m).real (Ent z) ≤ 25 * B ^ 4 * ρ / η ^ 2 := fun z => by
    by_cases hz : ℓ ≤ unitDist z.1 z.2
    · simp only [hEnt, ite_eq_left hz]
      have hne : z.1 ≠ z.2 := fun e => by
        rw [e, strip_unitDist_self] at hz
        linarith
      refine (strip_entry_prob h hν hR hne (by positivity) (hρ _ _ hz)).trans_eq ?_
      field_simp
      ring
    · simp only [hEnt, ite_eq_right hz, measureReal_empty]
      positivity
  have htilP : ∀ c, μ.real (Til c) ≤
      4 * Real.exp (-(s.R / A) + 0.51 * s.p / A) + 4 * Real.exp (2 * T) / n := fun c =>
    (strip_preimage_le (measurable_pi_apply c)
      (measurePreserving_eval (fun _ : Site m => fullTile χ s A τ t ν n) c).map_eq _).trans
      (strip_tile_bad hχ h hν hR hp hA hτ hτ1 hn hR0 hT)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (strip_preimage_le hfst hmap _).trans ((measureReal_union_le _ _).trans
      (add_le_add hcapP ?_))
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ =>
      hentP z).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      show Fintype.card (Site (b * m * q)) = b * m * q * (b * m * q) by simp]
    push_cast
    ring
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun c _ =>
      htilP c).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show Fintype.card (Site m) = m * m by simp]
    push_cast
    ring

/-- The probability that a masked pencil is singular or has a large inverse. -/
private theorem strip_mask_prob (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec : ∀ x, 0 ≤ spec x) (Q : Finset (Site m))
    (θ : Site m → ℝ) {B C₂ : ℝ} (hB : 0 < B)
    (hC₂ : ∀ spec' : Site (b * m * q) → ℝ, (∀ x, 0 ≤ spec' x) →
      (fullLaw χ s A τ t ν m n).real {ω | B < ‖maskInv s τ t spec' Q θ ω‖} ≤ C₂) :
    (fullLaw χ s A τ t ν m n).real {ω | ¬ (IsUnit (scatArg (torusHam (b * m * q)
      (gluePot b q m s.M (fun c => (ω c).1.2.2) +
        atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)))
      (atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec) s.E 0).det ∧
      ‖maskInv s τ t spec Q θ ω‖ ≤ B)} ≤ 2 * C₂ := by
  have hfull : IsProbabilityMeasure (fullTile χ s A τ t ν n) := strip_full_prob hχ h hν hR
  have hF : IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by unfold fullLaw; infer_instance
  refine strip_bad_cap (fun ω : Site m → FullSample t n =>
      gluePot b q m s.M (fun c => (ω c).1.2.2) +
      atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c))
    (fun ω => atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec) s.E
    (fun ω x => add_nonneg (strip_atCentres_nonneg
      (fun c => strip_fullStr_nonneg h hτ hτ1 _ _ _) x) (hspec x)) hB fun c hc => ?_
  have h1 := hC₂ (spec + fun _ => c) fun x => add_nonneg (hspec x) hc
  unfold maskInv at h1
  simp only [add_assoc] at h1 ⊢
  exact h1

end Sample

/-! ### Scattering blocks of a masked sample -/

/-- Two systems that agree on `S`: their inverses, restricted to `S`, differ in a column of `T` by
the block of one of them next to the boundary of `S` (§58.4). -/
private theorem strip_compare {ι : Type*} [Fintype ι] [DecidableEq ι] {h : Matrix ι ι ℂ}
    (hh : ‖h‖ ≤ 4) {z z' : ι → ℂ} {G G' : Matrix ι ι ℂ} (hG : G * (h + diagonal z) = 1)
    (hG' : (h + diagonal z') * G' = 1) {S T R : Set ι} (hz : ∀ x ∈ S, z x = z' x)
    (hR : ∀ x y, h x y ≠ 0 → ¬(x ∈ S ↔ y ∈ S) → y ∈ R) {x y : ι} (hx : x ∈ S) (hy : y ∈ T)
    (hyS : y ∈ S) : ‖G' x y - G x y‖ ≤ ‖G‖ * 8 * ‖cutBlock R T G'‖ := by
  classical
  have h1 := congrFun (congrFun (strip_cut_identity hG hG' S hz) x) y
  set K := h * (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) -
    (diagonal fun x => if x ∈ S then (1 : ℂ) else 0) * h with hK
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal, ite_eq_left hx, ite_eq_left hyS, one_mul,
    mul_one] at h1
  have hKR : ∀ w v, v ∉ R → (G * K) w v = 0 := fun w v hv => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hK, strip_comm_apply]
    by_cases hS : (u ∈ S ↔ v ∈ S)
    · simp [hS]
    · by_cases huv : h u v = 0
      · simp [huv]
      · exact absurd (hR u v huv hS) hv
  have h2 : (G * K * G') x y = (G * K * cutBlock R T G') x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ R
    · unfold cutBlock
      rw [Matrix.of_apply, ite_eq_left ⟨hv, hy⟩]
    · rw [hKR x v hv, zero_mul, zero_mul]
  rw [h1, add_sub_cancel_right, h2]
  refine (strip_entry_le _ x y).trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (strip_comm_norm hh S) (norm_nonneg _))

section Blocks

variable {b q m n : ℕ} [NeZero b] [NeZero q] [NeZero m] {χ : ℝ → ℝ} {s : TileScale} {A τ : ℝ}
  {t : Tile b q} {ν : Measure ℝ}

/-- The potential of a masked sample. -/
def strip_pot (s : TileScale) (t : Tile b q) (Q : Finset (Site m)) (θ : Site m → ℝ)
    (ω : Site m → FullSample t n) : Site (b * m * q) → ℝ :=
  gluePot b q m s.M (fun c => (ω c).1.2.2) +
    atCentres b q m fun c => fullShift (decide (c ∈ Q)) (θ c) (ω c)

/-- The strengths of a masked sample. -/
def strip_str (s : TileScale) (τ : ℝ) (t : Tile b q) (spec : Site (b * m * q) → ℝ)
    (Q : Finset (Site m)) (θ : Site m → ℝ) (ω : Site m → FullSample t n) :
    Site (b * m * q) → ℝ :=
  atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) + spec

private theorem strip_maskState_eq (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m))
    (θ : Site m → ℝ) (ω : Site m → FullSample t n) : maskState s τ t spec Q θ ω =
      scatMatrix (torusHam (b * m * q) (strip_pot s t Q θ ω)) (strip_str s τ t spec Q θ ω) s.E 0 :=
  rfl

private theorem strip_maskInv_eq (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m))
    (θ : Site m → ℝ) (ω : Site m → FullSample t n) : maskInv s τ t spec Q θ ω =
      scatResolvent (torusHam (b * m * q) (strip_pot s t Q θ ω)) (strip_str s τ t spec Q θ ω)
        s.E 0 :=
  rfl

omit [NeZero m] in
/-- The potential and the strength at a site depend on the sample of its tile only. -/
private theorem strip_same (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m)) (θ : Site m → ℝ)
    {ω ω' : Site m → FullSample t n} {x : Site (b * m * q)}
    (h : ω (tileOf b q m x) = ω' (tileOf b q m x)) :
    strip_pot s t Q θ ω x = strip_pot s t Q θ ω' x ∧
      strip_str s τ t spec Q θ ω x = strip_str s τ t spec Q θ ω' x := by
  unfold strip_pot strip_str gluePot atCentres
  simp only [Pi.add_apply, h, and_self]

omit [NeZero m] in
private theorem strip_str_nonneg (h : t.IsTileLaw s) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec : ∀ x, 0 ≤ spec x) (Q : Finset (Site m)) (θ : Site m → ℝ)
    (ω : Site m → FullSample t n) (x : Site (b * m * q)) : 0 ≤ strip_str s τ t spec Q θ ω x :=
  add_nonneg (strip_atCentres_nonneg (fun _ => strip_fullStr_nonneg h hτ hτ1 _ _ _) x) (hspec x)

omit [NeZero m] in
private theorem strip_str_le (h : t.IsTileLaw s) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec : ∀ x, spec x ≤ 1 / 2) (Q : Finset (Site m))
    (θ : Site m → ℝ) {ω : Site m → FullSample t n} (hω : ∀ c, (ω c).1.1 ≠ 2)
    (x : Site (b * m * q)) : strip_str s τ t spec Q θ ω x ≤ 1 := by
  have h1 : atCentres b q m (fun c => fullStr s τ (decide (c ∈ Q)) (θ c) (ω c)) x ≤ 1 / 2 := by
    unfold atCentres
    split_ifs
    · exact (strip_fullStr_le h hτ1 _ _ (hω _)).trans (strip_p_le h)
    · norm_num
  have := add_le_add h1 (hspec x)
  unfold strip_str
  rw [Pi.add_apply]
  linarith

/-- The scattering matrix of a masked sample has entries at most one. -/
private theorem strip_mask_le (h : t.IsTileLaw s) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec : ∀ x, 0 ≤ spec x) (Q : Finset (Site m)) (θ : Site m → ℝ)
    (ω : Site m → FullSample t n) (x y : Site (b * m * q)) :
    ‖maskState s τ t spec Q θ ω x y‖ ≤ 1 := by
  rw [strip_maskState_eq]
  exact strip_scat_le (strip_ham_symm _) (strip_str_nonneg h hτ hτ1 hspec Q θ ω) s.E x y

private theorem strip_mask_symm (spec : Site (b * m * q) → ℝ) (Q : Finset (Site m))
    (θ : Site m → ℝ) (ω : Site m → FullSample t n) (x y : Site (b * m * q)) :
    maskState s τ t spec Q θ ω x y = maskState s τ t spec Q θ ω y x := by
  rw [strip_maskState_eq]
  exact (congrFun (congrFun (scatMatrix_transpose (strip_ham_symm _) _ s.E 0) x) y).symm

/-- For strengths at most one an entry of the scattering matrix off the diagonal is at most twice
the entry of the inverse. -/
private theorem strip_mask_entry (h : t.IsTileLaw s) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec1 : ∀ x, spec x ≤ 1 / 2)
    (Q : Finset (Site m)) (θ : Site m → ℝ) {ω : Site m → FullSample t n}
    (hω : ∀ c, (ω c).1.1 ≠ 2) {x y : Site (b * m * q)} (hxy : x ≠ y) :
    ‖maskState s τ t spec Q θ ω x y‖ ≤ 2 * ‖maskInv s τ t spec Q θ ω x y‖ := by
  rw [strip_maskState_eq, strip_maskInv_eq, strip_scat_entry, ite_eq_right hxy, zero_add]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : ∀ z, Real.sqrt (strip_str s τ t spec Q θ ω z) ≤ 1 := fun z =>
    Real.sqrt_le_one.2 (strip_str_le h hτ1 hspec1 Q θ hω z)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact (mul_le_of_le_one_right (by positivity) (h1 y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h1 x))

/-- Two samples with the same strengths at `x` and `y`: the scattering entries differ by at most
twice the difference of the entries of the inverses. -/
private theorem strip_mask_diff (h : t.IsTileLaw s) (hτ1 : τ ≤ 1)
    {spec : Site (b * m * q) → ℝ} (hspec1 : ∀ x, spec x ≤ 1 / 2)
    (Q : Finset (Site m)) (θ : Site m → ℝ) {ω ω' : Site m → FullSample t n}
    (hω : ∀ c, (ω c).1.1 ≠ 2) {x y : Site (b * m * q)}
    (hx : strip_str s τ t spec Q θ ω x = strip_str s τ t spec Q θ ω' x)
    (hy : strip_str s τ t spec Q θ ω y = strip_str s τ t spec Q θ ω' y) :
    ‖maskState s τ t spec Q θ ω x y - maskState s τ t spec Q θ ω' x y‖ ≤
      2 * ‖maskInv s τ t spec Q θ ω x y - maskInv s τ t spec Q θ ω' x y‖ := by
  have e : maskState s τ t spec Q θ ω x y - maskState s τ t spec Q θ ω' x y =
      2 * Complex.I * (((Real.sqrt (strip_str s τ t spec Q θ ω x) : ℝ) : ℂ) *
        (maskInv s τ t spec Q θ ω x y - maskInv s τ t spec Q θ ω' x y) *
          ((Real.sqrt (strip_str s τ t spec Q θ ω y) : ℝ) : ℂ)) := by
    rw [strip_maskState_eq, strip_maskState_eq, strip_maskInv_eq, strip_maskInv_eq,
      strip_scat_entry, strip_scat_entry, ← hx, ← hy]
    ring
  rw [e]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : ∀ z, Real.sqrt (strip_str s τ t spec Q θ ω z) ≤ 1 := fun z =>
    Real.sqrt_le_one.2 (strip_str_le h hτ1 hspec1 Q θ hω z)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact (mul_le_of_le_one_right (by positivity) (h1 y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (h1 x))

private theorem strip_cutSq_le {L : ℕ} {S : Matrix (Site L) (Site L) ℂ} {X Y : Finset (Site L)}
    {c M : ℝ} (hc : 0 ≤ c) (hX : (X.card : ℝ) ≤ M) (hY : (Y.card : ℝ) ≤ M)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ‖S x y‖ ^ 2 ≤ c) : cutSq S X Y ≤ M ^ 2 * c := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hX
  unfold cutSq
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h x hx y hy).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  calc (X.card : ℝ) * (Y.card * c) = X.card * Y.card * c := by ring
    _ ≤ M * M * c := mul_le_mul_of_nonneg_right (mul_le_mul hX hY (Nat.cast_nonneg _) hM) hc
    _ = _ := by ring

omit [NeZero b] [NeZero q] in
private theorem strip_card (Q : Finset (Site m)) (i : Site (b * m * q)) :
    ((insert i (centresOf b q m Q)).card : ℝ) ≤ (m : ℝ) ^ 2 + 1 := by
  have h1 : (insert i (centresOf b q m Q)).card ≤ m * m + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    unfold centresOf
    refine Finset.card_image_le.trans ((Finset.card_le_univ Q).trans ?_)
    simp
  calc _ ≤ ((m * m + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = _ := by push_cast; ring

/-- The conclusion of Lemma 30 [lem:strip] about `i` for the samples of `strip_Good`: every mask
that keeps an annulus of width at least `w₀` at the time `T`, away from the added strengths. -/
def strip_Key (s : TileScale) (τ : ℝ) (t : Tile b q) (m n : ℕ) [NeZero m] (T B δ w₀ ℓ η : ℝ)
    (spec : Site (b * m * q) → ℝ) (i : Site (b * m * q)) : Prop :=
  ∀ ω : Site m → FullSample t n, strip_Good s t m T B ℓ η ω → ∀ (Q : Finset (Site m))
    (θ : Site m → ℝ) (r₁ r₂ : ℝ), w₀ ≤ r₂ - r₁ →
    (∀ c, r₁ ≤ unitDist i (centreSite b q m c) → unitDist i (centreSite b q m c) ≤ r₂ →
      c ∈ Q ∧ θ c = T) →
    (∀ x, r₁ ≤ unitDist i x → unitDist i x ≤ r₂ → spec x = 0) →
    ‖maskInv s τ t spec Q θ ω‖ ≤ B →
    ‖cutBlock {x | (r₁ + r₂) / 2 - 1 ≤ unitDist i x} {y | unitDist i y ≤ r₁}
      (maskInv s τ t spec Q θ ω)‖ ≤ δ ∧
    ‖cutBlock {x | unitDist i x ≤ (r₁ + r₂) / 2 + 1} {y | r₂ ≤ unitDist i y}
      (maskInv s τ t spec Q θ ω)‖ ≤ δ

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem strip_probe_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (F : Finset (Site (b * m * q)))
    (x : Site (b * m * q)) : 0 ≤ probeStr γ F x := by
  unfold probeStr
  split_ifs
  exacts [hγ, le_rfl]

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem strip_probe_le {γ : ℝ} (hγ : γ ≤ 1 / 2) (F : Finset (Site (b * m * q)))
    (x : Site (b * m * q)) : probeStr γ F x ≤ 1 / 2 := by
  unfold probeStr
  split_ifs
  exacts [hγ, by norm_num]

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem strip_probe_off {γ r₁ r₂ : ℝ} {i j : Site (b * m * q)} (h1 : 0 < r₁)
    (h2 : r₂ < unitDist i j) (x : Site (b * m * q)) (hx1 : r₁ ≤ unitDist i x)
    (hx2 : unitDist i x ≤ r₂) : probeStr γ {i, j} x = 0 := by
  unfold probeStr
  refine ite_eq_right fun hx => ?_
  rcases Finset.mem_insert.1 hx with hx | hx
  · rw [hx, strip_unitDist_self] at hx1
    linarith
  · rw [Finset.mem_singleton.1 hx] at hx2
    linarith

omit [NeZero b] [NeZero q] in
private theorem strip_mem_shell {i : Site (b * m * q)} {r r' : ℝ} {c : Site m} :
    c ∈ shell b q m i r r' ↔
      r ≤ unitDist i (centreSite b q m c) ∧ unitDist i (centreSite b q m c) ≤ r' := by
  unfold shell
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩

omit [NeZero b] [NeZero q] in
/-- The rows of (57.2) [eq:C30], (57.3) [eq:C31] are within `R` units of `i`. -/
private theorem strip_rows {i : Site (b * m * q)} {R : ℝ} (hR : 0 ≤ R) {Q : Finset (Site m)}
    (hQ : Q ⊆ shell b q m i 0 R) {x : Site (b * m * q)} (hx : x ∈ insert i (centresOf b q m Q)) :
    unitDist i x ≤ R := by
  rcases Finset.mem_insert.1 hx with hx | hx
  · rw [hx, strip_unitDist_self]
    exact hR
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact (strip_mem_shell.1 (hQ hc)).2

omit [NeZero b] [NeZero q] in
/-- The columns of (57.2) [eq:C30], (57.3) [eq:C31] are at least `r` units from `i`. -/
private theorem strip_cols {i j : Site (b * m * q)} {r r' : ℝ} (hj : r ≤ unitDist i j)
    {y : Site (b * m * q)} (hy : y ∈ insert j (centresOf b q m (shell b q m i r r'))) :
    r ≤ unitDist i y := by
  rcases Finset.mem_insert.1 hy with hy | hy
  · rw [hy]
    exact hj
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    exact (strip_mem_shell.1 hc).1

variable {T B δ w₀ ℓ η γ P₁ P₂ : ℝ} {i j : Site (b * m * q)}

/-- (57.2) [eq:C30] from the block bounds and the probability of the exceptional samples. -/
private theorem strip_outer (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hkey : strip_Key s τ t m n T B δ w₀ ℓ η (probeStr γ {i, j}) i)
    (h1 : (fullLaw χ s A τ t ν m n).real {ω | ¬ strip_Good s t m T B ℓ η ω} ≤ P₁)
    (h2 : ∀ (Q : Finset (Site m)) (θ : Site m → ℝ), (fullLaw χ s A τ t ν m n).real
      {ω | ¬ (IsUnit (scatArg (torusHam (b * m * q) (strip_pot s t Q θ ω))
        (strip_str s τ t (probeStr γ {i, j}) Q θ ω) s.E 0).det ∧
        ‖maskInv s τ t (probeStr γ {i, j}) Q θ ω‖ ≤ B)} ≤ P₂)
    {Q : Finset (Site m)} {R : ℝ} (hR0 : 0 < R) (hw : w₀ ≤ 7 / 10 * R) (hR10 : 10 ≤ R)
    (hj : 4 * R < unitDist i j) (hQ : Q ⊆ shell b q m i 0 R) (r : ℝ) :
    ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ shell b q m i (2 * R) (4 * R))
        (fun c => if c ∈ shell b q m i (3 * R) (4 * R) then T + r else T) ω)
      (insert i (centresOf b q m Q)) (insert j (centresOf b q m (shell b q m i (3 * R) (4 * R))))
      ∂fullLaw χ s A τ t ν m n ≤
        ((m : ℝ) ^ 2 + 1) ^ 2 * (2 * δ) ^ 2 + ((m : ℝ) ^ 2 + 1) ^ 2 * (P₁ + P₂) := by
  have hfull : IsProbabilityMeasure (fullTile χ s A τ t ν n) := strip_full_prob hχ h hν hR
  have hF : IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by unfold fullLaw; infer_instance
  set spec := probeStr γ {i, j}
  have hsp0 : ∀ x, 0 ≤ spec x := strip_probe_nonneg hγ _
  have hsp1 : ∀ x, spec x ≤ 1 / 2 := strip_probe_le hγ1 _
  set Q' := Q ∪ shell b q m i (2 * R) (4 * R)
  set θ : Site m → ℝ := fun c => if c ∈ shell b q m i (3 * R) (4 * R) then T + r else T with hθ
  refine strip_integral_le (by positivity) (by positivity) (fun ω => ?_)
    ((measureReal_union_le _ _).trans (add_le_add h1 (h2 Q' θ))) fun ω hω => ?_
  · refine (strip_cutSq_le zero_le_one (strip_card _ _) (strip_card _ _) fun x _ y _ => ?_).trans
      (by rw [mul_one])
    exact pow_le_one₀ (norm_nonneg _) (strip_mask_le h hτ hτ1 hsp0 _ _ _ _ _)
  · simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hω
    obtain ⟨hg, -, hcap⟩ := hω
    have hb := (hkey ω hg Q' θ (21 / 10 * R) (29 / 10 * R) (by linarith) (fun c hc1 hc2 => ?_)
      (strip_probe_off (by linarith) (by linarith)) hcap).2
    · refine strip_cutSq_le (by positivity) (strip_card _ _) (strip_card _ _) fun x hx y hy => ?_
      have hx1 := strip_rows hR0.le hQ hx
      have hy1 := strip_cols (by linarith) hy
      have hxy : x ≠ y := fun e => by
        rw [e] at hx1
        linarith
      refine pow_le_pow_left₀ (norm_nonneg _) ((strip_mask_entry h hτ1 hsp1 Q' θ hg.status
        hxy).trans (mul_le_mul_of_nonneg_left (le_trans (strip_entry_cut ?_ ?_) hb) zero_le_two)) 2
      · simp only [Set.mem_ofPred_eq]
        linarith
      · simp only [Set.mem_ofPred_eq]
        linarith
    · refine ⟨Finset.mem_union_right _ (strip_mem_shell.2 ⟨by linarith, by linarith⟩), ?_⟩
      simp only [hθ]
      refine ite_eq_right fun hc => ?_
      linarith [(strip_mem_shell.1 hc).1]

omit [NeZero b] [NeZero q] [NeZero m] in
private theorem strip_splice_meas (i : Site (b * m * q)) (r : ℝ) :
    Measurable fun z : (Site m → FullSample t n) × (Site m → FullSample t n) =>
      splice i r z.1 z.2 := by
  refine Measurable.of_eval fun c => ?_
  unfold splice
  by_cases hc : unitDist i (centreSite b q m c) < r
  · simp only [ite_eq_left hc]
    exact (measurable_pi_apply c).comp measurable_fst
  · simp only [ite_eq_right hc]
    exact (measurable_pi_apply c).comp measurable_snd

/-- A row next to the boundary of a ball or of its complement. -/
private theorem strip_near {i : Site (b * m * q)} {x y : Site (b * m * q)}
    (h : Anderson2D.hopping (b * m * q) x y ≠ 0) : |unitDist i x - unitDist i y| ≤ 1 := by
  refine (strip_unitDist_sub i x y).trans ?_
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [strip_unitDist, div_le_one (by linarith)]
  have : (Anderson2D.torusDist x y : ℝ) ≤ 1 := by exact_mod_cast strip_hop_dist h
  linarith

/-- The inverses of two samples that agree on the tiles of a set of sites. -/
private theorem strip_sample_compare {spec : Site (b * m * q) → ℝ} {Q : Finset (Site m)}
    {θ : Site m → ℝ} {ω ω' : Site m → FullSample t n}
    (hu : IsUnit (scatArg (torusHam (b * m * q) (strip_pot s t Q θ ω))
      (strip_str s τ t spec Q θ ω) s.E 0).det)
    (hu' : IsUnit (scatArg (torusHam (b * m * q) (strip_pot s t Q θ ω'))
      (strip_str s τ t spec Q θ ω') s.E 0).det) (hB : ‖maskInv s τ t spec Q θ ω'‖ ≤ B)
    (hB0 : 0 ≤ B) {S C R : Set (Site (b * m * q))}
    (hS : ∀ x ∈ S, ω (tileOf b q m x) = ω' (tileOf b q m x))
    (hR : ∀ x y, Anderson2D.hopping (b * m * q) x y ≠ 0 → ¬(x ∈ S ↔ y ∈ S) → y ∈ R)
    (hδ : ‖cutBlock R C (maskInv s τ t spec Q θ ω)‖ ≤ δ) {x y : Site (b * m * q)} (hx : x ∈ S)
    (hy : y ∈ S) (hyC : y ∈ C) :
    ‖maskInv s τ t spec Q θ ω x y - maskInv s τ t spec Q θ ω' x y‖ ≤ B * 8 * δ := by
  have hG' : maskInv s τ t spec Q θ ω' * (Anderson2D.hopping (b * m * q) + diagonal fun x =>
      ((strip_pot s t Q θ ω' x - s.E : ℝ) : ℂ) - Complex.I * (strip_str s τ t spec Q θ ω' x : ℂ)) =
        1 := by
    rw [← strip_arg_eq, strip_maskInv_eq]
    exact Matrix.nonsing_inv_mul _ hu'
  have hG : (Anderson2D.hopping (b * m * q) + diagonal fun x =>
      ((strip_pot s t Q θ ω x - s.E : ℝ) : ℂ) - Complex.I * (strip_str s τ t spec Q θ ω x : ℂ)) *
        maskInv s τ t spec Q θ ω = 1 := by
    rw [← strip_arg_eq, strip_maskInv_eq]
    exact Matrix.mul_nonsing_inv _ hu
  refine (strip_compare strip_hop_norm hG' hG (S := S) (T := C) (R := R) (fun z hz => ?_) hR hx hyC
    hy).trans ?_
  · have h1 := strip_same (s := s) (τ := τ) spec Q θ (hS z hz)
    rw [h1.1, h1.2]
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hB (by norm_num)) hδ (norm_nonneg _)
      (by positivity)

/-- (57.3) [eq:C31] from the block bounds and the probability of the exceptional samples. -/
private theorem strip_copies (hχ : IsShiftCutoff χ) (h : t.IsTileLaw s)
    (hν : IsProbabilityMeasure ν) (hR : ∀ᵐ y ∂ν, |y| ≤ s.R) (hA : 0 < A) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2) (hδ : 0 ≤ δ) (hB : 1 ≤ B) (hBδ : 16 * (B * δ) ≤ 1)
    (hkey : strip_Key s τ t m n T B δ w₀ ℓ η (probeStr γ {i, j}) i)
    (h1 : (fullLaw χ s A τ t ν m n).real {ω | ¬ strip_Good s t m T B ℓ η ω} ≤ P₁)
    (h2 : ∀ (Q : Finset (Site m)) (θ : Site m → ℝ), (fullLaw χ s A τ t ν m n).real
      {ω | ¬ (IsUnit (scatArg (torusHam (b * m * q) (strip_pot s t Q θ ω))
        (strip_str s τ t (probeStr γ {i, j}) Q θ ω) s.E 0).det ∧
        ‖maskInv s τ t (probeStr γ {i, j}) Q θ ω‖ ≤ B)} ≤ P₂)
    {Q : Finset (Site m)} {R : ℝ} (hR0 : 0 < R) (hw : w₀ ≤ 7 / 10 * R) (hR10 : 10 ≤ R)
    (hbR : 10 * (b : ℝ) ≤ R) (hj : 4 * R < unitDist i j) (hQ : Q ⊆ shell b q m i 0 R) :
    let St := maskState (n := n) s τ t (probeStr γ {i, j}) (Q ∪ shell b q m i (2 * R) (4 * R))
      fun _ => T
    let U := fun ω => cutSq (St ω) (insert i (centresOf b q m Q))
      (insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))))
    ∫ z, ‖St z.1 j j - St (splice i (3 * R) z.2 z.1) j j‖
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) +
      ∫ z, max (U z.1 - U (splice i (3 * R) z.1 z.2)) 0
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) ≤
      (16 * (B * δ) + 2 * (P₁ + P₂ + P₂)) + (((m : ℝ) ^ 2 + 1) ^ 2 * (3 * (16 * (B * δ))) +
        ((m : ℝ) ^ 2 + 1) ^ 2 * (P₁ + P₂ + P₂)) := by
  intro St U
  have hfull : IsProbabilityMeasure (fullTile χ s A τ t ν n) := strip_full_prob hχ h hν hR
  have hF : IsProbabilityMeasure (fullLaw χ s A τ t ν m n) := by unfold fullLaw; infer_instance
  set μ := fullLaw χ s A τ t ν m n with hμ
  set spec := probeStr γ {i, j} with hspec
  have hsp0 : ∀ x, 0 ≤ spec x := strip_probe_nonneg hγ _
  have hsp1 : ∀ x, spec x ≤ 1 / 2 := strip_probe_le hγ1 _
  set Q' := Q ∪ shell b q m i (2 * R) (4 * R) with hQ'
  set θ : Site m → ℝ := fun _ => T with hθ
  set Good : Set (Site m → FullSample t n) := {ω | ¬ strip_Good s t m T B ℓ η ω} with hGood
  set Cap : Set (Site m → FullSample t n) :=
    {ω | ¬ (IsUnit (scatArg (torusHam (b * m * q) (strip_pot s t Q' θ ω))
      (strip_str s τ t spec Q' θ ω) s.E 0).det ∧ ‖maskInv s τ t spec Q' θ ω‖ ≤ B)} with hCap
  have hB0 : 0 ≤ B := by linarith
  -- the first sample and the splice have the law of one sample
  have hfst : ∀ E : Set (Site m → FullSample t n), (μ.prod μ).real (Prod.fst ⁻¹' E) ≤ μ.real E :=
    strip_preimage_le measurable_fst (by rw [Measure.map_fst_prod, measure_univ, one_smul])
  have hbad : ∀ f : (Site m → FullSample t n) × (Site m → FullSample t n) →
      (Site m → FullSample t n), Measurable f → (μ.prod μ).map f = μ →
      (μ.prod μ).real (Prod.fst ⁻¹' Good ∪ Prod.fst ⁻¹' Cap ∪ f ⁻¹' Cap) ≤ P₁ + P₂ + P₂ :=
    fun f hf hfμ => (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((hfst _).trans h1) ((hfst _).trans (h2 Q' θ))))
        ((strip_preimage_le hf hfμ _).trans (h2 Q' θ)))
  have hkept : ∀ c, 2 * R ≤ unitDist i (centreSite b q m c) →
      unitDist i (centreSite b q m c) ≤ 4 * R → c ∈ Q' ∧ θ c = T := fun c hc1 hc2 =>
    ⟨Finset.mem_union_right _ (strip_mem_shell.2 ⟨hc1, hc2⟩), rfl⟩
  have hctr : ∀ x, |unitDist i x - unitDist i (centreSite b q m (tileOf b q m x))| ≤ b :=
    fun x => (strip_unitDist_sub i _ _).trans (strip_centre_dist x)
  refine add_le_add ?_ ?_
  · -- the reflection at `j`: the samples agree outside
    refine strip_integral_le (by positivity) zero_le_two (fun z => ?_)
      (hbad (fun z => splice i (3 * R) z.2 z.1)
        ((strip_splice_meas i (3 * R)).comp measurable_swap) ?_) fun z hz => ?_
    · refine (norm_sub_le _ _).trans ?_
      have a1 := strip_mask_le h hτ hτ1 hsp0 Q' θ z.1 j j
      have a2 := strip_mask_le h hτ hτ1 hsp0 Q' θ (splice i (3 * R) z.2 z.1) j j
      exact (add_le_add a1 a2).trans (by norm_num)
    · have e : (fun z : (Site m → FullSample t n) × (Site m → FullSample t n) =>
          splice i (3 * R) z.2 z.1) = (fun z => splice i (3 * R) z.1 z.2) ∘ Prod.swap := rfl
      rw [e, ← Measure.map_map (strip_splice_meas i (3 * R)) measurable_swap, Measure.prod_swap]
      exact splice_law hχ h hν hR hA i (3 * R)
    · simp only [Set.mem_union, Set.mem_preimage, hGood, hCap, Set.mem_ofPred_eq, not_or,
        not_not] at hz
      obtain ⟨⟨hg, hu, hcap⟩, hu', hcap'⟩ := hz
      have hb := (hkey z.1 hg Q' θ (31 / 10 * R) (38 / 10 * R) (by linarith)
        (fun c hc1 hc2 => hkept c (by linarith) (by linarith))
        (strip_probe_off (by linarith) (by linarith)) hcap).2
      have hsame : ∀ x ∈ {x | 69 / 20 * R ≤ unitDist i x}, z.1 (tileOf b q m x) =
          splice i (3 * R) z.2 z.1 (tileOf b q m x) := fun x hx => by
        have hx' : 69 / 20 * R ≤ unitDist i x := hx
        unfold splice
        rw [ite_eq_right]
        have := abs_le.1 (hctr x)
        linarith [this.2]
      have hjS : j ∈ {x | 69 / 20 * R ≤ unitDist i x} := by
        simp only [Set.mem_ofPred_eq]
        linarith
      have hc := strip_sample_compare hu hu' hcap' hB0 hsame (fun x y hxy hn => ?_) hb hjS hjS
        (by simp only [Set.mem_ofPred_eq]; linarith)
      · have hs := (strip_same (s := s) (τ := τ) spec Q' θ (hsame j hjS)).2
        refine (strip_mask_diff h hτ1 hsp1 Q' θ hg.status hs hs).trans ?_
        linarith
      · have h3 := abs_le.1 (strip_near (i := i) hxy)
        simp only [Set.mem_ofPred_eq] at hn ⊢
        by_contra hc
        push Not at hc
        exact hn ⟨fun _ => by linarith [h3.1, h3.2], fun _ => by linarith [h3.1, h3.2]⟩
  · -- the cut: the samples agree inside
    refine strip_integral_le (by positivity) (by positivity) (fun z => ?_)
      (hbad (fun z => splice i (3 * R) z.1 z.2) (strip_splice_meas i (3 * R))
        (splice_law hχ h hν hR hA i (3 * R))) fun z hz => ?_
    · refine max_le ?_ (by positivity)
      have a1 : U z.1 ≤ ((m : ℝ) ^ 2 + 1) ^ 2 * 1 :=
        strip_cutSq_le zero_le_one (strip_card _ _) (strip_card _ _) fun x _ y _ =>
          pow_le_one₀ (norm_nonneg _) (strip_mask_le h hτ hτ1 hsp0 _ _ _ _ _)
      have a2 : 0 ≤ U (splice i (3 * R) z.1 z.2) :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
      linarith
    · simp only [Set.mem_union, Set.mem_preimage, hGood, hCap, Set.mem_ofPred_eq, not_or,
        not_not] at hz
      obtain ⟨⟨hg, hu, hcap⟩, hu', hcap'⟩ := hz
      set ω' := splice i (3 * R) z.1 z.2 with hω'
      have hb := (hkey z.1 hg Q' θ (22 / 10 * R) (29 / 10 * R) (by linarith)
        (fun c hc1 hc2 => hkept c (by linarith) (by linarith))
        (strip_probe_off (by linarith) (by linarith)) hcap).1
      have hsame : ∀ x ∈ {x | unitDist i x ≤ 51 / 20 * R}, z.1 (tileOf b q m x) =
          ω' (tileOf b q m x) := fun x hx => by
        have hx' : unitDist i x ≤ 51 / 20 * R := hx
        rw [hω']
        unfold splice
        rw [ite_eq_left]
        have := abs_le.1 (hctr x)
        linarith [this.1]
      have hent : ∀ x ∈ insert i (centresOf b q m Q),
          ∀ y ∈ insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))),
          ‖St z.1 x y‖ ^ 2 ≤ ‖St ω' x y‖ ^ 2 + 3 * (16 * (B * δ)) := by
        intro x hx y hy
        have hx1 := strip_rows hR0.le hQ hx
        have hy1 := strip_cols (by linarith) hy
        have hxy : y ≠ x := fun e => by
          rw [← e] at hx1
          linarith
        have hxS : x ∈ {x | unitDist i x ≤ 51 / 20 * R} := by
          simp only [Set.mem_ofPred_eq]
          linarith
        have hxC : x ∈ {y | unitDist i y ≤ 22 / 10 * R} := by
          simp only [Set.mem_ofPred_eq]
          linarith
        have h0 : 0 ≤ B * δ := mul_nonneg hB0 hδ
        have hle' : ‖St ω' x y‖ ≤ 1 := strip_mask_le h hτ hτ1 hsp0 Q' θ ω' x y
        have hn' := norm_nonneg (St ω' x y)
        have hn := norm_nonneg (St z.1 x y)
        have hmain : ‖St z.1 x y‖ ≤ ‖St ω' x y‖ + 16 * (B * δ) := by
          have e1 : St z.1 x y = St z.1 y x := strip_mask_symm spec Q' θ z.1 x y
          have e2 : St ω' x y = St ω' y x := strip_mask_symm spec Q' θ ω' x y
          by_cases hyS : y ∈ {x | unitDist i x ≤ 51 / 20 * R}
          · have hc := strip_sample_compare hu hu' hcap' hB0 hsame (fun x y hxy hn => ?_) hb hyS
              hxS hxC
            · have hd := strip_mask_diff h hτ1 hsp1 Q' θ hg.status
                (strip_same (s := s) (τ := τ) spec Q' θ (hsame y hyS)).2
                (strip_same (s := s) (τ := τ) spec Q' θ (hsame x hxS)).2
              have h3 : ‖St z.1 y x - St ω' y x‖ ≤ 16 * (B * δ) := by linarith
              rw [e1, e2]
              have h4 := norm_sub_norm_le (St z.1 y x) (St ω' y x)
              linarith
            · have h3 := abs_le.1 (strip_near (i := i) hxy)
              simp only [Set.mem_ofPred_eq] at hn ⊢
              by_contra hc
              push Not at hc
              exact hn ⟨fun _ => by linarith [h3.1, h3.2], fun _ => by linarith [h3.1, h3.2]⟩
          · have h3 : ‖maskInv s τ t spec Q' θ z.1 y x‖ ≤ δ := by
              refine (strip_entry_cut ?_ hxC).trans hb
              simp only [Set.mem_ofPred_eq, not_le] at hyS ⊢
              linarith
            have h4 := strip_mask_entry h hτ1 hsp1 Q' θ hg.status hxy
            have h5 : ‖St z.1 y x‖ ≤ 2 * δ := h4.trans (by linarith)
            rw [e1]
            have h6 : δ ≤ B * δ := le_mul_of_one_le_left hδ hB
            linarith
        have h7 := pow_le_pow_left₀ hn hmain 2
        nlinarith
      refine max_le ?_ (by positivity)
      have h8 : U z.1 ≤ ∑ x ∈ insert i (centresOf b q m Q),
          ∑ y ∈ insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))),
            (‖St ω' x y‖ ^ 2 + 3 * (16 * (B * δ))) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hent x hx y hy
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h8
      have h9 : ((insert i (centresOf b q m Q)).card : ℝ) *
          (((insert j (centresOf b q m (shell b q m i (2 * R) (4 * R)))).card : ℝ) *
            (3 * (16 * (B * δ)))) ≤ ((m : ℝ) ^ 2 + 1) ^ 2 * (3 * (16 * (B * δ))) := by
        rw [← mul_assoc, sq ((m : ℝ) ^ 2 + 1)]
        have h0 : 0 ≤ B * δ := mul_nonneg hB0 hδ
        exact mul_le_mul_of_nonneg_right (mul_le_mul (strip_card _ _) (strip_card _ _)
          (Nat.cast_nonneg _) (by positivity)) (by positivity)
      have h10 : U ω' = ∑ x ∈ insert i (centresOf b q m Q),
          ∑ y ∈ insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))), ‖St ω' x y‖ ^ 2 := rfl
      rw [h10]
      linarith

end Blocks

/-- The output of Lemma 30 [lem:strip] for the two passes: the fields `outer` and `copies` of
`FeedbackInputs`, that is (57.2) [eq:C30] and (57.3) [eq:C31], with the same expressions. -/
structure StripBounds (χ : ℝ → ℝ) {b q : ℕ} [NeZero b] [NeZero q] (s : TileScale) (A τ : ℝ)
    (t : Tile b q) (ν : Measure ℝ) (m n : ℕ) [NeZero m] (B₀ T S γ : ℝ)
    (i j : Site (b * m * q)) : Prop where
  /-- (57.2) [eq:C30] at every time of the outer pass. -/
  outer : ∀ (Q : Finset (Site m)) (R : ℝ), ((b * m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ R →
    R ≤ ((b * m : ℕ) : ℝ) / 10 ^ 4 → Q ⊆ shell b q m i 0 R → ∀ r ∈ Set.Icc 0 S,
    ∫ ω, cutSq (maskState s τ t (probeStr γ {i, j}) (Q ∪ shell b q m i (2 * R) (4 * R))
        (fun c => if c ∈ shell b q m i (3 * R) (4 * R) then T + r else T) ω)
      (insert i (centresOf b q m Q)) (insert j (centresOf b q m (shell b q m i (3 * R) (4 * R))))
      ∂fullLaw χ s A τ t ν m n ≤ ((b * m : ℕ) : ℝ) ^ (-(9000 * B₀))
  /-- (57.3) [eq:C31] with one independent sample for each comparison. -/
  copies : ∀ (Q : Finset (Site m)) (R : ℝ), ((b * m : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ R →
    R ≤ ((b * m : ℕ) : ℝ) / 10 ^ 4 → Q ⊆ shell b q m i 0 R →
    let St := maskState s τ t (probeStr γ {i, j}) (Q ∪ shell b q m i (2 * R) (4 * R)) fun _ => T
    let U := fun ω => cutSq (St ω) (insert i (centresOf b q m Q))
      (insert j (centresOf b q m (shell b q m i (2 * R) (4 * R))))
    ∫ z, ‖St z.1 j j - St (splice i (3 * R) z.2 z.1) j j‖
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) +
      ∫ z, max (U z.1 - U (splice i (3 * R) z.1 z.2)) 0
        ∂(fullLaw χ s A τ t ν m n).prod (fullLaw χ s A τ t ν m n) ≤
      ((b * m : ℕ) : ℝ) ^ (-(1000 * B₀))

/-! ### The two passes -/

/-- The probabilities and block bounds of §58.4 in powers of the side `x`, with
`H = 10⁴ (B₀ + 1)`. -/
private theorem strip_powers {x H B₀ P δB δ : ℝ} (hB₀ : 1 ≤ B₀) (hH : H = 10 ^ 4 * (B₀ + 1))
    (hx : 1000 ≤ x) {m : ℕ} (hm : (m : ℝ) ≤ x) (hP : P ≤ x ^ (1 - H))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ δB) (hδB0 : 0 ≤ δB) (hδB : δB ≤ x ^ (-H)) :
    16 * δB ≤ 1 ∧ ((m : ℝ) ^ 2 + 1) ^ 2 * (2 * δ) ^ 2 + ((m : ℝ) ^ 2 + 1) ^ 2 * P ≤
        x ^ (-(9000 * B₀)) ∧
      (16 * δB + 2 * P) + (((m : ℝ) ^ 2 + 1) ^ 2 * (3 * (16 * δB)) +
        ((m : ℝ) ^ 2 + 1) ^ 2 * P) ≤ x ^ (-(1000 * B₀)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hM : ((m : ℝ) ^ 2 + 1) ^ 2 ≤ 4 * x ^ 4 := by
    have h1 : (m : ℝ) ^ 2 + 1 ≤ 2 * x ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
      nlinarith
    calc _ ≤ (2 * x ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have hy0 : 0 < x ^ (-H) := by positivity
  have hyx : x ^ (1 - H) = x * x ^ (-H) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
  have hy1 : x ^ (-H) ≤ 1 / 1000 := by
    calc x ^ (-H) ≤ x ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hH]; linarith)
      _ = 1 / x := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hx
  have hfin : ∀ c : ℝ, 0 ≤ c → c ≤ 9000 → 1000 * x ^ 5 * x ^ (-H) ≤ x ^ (-(c * B₀)) :=
    fun c hc0 hc => by
    calc 1000 * x ^ 5 * x ^ (-H) ≤ x * x ^ 5 * x ^ (-H) := by gcongr
      _ = x ^ (6 - H) := by
        rw [show x * x ^ 5 = x ^ 6 by ring, sub_eq_add_neg, Real.rpow_add hx0,
          ← Real.rpow_natCast x 6]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hH]; nlinarith)
  have hP' : ((m : ℝ) ^ 2 + 1) ^ 2 * P ≤ 4 * x ^ 5 * x ^ (-H) := by
    calc _ ≤ ((m : ℝ) ^ 2 + 1) ^ 2 * (x * x ^ (-H)) :=
          mul_le_mul_of_nonneg_left (hP.trans_eq hyx) (by positivity)
      _ ≤ 4 * x ^ 4 * (x * x ^ (-H)) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = _ := by ring
  have h45 : x ^ 4 * x ^ (-H) ≤ x ^ 5 * x ^ (-H) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) hy0.le
  have h05 : x ^ (-H) ≤ x ^ 5 * x ^ (-H) := le_mul_of_one_le_left hy0.le (one_le_pow₀ hx1)
  have h15 : x * x ^ (-H) ≤ x ^ 5 * x ^ (-H) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hx1 (by norm_num)) hy0.le
  have hpos : 0 < x ^ 5 * x ^ (-H) := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · refine le_trans ?_ (hfin 9000 (by norm_num) le_rfl)
    have h1 : (2 * δ) ^ 2 ≤ 4 * x ^ (-H) := by
      have h2 : δ ≤ x ^ (-H) := hδ.trans hδB
      nlinarith
    have h2 : ((m : ℝ) ^ 2 + 1) ^ 2 * (2 * δ) ^ 2 ≤ 4 * x ^ 4 * (4 * x ^ (-H)) :=
      mul_le_mul hM h1 (sq_nonneg _) (by positivity)
    linarith
  · refine le_trans ?_ (hfin 1000 (by norm_num) (by norm_num))
    have h2 : ((m : ℝ) ^ 2 + 1) ^ 2 * (3 * (16 * δB)) ≤ 4 * x ^ 4 * (3 * (16 * x ^ (-H))) :=
      mul_le_mul hM (by linarith) (by positivity) (by positivity)
    have h3 := hP.trans_eq hyx
    linarith

/-- The probability of an exceptional sample in powers of the side (§58.4). -/
private theorem strip_prob_powers {x a H b₁ D₁ L C₁ M l T : ℝ} (hC₁ : 0 < C₁)
    (hH : 20000 ≤ H) (hb₁ : b₁ = H + 3 * (1 + a) + 11)
    (hL : L = 4 * b₁ + 2 * D₁ + 4 * (1 + a) + H + 11) (hx : 1 ≤ x) (hM : M ≤ x ^ (2 * a))
    (hl0 : 0 ≤ l) (hl : l ≤ x ^ (1 + a)) :
    C₁ * l ^ 2 * Real.sqrt M / x ^ b₁ ≤ C₁ * x ^ (-H) ∧
      l ^ 4 * (25 * (x ^ b₁) ^ 4 * x ^ (-L) / (x ^ (-D₁)) ^ 2) ≤ 25 * x ^ (-H) ∧
      ∀ (m n : ℕ) (p A R : ℝ), (m : ℝ) ≤ x → 0 < p → 4 * p ≤ A → 2 * H * Real.log x ≤ R / A →
        4 * Real.exp (2 * T) * x ^ (2 + H) ≤ n → 0 < n →
        (m : ℝ) ^ 2 * (4 * Real.exp (-(R / A) + 0.51 * p / A) + 4 * Real.exp (2 * T) / n) ≤
          13 * x ^ (-H) := by
  have hx0 : 0 < x := by linarith
  have hsq : Real.sqrt M ≤ x ^ a := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    refine hM.trans_eq ?_
    congr 1
    push_cast
    ring
  have hlp : ∀ k : ℕ, l ^ k ≤ x ^ ((1 + a) * k) := fun k => by
    rw [Real.rpow_mul hx0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hl0 hl k
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    calc l ^ 2 * Real.sqrt M ≤ x ^ ((1 + a) * (2 : ℕ)) * x ^ a :=
          mul_le_mul (hlp 2) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = x ^ ((1 + a) * (2 : ℕ) + a) := by rw [Real.rpow_add hx0]
      _ ≤ x ^ (-H + b₁) := Real.rpow_le_rpow_of_exponent_le hx (by
          rw [hb₁]; push_cast; linarith)
      _ = _ := by rw [Real.rpow_add hx0]
  · have e1 : 25 * (x ^ b₁) ^ 4 * x ^ (-L) / (x ^ (-D₁)) ^ 2 =
        25 * x ^ (4 * b₁ - L + 2 * D₁) := by
      have h1 : (x ^ (-D₁)) ^ 2 = x ^ (-(2 * D₁)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        push_cast
        ring
      have h2 : (x ^ b₁) ^ 4 = x ^ (4 * b₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        push_cast
        ring
      rw [h1, h2, div_eq_mul_inv, ← Real.rpow_neg hx0.le, neg_neg, mul_assoc 25, mul_assoc 25,
        ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 2
    rw [e1]
    calc _ ≤ x ^ ((1 + a) * (4 : ℕ)) * (25 * x ^ (4 * b₁ - L + 2 * D₁)) :=
          mul_le_mul_of_nonneg_right (hlp 4) (by positivity)
      _ = 25 * x ^ ((1 + a) * (4 : ℕ) + (4 * b₁ - L + 2 * D₁)) := by
        rw [Real.rpow_add hx0 ((1 + a) * (4 : ℕ))]
        exact mul_left_comm _ _ _
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (by norm_num)
        rw [hL]
        push_cast
        linarith
  · intro m n p A R hm hp hA hR hn hn0
    have hA0 : 0 < A := by linarith
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm2 : (m : ℝ) ^ 2 ≤ x ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
    have h1 : Real.exp (-(R / A) + 0.51 * p / A) ≤ 3 * x ^ (-(2 * H)) := by
      have h2 : 0.51 * p / A ≤ 1 := by
        rw [div_le_one hA0]
        linarith
      calc _ ≤ Real.exp (1 + -(2 * H) * Real.log x) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1 * x ^ (-(2 * H)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num))
          (by positivity)
    have h2 : 4 * Real.exp (2 * T) / n ≤ x ^ (-(2 + H)) := by
      rw [div_le_iff₀ hn0', Real.rpow_neg hx0.le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hn
    calc _ ≤ x ^ (2 : ℝ) * (4 * (3 * x ^ (-(2 * H))) + x ^ (-(2 + H))) :=
          mul_le_mul hm2 (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2)
            (by positivity) (by positivity)
      _ = 12 * x ^ (2 + -(2 * H)) + x ^ (2 + -(2 + H)) := by
        rw [Real.rpow_add hx0 2, Real.rpow_add hx0 2]
        ring
      _ ≤ 12 * x ^ (-H) + x ^ (-H) := add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
            (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      _ = _ := by ring

/-- Lemma 30 [lem:strip] applied to the two passes (§58.4, §65.3), for the laws of §§44, 65 and 66:
`N` is the side in units, there are at most `N^a` sites per unit, and the screen of the time-zero
law is in units with a power `L` that depends on `B₀` and `a`. The threshold `n₀` precedes the
tile, the central shift law and the probes. -/
theorem strip_bounds {χ : ℝ → ℝ} (hχ : IsShiftCutoff χ) (B₀ CT CN a : ℝ) (hB₀ : 1 ≤ B₀)
    (hCT : 1 ≤ CT) (hCN : 100 * (4 + CT) ≤ CN) (ha : 0 ≤ a) :
    ∃ L K₀ : ℝ, 0 < L ∧ ∀ K : ℝ, K₀ ≤ K → ∀ (b m q : ℕ) [NeZero b] [NeZero m] [NeZero q]
      (s : TileScale) (A S : ℝ), Real.exp (CN * K) ≤ (b * m : ℕ) →
      ((b * m : ℕ) : ℝ) ≤ 2 * Real.exp (CN * K) → (b : ℝ) ≤ ((b * m : ℕ) : ℝ) ^ (1 / 4 : ℝ) →
      (q : ℝ) ≤ ((b * m : ℕ) : ℝ) ^ a → s.M ≤ ((b * m : ℕ) : ℝ) ^ (2 * a) →
      Real.exp (-K) ≤ s.p → 4 * s.p ≤ A → s.p' = 0 → s.R ≤ K ^ 3 →
      2 * 10 ^ 4 * (B₀ + 1) * Real.log ((b * m : ℕ) : ℝ) ≤ s.R / A → 0 ≤ S →
    ∃ n₀ : ℕ, ∀ (t : Tile b q) (ν : Measure ℝ) (n : ℕ) (i j : Site (b * m * q)), n₀ ≤ n →
      t.IsTileLaw s → IsProbabilityMeasure ν → (∀ᵐ y ∂ν, |y| ≤ s.R) →
      ((b * m : ℕ) : ℝ) / 20 ≤ unitDist i j →
      (∀ x y : Site (b * m * q), ((b * m : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ unitDist x y →
        ∫ w, ‖startProbe s t m x y w x y‖ ^ 2 ∂startLaw s t ν m ≤ ((b * m : ℕ) : ℝ) ^ (-L)) →
      StripBounds χ s A (Real.exp (-S)) t ν m n B₀ (CT * K) S (((b * m : ℕ) : ℝ) ^ (-2 : ℝ)) i j :=
  by
  obtain ⟨C₁, hC₁, hstart⟩ := start_cap
  obtain ⟨C₂, hC₂, hmask⟩ := mask_cap
  set H : ℝ := 10 ^ 4 * (B₀ + 1) with hH
  have hH1 : 20000 ≤ H := by
    rw [hH]
    linarith
  set b₁ : ℝ := H + 3 * (1 + a) + 11 with hb₁
  set Ds : ℝ := 2 * b₁ + H + 21 with hDs
  set D₁ : ℝ := 4 * b₁ + 2 * (1 + a) + Ds + 21 with hD₁
  have hb0 : 0 ≤ b₁ := by linarith
  have hDs0 : 0 ≤ Ds := by linarith
  obtain ⟨N₀, hN₀⟩ := strip_norm b₁ a Ds D₁ hb0 ha hDs0 le_rfl
  refine ⟨4 * b₁ + 2 * D₁ + 4 * (1 + a) + H + 11,
    max 1 (max (N₀ : ℝ) (max (10 ^ 24) (38 + 2 * C₁ + 4 * C₂))), by linarith, ?_⟩
  intro K hK b m q _ _ _ s A S hN1 hN2 hbN hqN hMN hpK hA hp' hRK hRA hS
  obtain ⟨hK1, hK2, hK3, hK4⟩ : 1 ≤ K ∧ (N₀ : ℝ) ≤ K ∧ 10 ^ 24 ≤ K ∧ 38 + 2 * C₁ + 4 * C₂ ≤ K := by
    simpa only [max_le_iff] using hK
  set x : ℝ := ((b * m : ℕ) : ℝ) with hx
  set T : ℝ := CT * K with hT
  have hT0 : 0 ≤ T := by positivity
  have hKx : K ≤ x := by
    have h1 := Real.add_one_le_exp (CN * K)
    have h2 : 1 * K ≤ CN * K := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hx24 : 10 ^ 24 ≤ x := hK3.trans hKx
  have hx1 : 1 ≤ x := hK1.trans hKx
  have hx0 : 0 < x := by linarith
  refine ⟨⌈4 * Real.exp (2 * T) * x ^ (2 + H)⌉₊ + 1, ?_⟩
  intro t ν n i j hn h hν hR hij hscr
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left _ _) hn
  have hnx : 4 * Real.exp (2 * T) * x ^ (2 + H) ≤ n := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.le_succ _).trans hn
  have hp0 := h.p_pos
  have hA0 : 0 < A := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hRA' : 2 * H * Real.log x ≤ s.R / A := by
    refine le_trans (le_of_eq ?_) hRA
    rw [hH]
    ring
  have hR0 : 0 ≤ s.R := by
    have h1 : 0 < s.R / A := lt_of_lt_of_le (by positivity) hRA'
    exact ((div_pos_iff_of_pos_right hA0).1 h1).le
  set τ := Real.exp (-S) with hτ
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set γ := x ^ (-2 : ℝ) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 / 2 := by
    calc γ ≤ x ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = 1 / x := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmx : (m : ℝ) ≤ x := by
    rw [hx]
    exact_mod_cast Nat.le_mul_of_pos_left m (Nat.pos_of_neZero b)
  set B := x ^ b₁ with hB
  have hB1 : 1 ≤ B := Real.one_le_rpow hx1 hb0
  set δ := x ^ (-Ds) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set L : ℝ := 4 * b₁ + 2 * D₁ + 4 * (1 + a) + H + 11 with hL
  have hl : ((b * m * q : ℕ) : ℝ) ≤ x ^ (1 + a) := by
    rw [Real.rpow_add hx0, Real.rpow_one, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hqN hx0.le
  -- the blocks of a good sample
  have hκ : 2 * Real.exp T * (s.R + 1) / s.p ≤ x ^ (1 / 100 : ℝ) := by
    have h1 : 2 * (K ^ 3 + 1) ≤ Real.exp (3 * K) := by
      have h2 := Real.pow_div_factorial_le_exp (3 * K) (by linarith) 3
      have h3 : 1 ≤ K ^ 3 := one_le_pow₀ hK1
      have h4 : (3 * K) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) = 9 / 2 * K ^ 3 := by
        norm_num [Nat.factorial]
        ring
      rw [h4] at h2
      linarith
    have h5 : Real.exp ((4 + CT) * K) ≤ x ^ (1 / 100 : ℝ) := by
      calc Real.exp ((4 + CT) * K) ≤ Real.exp (CN * K * (1 / 100)) := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_right hCN (by linarith : 0 ≤ K)
            linarith
        _ = Real.exp (CN * K) ^ (1 / 100 : ℝ) := Real.exp_mul _ _
        _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hN1 (by norm_num)
    refine le_trans ?_ h5
    rw [div_le_iff₀ hp0]
    have e : Real.exp ((4 + CT) * K) * Real.exp (-K) = Real.exp (3 * K) * Real.exp T := by
      rw [← Real.exp_add, ← Real.exp_add, hT]
      congr 1
      ring
    calc 2 * Real.exp T * (s.R + 1) = 2 * (s.R + 1) * Real.exp T := by ring
      _ ≤ Real.exp (3 * K) * Real.exp T :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp ((4 + CT) * K) * Real.exp (-K) := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hpK (Real.exp_pos _).le
  have hkey : strip_Key s τ t m n T B δ (x ^ (1 / 3 : ℝ) / 10) (x ^ (1 / 20 : ℝ)) (x ^ (-D₁))
      (probeStr γ {i, j}) i := by
    intro ω hω Q θ r₁ r₂ hw hQ hsp hcap
    have hN₀' : N₀ ≤ b * m := by
      have : (N₀ : ℝ) ≤ ((b * m : ℕ) : ℝ) := hK2.trans hKx
      exact_mod_cast this
    have h1 := hN₀ (b * m) q hN₀' hqN s.E s.p T s.R r₁ r₂ i _ _ _ _ hp0
      ((strip_p_le h).trans (by norm_num)) hT0 hR0 hκ hw
      (strip_atCentres_nonneg (strip_startStr_nonneg h fun c => (ω c).1)) hω.unit hω.norm
      (fun y z hyz => hω.entry y z (by rwa [strip_unitDist]))
      (strip_retained hω hp0 hT0 hτ0 hτ1 hn1 hQ hsp) hcap
    simp only [strip_unitDist]
    exact h1
  -- the exceptional samples
  have hpow := strip_prob_powers (T := T) (M := s.M) hC₁ hH1 hb₁ hL hx1 hMN
    (Nat.cast_nonneg (b * m * q)) hl
  have hpow₂ := strip_prob_powers (T := T) (M := s.M) hC₂ hH1 hb₁ hL hx1 hMN
    (Nat.cast_nonneg (b * m * q)) hl
  have hP₁ : (fullLaw χ s A τ t ν m n).real {ω | ¬ strip_Good s t m T B (x ^ (1 / 20 : ℝ))
      (x ^ (-D₁)) ω} ≤ (38 + 2 * C₁) * x ^ (-H) := by
    refine (strip_bad_prob hχ h hν hR hp' hA hτ0 hτ1 hn1 hR0 hT0 hB1 (by positivity)
      (by positivity) (by positivity : 0 ≤ x ^ (-L)) (fun spec hspec =>
        (hstart b q m s B t ν spec h hν hR hspec (by linarith)).trans hpow.1) hscr).trans ?_
    have h3 := hpow.2.2 m n s.p A s.R hmx hp0 hA hRA' hnx hn1
    linarith [hpow.2.1]
  have hP₂ : ∀ (Q : Finset (Site m)) (θ : Site m → ℝ), (fullLaw χ s A τ t ν m n).real
      {ω | ¬ (IsUnit (scatArg (torusHam (b * m * q) (strip_pot s t Q θ ω))
        (strip_str s τ t (probeStr γ {i, j}) Q θ ω) s.E 0).det ∧
        ‖maskInv s τ t (probeStr γ {i, j}) Q θ ω‖ ≤ B)} ≤ 2 * (C₂ * x ^ (-H)) := fun Q θ =>
    strip_mask_prob hχ h hν hR hτ0.le hτ1 (strip_probe_nonneg hγ0 _) Q θ (by linarith)
      fun spec' hspec' => (hmask hχ b q m n s A τ B t ν spec' Q θ h hν hR hA0 hτ0.le hτ1 hspec'
        (by linarith)).trans hpow₂.1
  have hy0 : 0 < x ^ (-H) := by positivity
  have hP : (38 + 2 * C₁) * x ^ (-H) + 2 * (C₂ * x ^ (-H)) + 2 * (C₂ * x ^ (-H)) ≤ x ^ (1 - H) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    calc _ = (38 + 2 * C₁ + 4 * C₂) * x ^ (-H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK4.trans hKx) hy0.le
  have hBδ : B * δ ≤ x ^ (-H) := by
    rw [hB, hδ, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hBδ0 : 0 ≤ B * δ := by positivity
  obtain ⟨f1, f2, f3⟩ := strip_powers hB₀ hH (by linarith) hmx hP hδ0
    (le_mul_of_one_le_left hδ0 hB1) hBδ0 hBδ
  -- the radii
  have hrad : ∀ R : ℝ, x ^ (1 / 3 : ℝ) ≤ R → R ≤ x / 10 ^ 4 → 0 < R ∧
      x ^ (1 / 3 : ℝ) / 10 ≤ 7 / 10 * R ∧ 10 ≤ R ∧ 10 * (b : ℝ) ≤ R ∧ 4 * R < unitDist i j := by
    intro R hR1 hR2
    have h12 : (100 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
      calc (100 : ℝ) = ((10 : ℝ) ^ 24) ^ (1 / 12 : ℝ) := by
            rw [show ((10 : ℝ) ^ 24) = (100 : ℝ) ^ (12 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hx24 (by norm_num)
    have h14 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h13 : x ^ (1 / 3 : ℝ) = x ^ (1 / 12 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have h15 : 100 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
      rw [h13]
      exact mul_le_mul_of_nonneg_right h12 (by linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    refine lt_of_lt_of_le ?_ hij
    linarith
  constructor
  · intro Q R hR1 hR2 hQ r _
    obtain ⟨g1, g2, g3, -, g5⟩ := hrad R hR1 hR2
    refine (strip_outer hχ h hν hR hτ0.le hτ1 hγ0 hγ1 hkey hP₁ hP₂ g1 g2 g3 g5 hQ r).trans ?_
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) f2
    linarith [mul_nonneg hC₂.le hy0.le]
  · intro Q R hR1 hR2 hQ
    obtain ⟨g1, g2, g3, g4, g5⟩ := hrad R hR1 hR2
    exact (strip_copies hχ h hν hR hA0 hτ0.le hτ1 hγ0 hγ1 hδ0 hB1 f1 hkey hP₁ hP₂ g1 g2 g3 g4 g5
      hQ).trans f3

end AndersonEdge
