module

public import Anderson2D.Boundary.Layer
public import Anderson2D.Boundary.ShiftTrace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Eight tests with a common weight, §38.1.3

The test resolvents, test vectors and failure events of the eight tests, the corner weight and
box, the bound on the plane compression when all tests pass, and the length of the set of
failing shifts of one triple.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Boundary

open Anderson2D.Transmission Anderson2D.Transmission.Resonant

variable {m : ℕ}

/-! ### Eight tests with a common weight, §38.1.3 -/

/-- `G_η = (H - iΠ₀ - iηQ)⁻¹`. -/
def testRes (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ)
    (η : ℝ) : Matrix (LayerIdx m) (LayerIdx m) ℂ :=
  (cornerHam T fr u - Complex.I • singleProj - (Complex.I * η) • planeProj fr)⁻¹

/-- The test vector `b = r_j` of the triple `ν`, extended by zero. -/
def testVec (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) : LayerIdx m → ℂ :=
  Sum.elim 0 fun c => if c.1 = ν then ((fr.r ν j c.2 : ℝ) : ℂ) else 0

/-- The failure event `E_b = {η Im(bᵀ G_η b) ≥ 1/40}`. -/
def TestFails (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ)
    (η : ℝ) (ν : Fin 4) (j : Fin 2) : Prop :=
  1 / 40 ≤ η * (testVec fr ν j ⬝ᵥ (testRes T fr u η *ᵥ testVec fr ν j)).im

/-- `𝒢`: all eight tests pass. -/
def TestsPass (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ)
    (η : ℝ) : Prop :=
  ∀ ν j, ¬ TestFails T fr u η ν j

/-- `ρ₀ = ‖Π (H - iΠ)⁻¹ k‖²`. -/
def cornerWeight (T : Matrix (LayerIdx m) (LayerIdx m) ℂ) (fr : LayerFrame) (k : LayerIdx m → ℂ)
    (u : Fin 4 × Fin 3 → ℝ) : ℝ :=
  vecSq (layerProj fr *ᵥ ((cornerHam T fr u - Complex.I • layerProj fr)⁻¹ *ᵥ k))

/-- The box `[-h, h]^{12}` of the corner uniforms. -/
def cornerBox (h : ℝ) : Set (Fin 4 × Fin 3 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-h) h

/-! ### Quadratic forms and inverses -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `v* v = ‖v‖²`. -/
private theorem tests_star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = (vecSq v : ℂ) := by
  simp only [dotProduct, vecSq, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

/-- For invertible `B` and `x = B⁻¹ z`: `Im(z* B⁻¹ z) = -Im(x* B x)`, §38.1.2 [step:I2]. -/
private theorem tests_im_inv {B : Matrix ι ι ℂ} (hB : IsUnit B.det) (z : ι → ℂ) :
    (star z ⬝ᵥ (B⁻¹ *ᵥ z)).im = -(star (B⁻¹ *ᵥ z) ⬝ᵥ (B *ᵥ (B⁻¹ *ᵥ z))).im := by
  have h : B *ᵥ (B⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  rw [h, Matrix.star_dotProduct z, Complex.star_def, Complex.conj_im]

/-- The quadratic form of a real diagonal matrix is real: `x* diag(d) x = Σ d_p |x_p|²`. -/
private theorem tests_dot_diag (d : ι → ℝ) (x : ι → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ x) =
      ((∑ p, d p * ‖x p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, show (starRingEnd ℂ) (x p) * ((d p : ℂ) * x p) =
    (d p : ℂ) * ((starRingEnd ℂ) (x p) * x p) by ring, Complex.conj_mul']
  push_cast
  ring

omit [DecidableEq ι] in
/-- Cauchy–Schwarz for a family of linear combinations:
`Σ_l |Σ_k c_k d_{kl}|² ≤ (Σ_k |c_k|²) Σ_{k,l} |d_{kl}|²`. -/
private theorem tests_cs {κ : Type*} [Fintype κ] (c : κ → ℂ) (d : κ → ι → ℂ) :
    ∑ l, ‖∑ k, c k * d k l‖ ^ 2 ≤ (∑ k, ‖c k‖ ^ 2) * ∑ k, ∑ l, ‖d k l‖ ^ 2 := by
  have h1 : ∀ l, ‖∑ k, c k * d k l‖ ^ 2 ≤ (∑ k, ‖c k‖ ^ 2) * ∑ k, ‖d k l‖ ^ 2 := by
    intro l
    have h2 : ‖∑ k, c k * d k l‖ ≤ ∑ k, ‖c k‖ * ‖d k l‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
    calc ‖∑ k, c k * d k l‖ ^ 2 ≤ (∑ k, ‖c k‖ * ‖d k l‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ (∑ k, ‖c k‖ ^ 2) * ∑ k, ‖d k l‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ∑ l, ‖∑ k, c k * d k l‖ ^ 2 ≤ ∑ l, (∑ k, ‖c k‖ ^ 2) * ∑ k, ‖d k l‖ ^ 2 :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (∑ k, ‖c k‖ ^ 2) * ∑ k, ∑ l, ‖d k l‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

end Generic

/-! ### The plane projection in the test vectors -/

/-- `Q = Σ_{ν,j} b b^T` over the eight test vectors, entrywise. -/
private theorem tests_planeProj_apply (fr : LayerFrame) (p q : LayerIdx m) :
    planeProj fr p q = ∑ k : Fin 4 × Fin 2, testVec fr k.1 k.2 p * testVec fr k.1 k.2 q := by
  rcases p with i | ⟨ν, a⟩ <;> rcases q with i' | ⟨ν', a'⟩ <;>
    simp [planeProj, layerProj, singleProj, layerBasis, testVec, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.diagonal] <;> split_ifs <;> simp_all

/-- `Q x = Σ_{ν,j} (bᵀx) b`. -/
private theorem tests_planeProj_mulVec (fr : LayerFrame) (x : LayerIdx m → ℂ) :
    planeProj fr *ᵥ x =
      ∑ k : Fin 4 × Fin 2, (testVec fr k.1 k.2 ⬝ᵥ x) • testVec fr k.1 k.2 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, tests_planeProj_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by ring

/-- The eight test vectors are orthonormal. -/
private theorem tests_testVec_dot (fr : LayerFrame) (k k' : Fin 4 × Fin 2) :
    testVec (m := m) fr k.1 k.2 ⬝ᵥ testVec fr k'.1 k'.2 = if k = k' then 1 else 0 := by
  obtain ⟨ν, j⟩ := k
  obtain ⟨ν', j'⟩ := k'
  have h := fr.orthonormal ν j j'
  simp only [dotProduct, Fin.sum_univ_three] at h
  by_cases hν : ν = ν'
  · subst hν
    by_cases hj : j = j'
    · subst hj
      simp only [↓reduceIte] at h
      simp [dotProduct, testVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
      exact_mod_cast h
    · simp only [hj, ↓reduceIte] at h
      simp [dotProduct, testVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
        hj]
      exact_mod_cast h
  · simp [dotProduct, testVec, Fintype.sum_sum_type, Fintype.sum_prod_type, hν]
    intro h'
    exact absurd h'.symm hν

/-- The test vectors are real. -/
private theorem tests_star_testVec (fr : LayerFrame) (ν : Fin 4) (j : Fin 2) :
    star (testVec (m := m) fr ν j) = testVec fr ν j := by
  funext p
  rcases p with i | ⟨ν', a⟩ <;> simp [testVec]
  split_ifs <;> simp

/-- `bᵀ (Q x) = bᵀ x` for each test vector `b`. -/
private theorem tests_dot_planeProj (fr : LayerFrame) (k : Fin 4 × Fin 2)
    (x : LayerIdx m → ℂ) :
    testVec fr k.1 k.2 ⬝ᵥ (planeProj fr *ᵥ x) = testVec fr k.1 k.2 ⬝ᵥ x := by
  rw [tests_planeProj_mulVec, dotProduct_sum]
  simp only [dotProduct_smul, tests_testVec_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- `Q (Q x) = Q x`. -/
private theorem tests_planeProj_idem (fr : LayerFrame) (x : LayerIdx m → ℂ) :
    planeProj fr *ᵥ (planeProj fr *ᵥ x) = planeProj fr *ᵥ x := by
  rw [tests_planeProj_mulVec fr (planeProj fr *ᵥ x)]
  simp only [tests_dot_planeProj]
  rw [← tests_planeProj_mulVec]

/-- `x* (Q x) = Σ_{ν,j} |bᵀx|²`. -/
private theorem tests_dot_planeProj_self (fr : LayerFrame) (x : LayerIdx m → ℂ) :
    star x ⬝ᵥ (planeProj fr *ᵥ x) =
      ((∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [tests_planeProj_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct, tests_star_testVec, mul_comm,
    Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- `‖Q x‖² = Σ_{ν,j} |bᵀx|²`. -/
private theorem tests_vecSq_planeProj (fr : LayerFrame) (x : LayerIdx m → ℂ) :
    vecSq (planeProj fr *ᵥ x) = ∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ x‖ ^ 2 := by
  have h := tests_dot_planeProj_self fr (planeProj fr *ᵥ x)
  simp only [tests_dot_planeProj, tests_planeProj_idem, tests_star_dot_self] at h
  exact_mod_cast h

/-- The squared Euclidean norm is nonnegative. -/
private theorem tests_vecSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Bessel's inequality for the test vectors: `Σ_{ν,j} |bᵀx|² ≤ ‖x‖²`. -/
private theorem tests_bessel (fr : LayerFrame) (x : LayerIdx m → ℂ) :
    ∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ x‖ ^ 2 ≤ vecSq x := by
  set y := planeProj fr *ᵥ x with hy
  set S := ∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ x‖ ^ 2 with hS
  have h0 := tests_vecSq_nonneg (x - y)
  have h1 : star (x - y) ⬝ᵥ (x - y) =
      star x ⬝ᵥ x - star x ⬝ᵥ y - star y ⬝ᵥ x + star y ⬝ᵥ y := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    ring
  have hxy : star x ⬝ᵥ y = (S : ℂ) := tests_dot_planeProj_self fr x
  have hyx : star y ⬝ᵥ x = (S : ℂ) := by
    rw [Matrix.star_dotProduct, hxy, Complex.star_def, Complex.conj_ofReal]
  have hyy : star y ⬝ᵥ y = (S : ℂ) := by
    rw [tests_star_dot_self, hy, tests_vecSq_planeProj]
  rw [tests_star_dot_self, tests_star_dot_self, hxy, hyx, hyy] at h1
  have h2 : vecSq (x - y) = vecSq x - S := by
    have h3 : ((vecSq (x - y) : ℝ) : ℂ) = ((vecSq x - S : ℝ) : ℂ) := by
      rw [h1]
      push_cast
      ring
    exact_mod_cast h3
  linarith

/-- `singleProj` is the real diagonal matrix of the singles. -/
private theorem tests_singleProj_eq :
    (singleProj : Matrix (LayerIdx m) (LayerIdx m) ℂ) =
      Matrix.diagonal fun p => ((Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p : ℝ) : ℂ) := by
  unfold singleProj
  congr 1
  funext p
  rcases p with i | c <;> simp

/-- The absorption of `H - iΠ₀ - iηQ`, §38.1.3 [step:I3]:
`-Im x*(H - iΠ₀ - iηQ)x ≥ -Im x*Tx + η Σ_{ν,j} |bᵀx|²`. -/
private theorem tests_absorb (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (u : Fin 4 × Fin 3 → ℝ) (η : ℝ) (x : LayerIdx m → ℂ) :
    -(star x ⬝ᵥ (T *ᵥ x)).im + η * ∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ x‖ ^ 2 ≤
      -(star x ⬝ᵥ ((cornerHam T fr u - Complex.I • singleProj -
        (Complex.I * η) • planeProj fr) *ᵥ x)).im := by
  have hD := tests_dot_diag (fun p => cornerDiag fr u p) x
  have hS := tests_dot_diag (fun p : LayerIdx m => Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p) x
  have hQ := tests_dot_planeProj_self fr x
  rw [← tests_singleProj_eq] at hS
  have hnn : 0 ≤ ∑ p : LayerIdx m, Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) p * ‖x p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (by rcases p <;> simp) (sq_nonneg _)
  simp only [cornerHam, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hD, hS, hQ, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, Complex.mul_re]
  nlinarith

/-- `bₗᵀ G (Q z) = Σ_{ν,j} (bᵀz) (bₗᵀ G b)`. -/
private theorem tests_dot_mulVec_planeProj (fr : LayerFrame)
    (G : Matrix (LayerIdx m) (LayerIdx m) ℂ) (z : LayerIdx m → ℂ) (l : Fin 4 × Fin 2) :
    testVec fr l.1 l.2 ⬝ᵥ (G *ᵥ (planeProj fr *ᵥ z)) =
      ∑ k : Fin 4 × Fin 2,
        (testVec fr k.1 k.2 ⬝ᵥ z) * (testVec fr l.1 l.2 ⬝ᵥ (G *ᵥ testVec fr k.1 k.2)) := by
  rw [tests_planeProj_mulVec, Matrix.mulVec_sum, dotProduct_sum]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-! ### The plane compression on `𝒢`, (38.6) [eq:I6] -/

/-- (38.6): on `𝒢`, `‖Q (H - iΠ₀)⁻¹ Q‖ ≤ η⁻¹`. -/
theorem test_complement (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (hT : Tᵀ = T) (hP : IsPassive T) (u : Fin 4 × Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hG : IsUnit (cornerHam T fr u - Complex.I • singleProj -
      (Complex.I * η) • planeProj fr).det)
    (hG' : IsUnit (cornerHam T fr u - Complex.I • singleProj).det)
    (hpass : TestsPass T fr u η) :
    resOpLe (planeProj fr * (cornerHam T fr u - Complex.I • singleProj)⁻¹ * planeProj fr)
      η⁻¹ := by
  set A₀ := cornerHam T fr u - Complex.I • singleProj with hA₀
  set Aη := cornerHam T fr u - Complex.I • singleProj - (Complex.I * η) • planeProj fr with hAη
  set S : ℝ := ∑ k : Fin 4 × Fin 2, ∑ l : Fin 4 × Fin 2,
    ‖testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ testVec fr k.1 k.2)‖ ^ 2 with hSdef
  -- each passing test bounds one column of `Q G_η Q`
  have hk : ∀ k : Fin 4 × Fin 2, η ^ 2 * ∑ l : Fin 4 × Fin 2,
      ‖testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ testVec fr k.1 k.2)‖ ^ 2 ≤ 1 / 40 := by
    intro k
    have h1 := tests_absorb fr T u η (Aη⁻¹ *ᵥ testVec fr k.1 k.2)
    have h2 := tests_im_inv hG (testVec fr k.1 k.2)
    have h3 := hP (Aη⁻¹ *ᵥ testVec fr k.1 k.2)
    have h4 := hpass k.1 k.2
    unfold TestFails testRes at h4
    rw [tests_star_testVec] at h2
    push Not at h4
    have h5 : 0 ≤ ∑ l : Fin 4 × Fin 2,
        ‖testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ testVec fr k.1 k.2)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hS : η ^ 2 * S ≤ 1 / 5 := by
    rw [hSdef, Finset.mul_sum]
    calc ∑ k : Fin 4 × Fin 2, η ^ 2 * ∑ l : Fin 4 × Fin 2,
          ‖testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ testVec fr k.1 k.2)‖ ^ 2
        ≤ ∑ _k : Fin 4 × Fin 2, (1 / 40 : ℝ) := Finset.sum_le_sum fun k _ => hk k
      _ = 1 / 5 := by simp; norm_num
  -- `‖Q G_η Q z‖² ≤ S ‖Q z‖²` in the coordinates of the test vectors
  have hHS : ∀ z : LayerIdx m → ℂ, ∑ l : Fin 4 × Fin 2,
      ‖testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ (planeProj fr *ᵥ z))‖ ^ 2 ≤
        (∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ z‖ ^ 2) * S := by
    intro z
    have h := tests_cs (fun k : Fin 4 × Fin 2 => testVec fr k.1 k.2 ⬝ᵥ z)
      (fun k l : Fin 4 × Fin 2 => testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ testVec fr k.1 k.2))
    simp only [tests_dot_mulVec_planeProj]
    rw [hSdef]
    exact h
  intro v
  change vecSq _ ≤ η⁻¹ ^ 2 * vecSq v
  set x := A₀⁻¹ *ᵥ (planeProj fr *ᵥ v) with hx
  have hQx : (planeProj fr * A₀⁻¹ * planeProj fr) *ᵥ v = planeProj fr *ᵥ x := by
    rw [hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hQx, tests_vecSq_planeProj]
  -- the resolvent identity in `η`
  have hA₀x : A₀ *ᵥ x = planeProj fr *ᵥ v := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₀ hG', Matrix.one_mulVec]
  have hAηx : Aη *ᵥ x = planeProj fr *ᵥ v - (Complex.I * η) • (planeProj fr *ᵥ x) := by
    rw [hAη, Matrix.sub_mulVec, ← hA₀, hA₀x, Matrix.smul_mulVec]
  have hxeq : x = Aη⁻¹ *ᵥ (planeProj fr *ᵥ v) -
      (Complex.I * η) • (Aη⁻¹ *ᵥ (planeProj fr *ᵥ x)) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← hAηx, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul Aη hG, Matrix.one_mulVec]
  -- coordinates
  set cx : Fin 4 × Fin 2 → ℂ := fun l => testVec fr l.1 l.2 ⬝ᵥ x with hcx
  set cw : Fin 4 × Fin 2 → ℂ := fun l =>
    testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ (planeProj fr *ᵥ v)) with hcw
  set cy : Fin 4 × Fin 2 → ℂ := fun l =>
    testVec fr l.1 l.2 ⬝ᵥ (Aη⁻¹ *ᵥ (planeProj fr *ᵥ x)) with hcy
  have hc : cx = cw - (Complex.I * η) • cy := by
    funext l
    simp only [hcx, hcw, hcy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hxeq]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hn : ∀ c : Fin 4 × Fin 2 → ℂ,
      ‖(WithLp.toLp 2 c : EuclideanSpace ℂ (Fin 4 × Fin 2))‖ ^ 2 = ∑ l, ‖c l‖ ^ 2 := by
    intro c
    rw [EuclideanSpace.norm_sq_eq]
  set X := ‖(WithLp.toLp 2 cx : EuclideanSpace ℂ (Fin 4 × Fin 2))‖ with hX
  set W := ‖(WithLp.toLp 2 cw : EuclideanSpace ℂ (Fin 4 × Fin 2))‖ with hW
  set Y := ‖(WithLp.toLp 2 cy : EuclideanSpace ℂ (Fin 4 × Fin 2))‖ with hY
  have hX0 : 0 ≤ X := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hV0 : 0 ≤ vecSq v := tests_vecSq_nonneg v
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX2 : X ^ 2 = ∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ x‖ ^ 2 := hn cx
  have hW2 : W ^ 2 ≤ (∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ v‖ ^ 2) * S :=
    (hn cw).le.trans (hHS v)
  have hY2 : Y ^ 2 ≤ X ^ 2 * S := by
    rw [hX2]
    exact (hn cy).le.trans (hHS x)
  have hbes := tests_bessel fr v
  have htri : X ≤ W + η * Y := by
    rw [hX, hc, WithLp.toLp_sub, WithLp.toLp_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hη.le,
      one_mul]
  -- `η W ≤ ‖v‖/2` and `η Y ≤ X/2`
  have hW' : (η * W) ^ 2 ≤ (Real.sqrt (vecSq v) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hV0, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hW2 (sq_nonneg η),
      mul_le_mul_of_nonneg_left hbes (sq_nonneg η)]
  have hY' : (η * Y) ^ 2 ≤ (X / 2) ^ 2 := by
    rw [div_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hY2 (sq_nonneg η), sq_nonneg X]
  have hW'' : η * W ≤ Real.sqrt (vecSq v) / 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hW'
  have hY'' : η * Y ≤ X / 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hY'
  have hfin : η * X ≤ Real.sqrt (vecSq v) := by nlinarith
  have hfin2 : η ^ 2 * X ^ 2 ≤ vecSq v := by
    have := pow_le_pow_left₀ (by positivity) hfin 2
    rwa [mul_pow, Real.sq_sqrt hV0] at this
  rw [← hX2]
  calc X ^ 2 = η⁻¹ ^ 2 * (η ^ 2 * X ^ 2) := by field_simp
    _ ≤ η⁻¹ ^ 2 * vecSq v := mul_le_mul_of_nonneg_left hfin2 (by positivity)

/-! ### The determinant in a partial shift, §38.1.2 [step:I2] -/

section Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The polynomial `det(A + X E)` evaluates to `det(A + x E)`. -/
private theorem tests_eval_det (A E : Matrix ι ι ℂ) (x : ℂ) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det.eval x =
      (A + x • E).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Jacobi's formula through the roots: for `det(A + c E) ≠ 0`,
`Tr((A + c E)⁻¹ E) = Σ_z 1/(c - z)` over the roots `z` of `det(A + X E)`, §38.1.2 [step:I2]. -/
private theorem tests_trace_inv {A E : Matrix ι ι ℂ} {c : ℂ} (hc : (A + c • E).det ≠ 0) :
    Matrix.trace ((A + c • E)⁻¹ * E) =
      ((A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det.roots.map
        fun z => 1 / (c - z)).sum := by
  set P := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det
    with hP
  set B := A + c • E with hB
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hc
  have hev : P.eval c = B.det := tests_eval_det A E c
  have hcomp : P.comp (Polynomial.X + Polynomial.C c) =
      (B.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det := by
    rw [hP]
    change Polynomial.compRingHom (Polynomial.X + Polynomial.C c) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [hB]
    ring
  have hfac : (B.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det =
      Polynomial.C B.det *
        (1 + (Polynomial.X : Polynomial ℂ) • (B⁻¹ * E).map Polynomial.C).det := by
    have h1 : Polynomial.C B.det = (B.map Polynomial.C).det := by
      rw [RingHom.map_det]
      rfl
    rw [h1, ← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hu, Matrix.one_mul]
  have hder : (P.derivative).eval c = B.det * Matrix.trace (B⁻¹ * E) := by
    have h1 := congrArg (fun p => (Polynomial.derivative p).eval 0) hcomp
    simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add] at h1
    rw [h1, hfac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Matrix.derivative_det_one_add_X_smul]
  have hsplit := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero
    (x := c) (by rw [hev]; exact hc)
  rw [← hsplit, hder, hev, mul_div_cancel_left₀ _ hc]

/-- A root `z` of `det(A + X diag(e))` has `Im z ≥ 0` when `A` is passive and `e ≥ 0`. -/
private theorem tests_root_im {A : Matrix ι ι ℂ} (hA : IsPassive A) {e : ι → ℝ}
    (he : ∀ p, 0 ≤ e p) {z : ℂ}
    (hz : z ∈ (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
      (Matrix.diagonal fun p => (e p : ℂ)).map Polynomial.C).det.roots) : 0 ≤ z.im := by
  set E := Matrix.diagonal fun p => (e p : ℂ) with hE
  obtain ⟨hP0, hroot⟩ := Polynomial.mem_roots'.mp hz
  have h0 : (A + z • E).det = 0 := by rw [← tests_eval_det]; exact hroot
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [Matrix.add_mulVec, Matrix.smul_mulVec] at hAv
  have hAv' : A *ᵥ v = -(z • (E *ᵥ v)) := eq_neg_of_add_eq_zero_left hAv
  have hq := tests_dot_diag e v
  set r := ∑ p, e p * ‖v p‖ ^ 2 with hr
  have key := hA v
  rw [hAv', dotProduct_neg, dotProduct_smul, smul_eq_mul, hq] at key
  simp only [Complex.neg_im, neg_neg, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero] at key
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun p _ => mul_nonneg (he p) (sq_nonneg _)
  by_contra hneg
  push Not at hneg
  have hr1 : r = 0 := by nlinarith
  have hEv : E *ᵥ v = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      fun p _ => mul_nonneg (he p) (sq_nonneg ‖v p‖)).mp hr1
    funext p
    have hp := h p (Finset.mem_univ p)
    rw [hE, Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp hp with h1 | h1
    · simp [h1]
    · simp [norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)]
  apply hP0
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_zero, tests_eval_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, hEv, smul_zero, add_zero, hAv', hEv, smul_zero,
    neg_zero]

/-- `deg det(A + X diag(e)) ≤ #{p : e p ≠ 0}`. -/
private theorem tests_natDegree_le (A : Matrix ι ι ℂ) (e : ι → ℝ) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
      (Matrix.diagonal fun p => (e p : ℂ)).map Polynomial.C).det.natDegree ≤
      ∑ p, if e p = 0 then 0 else 1 := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases he : e i = 0
  · have h : (if σ i = i then ((e (σ i) : ℝ) : ℂ) else 0) = 0 := by
      split_ifs with h
      · rw [h, he, Complex.ofReal_zero]
      · rfl
    rw [h, Polynomial.C_0, mul_zero, add_zero, Polynomial.natDegree_C]
    exact Nat.zero_le _
  · simp only [he, ↓reduceIte]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le _
    · exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C])

end Shift

/-! ### The Cauchy integral, §38.1.2 [step:I2] -/

/-- `Im (1/(y − z)) = Im z / ((y − Re z)² + (Im z)²)` for real `y`. -/
private theorem tests_im_inv_sub (z : ℂ) (y : ℝ) :
    (1 / ((y : ℂ) - z)).im = z.im * ((y - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [one_div, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re, zero_sub,
    neg_neg, div_eq_mul_inv]
  congr 2
  ring

/-- The Cauchy integral `∫ Im (1/(y − z)) dy ≤ π` for `Im z ≥ 0`. -/
private theorem tests_cauchy_le {z : ℂ} (hz : 0 ≤ z.im) :
    ∫⁻ y : ℝ, ENNReal.ofReal (1 / ((y : ℂ) - z)).im ≤ ENNReal.ofReal Real.pi := by
  simp only [tests_im_inv_sub]
  set a := z.re
  set b := z.im
  rcases hz.lt_or_eq with hb | hb
  · have hfun : (fun y : ℝ => b * ((y - a) ^ 2 + b ^ 2)⁻¹) =
        fun y : ℝ => b⁻¹ * (fun x : ℝ => (1 + (x / b) ^ 2)⁻¹) (y - a) := by
      funext y
      have : 0 < (y - a) ^ 2 + b ^ 2 := by positivity
      field_simp
      ring
    have hint : Integrable (fun y : ℝ => b * ((y - a) ^ 2 + b ^ 2)⁻¹) := by
      rw [hfun]
      exact ((integrable_inv_one_add_sq.comp_div hb.ne').comp_sub_right a).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity), hfun,
      integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => (1 + (x / b) ^ 2)⁻¹) a,
      Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq,
      abs_of_pos hb, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  · simp [← hb]

/-- `ofReal (Im Σ f) ≤ Σ g` when `ofReal (Im f z) ≤ g z` on the multiset. -/
private theorem tests_ofReal_sum_le (s : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℝ≥0∞)
    (h : ∀ z ∈ s, ENNReal.ofReal (f z).im ≤ g z) :
    ENNReal.ofReal ((s.map f).sum.im) ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    exact ENNReal.ofReal_add_le.trans (add_le_add (h a (Multiset.mem_cons_self a t))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)))

/-- A multiset sum of measurable functions is measurable, and its lower integral is the sum of
the lower integrals. -/
private theorem tests_lintegral_sum (s : Multiset ℂ) (F : ℂ → ℝ → ℝ≥0∞)
    (hF : ∀ z, Measurable (F z)) :
    Measurable (fun y => (s.map fun z => F z y).sum) ∧
      ∫⁻ y, (s.map fun z => F z y).sum = (s.map fun z => ∫⁻ y, F z y).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨(hF a).add ih.1, by rw [lintegral_add_left (hF a), ih.2]⟩

/-! ### The shifted trace bound on a coordinate block, (38.3) [eq:I3] -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (38.3) [eq:I3] with the shift acting on the block where `e ≠ 0`: if `f s ≤ Im Tr((A + s E)⁻¹ E)`
wherever `A + s E` is invertible and `f s ≤ 0` elsewhere, with `E = diag(e)`, `e ≥ 0` and `A`
passive, then `∫ f⁺ ≤ π #{p : e p ≠ 0}`, through a measurable majorant. -/
private theorem tests_block_trace {A : Matrix ι ι ℂ} (hA : IsPassive A) {e : ι → ℝ}
    (he : ∀ p, 0 ≤ e p) (f : ℝ → ℝ)
    (hf : ∀ s : ℝ, IsUnit (A + (s : ℂ) • Matrix.diagonal (fun p => (e p : ℂ))).det →
      f s ≤ (Matrix.trace ((A + (s : ℂ) • Matrix.diagonal (fun p => (e p : ℂ)))⁻¹ *
        Matrix.diagonal (fun p => (e p : ℂ)))).im)
    (hf0 : ∀ s : ℝ, ¬ IsUnit (A + (s : ℂ) • Matrix.diagonal (fun p => (e p : ℂ))).det →
      f s ≤ 0) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ s, ENNReal.ofReal (f s) ≤ g s) ∧
      ∫⁻ s, g s ≤ ENNReal.ofReal (Real.pi * ∑ p, if e p = 0 then 0 else 1) := by
  set E := Matrix.diagonal fun p => (e p : ℂ) with hE
  set P := (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • E.map Polynomial.C).det
    with hP
  set F : ℂ → ℝ → ℝ≥0∞ := fun z y => ENNReal.ofReal (1 / ((y : ℂ) - z)).im with hF
  have hFm : ∀ z, Measurable (F z) := fun z => by
    simp only [hF, tests_im_inv_sub]
    fun_prop
  obtain ⟨hgm, hgi⟩ := tests_lintegral_sum P.roots F hFm
  refine ⟨fun s => (P.roots.map fun z => F z s).sum, hgm, fun s => ?_, ?_⟩
  · by_cases hu : IsUnit (A + (s : ℂ) • E).det
    · refine (ENNReal.ofReal_le_ofReal (hf s hu)).trans ?_
      rw [tests_trace_inv (isUnit_iff_ne_zero.mp hu)]
      exact tests_ofReal_sum_le _ _ _ fun z _ => le_rfl
    · rw [ENNReal.ofReal_of_nonpos (hf0 s hu)]
      exact zero_le
  · rw [hgi]
    calc (P.roots.map fun z => ∫⁻ y, F z y).sum
        ≤ Multiset.card (P.roots.map fun z => ∫⁻ y, F z y) • ENNReal.ofReal Real.pi := by
          refine Multiset.sum_le_card_nsmul _ _ fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          exact tests_cauchy_le (tests_root_im hA he hz)
      _ ≤ (∑ p, if e p = 0 then 0 else 1 : ℕ) • ENNReal.ofReal Real.pi := by
          rw [Multiset.card_map]
          exact nsmul_le_nsmul_left zero_le
            ((Polynomial.card_roots' _).trans (tests_natDegree_le A e))
      _ = ENNReal.ofReal (Real.pi * ∑ p, if e p = 0 then 0 else 1) := by
          rw [nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le]
          congr 1
          rw [← ENNReal.ofReal_natCast]
          congr 1
          push_cast
          rfl

end Block

/-- For invertible passive `B` and a real vector `w`: `Im(wᵀ B⁻¹ w) ≥ 0`, §38.1.2 [step:I2]. -/
private theorem tests_im_real_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : IsUnit B.det) (hP : IsPassive B) (w : ι → ℝ) :
    0 ≤ ((fun p => (w p : ℂ)) ⬝ᵥ (B⁻¹ *ᵥ fun p => (w p : ℂ))).im := by
  have hs : star (fun p => (w p : ℂ)) = fun p => (w p : ℂ) := by
    funext p
    simp [Complex.conj_ofReal]
  have h := tests_im_inv hB (fun p => (w p : ℂ))
  rw [hs] at h
  rw [h]
  exact hP _

/-! ### One triple -/

/-- `r₁, r₂, n` is an orthonormal basis of each triple: `Σ_j r_j r_jᵀ + n nᵀ = I₃`,
§38.1.1 [step:I1]. -/
private theorem tests_frame_complete (fr : LayerFrame) (ν : Fin 4) (a a' : Fin 3) :
    (∑ j : Fin 2, fr.r ν j a * fr.r ν j a') + layerNormal a * layerNormal a' =
      if a = a' then 1 else 0 := by
  have h := congrFun (congrFun (layerBasis_orthogonal (m := 0) fr).2 (Sum.inr (ν, a)))
    (Sum.inr (ν, a'))
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    layerBasis, Matrix.one_apply] at h
  rw [Fin.sum_univ_two, h]

/-- The quadratic form of `G` on a vector of the triple `ν` with real entries `w`. -/
private theorem tests_tri_form (G : Matrix (LayerIdx m) (LayerIdx m) ℂ) (ν : Fin 4)
    (w : Fin 3 → ℝ) :
    (fun p => ((Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then w c.2 else 0) p : ℝ) : ℂ))
        ⬝ᵥ (G *ᵥ fun p =>
          ((Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then w c.2 else 0) p : ℝ) : ℂ)) =
      ∑ a : Fin 3, ∑ a' : Fin 3,
        (w a : ℂ) * G (Sum.inr (ν, a)) (Sum.inr (ν, a')) * (w a' : ℂ) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.mul_sum,
    apply_ite, ite_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- `Tr(G I_ν) = Σ_j r_jᵀ G r_j + nᵀ G n` for the triple `ν`, with `I_ν` the identity of the
triple. -/
private theorem tests_trace_split (fr : LayerFrame) (G : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (ν : Fin 4) :
    Matrix.trace (G * Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then 1 else 0) p : ℝ) : ℂ)) =
      (∑ j : Fin 2, ∑ a : Fin 3, ∑ a' : Fin 3,
          (fr.r ν j a : ℂ) * G (Sum.inr (ν, a)) (Sum.inr (ν, a')) * (fr.r ν j a' : ℂ)) +
        ∑ a : Fin 3, ∑ a' : Fin 3,
          (layerNormal a : ℂ) * G (Sum.inr (ν, a)) (Sum.inr (ν, a')) * (layerNormal a' : ℂ) := by
  have htr : Matrix.trace (G * Matrix.diagonal fun p =>
      ((Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then 1 else 0) p : ℝ) : ℂ)) =
      ∑ a : Fin 3, G (Sum.inr (ν, a)) (Sum.inr (ν, a)) := by
    simp [Matrix.trace, Matrix.mul_diagonal, Fintype.sum_sum_type, Fintype.sum_prod_type,
      apply_ite (fun r : ℝ => (r : ℂ)), mul_ite]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hδ : ∀ a : Fin 3, G (Sum.inr (ν, a)) (Sum.inr (ν, a)) = ∑ a' : Fin 3,
      G (Sum.inr (ν, a)) (Sum.inr (ν, a')) *
        (((∑ j : Fin 2, fr.r ν j a * fr.r ν j a') + layerNormal a * layerNormal a' : ℝ) : ℂ) := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [tests_frame_complete]
      simp only [↓reduceIte, Complex.ofReal_one, mul_one]
    · intro b _ hb
      rw [tests_frame_complete]
      simp only [Ne.symm hb, ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · simp
  rw [htr, Finset.sum_congr rfl fun a _ => hδ a]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three]
  push_cast
  ring

/-- For invertible passive `B` and a test vector `b` of the triple `ν`:
`Im(bᵀ B⁻¹ b) ≤ Im Tr(B⁻¹ I_ν)`. -/
private theorem tests_im_le_trace (fr : LayerFrame) {B : Matrix (LayerIdx m) (LayerIdx m) ℂ}
    (hB : IsUnit B.det) (hP : IsPassive B) (ν : Fin 4) (j : Fin 2) :
    (testVec fr ν j ⬝ᵥ (B⁻¹ *ᵥ testVec fr ν j)).im ≤
      (Matrix.trace (B⁻¹ * Matrix.diagonal fun p : LayerIdx m =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then 1 else 0) p : ℝ) : ℂ))).im := by
  have hv : ∀ w : Fin 3 → ℝ, 0 ≤ (∑ a : Fin 3, ∑ a' : Fin 3,
      (w a : ℂ) * B⁻¹ (Sum.inr (ν, a)) (Sum.inr (ν, a')) * (w a' : ℂ)).im := by
    intro w
    rw [← tests_tri_form]
    exact tests_im_real_nonneg hB hP _
  have hb : testVec fr ν j = fun p : LayerIdx m => ((Sum.elim (fun _ => (0 : ℝ))
      (fun c => if c.1 = ν then fr.r ν j c.2 else 0) p : ℝ) : ℂ) := by
    funext p
    rcases p with i | c <;> simp [testVec]
    split_ifs <;> simp
  have h0 := hv (fr.r ν 0)
  have h1 := hv (fr.r ν 1)
  have hn := hv layerNormal
  rw [tests_trace_split, hb, tests_tri_form, Complex.add_im, Fin.sum_univ_two, Complex.add_im]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h1) hn
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left h0) hn

/-- The shift `s` of the triple `ν` enters the corner Hamiltonian as `s I_ν`. -/
private theorem tests_cornerHam_update (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (fr : LayerFrame) (u : Fin 4 × Fin 3 → ℝ) (ν : Fin 4) (s : ℝ) :
    cornerHam T fr (Function.update u (ν, 0) s) =
      cornerHam T fr (Function.update u (ν, 0) 0) + (s : ℂ) • Matrix.diagonal fun p =>
        ((Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then 1 else 0) p : ℝ) : ℂ) := by
  simp only [cornerHam, add_assoc, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 2
  funext p
  rcases p with i | ⟨ν', a⟩
  · simp [cornerDiag]
  · simp [cornerDiag, Function.update_apply]
    split_ifs
    · simp_all
      ring
    · simp_all

/-! ### The length of the failing shifts, (38.8) [eq:I8] -/

/-- (38.8): at fixed `t` and fixed other triples, the shifts `s` of the tested triple
that fail the test have length at most `120 π η`. -/
theorem test_slice_length (fr : LayerFrame) (T : Matrix (LayerIdx m) (LayerIdx m) ℂ)
    (hT : Tᵀ = T) (hP : IsPassive T) (u : Fin 4 × Fin 3 → ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ν : Fin 4) (j : Fin 2) :
    volume {s : ℝ | TestFails T fr (Function.update u (ν, 0) s) η ν j} ≤
      ENNReal.ofReal (120 * Real.pi * η) := by
  set e : LayerIdx m → ℝ := fun p =>
    Sum.elim (fun _ => (0 : ℝ)) (fun c => if c.1 = ν then 1 else 0) p with he
  set E := Matrix.diagonal fun p => ((e p : ℝ) : ℂ) with hE
  set A := cornerHam T fr (Function.update u (ν, 0) 0) - Complex.I • singleProj -
    (Complex.I * η) • planeProj fr with hA
  have hAs : ∀ s : ℝ, cornerHam T fr (Function.update u (ν, 0) s) - Complex.I • singleProj -
      (Complex.I * η) • planeProj fr = A + (s : ℂ) • E := by
    intro s
    rw [hA, tests_cornerHam_update T fr u ν s]
    abel
  have hpas : ∀ s : ℝ, IsPassive (A + (s : ℂ) • E) := by
    intro s v
    rw [← hAs s]
    have h1 := tests_absorb fr T (Function.update u (ν, 0) s) η v
    have h2 := hP v
    have h3 : 0 ≤ η * ∑ k : Fin 4 × Fin 2, ‖testVec fr k.1 k.2 ⬝ᵥ v‖ ^ 2 :=
      mul_nonneg hη.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hA0 : IsPassive A := by simpa using hpas 0
  have he0 : ∀ p, 0 ≤ e p := by
    intro p
    rcases p with i | c
    · simp [he]
    · simp only [he, Sum.elim_inr]
      split_ifs <;> norm_num
  set f : ℝ → ℝ := fun s => (testVec fr ν j ⬝ᵥ ((A + (s : ℂ) • E)⁻¹ *ᵥ testVec fr ν j)).im
    with hf
  obtain ⟨g, hgm, hfg, hgi⟩ := tests_block_trace hA0 he0 f
    (fun s hs => tests_im_le_trace fr hs (hpas s) ν j)
    (fun s hs => by
      have hz : (A + (s : ℂ) • E)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hs
      change (testVec fr ν j ⬝ᵥ ((A + (s : ℂ) • E)⁻¹ *ᵥ testVec fr ν j)).im ≤ 0
      rw [hz, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_im])
  have hc : (Finset.univ.filter fun x : Fin 4 × Fin 3 => x.1 = ν).card = 3 := by
    fin_cases ν <;> decide
  have h3 : (∑ p, if e p = 0 then (0 : ℝ) else 1) = 3 := by
    simp [he, Fintype.sum_sum_type, hc]
  rw [h3] at hgi
  have hsub : {s : ℝ | TestFails T fr (Function.update u (ν, 0) s) η ν j} ⊆
      {s | ENNReal.ofReal (1 / (40 * η)) ≤ g s} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, TestFails, testRes] at hs ⊢
    rw [hAs s] at hs
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfg s)
    rw [div_le_iff₀ (by positivity)]
    simp only [hf]
    linarith
  have hε : ENNReal.ofReal (1 / (40 * η)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  calc volume {s : ℝ | TestFails T fr (Function.update u (ν, 0) s) η ν j}
      ≤ volume {s | ENNReal.ofReal (1 / (40 * η)) ≤ g s} := measure_mono hsub
    _ ≤ (∫⁻ s, g s) / ENNReal.ofReal (1 / (40 * η)) :=
        meas_ge_le_lintegral_div hgm.aemeasurable hε ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.pi * 3) / ENNReal.ofReal (1 / (40 * η)) := by gcongr
    _ = ENNReal.ofReal (120 * Real.pi * η) := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp
        ring

end Anderson2D.Boundary
