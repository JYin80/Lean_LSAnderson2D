module

public import AndersonEdge.Bridge
public import Anderson2D.Ward
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Anderson2D.Plane.Coupling
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# The resolvent with uniform absorption

The resolvent `G = (E - H - iη)⁻¹` of §75 [dense] on the torus for every real energy `E`: the Ward
identity, the comparison of two heights, the difference of two heights in the proof of Lemma 36
[up:basic], translations and the derivative in one site variable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace AndersonEdge

variable {l : ℕ} [NeZero l]

/-- The resolvent `G = (E - H - iη)⁻¹` of §75 [dense], with `λ = M^{-1/2}`. -/
def denseG (M E η : ℝ) (ω : Site l → ℝ) : Matrix (Site l) (Site l) ℂ :=
  (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω)⁻¹

/-- The matrix `E - iη - H` is invertible at every positive height. -/
private theorem denseG_isUnit (M E : ℝ) {η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) :
    IsUnit (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
      hamiltonian M ω) := by
  have hz : ((E : ℂ) - Complex.I * η).im ≠ 0 := by simpa using hη.ne'
  have h : IsUnit (hamiltonian M ω -
      ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Anderson2D.coupling_isUnit_det M ω hz)
  have h' := h.neg
  rwa [neg_sub] at h'

/-- `denseG` is a two-sided inverse at every positive height, and the matrix `S` of
Proposition 37 [up:dense] is `1 + 2iη G`. -/
theorem denseG_inv {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) :
    (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω) *
        denseG M E η ω = 1 ∧
      denseG M E η ω *
        (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω) = 1 ∧
      scatter M E η ω = 1 + (2 * Complex.I * η) • denseG M E η ω := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (denseG_isUnit M E hη ω)
  exact ⟨Matrix.mul_nonsing_inv _ h, Matrix.nonsing_inv_mul _ h, rfl⟩

/-- `denseG` is minus the resolvent `(H - z)⁻¹` at `z = E - iη`. -/
private theorem denseG_eq_neg (M E : ℝ) {η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) :
    denseG M E η ω = -(hamiltonian M ω -
      ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hz : ((E : ℂ) - Complex.I * η).im ≠ 0 := by simpa using hη.ne'
  rw [Matrix.mul_neg, ← Matrix.neg_mul, neg_sub]
  exact Matrix.mul_nonsing_inv _ (Anderson2D.coupling_isUnit_det M ω hz)

/-- The matrix `H` of (2.2) [eq:model] is symmetric. -/
private theorem denseG_ham_transpose (M : ℝ) (ω : Site l → ℝ) :
    (hamiltonian M ω).transpose = hamiltonian M ω := by
  have hH : (hamiltonian M ω).IsHermitian := Anderson2D.hamiltonian_isHermitian M ω
  have hr : ∀ x y, star (hamiltonian M ω x y) = hamiltonian M ω x y := by
    intro x y
    simp only [hamiltonian, hopping, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      star_add]
    split_ifs <;> simp
  ext x y
  rw [Matrix.transpose_apply, ← hr y x]
  exact hH.apply x y

/-- The Ward identity `∑_y |G_xy|² = Y_x / η` in the proof of Lemma 36 [up:basic], the symmetry of
`G`, the trivial bounds, and the unitarity of `S` in Proposition 37 [up:dense]. -/
theorem denseG_row {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) :
    (denseG M E η ω).transpose = denseG M E η ω ∧
      (∀ x, ∑ y, ‖denseG M E η ω x y‖ ^ 2 = (denseG M E η ω x x).im / η) ∧
      (∀ x, 0 < (denseG M E η ω x x).im) ∧ (∀ x y, ‖denseG M E η ω x y‖ ≤ 1 / η) ∧
      scatter M E η ω * (scatter M E η ω).conjTranspose = 1 := by
  have hz : ((E : ℂ) - Complex.I * η).im = -η := by simp
  have hz0 : ((E : ℂ) - Complex.I * η).im ≠ 0 := by rw [hz]; exact neg_ne_zero.2 hη.ne'
  obtain ⟨h1, h2, h3⟩ := denseG_inv (M := M) (E := E) hη ω
  have hsym : (denseG M E η ω).transpose = denseG M E η ω := by
    unfold denseG
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, denseG_ham_transpose]
  have hsymm : ∀ x y, denseG M E η ω x y = denseG M E η ω y x := fun x y =>
    congrFun (congrFun hsym y) x
  have hward : ∀ x, ∑ y, ‖denseG M E η ω x y‖ ^ 2 = (denseG M E η ω x x).im / η := by
    intro x
    have h : ((E : ℂ) - Complex.I * η).im * ∑ i, ‖(hamiltonian M ω -
          ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i x‖ ^ 2 =
        ((hamiltonian M ω -
          ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x x).im :=
      Anderson2D.coupling_im_mul_sum M ω hz0 x
    have hsum : ∑ y, ‖denseG M E η ω x y‖ ^ 2 = ∑ i, ‖(hamiltonian M ω -
          ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ i x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hsymm x y, denseG_eq_neg M E hη, Matrix.neg_apply, norm_neg]
    rw [eq_div_iff hη.ne', hsum, denseG_eq_neg M E hη, Matrix.neg_apply, Complex.neg_im, ← h, hz]
    ring
  refine ⟨hsym, hward, fun x => ?_, fun x y => ?_, ?_⟩
  · have hne : ∃ y, denseG M E η ω x y ≠ 0 := by
      by_contra hc
      push Not at hc
      have h := congrFun (congrFun h2 x) x
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      simp [hc] at h
    obtain ⟨y, hy⟩ := hne
    have hpos : 0 < ∑ y, ‖denseG M E η ω x y‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨y, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hy) 2⟩
    rw [hward x] at hpos
    exact (div_pos_iff_of_pos_right hη).1 hpos
  · have h : ‖(hamiltonian M ω -
          ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ x y‖ ≤
        1 / |((E : ℂ) - Complex.I * η).im| := Anderson2D.coupling_entry_le M ω hz0 x y
    rw [hz, abs_neg, abs_of_pos hη] at h
    rw [denseG_eq_neg M E hη, Matrix.neg_apply, norm_neg]
    exact h
  · set G := denseG M E η ω with hG
    set c : ℂ := 2 * Complex.I * η with hc
    set A := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω with hA
    have hcs : star c = -c := by simp [hc]
    have hH : (hamiltonian M ω).conjTranspose = hamiltonian M ω :=
      (Anderson2D.hamiltonian_isHermitian M ω).eq
    have hAc : A.conjTranspose = A + c • (1 : Matrix (Site l) (Site l) ℂ) := by
      have hzs : star ((E : ℂ) - Complex.I * η) = ((E : ℂ) - Complex.I * η) + c := by
        simp only [hc, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hA, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH,
        hzs, add_smul]
      abel
    have h4 : A.conjTranspose * G.conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, h2, Matrix.conjTranspose_one]
    have h5 : G.conjTranspose = G - c • (G * G.conjTranspose) := by
      have h6 : G * (A.conjTranspose * G.conjTranspose) = G := by rw [h4, Matrix.mul_one]
      rw [hAc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
        ← Matrix.mul_assoc, h2, Matrix.one_mul] at h6
      exact eq_sub_of_add_eq h6
    have h7 : G = G.conjTranspose + c • (G * G.conjTranspose) := by
      conv_rhs => arg 1; rw [h5]
      abel
    have h8 : G - G.conjTranspose = c • (G * G.conjTranspose) := sub_eq_of_eq_add' h7
    rw [h3, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hcs,
      neg_smul, ← sub_eq_add_neg, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    calc (1 : Matrix (Site l) (Site l) ℂ) - c • G.conjTranspose +
          (c • G - c • c • (G * G.conjTranspose))
        = 1 + c • (G - G.conjTranspose - c • (G * G.conjTranspose)) := by
          rw [smul_sub, smul_sub]; abel
      _ = 1 := by rw [h8, sub_self, smul_zero, add_zero]

/-- The entries of `U diag(δ) U*`. -/
private theorem denseG_conj_apply (U : Matrix (Site l) (Site l) ℂ) (δ : Site l → ℂ)
    (x y : Site l) :
    (U * Matrix.diagonal δ * star U) x y = ∑ j, U x j * δ j * star (U y j) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply]

/-- Spectral form of `denseG`, with one real eigenframe for all positive heights. -/
private theorem denseG_spectral (M E : ℝ) (ω : Site l → ℝ) :
    ∃ (U : Matrix (Site l) (Site l) ℂ) (e : Site l → ℝ), star U * U = 1 ∧
      ∀ η : ℝ, 0 < η →
        denseG M E η ω = U * Matrix.diagonal (fun j => ((e j : ℂ) - Complex.I * η)⁻¹) * star U := by
  have hH : (hamiltonian M ω).IsHermitian := Anderson2D.hamiltonian_isHermitian M ω
  set U : Matrix (Site l) (Site l) ℂ := (hH.eigenvectorUnitary : Matrix (Site l) (Site l) ℂ)
    with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : hamiltonian M ω =
      U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨U, fun j => E - hH.eigenvalues j, hU1, fun η hη => ?_⟩
  set d : Site l → ℂ := fun j => ((E - hH.eigenvalues j : ℝ) : ℂ) - Complex.I * η with hd
  have hd0 : ∀ j, d j ≠ 0 := by
    intro j h
    have := congrArg Complex.im h
    have him : (d j).im = -η := by simp [hd]
    rw [him, Complex.zero_im, neg_eq_zero] at this
    exact hη.ne' this
  have hA : ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω =
      U * Matrix.diagonal d * star U := by
    have h1 : ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) =
        U * (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ)) * star U := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2]
    have h2 : Matrix.diagonal d = ((E : ℂ) - Complex.I * η) •
        (1 : Matrix (Site l) (Site l) ℂ) -
        Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      congr 1
      funext j
      simp only [hd, Complex.ofReal_sub]
      ring
    conv_lhs => rw [h1, hspec]
    rw [h2, Matrix.mul_sub, Matrix.sub_mul]
  refine Matrix.inv_eq_right_inv ?_
  change _ * (U * Matrix.diagonal (fun j => (d j)⁻¹) * star U) = 1
  rw [hA]
  have h3 : Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact mul_inv_cancel₀ (hd0 j)
  calc U * Matrix.diagonal d * star U * (U * Matrix.diagonal (fun j => (d j)⁻¹) * star U)
      = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal (fun j => (d j)⁻¹) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal (fun j => (d j)⁻¹)) * star U := by
        rw [hU1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h3, Matrix.mul_one, hU2]

/-- `Y_x` as a sum of Poisson kernels over an eigenframe. -/
private theorem denseG_im_sum (U : Matrix (Site l) (Site l) ℂ) (e : Site l → ℝ) (η : ℝ)
    (x : Site l) :
    ((U * Matrix.diagonal (fun j => ((e j : ℂ) - Complex.I * η)⁻¹) * star U) x x).im =
      ∑ j, ‖U x j‖ ^ 2 * (η / (e j ^ 2 + η ^ 2)) := by
  rw [denseG_conj_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : U x j * ((e j : ℂ) - Complex.I * η)⁻¹ * star (U x j) =
      ((‖U x j‖ ^ 2 : ℝ) : ℂ) * ((e j : ℂ) - Complex.I * η)⁻¹ := by
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj']
    push_cast
    ring
  have h1 : (((e j : ℂ) - Complex.I * η)⁻¹).im = η / (e j ^ 2 + η ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp [sq]
  rw [h, Complex.im_ofReal_mul, h1]

/-- `Y(η) ≤ (η'/η) Y(η')` for `η' ≥ η`, end of the proof of Lemma 36 [up:basic]. -/
theorem denseG_height {M E η η' : ℝ} (hη : 0 < η) (h : η ≤ η') (ω : Site l → ℝ) (x : Site l) :
    (denseG M E η ω x x).im ≤ η' / η * (denseG M E η' ω x x).im := by
  have hη' : 0 < η' := hη.trans_le h
  obtain ⟨U, e, -, hG⟩ := denseG_spectral M E ω
  rw [hG η hη, hG η' hη', denseG_im_sum, denseG_im_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : 0 < e j ^ 2 + η ^ 2 := by positivity
  have h2 : 0 < e j ^ 2 + η' ^ 2 := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ h1 (mul_pos hη h2)]
  have h3 : η ^ 2 ≤ η' ^ 2 := pow_le_pow_left₀ hη.le h 2
  have h4 : η ^ 2 * e j ^ 2 ≤ η' ^ 2 * e j ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  linarith

/-- The squared modulus of the symbol of `G(η) - G(4η)`. -/
private theorem denseG_symbol (e : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖((e : ℂ) - Complex.I * η)⁻¹ - ((e : ℂ) - Complex.I * ((4 * η : ℝ) : ℂ))⁻¹‖ ^ 2 =
      9 * η ^ 2 / ((e ^ 2 + η ^ 2) * (e ^ 2 + 16 * η ^ 2)) := by
  have h0 : ∀ t : ℝ, 0 < t → (e : ℂ) - Complex.I * t ≠ 0 := by
    intro t ht h
    have := congrArg Complex.im h
    have him : ((e : ℂ) - Complex.I * t).im = -t := by simp
    rw [him, Complex.zero_im, neg_eq_zero] at this
    exact ht.ne' this
  have h1 : ((e : ℂ) - Complex.I * ((4 * η : ℝ) : ℂ)) - ((e : ℂ) - Complex.I * η) =
      ((-(3 * η) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : ∀ t : ℝ, Complex.normSq ((e : ℂ) - Complex.I * t) = e ^ 2 + t ^ 2 := by
    intro t
    rw [Complex.normSq_apply]
    simp [sq]
  rw [← Complex.normSq_eq_norm_sq, inv_sub_inv (h0 η hη) (h0 (4 * η) (by positivity)), h1,
    Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_I, h2, h2]
  ring

/-- The bounds of `D = G(η) - G(4η)` at the start of the proof of Lemma 36 [up:basic]:
`|D_xy|² ≤ 9 Y'_x Y'_y` and `∑_y |D_xy|² ≤ (9/4) Y'_x / η`. -/
theorem denseG_diff {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) (x : Site l) :
    (∀ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 ≤
      9 * (denseG M E (4 * η) ω x x).im * (denseG M E (4 * η) ω y y).im) ∧
    ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 ≤
      9 / 4 * (denseG M E (4 * η) ω x x).im / η := by
  have h4 : 0 < 4 * η := by positivity
  obtain ⟨U, e, hU, hG⟩ := denseG_spectral M E ω
  set δ : Site l → ℂ := fun j =>
    ((e j : ℂ) - Complex.I * η)⁻¹ - ((e j : ℂ) - Complex.I * ((4 * η : ℝ) : ℂ))⁻¹ with hδ
  set p : Site l → ℝ := fun j => 4 * η / (e j ^ 2 + (4 * η) ^ 2) with hp
  have hD : denseG M E η ω - denseG M E (4 * η) ω = U * Matrix.diagonal δ * star U := by
    rw [hG η hη, hG (4 * η) h4, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hY : ∀ z, (denseG M E (4 * η) ω z z).im = ∑ j, ‖U z j‖ ^ 2 * p j := by
    intro z
    rw [hG (4 * η) h4, denseG_im_sum]
  have hp0 : ∀ j, 0 ≤ p j := fun j => by positivity
  have hsym : ∀ j, ‖δ j‖ ^ 2 = 9 * η ^ 2 / ((e j ^ 2 + η ^ 2) * (e j ^ 2 + 16 * η ^ 2)) :=
    fun j => denseG_symbol (e j) hη
  have hb1 : ∀ j, ‖δ j‖ ^ 2 ≤ 9 * p j ^ 2 := by
    intro j
    have h1 : 0 < e j ^ 2 + η ^ 2 := by positivity
    have h2 : 0 < e j ^ 2 + 16 * η ^ 2 := by positivity
    have h3 : 9 * p j ^ 2 = 9 * (16 * η ^ 2) / (e j ^ 2 + 16 * η ^ 2) ^ 2 := by
      simp only [hp]
      rw [div_pow, show e j ^ 2 + (4 * η) ^ 2 = e j ^ 2 + 16 * η ^ 2 by ring]
      ring
    rw [hsym, h3, div_le_div_iff₀ (mul_pos h1 h2) (pow_pos h2 2)]
    have h5 : 0 ≤ 9 * η ^ 2 * (e j ^ 2 + 16 * η ^ 2) * (15 * e j ^ 2) := by positivity
    linear_combination h5
  have hb2 : ∀ j, ‖δ j‖ ^ 2 ≤ 9 / (4 * η) * p j := by
    intro j
    have h1 : 0 < e j ^ 2 + η ^ 2 := by positivity
    have h2 : 0 < e j ^ 2 + 16 * η ^ 2 := by positivity
    have h3 : 9 / (4 * η) * p j = 9 / (e j ^ 2 + 16 * η ^ 2) := by
      simp only [hp]
      rw [show e j ^ 2 + (4 * η) ^ 2 = e j ^ 2 + 16 * η ^ 2 by ring]
      field_simp
    rw [hsym, h3, div_le_div_iff₀ (mul_pos h1 h2) h2]
    have h5 : 0 ≤ 9 * (e j ^ 2 + 16 * η ^ 2) * e j ^ 2 := by positivity
    linear_combination h5
  constructor
  · intro y
    have hn : ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ≤
        ∑ j, ‖U x j‖ * ‖δ j‖ * ‖U y j‖ := by
      rw [hD, denseG_conj_apply]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_star]
    have hcs : (∑ j, ‖U x j‖ * ‖δ j‖ * ‖U y j‖) ^ 2 ≤
        (∑ j, 3 * (‖U x j‖ ^ 2 * p j)) * ∑ j, 3 * (‖U y j‖ ^ 2 * p j) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun j _ => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hp0 j)))
        (fun j _ => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hp0 j)))
        (fun j _ => ?_)
      have := mul_le_mul_of_nonneg_left (hb1 j)
        (mul_nonneg (sq_nonneg ‖U x j‖) (sq_nonneg ‖U y j‖))
      linear_combination this
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hcs.trans_eq ?_)
    rw [hY, hY, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · have hsum : ∑ y, ‖(denseG M E η ω - denseG M E (4 * η) ω) x y‖ ^ 2 =
        ∑ j, ‖U x j‖ ^ 2 * ‖δ j‖ ^ 2 := by
      set D := U * Matrix.diagonal δ * star U with hDdef
      have h1 : D * star D = U * Matrix.diagonal (fun j => δ j * star (δ j)) * star U := by
        have h2 : star D = U * Matrix.diagonal (star δ) * star U := by
          rw [hDdef, star_mul, star_mul, star_star,
            Matrix.star_eq_conjTranspose (Matrix.diagonal δ), Matrix.diagonal_conjTranspose,
            ← Matrix.mul_assoc]
        calc D * star D
            = U * Matrix.diagonal δ * (star U * U) * Matrix.diagonal (star δ) * star U := by
              rw [h2, hDdef]
              simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal δ * Matrix.diagonal (star δ)) * star U := by
              rw [hU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              rfl
      have h3 := congrFun (congrFun h1 x) x
      rw [Matrix.mul_apply, denseG_conj_apply] at h3
      have h4' : ((∑ y, ‖D x y‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖U x j‖ ^ 2 * ‖δ j‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine (Finset.sum_congr rfl fun y _ => ?_).trans
          (h3.trans (Finset.sum_congr rfl fun j _ => ?_))
        · rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj']
        · change U x j * (δ j * (starRingEnd ℂ) (δ j)) * (starRingEnd ℂ) (U x j) = _
          rw [Complex.mul_conj', mul_right_comm, Complex.mul_conj']
      rw [hD]
      exact_mod_cast h4'
    rw [hsum, hY]
    have h5 : 9 / 4 * (∑ j, ‖U x j‖ ^ 2 * p j) / η =
        ∑ j, ‖U x j‖ ^ 2 * (9 / (4 * η) * p j) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [h5]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb2 j) (sq_nonneg _)

/-- The resolvent of the translated sample is the translated resolvent, §75 [dense]. -/
theorem denseG_shift (M E η : ℝ) (ω : Site l → ℝ) (a x y : Site l) :
    denseG M E η (fun z => ω (z + a)) x y = denseG M E η ω (x + a) (y + a) := by
  have h : ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
        hamiltonian M (fun z => ω (z + a)) =
      (((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
        hamiltonian M ω).submatrix (Equiv.addRight a) (Equiv.addRight a) := by
    ext i k
    simp only [hamiltonian, hopping, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Equiv.coe_addRight, add_left_inj, add_right_comm i a, add_sub_right_comm i a]
  unfold denseG
  rw [h, Matrix.inv_submatrix_equiv]
  rfl

/-- The law of the site variables of (2.2) [eq:model] is invariant under translations. -/
theorem noiseLaw_shift (a : Site l) :
    MeasurePreserving (fun (ω : Site l → ℝ) z => ω (z + a)) (noiseLaw l) (noiseLaw l) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Site l => ProbabilityTheory.gaussianReal 0 1) (Equiv.addRight a).symm
  unfold noiseLaw
  convert h using 1
  funext ω i
  obtain ⟨j, rfl⟩ := (Equiv.addRight a).symm.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp

open scoped Matrix.Norms.Operator in
/-- The entries of `G` are continuously differentiable functions of the sample, and
`∂G_xz / ∂V_y = λ G_xy G_yz`, before the bound of `Z_x` in the proof of Lemma 36 [up:basic]. -/
theorem denseG_deriv {M E η : ℝ} (hη : 0 < η) (x z : Site l) :
    ContDiff ℝ 1 (fun ω : Site l → ℝ => denseG M E η ω x z) ∧
      ∀ (ω : Site l → ℝ) (y : Site l),
        fderiv ℝ (fun ω : Site l → ℝ => denseG M E η ω x z) ω (Pi.single y 1) =
          ((Real.sqrt M)⁻¹ : ℝ) * denseG M E η ω x y * denseG M E η ω y z := by
  let L : (Site l → ℝ) →L[ℝ] Matrix (Site l) (Site l) ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun h => Matrix.diagonal fun s => ((h s / Real.sqrt M : ℝ) : ℂ)
      map_add' := fun f g => by
        rw [Matrix.diagonal_add]
        congr 1
        funext s
        simp [add_div]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← Matrix.diagonal_smul]
        congr 1
        funext s
        simp [mul_div_assoc] }
  let B : Matrix (Site l) (Site l) ℂ :=
    ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hopping l
  let P : Matrix (Site l) (Site l) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ x z)
  have hB : ∀ ω : Site l → ℝ, ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) -
      hamiltonian M ω = B - L ω := fun ω => sub_add_eq_sub_sub _ _ _
  have hG : ∀ ω : Site l → ℝ, denseG M E η ω = Ring.inverse (B - L ω) := fun ω => by
    rw [← hB, ← Matrix.nonsing_inv_eq_ringInverse]
    rfl
  have hfun : (fun ω : Site l → ℝ => denseG M E η ω x z) =
      fun ω => P (Ring.inverse (B - L ω)) := by
    funext ω
    rw [hG]
    rfl
  have hu : ∀ ω : Site l → ℝ, IsUnit (B - L ω) := fun ω => hB ω ▸ denseG_isUnit M E hη ω
  rw [hfun]
  refine ⟨P.contDiff.comp (contDiff_iff_contDiffAt.2 fun ω => ?_), fun ω y => ?_⟩
  · have h1 : ContDiffAt ℝ 1 Ring.inverse (B - L ω) := contDiffAt_ringInverse ℝ (hu ω).unit
    exact h1.comp ω (contDiff_const.sub L.contDiff).contDiffAt
  · have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (hu ω).unit
    rw [IsUnit.unit_spec] at h1
    have h2 : HasFDerivAt (fun ω => B - L ω) (-L) ω := L.hasFDerivAt.const_sub B
    have h3 := P.hasFDerivAt.comp ω (h1.comp ω h2)
    have h4 : (((hu ω).unit⁻¹ : (Matrix (Site l) (Site l) ℂ)ˣ) : Matrix (Site l) (Site l) ℂ) =
        denseG M E η ω := by
      rw [hG, ← Ring.inverse_unit, IsUnit.unit_spec]
    have h5 : L (Pi.single y 1) =
        Matrix.diagonal (Pi.single y (((Real.sqrt M)⁻¹ : ℝ) : ℂ)) := by
      change Matrix.diagonal _ = _
      congr 1
      funext s
      rcases eq_or_ne s y with rfl | hs
      · simp
      · simp [hs]
    refine (DFunLike.congr_fun h3.fderiv (Pi.single y 1)).trans ?_
    rw [h4]
    change (-(denseG M E η ω * -(L (Pi.single y 1)) * denseG M E η ω)) x z = _
    rw [h5, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [Matrix.mul_diagonal, Pi.single_eq_same]
      ring
    · intro s _ hs
      rw [Matrix.mul_diagonal, Pi.single_eq_of_ne hs, mul_zero, zero_mul]
    · simp

end AndersonEdge
