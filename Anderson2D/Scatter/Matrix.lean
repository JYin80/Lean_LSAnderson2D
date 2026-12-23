module

public import Anderson2D.MainDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The scattering matrix, chords and energies, §37.2.1

The scattering matrix `S_ξ` of a finite Hamiltonian with absorbing sites, its transpose and
unitarity, the chords of the torus and their comparison with the torus distance, and the
aggregate energies of a unitary matrix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex ComplexConjugate Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Transmission

section Physical

variable {N : ℕ} [NeZero N]

/-- The argument `Ĥ − E − iD − iξ` of `G_ξ`, `D = diag a` (Section 37.2.1). -/
def scatArg (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ) :
    Matrix (Site N) (Site N) ℂ :=
  H.map (fun t => (t : ℂ)) - (E : ℂ) • 1 -
    Complex.I • Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * ξ) • 1

/-- `G_ξ = (Ĥ - E - iD - iξ)^{-1}` with `D = diag a` (Section 37.2). -/
def scatResolvent (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ) :
    Matrix (Site N) (Site N) ℂ :=
  (H.map (fun t => (t : ℂ)) - (E : ℂ) • 1 -
    Complex.I • Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) - (Complex.I * ξ) • 1)⁻¹

/-- `S_ξ = I + 2i Uᵀ G_ξ U` with `U = diag √a` (Section 37.2). -/
def scatMatrix (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ) :
    Matrix (Site N) (Site N) ℂ :=
  1 + (2 * Complex.I) •
    (Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)) * scatResolvent H a E ξ *
      Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ)))

/-- The squared doubled chord distance `r_{ij}^2` on side `N` (Section 37.2). -/
def chordSq (N : ℕ) [NeZero N] (x y : Site N) : ℝ :=
  let θ : ZMod N → ℝ := fun u => 2 * Real.pi * (u.val : ℝ) / N
  ((N : ℝ) / Real.pi) ^ 2 *
    ((Real.cos (θ x.1) - Real.cos (θ y.1)) ^ 2 + (Real.sin (θ x.1) - Real.sin (θ y.1)) ^ 2 +
     (Real.cos (θ x.2) - Real.cos (θ y.2)) ^ 2 + (Real.sin (θ x.2) - Real.sin (θ y.2)) ^ 2)

/-- The transmission energy `d = Σ_{ij} |(S - I)_{ij}|^2 r_{ij}^2` (Section 37.2). -/
def transEnergy (S : Matrix (Site N) (Site N) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖(S - 1) i j‖ ^ 2 * chordSq N i j

/-- The resolvent is the inverse of the argument. -/
theorem scatResolvent_eq (H : Matrix (Site N) (Site N) ℝ) (a : Site N → ℝ) (E ξ : ℝ) :
    scatResolvent H a E ξ = (scatArg H a E ξ)⁻¹ := rfl

/-- The channel matrix `U = diag √a` of Section 37.2.1. -/
def scatChan (a : Site N → ℝ) : Matrix (Site N) (Site N) ℂ :=
  Matrix.diagonal (fun x => ((Real.sqrt (a x) : ℝ) : ℂ))

/-- `S_ξ` is symmetric for a real symmetric `Ĥ` (Section 37.2.1). -/
theorem scatMatrix_transpose {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) : (scatMatrix H a E ξ)ᵀ = scatMatrix H a E ξ := by
  have hA : (scatArg H a E ξ)ᵀ = scatArg H a E ξ := by
    simp only [scatArg, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.diagonal_transpose, ← Matrix.transpose_map, hH]
  simp only [scatMatrix, scatResolvent_eq, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_nonsing_inv, hA, Matrix.mul_assoc]

omit [NeZero N] in
/-- `Ĥ` is its own conjugate transpose after the entrywise embedding into `ℂ`. -/
private theorem star_map_real {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) :
    star (H.map (fun t => (t : ℂ))) = H.map (fun t => (t : ℂ)) := by
  ext i j
  have := congrFun (congrFun hH i) j
  simp only [Matrix.transpose_apply] at this
  simp [Matrix.star_apply, this]

/-- The adjoint of the argument: `A* = A + 2i (D + ξ)`. -/
private theorem star_scatArg {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) (a : Site N → ℝ)
    (E ξ : ℝ) :
    star (scatArg H a E ξ) = scatArg H a E ξ +
      (2 * Complex.I) • (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) + (ξ : ℂ) • 1) := by
  unfold scatArg
  have hd : star (Matrix.diagonal fun x => ((a x : ℝ) : ℂ)) =
      Matrix.diagonal fun x => ((a x : ℝ) : ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hE : star (E : ℂ) = E := Complex.conj_ofReal E
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hIξ : star (Complex.I * (ξ : ℂ)) = -(Complex.I * ξ) := by simp
  rw [star_sub, star_sub, star_sub, star_map_real hH, star_smul, star_smul, star_smul, star_one,
    hd, hE, hI, hIξ]
  module

omit [NeZero N] in
/-- The channel matrix `U` is self-adjoint. -/
private theorem star_scatChan (a : Site N → ℝ) : star (scatChan a) = scatChan a := by
  rw [Matrix.star_eq_conjTranspose, scatChan, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp

/-- `U² = D` for nonnegative strengths. -/
private theorem scatChan_mul_self {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) :
    scatChan a * scatChan a = Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) := by
  unfold scatChan
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ha x)]

/-- The algebra behind `S* S = I − 4ξ (GU)*(GU)`: `A* = A + 2i(D + ξ)`, `G = A⁻¹`, `U* = U`,
`U² = D`. -/
private theorem scat_core {ι : Type*} [Fintype ι] [DecidableEq ι] (A G U D : Matrix ι ι ℂ)
    (ξ : ℝ) (hAG : A * G = 1)
    (hsA : star A = A + (2 * Complex.I) • (D + (ξ : ℂ) • 1)) (hU : star U = U)
    (hUU : U * U = D) :
    star (1 + (2 * Complex.I) • (U * G * U)) * (1 + (2 * Complex.I) • (U * G * U)) =
      1 - ((4 * ξ : ℝ) : ℂ) • (star (G * U) * (G * U)) := by
  have h1 : star G * star A = 1 := by rw [← star_mul, hAG, star_one]
  have hkey : G - star G = (2 * Complex.I) • (star G * (D + (ξ : ℂ) • 1) * G) := by
    have e1 : G = star G * star A * G := by rw [h1, Matrix.one_mul]
    have e2 : star G = star G * A * G := by rw [Matrix.mul_assoc, hAG, Matrix.mul_one]
    calc G - star G = star G * star A * G - star G * A * G := by rw [← e1, ← e2]
      _ = star G * (star A - A) * G := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ A]
      _ = _ := by
        rw [hsA, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
  have hst : star (1 + (2 * Complex.I) • (U * G * U)) =
      1 + (-(2 * Complex.I)) • (U * star G * U) := by
    have hc : star (2 * Complex.I) = -(2 * Complex.I) := by simp
    rw [star_add, star_one, star_smul, hc, star_mul, star_mul, hU, Matrix.mul_assoc U]
  have hstar2 : star (G * U) = U * star G := by rw [star_mul, hU]
  rw [hst, hstar2]
  have e : (1 + (-(2 * Complex.I)) • (U * star G * U)) * (1 + (2 * Complex.I) • (U * G * U)) =
      1 + (2 * Complex.I) • (U * (G - star G) * U) +
        (4 : ℂ) • (U * star G * (U * U) * G * U) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
    match_scalars <;> first | ring1 | linear_combination (-4 : ℂ) * Complex.I_mul_I
  have hc' : (2 * Complex.I * (2 * Complex.I)) = (-4 : ℂ) := by
    linear_combination (4 : ℂ) * Complex.I_mul_I
  rw [e, hkey, hUU]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [hc']
  push_cast
  module

/-- `Im G_ξ = G_ξ*(D + ξ)G_ξ` gives `S_ξ* S_ξ = I − 4ξ (G_ξ U)*(G_ξ U)`
(Section 37.2.1). -/
theorem scatMatrix_star_mul {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E ξ : ℝ) (hinv : IsUnit (scatArg H a E ξ).det) :
    star (scatMatrix H a E ξ) * scatMatrix H a E ξ =
      1 - ((4 * ξ : ℝ) : ℂ) • (star (scatResolvent H a E ξ * scatChan a) *
        (scatResolvent H a E ξ * scatChan a)) := by
  have hAG : scatArg H a E ξ * scatResolvent H a E ξ = 1 := Matrix.mul_nonsing_inv _ hinv
  exact scat_core (scatArg H a E ξ) (scatResolvent H a E ξ) (scatChan a) _ ξ hAG
    (star_scatArg hH a E ξ) (star_scatChan a) (scatChan_mul_self ha)

/-- For `ξ > 0` the argument of `G_ξ` is invertible (Section 37.2.1). -/
theorem scatArg_isUnit {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H) {a : Site N → ℝ}
    (ha : ∀ x, 0 ≤ a x) (E : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : IsUnit (scatArg H a E ξ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  have hHerm : (H.map (fun t => (t : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← Matrix.star_eq_conjTranspose]
    exact star_map_real hH
  have him' : (star v ⬝ᵥ (H.map (fun t => (t : ℂ))) *ᵥ v).im = 0 :=
    Complex.conj_eq_iff_im.mp (Matrix.IsHermitian.star_dotProduct_mulVec_comm hHerm v v)
  have h0 : star v ⬝ᵥ (scatArg H a E ξ *ᵥ v) = 0 := by rw [hAv]; simp
  have hs : star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  have ht : star v ⬝ᵥ (Matrix.diagonal (fun x => ((a x : ℝ) : ℂ)) *ᵥ v) =
      ((∑ x, a x * ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, Complex.conj_mul']
  simp only [scatArg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at h0
  rw [hs, ht] at h0
  have hT : 0 ≤ ∑ x, a x * ‖v x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (sq_nonneg _)
  have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  generalize (∑ x, a x * ‖v x‖ ^ 2 : ℝ) = T at hT h0
  generalize hSdef : (∑ x, ‖v x‖ ^ 2 : ℝ) = S at hS h0
  have h1 := congrArg Complex.im h0
  simp [him'] at h1
  have hS0 : S = 0 := by nlinarith
  rw [← hSdef, Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)] at hS0
  funext x
  simpa using hS0 x (Finset.mem_univ x)

/-- `S = S_0` is unitary when `Ĥ − E − iD` is invertible (Section 37.2.1). -/
theorem scatMatrix_mem_unitaryGroup {H : Matrix (Site N) (Site N) ℝ} (hH : Hᵀ = H)
    {a : Site N → ℝ} (ha : ∀ x, 0 ≤ a x) (E : ℝ) (hinv : IsUnit (scatArg H a E 0).det) :
    scatMatrix H a E 0 ∈ unitaryGroup (Site N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', scatMatrix_star_mul hH ha E 0 hinv]
  simp

/-- The four doubled chord coordinates `x_i = (N/π)(cos, sin)(2π i_ν/N)` (Section 37.2.1). -/
def chordCoord (N : ℕ) (ν : Fin 4) (x : Site N) : ℝ :=
  let θ : ZMod N → ℝ := fun u => 2 * Real.pi * (u.val : ℝ) / N
  (N : ℝ) / Real.pi *
    ![Real.cos (θ x.1), Real.sin (θ x.1), Real.cos (θ x.2), Real.sin (θ x.2)] ν

/-- `r_{ij}^2 = Σ_ν (x_i^ν − x_j^ν)^2`. -/
theorem chordSq_eq_sum (x y : Site N) :
    chordSq N x y = ∑ ν, (chordCoord N ν x - chordCoord N ν y) ^ 2 := by
  simp only [chordSq, chordCoord, Fin.sum_univ_four]
  simp
  ring

private theorem cyc_two_le (u v : ZMod N) : 2 * cyclicDist u v ≤ N := by
  unfold cyclicDist
  have h1 : (u - v).val + (v - u).val ≤ N := by
    rw [← neg_sub u v, ZMod.neg_val]
    split_ifs with h
    · simp [h]
    · have := ZMod.val_lt (u - v)
      omega
  omega

private theorem cos_cyc (u v : ZMod N) :
    Real.cos (2 * Real.pi * (u.val : ℝ) / N - 2 * Real.pi * (v.val : ℝ) / N) =
      Real.cos (2 * Real.pi * (cyclicDist u v : ℝ) / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- reduction to the representative of `u - v`
  have hm : ∃ m : ℤ, (u.val : ℤ) - v.val - (u - v).val = N * m := by
    have h : (((u.val : ℤ) - v.val : ℤ) : ZMod N) = (((u - v).val : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨-m, by linarith⟩
  obtain ⟨m, hm⟩ := hm
  have hm' : (u.val : ℝ) - v.val - (u - v).val = N * m := by exact_mod_cast hm
  have e1 : 2 * Real.pi * (u.val : ℝ) / N - 2 * Real.pi * (v.val : ℝ) / N =
      2 * Real.pi * ((u - v).val : ℝ) / N + m * (2 * Real.pi) := by
    have h2 : (u.val : ℝ) = v.val + (u - v).val + N * m := by linarith
    rw [h2]
    field_simp
    ring
  rw [e1, Real.cos_add_int_mul_two_pi]
  unfold cyclicDist
  rcases le_total (u - v).val (v - u).val with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rw [← neg_sub u v] at h ⊢
    rw [ZMod.neg_val] at h ⊢
    split_ifs with h0
    · simp [h0]
    · have hk := ZMod.val_lt (u - v)
      have e2 : 2 * Real.pi * (((N - (u - v).val : ℕ) : ℝ)) / N =
          2 * Real.pi - 2 * Real.pi * ((u - v).val : ℝ) / N := by
        rw [Nat.cast_sub hk.le]
        field_simp
      rw [e2, Real.cos_two_pi_sub]

private theorem circ_sq (u v : ZMod N) :
    (Real.cos (2 * Real.pi * (u.val : ℝ) / N) - Real.cos (2 * Real.pi * (v.val : ℝ) / N)) ^ 2 +
      (Real.sin (2 * Real.pi * (u.val : ℝ) / N) - Real.sin (2 * Real.pi * (v.val : ℝ) / N)) ^ 2 =
      4 * Real.sin (Real.pi * (cyclicDist u v : ℝ) / N) ^ 2 := by
  have h1 := cos_cyc u v
  rw [Real.cos_sub] at h1
  have h2 : Real.cos (2 * Real.pi * (cyclicDist u v : ℝ) / N) =
      1 - 2 * Real.sin (Real.pi * (cyclicDist u v : ℝ) / N) ^ 2 := by
    rw [show 2 * Real.pi * (cyclicDist u v : ℝ) / N = 2 * (Real.pi * (cyclicDist u v : ℝ) / N) by
      ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [h2] at h1
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (u.val : ℝ) / N),
    Real.sin_sq_add_cos_sq (2 * Real.pi * (v.val : ℝ) / N)]

private theorem chordSq_eq_sin (x y : Site N) :
    chordSq N x y = 4 / Real.pi ^ 2 *
      (((N : ℝ) * Real.sin (Real.pi * (cyclicDist x.1 y.1 : ℝ) / N)) ^ 2 +
        ((N : ℝ) * Real.sin (Real.pi * (cyclicDist x.2 y.2 : ℝ) / N)) ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [chordSq]
  have c1 := circ_sq x.1 y.1
  have c2 := circ_sq x.2 y.2
  linear_combination ((N : ℝ) / Real.pi) ^ 2 * (c1 + c2)

private theorem N_sin_bounds (u v : ZMod N) :
    2 * (cyclicDist u v : ℝ) ≤ (N : ℝ) * Real.sin (Real.pi * (cyclicDist u v : ℝ) / N) ∧
      (N : ℝ) * Real.sin (Real.pi * (cyclicDist u v : ℝ) / N) ≤ Real.pi * (cyclicDist u v : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hpi := Real.pi_pos
  have hδ : (0 : ℝ) ≤ cyclicDist u v := Nat.cast_nonneg _
  have h2 : 2 * (cyclicDist u v : ℝ) ≤ N := by exact_mod_cast cyc_two_le u v
  have hx0 : 0 ≤ Real.pi * (cyclicDist u v : ℝ) / N := by positivity
  constructor
  · have hx1 : Real.pi * (cyclicDist u v : ℝ) / N ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hN]
      nlinarith
    have := Real.mul_le_sin hx0 hx1
    have e : 2 / Real.pi * (Real.pi * (cyclicDist u v : ℝ) / N) = 2 * (cyclicDist u v : ℝ) / N := by
      field_simp
    rw [e, div_le_iff₀ hN] at this
    linarith
  · have := Real.sin_le hx0
    have e : (N : ℝ) * (Real.pi * (cyclicDist u v : ℝ) / N) = Real.pi * (cyclicDist u v : ℝ) := by
      field_simp
    calc (N : ℝ) * Real.sin (Real.pi * (cyclicDist u v : ℝ) / N)
        ≤ (N : ℝ) * (Real.pi * (cyclicDist u v : ℝ) / N) := mul_le_mul_of_nonneg_left this hN.le
      _ = _ := e

omit [NeZero N] in
private theorem torusDist_sq_le (x y : Site N) :
    (torusDist x y : ℝ) ^ 2 ≤ (cyclicDist x.1 y.1 : ℝ) ^ 2 + (cyclicDist x.2 y.2 : ℝ) ^ 2 := by
  unfold torusDist
  rw [Nat.cast_max]
  rcases le_total (cyclicDist x.1 y.1 : ℝ) (cyclicDist x.2 y.2 : ℝ) with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (cyclicDist x.1 y.1 : ℝ)]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (cyclicDist x.2 y.2 : ℝ)]

omit [NeZero N] in
private theorem le_two_torusDist_sq (x y : Site N) :
    (cyclicDist x.1 y.1 : ℝ) ^ 2 + (cyclicDist x.2 y.2 : ℝ) ^ 2 ≤ 2 * (torusDist x y : ℝ) ^ 2 := by
  unfold torusDist
  rw [Nat.cast_max]
  have h1 : (cyclicDist x.1 y.1 : ℝ) ≤ max (cyclicDist x.1 y.1 : ℝ) (cyclicDist x.2 y.2 : ℝ) :=
    le_max_left _ _
  have h2 : (cyclicDist x.2 y.2 : ℝ) ≤ max (cyclicDist x.1 y.1 : ℝ) (cyclicDist x.2 y.2 : ℝ) :=
    le_max_right _ _
  have h1' := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
  linarith

/-- Comparability with the torus distance, lower side: `r_{ij} ≥ (4/π) d(i,j)`
(Section 37.2.1). -/
theorem chordSq_ge_torusDist (x y : Site N) :
    16 / Real.pi ^ 2 * (torusDist x y : ℝ) ^ 2 ≤ chordSq N x y := by
  rw [chordSq_eq_sin]
  obtain ⟨h1, -⟩ := N_sin_bounds x.1 y.1
  obtain ⟨h2, -⟩ := N_sin_bounds x.2 y.2
  have hpi := Real.pi_pos
  have a1 := pow_le_pow_left₀ (by positivity) h1 2
  have a2 := pow_le_pow_left₀ (by positivity) h2 2
  calc 16 / Real.pi ^ 2 * (torusDist x y : ℝ) ^ 2
      ≤ 16 / Real.pi ^ 2 * ((cyclicDist x.1 y.1 : ℝ) ^ 2 + (cyclicDist x.2 y.2 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (torusDist_sq_le x y) (by positivity)
    _ = 4 / Real.pi ^ 2 *
        ((2 * (cyclicDist x.1 y.1 : ℝ)) ^ 2 + (2 * (cyclicDist x.2 y.2 : ℝ)) ^ 2) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)

/-- Comparability with the torus distance, upper side: `r_{ij} ≤ 2√2 d(i,j)`. -/
theorem chordSq_le_torusDist (x y : Site N) : chordSq N x y ≤ 8 * (torusDist x y : ℝ) ^ 2 := by
  rw [chordSq_eq_sin]
  obtain ⟨l1, h1⟩ := N_sin_bounds x.1 y.1
  obtain ⟨l2, h2⟩ := N_sin_bounds x.2 y.2
  have hpi := Real.pi_pos
  have d1 : (0 : ℝ) ≤ cyclicDist x.1 y.1 := Nat.cast_nonneg _
  have d2 : (0 : ℝ) ≤ cyclicDist x.2 y.2 := Nat.cast_nonneg _
  have b1 := pow_le_pow_left₀ (by linarith) h1 2
  have b2 := pow_le_pow_left₀ (by linarith) h2 2
  have hd := le_two_torusDist_sq x y
  calc 4 / Real.pi ^ 2 * _
      ≤ 4 / Real.pi ^ 2 * ((Real.pi * (cyclicDist x.1 y.1 : ℝ)) ^ 2 +
        (Real.pi * (cyclicDist x.2 y.2 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity)
    _ = 4 * ((cyclicDist x.1 y.1 : ℝ) ^ 2 + (cyclicDist x.2 y.2 : ℝ) ^ 2) := by
        field_simp
    _ ≤ 8 * (torusDist x y : ℝ) ^ 2 := by linarith

/-- `diam(X)^2 ≤ 8N^2/π^2`. -/
theorem chordSq_le_diam (x y : Site N) : chordSq N x y ≤ 8 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by
  have key : ∀ a b : ℝ, (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ 4 := by
    intro a b
    nlinarith [sq_nonneg (Real.cos a + Real.cos b), sq_nonneg (Real.sin a + Real.sin b),
      Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  have k1 := key (2 * Real.pi * (x.1.val : ℝ) / N) (2 * Real.pi * (y.1.val : ℝ) / N)
  have k2 := key (2 * Real.pi * (x.2.val : ℝ) / N) (2 * Real.pi * (y.2.val : ℝ) / N)
  simp only [chordSq]
  calc ((N : ℝ) / Real.pi) ^ 2 * _ ≤ ((N : ℝ) / Real.pi) ^ 2 * 8 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = 8 * (N : ℝ) ^ 2 / Real.pi ^ 2 := by ring

end Physical

section Aggregate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `W_{ij} = |B_{ij}|^2`, `B = S − I` (Section 37.2.1). -/
def scatW (S : Matrix ι ι ℂ) (i j : ι) : ℝ := ‖(S - 1) i j‖ ^ 2

/-- `α_i = Σ_j W_{ij}`. -/
def scatAlpha (S : Matrix ι ι ℂ) (i : ι) : ℝ := ∑ j, scatW S i j

/-- `P_{ij} = W_{ij}/α_i` (zero when `α_i = 0`). -/
def scatP (S : Matrix ι ι ℂ) (i j : ι) : ℝ := scatW S i j / scatAlpha S i

/-- Each row of a unitary matrix has `Σ_j |S_{ij}|^2 = 1`. -/
private theorem unitary_row_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- Each column of a unitary matrix has `Σ_i |S_{ij}|^2 = 1`. -/
private theorem unitary_col_sum {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (j : ι) :
    ∑ i, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hS) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ i, star (S i j) * S i j = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- `α_i = −2 Re B_{ii}` for unitary `S` (Section 37.2.1). -/
theorem scatAlpha_eq {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i = -2 * ((S - 1) i i).re := by
  have hrow := unitary_row_sum hS i
  have e : ∀ j, scatW S i j = ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) +
      (if i = j then 1 else 0) := by
    intro j
    by_cases h : i = j
    · subst h
      simp only [scatW, Matrix.sub_apply, Matrix.one_apply_eq, ite_true]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    · simp [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, h]
  unfold scatAlpha
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
  simp [Matrix.sub_apply]
  ring

/-- The energy of real data `x`: `Σ_{ij} |S_{ij}|^2 (x_i − x_j)^2`. -/
def dataEnergy (S : Matrix ι ι ℂ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ‖S i j‖ ^ 2 * (x i - x j) ^ 2

/-- The quadratic form `Σ_{ij} x_i x_j |S_{ij}|^2` of Section 37.2.3. -/
def dataForm (S : Matrix ι ι ℂ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * ‖S i j‖ ^ 2

/-- `d/2 = Σ_i x_i^2 − Σ_{ij} x_i x_j |s_{ij}|^2` for unitary `s` (Section 37.2.3). -/
theorem dataEnergy_eq_form {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (x : ι → ℝ) :
    dataEnergy S x = 2 * ((∑ i, x i ^ 2) - dataForm S x) := by
  have hrow := unitary_row_sum hS
  have hcol := unitary_col_sum hS
  unfold dataEnergy dataForm
  have e1 : ∀ i j, ‖S i j‖ ^ 2 * (x i - x j) ^ 2 =
      ‖S i j‖ ^ 2 * x i ^ 2 + ‖S i j‖ ^ 2 * x j ^ 2 - 2 * (x i * x j * ‖S i j‖ ^ 2) := by
    intros; ring
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 : ∑ i, ∑ j, ‖S i j‖ ^ 2 * x i ^ 2 = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow, one_mul]
  have t2 : ∑ i, ∑ j, ‖S i j‖ ^ 2 * x j ^ 2 = ∑ j, x j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol, one_mul]
  rw [t1, t2]
  ring

omit [DecidableEq ι] in
/-- The data energy does not see a constant translation of the data. -/
theorem dataEnergy_sub_const (S : Matrix ι ι ℂ) (x : ι → ℝ) (c : ℝ) :
    dataEnergy S (fun i => x i - c) = dataEnergy S x := by
  simp only [dataEnergy, sub_sub_sub_cancel_right]

end Aggregate

section PhysicalEnergy

variable {N : ℕ} [NeZero N]

/-- `d_i = Σ_j W_{ij} r_{ij}^2` (Section 37.2.1). -/
def siteEnergy (S : Matrix (Site N) (Site N) ℂ) (i : Site N) : ℝ :=
  ∑ j, scatW S i j * chordSq N i j

/-- `F = Σ_{ij} W_{ij} r_{ij}^4` (Section 37.2.1). -/
def fourthEnergy (S : Matrix (Site N) (Site N) ℂ) : ℝ :=
  ∑ i, ∑ j, scatW S i j * chordSq N i j ^ 2

/-- Only off-diagonal entries enter the transmission energy: `r_{ii} = 0`. -/
private theorem transEnergy_eq_abs (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, ∑ j, ‖S i j‖ ^ 2 * chordSq N i j := by
  unfold transEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h
    have h0 : chordSq N i i = 0 := by rw [chordSq_eq_sum]; simp
    rw [h0]
    simp
  · simp [Matrix.sub_apply, Matrix.one_apply_ne h]

/-- `d = Σ_i d_i`. -/
theorem transEnergy_eq_sum_siteEnergy (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ i, siteEnergy S i := rfl

/-- `d` is the sum of the data energies of the four chord coordinates. -/
theorem transEnergy_eq_sum_dataEnergy (S : Matrix (Site N) (Site N) ℂ) :
    transEnergy S = ∑ ν, dataEnergy S (chordCoord N ν) := by
  rw [transEnergy_eq_abs]
  unfold dataEnergy
  simp only [chordSq_eq_sum, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ ν, ‖S i j‖ ^ 2 * (chordCoord N ν i - chordCoord N ν j) ^ 2
      = ∑ i, ∑ ν, ∑ j, ‖S i j‖ ^ 2 * (chordCoord N ν i - chordCoord N ν j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ ν, ∑ i, ∑ j, ‖S i j‖ ^ 2 * (chordCoord N ν i - chordCoord N ν j) ^ 2 :=
        Finset.sum_comm

/-- `d ≤ V diam(X)^2` for unitary `S` (Section 37.2.2). -/
theorem transEnergy_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) :
    transEnergy S ≤ (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
  rw [transEnergy_eq_abs]
  have hM : ∀ i j : Site N, ‖S i j‖ ^ 2 * chordSq N i j ≤
      ‖S i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
    fun i j => mul_le_mul_of_nonneg_left (chordSq_le_diam i j) (sq_nonneg _)
  calc ∑ i, ∑ j, ‖S i j‖ ^ 2 * chordSq N i j
      ≤ ∑ i : Site N, ∑ j, ‖S i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM i j
    _ = ∑ _i : Site N, (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, unitary_row_sum hS, one_mul]
    _ = (N : ℝ) ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast
        ring

end PhysicalEnergy

end Anderson2D.Transmission
