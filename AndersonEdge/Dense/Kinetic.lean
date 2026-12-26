module

public import AndersonEdge.Dense.Basic
public import AndersonEdge.Dense.Chord
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The kinetic energy of the dense transmission

The energy `d_x = ∑_y |X_x - X_y|² |S_xy|²` of Proposition 37 [up:dense]: the pathwise bound by the
trace of `(𝓛 + l⁻²) Im G`, the mean of this trace, and the mean of `d_x`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace AndersonEdge

/-- The trace `Tr (4 - σA) Im G` in the proof of Proposition 37 [up:dense]. -/
def denseKin {l : ℕ} [NeZero l] (sg M E η : ℝ) (ω : Site l → ℝ) : ℝ :=
  ∑ x, (4 * (denseG M E η ω x x).im - sg * ∑ y, (hopping l x y).re * (denseG M E η ω y x).im)

section Helpers

variable {l : ℕ} [NeZero l]

/-- The law of the sample of §75 [dense] is a probability measure. -/
private theorem kinetic_prob : IsProbabilityMeasure (noiseLaw l) := by
  unfold noiseLaw; infer_instance

/-- The entries of the resolvent of §75 [dense] are measurable. -/
private theorem kinetic_meas (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y : Site l) :
    Measurable fun ω => denseG M E η ω x y := (denseG_deriv hη x y).1.continuous.measurable

/-- The entries of the resolvent of §75 [dense] are integrable. -/
private theorem kinetic_int (M E : ℝ) {η : ℝ} (hη : 0 < η) (x y : Site l) :
    Integrable (fun ω => denseG M E η ω x y) (noiseLaw l) := by
  have := kinetic_prob (l := l)
  exact Integrable.of_bound (kinetic_meas M E hη x y).aestronglyMeasurable (1 / η)
    (ae_of_all _ fun ω => (denseG_row hη ω).2.2.2.1 x y)

/-- The trivial bound `|m| ≤ 1/η`, the sign `Im m ≥ 0`, and `Re m`, `Im m` as means of
`Re G_00`, `Y_0`, used in the proof of Proposition 37 [up:dense]. -/
private theorem kinetic_mean (M E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖denseMean l M E η‖ ≤ 1 / η ∧ 0 ≤ (denseMean l M E η).im ∧
      (denseMean l M E η).im = ∫ ω, (denseG M E η ω 0 0).im ∂noiseLaw l ∧
      (denseMean l M E η).re = ∫ ω, (denseG M E η ω 0 0).re ∂noiseLaw l := by
  have := kinetic_prob (l := l)
  have hi := kinetic_int M E hη (0 : Site l) 0
  have h1 : (denseMean l M E η).im = ∫ ω, (denseG M E η ω 0 0).im ∂noiseLaw l :=
    (integral_im hi).symm
  have h2 : (denseMean l M E η).re = ∫ ω, (denseG M E η ω 0 0).re ∂noiseLaw l :=
    (integral_re hi).symm
  refine ⟨?_, ?_, h1, h2⟩
  · have h := norm_integral_le_of_norm_le_const (μ := noiseLaw l)
      (ae_of_all _ fun ω => (denseG_row (M := M) (E := E) hη ω).2.2.2.1 0 0)
    simpa [denseMean] using h
  · rw [h1]
    exact integral_nonneg fun ω => ((denseG_row hη ω).2.2.1 0).le

/-- The second moment is bounded by an `L^p` norm with `p ≥ 2`, used in the proof of
Proposition 37 [up:dense]. -/
private theorem kinetic_second {f : (Site l → ℝ) → ℂ} (hf : Measurable f) {K p a : ℝ}
    (hK : ∀ ω, ‖f ω‖ ≤ K) (hp : 2 ≤ p) (ha : 0 ≤ a)
    (h : eLpNorm f (ENNReal.ofReal p) (noiseLaw l) ≤ ENNReal.ofReal a) :
    Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂noiseLaw l) ≤ a := by
  have := kinetic_prob (l := l)
  have hm : MemLp f 2 (noiseLaw l) :=
    MemLp.of_bound hf.aestronglyMeasurable K (ae_of_all _ hK)
  have h1 : eLpNorm f 2 (noiseLaw l) ≤ ENNReal.ofReal a := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans h
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff ha] at h1
  rw [Real.sqrt_eq_rpow]
  simpa using h1

/-- The torus of §75 [dense] has `l²` sites. -/
private theorem kinetic_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The identity `G G^* = Im G / η`, entry by entry, in the proof of Proposition 37
[up:dense]. -/
private theorem kinetic_gram {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) (x z : Site l) :
    ∑ y, star (denseG M E η ω x y) * denseG M E η ω z y =
      (((denseG M E η ω z x).im / η : ℝ) : ℂ) := by
  obtain ⟨hsym, -, -, -, hU⟩ := denseG_row (M := M) (E := E) hη ω
  rw [(denseG_inv (M := M) (E := E) hη ω).2.2] at hU
  set G := denseG M E η ω with hG
  set c : ℂ := 2 * Complex.I * η with hc
  have hcs : star c = -c := by simp [hc]
  have hc0 : c ≠ 0 := by
    have : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    simp [hc, this]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hcs,
    add_mul, mul_add, mul_add] at hU
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul] at hU
  have h := congrFun (congrFun hU z) x
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] at h
  have hxz : G x z = G z x := congrFun (congrFun hsym z) x
  have hP : (G * G.conjTranspose) z x = ∑ y, star (G x y) * G z y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun y _ => by rw [Matrix.conjTranspose_apply, mul_comm]
  rw [hP, hxz] at h
  set P := ∑ y, star (G x y) * G z y
  have h1 : c * (G z x - star (G z x) - c * P) = 0 := by linear_combination h
  have h2 : G z x - star (G z x) = c * P :=
    sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hc0)
  have h3 : G z x - star (G z x) = c * (((G z x).im / η : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj, hc]
    have : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    push_cast
    field_simp
  exact mul_left_cancel₀ hc0 (h2.symm.trans h3)

/-- The operator bound `‖G‖ ≤ 1/η` from the unitarity of `S`, proof of Proposition 37
[up:dense]. -/
private theorem kinetic_opnorm {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) (w : Site l → ℂ) :
    η ^ 2 * ∑ x, ‖∑ a, denseG M E η ω x a * w a‖ ^ 2 ≤ ∑ a, ‖w a‖ ^ 2 := by
  have hU := (denseG_row (M := M) (E := E) hη ω).2.2.2.2
  have hU' := mul_eq_one_comm.1 hU
  set S := scatter M E η ω with hS
  have hsq : ∀ v : Site l → ℂ, star v ⬝ᵥ v = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hiso : ∑ x, ‖S.mulVec w x‖ ^ 2 = ∑ x, ‖w x‖ ^ 2 := by
    have h : star (S.mulVec w) ⬝ᵥ S.mulVec w = star w ⬝ᵥ w := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU',
        Matrix.one_mulVec]
    rw [hsq, hsq] at h
    exact_mod_cast h
  have hS' : ∀ x, S.mulVec w x = w x + (2 * Complex.I * η) * ∑ a, denseG M E η ω x a * w a := by
    intro x
    rw [hS, (denseG_inv (M := M) (E := E) hη ω).2.2, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have hx : ∀ x, 4 * η ^ 2 * ‖∑ a, denseG M E η ω x a * w a‖ ^ 2 ≤
      2 * ‖S.mulVec w x‖ ^ 2 + 2 * ‖w x‖ ^ 2 := by
    intro x
    set g := ∑ a, denseG M E η ω x a * w a
    have h1 : ‖(2 * Complex.I * η) * g‖ ≤ ‖S.mulVec w x‖ + ‖w x‖ := by
      rw [show (2 * Complex.I * η) * g = S.mulVec w x - w x by rw [hS' x]; ring]
      exact norm_sub_le _ _
    have h2 : ‖(2 * Complex.I * η) * g‖ = 2 * η * ‖g‖ := by
      simp [abs_of_pos hη]
    rw [h2] at h1
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg (‖S.mulVec w x‖ - ‖w x‖)]
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hx x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hiso] at h
  linarith

/-- The commutator of `G` with the chord coordinate `X_i` is `G (X_i A - A X_i) G`, entry by entry,
proof of Proposition 37 [up:dense]. -/
private theorem kinetic_comm {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) (i : Fin 4) (x y : Site l) :
    ((chord x i - chord y i : ℝ) : ℂ) * denseG M E η ω x y =
      ∑ a, denseG M E η ω x a *
        ∑ b, hopping l a b * ((chord a i - chord b i : ℝ) : ℂ) * denseG M E η ω b y := by
  obtain ⟨h1, h2, -⟩ := denseG_inv (M := M) (E := E) hη ω
  set G := denseG M E η ω
  set X : Matrix (Site l) (Site l) ℂ := Matrix.diagonal fun a => (chord a i : ℂ) with hX
  set K := ((E : ℂ) - Complex.I * η) • (1 : Matrix (Site l) (Site l) ℂ) - hamiltonian M ω with hK
  have hcm : K * X - X * K = X * hopping l - hopping l * X := by
    have hD : (Matrix.diagonal fun s => ((ω s / Real.sqrt M : ℝ) : ℂ)) * X =
        X * Matrix.diagonal fun s => ((ω s / Real.sqrt M : ℝ) : ℂ) := by
      simp only [hX, Matrix.diagonal_mul_diagonal, mul_comm]
    rw [hK, hamiltonian]
    rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      add_mul, mul_add, hD]
    abel
  have hmain : X * G - G * X = G * ((X * hopping l - hopping l * X) * G) := by
    have e1 : G * ((K * X) * G) = X * G := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have e2 : G * ((X * K) * G) = G * X := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← hcm, sub_mul, mul_sub, e1, e2]
  have h := congrFun (congrFun hmain x) y
  rw [Matrix.sub_apply, hX, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mul_apply] at h
  rw [Complex.ofReal_sub, sub_mul, mul_comm (chord y i : ℂ), h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
  ring

/-- One term of `d_x` as the sum over the four coordinates of the commutator entries, proof of
Proposition 37 [up:dense]. -/
private theorem kinetic_term {M E η : ℝ} (hη : 0 < η) (ω : Site l → ℝ) (x y : Site l) :
    ‖chord x - chord y‖ ^ 2 * ‖scatter M E η ω x y‖ ^ 2 =
      4 * η ^ 2 * ∑ i : Fin 4, ‖∑ a, denseG M E η ω x a *
        ∑ b, hopping l a b * ((chord a i - chord b i : ℝ) : ℂ) * denseG M E η ω b y‖ ^ 2 := by
  have hd : ‖chord x - chord y‖ ^ 2 = ∑ i : Fin 4, (chord x i - chord y i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hc : ∀ i : Fin 4, ‖∑ a, denseG M E η ω x a *
        ∑ b, hopping l a b * ((chord a i - chord b i : ℝ) : ℂ) * denseG M E η ω b y‖ ^ 2 =
      (chord x i - chord y i) ^ 2 * ‖denseG M E η ω x y‖ ^ 2 := by
    intro i
    rw [← kinetic_comm hη, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [hc]
  rw [← Finset.sum_mul, ← hd]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hS : scatter M E η ω x y = (2 * Complex.I * η) * denseG M E η ω x y := by
      rw [(denseG_inv (M := M) (E := E) hη ω).2.2]
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy]
    have hn : ‖scatter M E η ω x y‖ = 2 * η * ‖denseG M E η ω x y‖ := by
      rw [hS]
      simp [abs_of_pos hη]
    rw [hn]
    ring

end Helpers

/-- The pathwise bound of the energy by the trace of `(𝓛 + l⁻²) Im G`, for every sample and every
real energy, with explicit constants; proof of Proposition 37 [up:dense]. -/
theorem dense_energy {l : ℕ} [NeZero l] {sg M E η : ℝ} (hs : IsEdgeSign sg) (hη : 0 < η)
    (ω : Site l → ℝ) :
    ∑ x : Site l, rowMoment 2 M E η ω x ≤
      512 * η⁻¹ * (denseKin sg M E η ω +
        Real.pi ^ 2 / (l : ℝ) ^ 2 * ∑ x, (denseG M E η ω x x).im) := by
  set G := denseG M E η ω with hG
  set w : Fin 4 → Site l → Site l → ℂ := fun i y a =>
    ∑ b, hopping l a b * ((chord a i - chord b i : ℝ) : ℂ) * G b y with hw
  set Q : Site l → ℝ := fun y =>
    (∑ x, star (G x y) * (4 * G x y - sg * ∑ z, hopping l x z * G z y)).re with hQ
  have hrow : ∑ x : Site l, rowMoment 2 M E η ω x =
      4 * ∑ i : Fin 4, ∑ y, η ^ 2 * ∑ x, ‖∑ a, G x a * w i y a‖ ^ 2 := by
    have h1 : ∑ x : Site l, rowMoment 2 M E η ω x =
        ∑ x : Site l, ∑ y : Site l, ∑ i : Fin 4, 4 * η ^ 2 * ‖∑ a, G x a * w i y a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold rowMoment
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [kinetic_term hη, Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => Finset.sum_comm,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => ?_
    ring
  have hcol : ∀ (i : Fin 4) (y : Site l), η ^ 2 * ∑ x, ‖∑ a, G x a * w i y a‖ ^ 2 ≤
      32 * Q y + 32 * Real.pi ^ 2 / (l : ℝ) ^ 2 * ∑ b, ‖G b y‖ ^ 2 := by
    intro i y
    exact (kinetic_opnorm hη ω (w i y)).trans (chord_commutator hs i fun b => G b y)
  have hQsum : ∑ y, Q y = η⁻¹ * denseKin sg M E η ω := by
    have hx : ∀ x : Site l, ∑ y, star (G x y) * (4 * G x y - sg * ∑ z, hopping l x z * G z y) =
        4 * (((G x x).im / η : ℝ) : ℂ) -
          sg * ∑ z, hopping l x z * (((G z x).im / η : ℝ) : ℂ) := by
      intro x
      simp only [hG, ← kinetic_gram hη ω x, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      refine congrArg₂ _ (Finset.sum_congr rfl fun y _ => by ring) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    simp only [hQ, ← Complex.re_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => hx x, Complex.re_sum]
    unfold denseKin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h4 : (4 * (((G x x).im / η : ℝ) : ℂ)).re = 4 * ((G x x).im / η) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [Complex.sub_re, h4, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.re_mul_ofReal]
    rw [← hG, mul_sub, mul_left_comm η⁻¹ sg, Finset.mul_sum (a := η⁻¹)]
    refine congrArg₂ _ (by ring) (congrArg _ (Finset.sum_congr rfl fun z _ => by ring))
  have hYsum : ∑ y, ∑ b, ‖G b y‖ ^ 2 = η⁻¹ * ∑ x, (G x x).im := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(denseG_row hη ω).2.1 x, div_eq_inv_mul]
  rw [hrow]
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hcol i y
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQsum, hYsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The row equation `(E - iη - H) G = 1` at a site, imaginary part, at `E = σ(4 + δ)`, proof of
Proposition 37 [up:dense]. -/
private theorem kinetic_row_eq {l : ℕ} [NeZero l] {sg M δ η : ℝ} (hs : IsEdgeSign sg)
    (hη : 0 < η) (ω : Site l → ℝ) (x : Site l) :
    4 * (denseG M (sg * (4 + δ)) η ω x x).im -
        sg * ∑ y, (hopping l x y).re * (denseG M (sg * (4 + δ)) η ω y x).im =
      sg * η * (denseG M (sg * (4 + δ)) η ω x x).re -
        δ * (denseG M (sg * (4 + δ)) η ω x x).im +
        sg * (Real.sqrt M)⁻¹ * (ω x * (denseG M (sg * (4 + δ)) η ω x x).im) := by
  have h := congrFun (congrFun (denseG_inv (M := M) (E := sg * (4 + δ)) hη ω).1 x) x
  rw [hamiltonian, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.one_apply_eq, smul_eq_mul] at h
  rw [Matrix.mul_apply] at h
  have hA : ∀ y : Site l, (hopping l x y).im = 0 := fun y => by
    simp [hopping, apply_ite Complex.im]
  have h' := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.im_sum, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re,
    Complex.one_im, hA, zero_mul, add_zero, mul_zero, zero_sub, one_mul, sub_zero] at h'
  have hs2 : sg ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [div_eq_mul_inv] at h'
  linear_combination sg * h' -
    (4 + δ) * (denseG M (sg * (4 + δ)) η ω x x).im * hs2

/-- The mean of the trace, `l⁻² E Tr 𝓛 Im G = ση Re m - δ Im m + 2σλ² E[Re G_xx Y_x]` at
`E = σ(4 + δ)`, for both signs; proof of Proposition 37 [up:dense]. -/
theorem dense_trace {l : ℕ} [NeZero l] {sg M δ η : ℝ} (hs : IsEdgeSign sg) (hM : 0 < M)
    (hη : 0 < η) :
    ∫ ω, denseKin sg M (sg * (4 + δ)) η ω ∂noiseLaw l =
      (l : ℝ) ^ 2 * (sg * η * (denseMean l M (sg * (4 + δ)) η).re -
        δ * (denseMean l M (sg * (4 + δ)) η).im +
        2 * sg * M⁻¹ * ∫ ω, (denseG M (sg * (4 + δ)) η ω 0 0).re *
          (denseG M (sg * (4 + δ)) η ω 0 0).im ∂noiseLaw l) := by
  have := kinetic_prob (l := l)
  set E := sg * (4 + δ) with hE
  set m := denseMean l M E η with hm
  set P := ∫ ω, (denseG M E η ω 0 0).re * (denseG M E η ω 0 0).im ∂noiseLaw l with hP
  have hre : ∀ y z : Site l, Integrable (fun ω => (denseG M E η ω y z).re) (noiseLaw l) :=
    fun y z => (kinetic_int M E hη y z).re
  have him : ∀ y z : Site l, Integrable (fun ω => (denseG M E η ω y z).im) (noiseLaw l) :=
    fun y z => (kinetic_int M E hη y z).im
  have hco : ∀ x : Site l, Integrable (fun ω : Site l → ℝ => ω x) (noiseLaw l) := by
    intro x
    unfold noiseLaw
    exact integrable_comp_eval (μ := fun _ : Site l => ProbabilityTheory.gaussianReal 0 1)
      (i := x) (f := id) ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl)
  have hterm : ∀ x : Site l, Integrable (fun ω => 4 * (denseG M E η ω x x).im -
      sg * ∑ y, (hopping l x y).re * (denseG M E η ω y x).im) (noiseLaw l) := fun x =>
    ((him x x).const_mul 4).sub
      ((integrable_finsetSum _ fun y _ => (him y x).const_mul _).const_mul _)
  have hsite : ∀ x : Site l, ∫ ω, (4 * (denseG M E η ω x x).im -
      sg * ∑ y, (hopping l x y).re * (denseG M E η ω y x).im) ∂noiseLaw l =
      sg * η * m.re - δ * m.im + 2 * sg * M⁻¹ * P := by
    intro x
    have hGre : ∫ ω, (denseG M E η ω x x).re ∂noiseLaw l = m.re := by
      rw [hm, ← (denseMean_site M E η x).1]
      exact integral_re (kinetic_int M E hη x x)
    have hGim : ∫ ω, (denseG M E η ω x x).im ∂noiseLaw l = m.im := by
      rw [hm, ← (denseMean_site M E η x).1]
      exact integral_im (kinetic_int M E hη x x)
    have hωint : Integrable (fun ω => (ω x : ℂ) * denseG M E η ω x x) (noiseLaw l) :=
      (hco x).ofReal.mul_bdd (kinetic_meas M E hη x x).aestronglyMeasurable
        (ae_of_all _ fun ω => (denseG_row hη ω).2.2.2.1 x x)
    have hω : Integrable (fun ω => ω x * (denseG M E η ω x x).im) (noiseLaw l) := by
      refine (hco x).mul_bdd (c := 1 / η)
        (Complex.measurable_im.comp (kinetic_meas M E hη x x)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      exact (Complex.abs_im_le_norm _).trans ((denseG_row hη ω).2.2.2.1 x x)
    have hsqint : Integrable (fun ω => denseG M E η ω x x * denseG M E η ω x x) (noiseLaw l) :=
      (kinetic_int M E hη x x).mul_bdd (kinetic_meas M E hη x x).aestronglyMeasurable
        (ae_of_all _ fun ω => (denseG_row hη ω).2.2.2.1 x x)
    have hshift : ∫ ω, (denseG M E η ω x x).re * (denseG M E η ω x x).im ∂noiseLaw l = P := by
      have hmp := noiseLaw_shift x
      have hf : Measurable fun ω : Site l → ℝ =>
          (denseG M E η ω 0 0).re * (denseG M E η ω 0 0).im :=
        (Complex.measurable_re.comp (kinetic_meas M E hη 0 0)).mul
          (Complex.measurable_im.comp (kinetic_meas M E hη 0 0))
      have h := integral_map (μ := noiseLaw l) hmp.measurable.aemeasurable
        (f := fun ω => (denseG M E η ω 0 0).re * (denseG M E η ω 0 0).im)
        hf.aestronglyMeasurable
      rw [hmp.map_eq] at h
      rw [hP, h]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [denseG_shift, zero_add]
    have hibp : ∫ ω, ω x * (denseG M E η ω x x).im ∂noiseLaw l = (Real.sqrt M)⁻¹ * (2 * P) := by
      have h := congrArg Complex.im (dense_ibp (M := M) (E := E) hη x x)
      rw [Complex.im_ofReal_mul] at h
      have h1 : (∫ ω, (ω x : ℂ) * denseG M E η ω x x ∂noiseLaw l).im =
          ∫ ω, ω x * (denseG M E η ω x x).im ∂noiseLaw l := by
        refine (integral_im hωint).symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
        exact Complex.im_ofReal_mul _ _
      have h2 : (∫ ω, denseG M E η ω x x * denseG M E η ω x x ∂noiseLaw l).im = 2 * P := by
        rw [← hshift, ← integral_const_mul]
        refine (integral_im hsqint).symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_))
        refine (Complex.mul_im _ _).trans ?_
        ring
      rwa [h1, h2] at h
    have hrow : (fun ω => 4 * (denseG M E η ω x x).im -
        sg * ∑ y, (hopping l x y).re * (denseG M E η ω y x).im) =
        fun ω => sg * η * (denseG M E η ω x x).re - δ * (denseG M E η ω x x).im +
          sg * (Real.sqrt M)⁻¹ * (ω x * (denseG M E η ω x x).im) :=
      funext fun ω => kinetic_row_eq hs hη ω x
    have h12 : Integrable (fun ω => sg * η * (denseG M E η ω x x).re -
        δ * (denseG M E η ω x x).im) (noiseLaw l) :=
      ((hre x x).const_mul _).sub ((him x x).const_mul _)
    rw [hrow, integral_add h12 (hω.const_mul _),
      integral_sub ((hre x x).const_mul _) ((him x x).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hGre, hGim, hibp]
    have hsq : (Real.sqrt M)⁻¹ * (Real.sqrt M)⁻¹ = M⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hM.le]
    rw [← hsq]
    ring
  unfold denseKin
  rw [integral_finsetSum _ fun x _ => hterm x]
  simp only [hsite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [kinetic_card]

section SiteMean

variable {l : ℕ} [NeZero l]

/-- The rows at `x` are the rows at the origin of the translated sample, used in the proof of
Proposition 37 [up:dense]. -/
private theorem kinetic_row_shift {M E η : ℝ} (hη : 0 < η) (k : ℕ) (ω : Site l → ℝ)
    (x : Site l) :
    rowMoment k M E η ω x = rowMoment k M E η (fun z => ω (z + x)) 0 := by
  unfold rowMoment
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := chord_dist_shift 0 y x
  have h2 : scatter M E η ω x (y + x) = scatter M E η (fun z => ω (z + x)) 0 y := by
    rw [(denseG_inv hη ω).2.2, (denseG_inv hη _).2.2]
    simp only [Matrix.add_apply, Matrix.smul_apply, denseG_shift, zero_add, Matrix.one_apply]
    simp [eq_comm]
  rw [zero_add] at h1
  simp only [Equiv.coe_addRight, h1, h2]

/-- The rows `∑_y |X_x - X_y|^k |S_xy|²` of Proposition 37 [up:dense] are measurable functions of
the sample. -/
private theorem kinetic_row_meas {M E η : ℝ} (hη : 0 < η) (k : ℕ) (x : Site l) :
    Measurable fun ω => rowMoment k M E η ω x := by
  unfold rowMoment
  refine Finset.measurable_sum _ fun y _ => (Measurable.pow_const ?_ 2).const_mul _
  refine Measurable.norm ?_
  have h : (fun ω : Site l → ℝ => scatter M E η ω x y) = fun ω =>
      (1 : Matrix (Site l) (Site l) ℂ) x y + (2 * Complex.I * η) * denseG M E η ω x y := by
    funext ω
    rw [(denseG_inv hη ω).2.2]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  exact ((kinetic_meas M E hη x y).const_mul _).const_add _

/-- The mean of the energy at a site from the mean of the trace, proof of Proposition 37
[up:dense]. -/
private theorem kinetic_site_le {sg M δ η T : ℝ} (hs : IsEdgeSign sg) (hM : 0 < M) (hη : 0 < η)
    (hT : 512 * η⁻¹ * ((sg * η * (denseMean l M (sg * (4 + δ)) η).re -
        δ * (denseMean l M (sg * (4 + δ)) η).im +
        2 * sg * M⁻¹ * ∫ ω, (denseG M (sg * (4 + δ)) η ω 0 0).re *
          (denseG M (sg * (4 + δ)) η ω 0 0).im ∂noiseLaw l) +
        Real.pi ^ 2 / (l : ℝ) ^ 2 * (denseMean l M (sg * (4 + δ)) η).im) ≤ T) (x : Site l) :
    ∫⁻ ω, ENNReal.ofReal (rowMoment 2 M (sg * (4 + δ)) η ω x) ∂noiseLaw l ≤
      ENNReal.ofReal T := by
  have := kinetic_prob (l := l)
  set E := sg * (4 + δ) with hE
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
    positivity
  have hnn : ∀ (ω : Site l → ℝ) y, 0 ≤ rowMoment 2 M E η ω y := fun ω y => by
    unfold rowMoment; positivity
  have hstat : ∀ y : Site l, ∫⁻ ω, ENNReal.ofReal (rowMoment 2 M E η ω y) ∂noiseLaw l =
      ∫⁻ ω, ENNReal.ofReal (rowMoment 2 M E η ω 0) ∂noiseLaw l := by
    intro y
    simp_rw [kinetic_row_shift hη 2 _ y]
    exact (noiseLaw_shift y).lintegral_comp (kinetic_row_meas hη 2 0).ennreal_ofReal
  have hint : ∀ y z : Site l, Integrable (fun ω => (denseG M E η ω y z).im) (noiseLaw l) :=
    fun y z => (kinetic_int M E hη y z).im
  have hK : Integrable (fun ω => denseKin sg M E η ω) (noiseLaw l) := by
    unfold denseKin
    exact integrable_finsetSum _ fun y _ => ((hint y y).const_mul 4).sub
      ((integrable_finsetSum _ fun z _ => (hint z y).const_mul _).const_mul _)
  have hY : Integrable (fun ω => ∑ y : Site l, (denseG M E η ω y y).im) (noiseLaw l) :=
    integrable_finsetSum _ fun y _ => hint y y
  have hYm : ∫ ω, ∑ y : Site l, (denseG M E η ω y y).im ∂noiseLaw l =
      (l : ℝ) ^ 2 * (denseMean l M E η).im := by
    rw [integral_finsetSum _ fun y _ => hint y y]
    have h1 : ∀ y : Site l, ∫ ω, (denseG M E η ω y y).im ∂noiseLaw l =
        (denseMean l M E η).im := by
      intro y
      rw [← (denseMean_site M E η y).1]
      exact integral_im (kinetic_int M E hη y y)
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [kinetic_card]
  have hcard : ((Fintype.card (Site l) : ℕ) : ENNReal) = ENNReal.ofReal ((l : ℝ) ^ 2) := by
    rw [← kinetic_card, ENNReal.ofReal_natCast]
  have hsum : ENNReal.ofReal ((l : ℝ) ^ 2) *
      ∫⁻ ω, ENNReal.ofReal (rowMoment 2 M E η ω 0) ∂noiseLaw l ≤
        ENNReal.ofReal ((l : ℝ) ^ 2) * ENNReal.ofReal T := by
    calc _ = ∫⁻ ω, ENNReal.ofReal (∑ y : Site l, rowMoment 2 M E η ω y) ∂noiseLaw l := by
          simp_rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hnn _ y]
          rw [lintegral_finsetSum _ fun y _ => (kinetic_row_meas hη 2 y).ennreal_ofReal]
          simp only [hstat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [hcard]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (512 * η⁻¹ * (denseKin sg M E η ω +
          Real.pi ^ 2 / (l : ℝ) ^ 2 * ∑ y, (denseG M E η ω y y).im)) ∂noiseLaw l :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (dense_energy hs hη ω)
      _ = ENNReal.ofReal (∫ ω, 512 * η⁻¹ * (denseKin sg M E η ω +
          Real.pi ^ 2 / (l : ℝ) ^ 2 * ∑ y, (denseG M E η ω y y).im) ∂noiseLaw l) := by
          refine (ofReal_integral_eq_lintegral_ofReal ((hK.add (hY.const_mul _)).const_mul _)
            (ae_of_all _ fun ω => ?_)).symm
          exact (Finset.sum_nonneg fun y _ => hnn ω y).trans (dense_energy hs hη ω)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hl0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_add hK (hY.const_mul _), integral_const_mul, hYm,
            dense_trace hs hM hη]
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT hl0.le)
          ring
  rw [hstat x]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hl0).ne' ENNReal.ofReal_ne_top).1 hsum

end SiteMean

/-- The first estimate of Proposition 37 [up:dense] at each site: `E d_x ≤ C log M` with an absolute
constant `C`, for `δ ≥ 0`, `η = A₀ λ² ≤ 1` and `l ≥ λ⁻³`. -/
theorem dense_site_mean : ∃ A C : ℝ, 8 ≤ A ∧ 0 < C ∧ ∀ A₀ : ℝ, A ≤ A₀ → ∀ sg, IsEdgeSign sg →
    ∀ (l : ℕ) [NeZero l] (lam δ : ℝ), 0 < lam → A₀ * lam ^ 2 ≤ 1 → 0 ≤ δ →
      lam ^ (-3 : ℤ) ≤ (l : ℝ) → ∀ x : Site l,
      ∫⁻ ω, ENNReal.ofReal (rowMoment 2 (invDisorder lam) (sg * (4 + δ)) (A₀ * lam ^ 2) ω x)
        ∂noiseLaw l ≤ ENNReal.ofReal (C * Real.log (invDisorder lam)) := by
  obtain ⟨C, hC, hb⟩ := dense_basic
  obtain ⟨A, hA8, hA⟩ := hb 4 le_rfl
  refine ⟨A, 512 * (2 * C + 2 * (C * (1 + C ^ 2) + C ^ 2) + 10 * (1 + C ^ 2)), hA8,
    by positivity, fun A₀ hA₀ sg hs l _ lam δ h0 hη1 hδ hl x => ?_⟩
  have := kinetic_prob (l := l)
  have hA₀0 : 0 < A₀ := by linarith
  have hη : 0 < A₀ * lam ^ 2 := by positivity
  obtain ⟨hm, hYZ⟩ := hA A₀ hA₀ sg hs l lam δ _ h0 (by linarith) le_rfl hη1 hl
  have hM : 0 < invDisorder lam := by unfold invDisorder; positivity
  have hMη : invDisorder lam * (A₀ * lam ^ 2) = A₀ := by
    rw [invDisorder]; field_simp
  have hlM : invDisorder lam ≤ (l : ℝ) ^ 2 := by
    have hlam1 : lam ≤ 1 := by nlinarith
    have h1 : lam⁻¹ ≤ (l : ℝ) := by
      refine le_trans ?_ hl
      rw [show (-3 : ℤ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast]
      gcongr
      exact pow_le_of_le_one h0.le hlam1 (by norm_num)
    rw [invDisorder, ← inv_pow]
    gcongr
  refine kinetic_site_le hs hM hη ?_ x
  set M := invDisorder lam
  set η := A₀ * lam ^ 2 with hηdef
  set E := sg * (4 + δ)
  set m := denseMean l M E η
  have hM8 : 8 ≤ M := by nlinarith
  have hL : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM]; linarith [Real.exp_one_lt_d9]
  set L := Real.log M
  have hηM : 1 / η ≤ M := by rw [div_le_iff₀ hη]; linarith
  have hmL : ‖m‖ ≤ 2 * C * L := by
    have : Real.log (1 / η) ≤ L := Real.log_le_log (by positivity) hηM
    nlinarith
  obtain ⟨-, hu0, hu, -⟩ := kinetic_mean (l := l) M E hη
  have hg := kinetic_meas (l := l) M E hη 0 0
  have hY2 := kinetic_second (l := l) (f := fun ω => (((denseG M E η ω 0 0).im : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (Complex.measurable_im.comp hg)) (K := 1 / η) (p := 4) (a := C)
    (fun ω => by
      rw [Complex.norm_real]
      exact (Complex.abs_im_le_norm _).trans ((denseG_row hη ω).2.2.2.1 0 0))
    (by norm_num) (by linarith) (by
      refine le_trans (eLpNorm_mono (Complex.measurable_ofReal.comp
        (Complex.measurable_im.comp hg)).aestronglyMeasurable fun ω => ?_) (hYZ 0).1
      rw [Complex.norm_real])
  have hZ2 := kinetic_second (l := l) (hg.sub_const m) (K := 1 / η + 1 / η) (p := 4) (a := C)
    (fun ω => (norm_sub_le _ _).trans (add_le_add ((denseG_row hη ω).2.2.2.1 0 0)
          (kinetic_mean (l := l) M E hη).1)) (by norm_num) (by linarith) (by
      refine (hYZ 0).2.trans (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_of_le_one_right (by linarith) (Real.sqrt_le_one.2 ?_)
      rw [div_le_one hη, hηdef]
      gcongr
      linarith)
  have hsq : ∀ {a : ℝ}, Real.sqrt a ≤ C → a ≤ C ^ 2 := fun h =>
    (Real.sqrt_le_left (by linarith)).1 h
  have hY3 := hsq hY2
  have hZ3 := hsq hZ2
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hY3
  have hiY : Integrable (fun ω => (denseG M E η ω (0 : Site l) 0).im ^ 2) (noiseLaw l) :=
    Integrable.of_bound ((Complex.measurable_im.comp hg).pow_const 2).aestronglyMeasurable
      ((1 / η) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        gcongr
        exact (Complex.abs_im_le_norm _).trans ((denseG_row hη ω).2.2.2.1 0 0))
  have hiZ : Integrable (fun ω => ‖denseG M E η ω (0 : Site l) 0 - m‖ ^ 2) (noiseLaw l) :=
    Integrable.of_bound ((hg.sub_const m).norm.pow_const 2).aestronglyMeasurable
      ((1 / η + 1 / η) ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow, abs_norm]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add ((denseG_row hη ω).2.2.2.1 0 0)
          (kinetic_mean (l := l) M E hη).1))
  have hmain : ∫ ω, ‖denseG M E η ω (0 : Site l) 0‖ * (denseG M E η ω 0 0).im ∂noiseLaw l ≤
      ‖m‖ * ((1 + C ^ 2) / 2) + C ^ 2 := by
    calc _ ≤ ∫ ω, (‖m‖ / 2 + (‖m‖ / 2 + 1 / 2) * (denseG M E η ω (0 : Site l) 0).im ^ 2 +
          1 / 2 * ‖denseG M E η ω 0 0 - m‖ ^ 2) ∂noiseLaw l := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω =>
            mul_nonneg (norm_nonneg _) ((denseG_row hη ω).2.2.1 0).le)
            (((integrable_const _).add (hiY.const_mul _)).add (hiZ.const_mul _))
            (ae_of_all _ fun ω => ?_)
          have h1 := ((denseG_row (M := M) (E := E) hη ω).2.2.1 0).le
          have h2 : ‖denseG M E η ω 0 0‖ ≤ ‖denseG M E η ω 0 0 - m‖ + ‖m‖ := by
            simpa using norm_add_le (denseG M E η ω 0 0 - m) m
          dsimp only
          nlinarith [mul_le_mul_of_nonneg_right h2 h1, norm_nonneg m,
            sq_nonneg (‖denseG M E η ω 0 0 - m‖ - (denseG M E η ω 0 0).im),
            mul_nonneg (norm_nonneg m) (sq_nonneg ((denseG M E η ω 0 0).im - 1))]
      _ = ‖m‖ / 2 + (‖m‖ / 2 + 1 / 2) * ∫ ω, (denseG M E η ω (0 : Site l) 0).im ^ 2 ∂noiseLaw l +
          1 / 2 * ∫ ω, ‖denseG M E η ω (0 : Site l) 0 - m‖ ^ 2 ∂noiseLaw l := by
          have h12 : Integrable (fun ω => ‖m‖ / 2 + (‖m‖ / 2 + 1 / 2) *
              (denseG M E η ω (0 : Site l) 0).im ^ 2) (noiseLaw l) :=
            (integrable_const _).add (hiY.const_mul _)
          rw [integral_add h12 (hiZ.const_mul _),
            integral_add (integrable_const _) (hiY.const_mul _), integral_const_mul,
            integral_const_mul]
          simp
      _ ≤ ‖m‖ / 2 + (‖m‖ / 2 + 1 / 2) * C ^ 2 + 1 / 2 * C ^ 2 := by gcongr
      _ = _ := by ring
  have hu1 : m.im ≤ (1 + C ^ 2) / 2 := by
    have hm' : m.im = ∫ ω, (denseG M E η ω (0 : Site l) 0).im ∂noiseLaw l := hu
    rw [hm']
    calc _ ≤ ∫ ω, (1 / 2 + 1 / 2 * (denseG M E η ω (0 : Site l) 0).im ^ 2) ∂noiseLaw l := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => ((denseG_row hη ω).2.2.1 0).le)
            ((integrable_const _).add (hiY.const_mul _)) (ae_of_all _ fun ω => ?_)
          dsimp only
          nlinarith [sq_nonneg ((denseG M E η ω 0 0).im - 1)]
      _ = 1 / 2 + 1 / 2 * ∫ ω, (denseG M E η ω (0 : Site l) 0).im ^ 2 ∂noiseLaw l := by
          rw [integral_add (integrable_const _) (hiY.const_mul _), integral_const_mul]
          simp
      _ ≤ _ := by linarith
  have hsg : |sg| = 1 := by rcases hs with h | h <;> simp [h]
  have hre : sg * η * m.re ≤ η * (2 * C * L) := by
    calc sg * η * m.re ≤ |sg * η * m.re| := le_abs_self _
      _ = η * |m.re| := by rw [abs_mul, abs_mul, hsg, abs_of_pos hη, one_mul]
      _ ≤ _ := by gcongr; exact (Complex.abs_re_le_norm _).trans hmL
  have hMη' : M⁻¹ ≤ η := by
    rw [inv_eq_one_div, div_le_iff₀ hM]; linarith
  have hint : 2 * sg * M⁻¹ * ∫ ω, (denseG M E η ω (0 : Site l) 0).re *
      (denseG M E η ω 0 0).im ∂noiseLaw l ≤ η * (2 * (C * (1 + C ^ 2) + C ^ 2) * L) := by
    have h1 : |∫ ω, (denseG M E η ω (0 : Site l) 0).re * (denseG M E η ω 0 0).im ∂noiseLaw l| ≤
        (C * (1 + C ^ 2) + C ^ 2) * L := by
      refine (abs_integral_le_integral_abs).trans (le_trans ?_ (hmain.trans ?_))
      · refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) ?_
          (ae_of_all _ fun ω => ?_)
        · refine Integrable.of_bound (hg.norm.mul
            (Complex.measurable_im.comp hg)).aestronglyMeasurable (1 / η * (1 / η))
              (ae_of_all _ fun ω => ?_)
          rw [norm_mul, norm_norm]
          have := (denseG_row (M := M) (E := E) hη ω).2.2.2.1 0 0
          gcongr
          exact (Complex.abs_im_le_norm _).trans this
        · dsimp only
          rw [abs_mul, abs_of_nonneg ((denseG_row hη ω).2.2.1 0).le]
          exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _)
            ((denseG_row hη ω).2.2.1 0).le
      · nlinarith [mul_le_mul_of_nonneg_right hmL (by positivity : 0 ≤ (1 + C ^ 2) / 2),
          sq_nonneg C]
    calc _ ≤ |2 * sg * M⁻¹ * ∫ ω, (denseG M E η ω (0 : Site l) 0).re *
          (denseG M E η ω 0 0).im ∂noiseLaw l| := le_abs_self _
      _ = 2 * M⁻¹ * |∫ ω, (denseG M E η ω (0 : Site l) 0).re *
          (denseG M E η ω 0 0).im ∂noiseLaw l| := by
          rw [abs_mul, abs_mul, abs_mul, hsg, abs_of_pos (inv_pos.2 hM)]; norm_num
      _ ≤ 2 * η * ((C * (1 + C ^ 2) + C ^ 2) * L) := by gcongr
      _ = _ := by ring
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hrem : η⁻¹ * (Real.pi ^ 2 / (l : ℝ) ^ 2 * m.im) ≤ 10 * (1 + C ^ 2) * L := by
    calc η⁻¹ * (Real.pi ^ 2 / (l : ℝ) ^ 2 * m.im) ≤ M * (10 / M * ((1 + C ^ 2) / 2)) := by
          rw [inv_eq_one_div]
          gcongr
      _ = 10 * ((1 + C ^ 2) / 2) := by field_simp
      _ ≤ _ := by nlinarith [sq_nonneg C]
  have hfin : sg * η * m.re - δ * m.im + 2 * sg * M⁻¹ * ∫ ω, (denseG M E η ω (0 : Site l) 0).re *
      (denseG M E η ω 0 0).im ∂noiseLaw l ≤
        η * ((2 * C + 2 * (C * (1 + C ^ 2) + C ^ 2)) * L) := by
    have : 0 ≤ δ * m.im := mul_nonneg hδ hu0
    linarith
  calc _ = 512 * (η⁻¹ * (sg * η * m.re - δ * m.im + 2 * sg * M⁻¹ *
        ∫ ω, (denseG M E η ω (0 : Site l) 0).re * (denseG M E η ω 0 0).im ∂noiseLaw l) +
          η⁻¹ * (Real.pi ^ 2 / (l : ℝ) ^ 2 * m.im)) := by ring
    _ ≤ 512 * (η⁻¹ * (η * ((2 * C + 2 * (C * (1 + C ^ 2) + C ^ 2)) * L)) +
          10 * (1 + C ^ 2) * L) := by gcongr
    _ = _ := by rw [inv_mul_cancel_left₀ hη.ne']; ring

end AndersonEdge
