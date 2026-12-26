module

public import AndersonEdge.Stage.Process
public import Anderson2D.PathWarm.TrWidth

/-!
# The restricted squares at the start, with two bases (§18.4 [sec:compressions])
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Evol Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace AndersonEdge

/-- The two bases `Ξ = u` and `Ξ = 𝔟` of the cutoff mass `ρ_Ξ` of §18.4 [sec:compressions]. -/
def CapBase (u 𝔟 Ξ : ℝ) : Prop := Ξ = u ∨ Ξ = 𝔟

/-- Both bases are large and lie between fixed powers of each other: `Ξ ≤ 2u`, `𝔟 ≤ 2Ξ` and
`u ≤ (2Ξ)^{A_b}`. -/
theorem capStart_base (Ab X : ℝ) (hAb : 1 ≤ Ab) : ∃ u₀ : ℝ, ∀ u 𝔟 Ξ : ℝ, u₀ ≤ u → 0 < 𝔟 →
    𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → CapBase u 𝔟 Ξ →
    X ≤ Ξ ∧ Ξ ≤ 2 * u ∧ 𝔟 ≤ 2 * Ξ ∧ u ≤ (2 * Ξ) ^ Ab := by
  refine ⟨(max X 1) ^ Ab, fun u 𝔟 Ξ hu h𝔟 h𝔟2 hub hΞ => ?_⟩
  have hM : (1 : ℝ) ≤ max X 1 := le_max_right _ _
  have hM0 : 0 < max X 1 := by linarith
  have hMu : max X 1 ≤ u := by
    refine le_trans ?_ hu
    calc max X 1 = (max X 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM hAb
  have hu1 : 1 ≤ u := hM.trans hMu
  have hX : X ≤ u := (le_max_left _ _).trans hMu
  have hM𝔟 : max X 1 ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff hM0.le h𝔟.le (by linarith)).1 (hu.trans hub)
  rcases hΞ with h | h <;> rw [h]
  · refine ⟨hX, by linarith, by linarith, ?_⟩
    calc u ≤ 2 * u := by linarith
      _ = (2 * u) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hAb
  · refine ⟨(le_max_left _ _).trans hM𝔟, h𝔟2, by linarith, hub.trans ?_⟩
    exact Real.rpow_le_rpow h𝔟.le (by linarith) (by linarith)

/-! ### The resolvents `(A − it)⁻¹` of a Hermitian `A` -/

variable {l : ℕ} [NeZero l]

/-- `‖(A − it)v‖² = ‖Av‖² + t²‖v‖²` for a Hermitian `A`. -/
private theorem capStart_shift_sq {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ)
    (v : Site l → ℂ) :
    ∑ a, ‖((A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ v) a‖ ^ 2 =
      (∑ a, ‖(A *ᵥ v) a‖ ^ 2) + t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
  have him : ∑ a, ((starRingEnd ℂ) (v a) * (A *ᵥ v) a).im = 0 := by
    rw [← Complex.im_sum]
    have h := hA.im_star_dotProduct_mulVec_self v
    rwa [dotProduct] at h
  have e : ∀ a, ‖((A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *ᵥ v) a‖ ^ 2 =
      ‖(A *ᵥ v) a‖ ^ 2 + t ^ 2 * ‖v a‖ ^ 2 - 2 * t * ((starRingEnd ℂ) (v a) * (A *ᵥ v) a).im := by
    intro a
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, him,
    mul_zero, sub_zero]

/-- `A − it` is invertible for a Hermitian `A` and `t ≠ 0`. -/
private theorem capStart_isUnit {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) {t : ℝ}
    (ht : t ≠ 0) : IsUnit (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := capStart_shift_sq hA t v
  rw [hv] at h
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  have h1 : 0 ≤ ∑ a, ‖(A *ᵥ v) a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ a, ‖v a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 < t ^ 2 := by positivity
  have h4 : ∑ a, ‖v a‖ ^ 2 = 0 := by
    refine le_antisymm ?_ h2
    by_contra hc
    push Not at hc
    nlinarith [mul_pos h3 hc]
  apply hv0
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖v b‖).1 h4 a (Finset.mem_univ a)
  simpa using this

omit [NeZero l] in
/-- `(A − it)* = A + it` for a Hermitian `A`. -/
private theorem capStart_adj {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))ᴴ =
      A - (Complex.I * ((-t : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq]
  congr 2
  simp [Complex.conj_ofReal]

/-- The resolvents at two shifts commute. -/
private theorem capStart_comm (A : Matrix (Site l) (Site l) ℂ) (s t : ℝ) :
    Commute (A - (Complex.I * (s : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))
      (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) :=
  ((Commute.refl A).sub_right ((Commute.one_right A).smul_right _)).sub_left
    (((Commute.one_left A).smul_left _).sub_right
      (((Commute.one_left (1 : Matrix (Site l) (Site l) ℂ)).smul_left _).smul_right _))

/-- An invertible matrix commutes through: `M⁻¹N = NM⁻¹` when `MN = NM`. -/
private theorem capStart_comm_left {M N : Matrix (Site l) (Site l) ℂ} (h : Commute M N)
    (hM : IsUnit M.det) : Commute M⁻¹ N := by
  have h1 : M⁻¹ * (M * N) * M⁻¹ = M⁻¹ * (N * M) * M⁻¹ := by rw [h.eq]
  rw [← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM, Matrix.one_mul] at h1
  rw [← Matrix.mul_assoc M⁻¹ N, Matrix.mul_assoc (M⁻¹ * N), mul_nonsing_inv _ hM,
    Matrix.mul_one] at h1
  exact h1.symm

/-! ### The passive matrices at `C⁻¹ = L − i` -/

/-- The complex form of a real symmetric `L` is Hermitian and symmetric. -/
private theorem capStart_herm (d : RespData l) (hL : (realL d).IsSymm) :
    ((realL d).map Complex.ofReal).IsHermitian ∧
      ((realL d).map Complex.ofReal)ᵀ = (realL d).map Complex.ofReal := by
  have hs : ∀ a b, realL d b a = realL d a b := fun a b => hL.apply a b
  constructor
  · refine Matrix.IsHermitian.ext fun a b => ?_
    simp only [Matrix.map_apply, hs a b, Complex.star_def, Complex.conj_ofReal]
  · ext a b
    simp only [transpose_apply, Matrix.map_apply, hs a b]

/-- At `C⁻¹ = L − i` with `L` real symmetric: `C_ω = (L − iω)⁻¹`, `N_ω = ωC_ωC_ω*` and `C_ω` is
symmetric. -/
private theorem capStart_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    passiveC d.C w = ((realL d).map Complex.ofReal -
        (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧
      passiveN d.C w = (w : ℂ) • (passiveC d.C w * (passiveC d.C w)ᴴ) ∧
      (passiveC d.C w)ᵀ = passiveC d.C w := by
  set A := (realL d).map Complex.ofReal with hA
  obtain ⟨hAh, hAs⟩ := capStart_herm d hL
  rw [← hA] at hAh hAs
  have e : passiveC d.C w = (A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [passiveC, hroot, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  have hu := capStart_isUnit hAh hw.ne'
  have hu' := capStart_isUnit hAh (neg_ne_zero.2 hw.ne')
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  have hPh : (R⁻¹)ᴴ = (A - (Complex.I * ((-w : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [conjTranspose_nonsing_inv, hR, capStart_adj hAh]
  set R' := A - (Complex.I * ((-w : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR'
  have hdiff : R' - R = (2 * Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [hR', hR]
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hid : R⁻¹ - R'⁻¹ = (2 * Complex.I * (w : ℂ)) • (R⁻¹ * R'⁻¹) := by
    have h1 : R⁻¹ * (R' - R) * R'⁻¹ = R⁻¹ - R'⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu',
        Matrix.mul_one, nonsing_inv_mul _ hu, Matrix.one_mul]
    rw [← h1, hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  refine ⟨e, ?_, ?_⟩
  · rw [passiveN, e, hPh, hid, smul_smul]
    congr 1
    have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
  · rw [e, transpose_nonsing_inv, hR, transpose_sub, transpose_smul, transpose_one, hAs]

/-- `C = C_1 = (L − i)⁻¹`. -/
private theorem capStart_C (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) : d.C = passiveC d.C 1 := by
  obtain ⟨hAh, -⟩ := capStart_herm d hL
  have hu := capStart_isUnit hAh (one_ne_zero (α := ℝ))
  simp only [Complex.ofReal_one, mul_one] at hu
  have hdet : IsUnit d.C.det := by
    by_contra h
    have h0 := nonsing_inv_apply_not_isUnit d.C h
    rw [hroot] at h0
    rw [h0] at hu
    rw [det_zero] at hu
    exact not_isUnit_zero hu
  have e : d.C⁻¹ - (Complex.I * (((1 : ℝ) - 1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) =
      d.C⁻¹ := by simp
  rw [passiveC, e, nonsing_inv_nonsing_inv _ hdet]

/-- `C_ω` is symmetric in norm and `N_ω = Im C_ω` entrywise. -/
private theorem capStart_entries (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    (∀ x z, ‖passiveC d.C w x z‖ = ‖passiveC d.C w z x‖) ∧
      ∀ x z, passiveN d.C w x z = (((passiveC d.C w x z).im : ℝ) : ℂ) := by
  obtain ⟨-, -, hsym⟩ := capStart_passive d hroot hL w hw
  have hs : ∀ x z, passiveC d.C w z x = passiveC d.C w x z := fun x z => by
    have := congrFun (congrFun hsym x) z
    simpa only [transpose_apply] using this
  refine ⟨fun x z => by rw [hs x z], fun x z => ?_⟩
  rw [passiveN, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, hs x z, smul_eq_mul,
    Complex.star_def, Complex.sub_conj]
  have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  push_cast
  field_simp

/-! ### Positive solutions -/

/-- `y_x > 0` from `|y_x − 1| ≤ 𝔟^{−ϑ}` once `u ≥ 2^{A_b/ϑ}`. -/
private theorem capStart_y {d : RespData l} {Ab ϑ u 𝔟 : ℝ} (hAb : 0 < Ab) (hϑ : 0 < ϑ)
    (h𝔟 : 0 < 𝔟) (hu : 2 ^ (Ab / ϑ) ≤ u) (hub : u ≤ 𝔟 ^ Ab)
    (hy : ∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) : ∀ x, 0 < d.y x := by
  have h1 : 2 ^ (1 / ϑ) ≤ 𝔟 := by
    have h2 : (2 ^ (1 / ϑ)) ^ Ab ≤ 𝔟 ^ Ab := by
      rw [← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
      exact hu.trans hub
    exact (Real.rpow_le_rpow_iff (by positivity) h𝔟.le hAb).1 h2
  have h3 : 𝔟 ^ (-ϑ) ≤ 1 / 2 := by
    have h4 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hϑ.le)
    have h5 : ((2 : ℝ) ^ (1 / ϑ)) ^ (-ϑ) = 1 / 2 := by
      rw [← Real.rpow_mul zero_le_two, show 1 / ϑ * -ϑ = -1 by field_simp, Real.rpow_neg_one,
        one_div]
    exact h4.trans_eq h5
  intro x
  have := (abs_le.1 ((hy x).trans h3)).1
  linarith

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem capStart_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- A state with `K, β, y > 0`, `C⁻¹ = L − i`, `L` real symmetric and `ν = diag G` is a positive
solution of (4.2), with `H = R L R + β diag(Re ν)`, `R = diag √(βy)`, at the energy `0`. -/
private theorem capStart_root (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) : RootState d := by
  obtain ⟨hAh, -⟩ := capStart_herm d hL
  have hu := capStart_isUnit hAh (one_ne_zero (α := ℝ))
  simp only [Complex.ofReal_one, mul_one] at hu
  have hC : IsUnit d.C.det := by
    by_contra h
    have h0 := nonsing_inv_apply_not_isUnit d.C h
    rw [hroot] at h0
    rw [h0, det_zero] at hu
    exact not_isUnit_zero hu
  set r : Site l → ℝ := fun x => Real.sqrt d.β * Real.sqrt (d.y x) with hr
  have hr0 : ∀ x, 0 < r x := fun x => mul_pos (Real.sqrt_pos.2 hβ) (Real.sqrt_pos.2 (hy x))
  have hsq : ∀ x, r x * r x = d.β * d.y x := fun x => by
    simp only [hr]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le, Real.mul_self_sqrt (hy x).le]
  set R : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((r x : ℝ) : ℂ) with hR
  have hRu : IsUnit R.det := by
    rw [hR, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun x _ => Complex.ofReal_ne_zero.2 (hr0 x).ne'
  have hCR : d.C = R * d.G * R := by
    ext a b
    have hβs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [RespData.C, of_apply, hR, mul_diagonal, diagonal_mul, hr]
    push_cast
    linear_combination (-((Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ))) * hβs
  set A := (realL d).map Complex.ofReal with hA
  set H : Matrix (Site l) (Site l) ℂ :=
    R * A * R + (d.β : ℂ) • diagonal (fun x => (((d.ν x).re : ℝ) : ℂ)) with hH
  have hRR : R * R = (d.β : ℂ) • diagonal (fun x => ((d.y x : ℝ) : ℂ)) := by
    rw [hR, diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, hsq, Complex.ofReal_mul]
  have hνsplit : diagonal d.ν = diagonal (fun x => (((d.ν x).re : ℝ) : ℂ)) +
      Complex.I • diagonal (fun x => ((d.y x : ℝ) : ℂ)) := by
    rw [← diagonal_smul, diagonal_add]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]
    exact (Complex.re_add_im (d.ν x)).symm
  have hpen : fieldPencil H 0 d.β d.ν = R * (A - Complex.I • 1) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hRR, fieldPencil, hνsplit, hH, smul_add, smul_smul, smul_smul, mul_comm (d.β : ℂ),
      Complex.ofReal_zero, zero_smul, sub_zero]
    abel
  have hCA : d.C * (A - Complex.I • 1) = 1 := by
    rw [← hroot]
    exact mul_nonsing_inv _ hC
  have hGM : d.G * fieldPencil H 0 d.β d.ν = 1 := by
    rw [hpen]
    calc d.G * (R * (A - Complex.I • 1) * R)
        = (R⁻¹ * R) * d.G * (R * (A - Complex.I • 1) * R) := by
          rw [nonsing_inv_mul _ hRu, Matrix.one_mul]
      _ = R⁻¹ * ((R * d.G * R) * (A - Complex.I • 1)) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hCR, hCA, Matrix.mul_one, nonsing_inv_mul _ hRu]
  have hs : ∀ a b, realL d b a = realL d a b := fun a b => hL.apply a b
  have hHe : ∀ a b, H a b =
      ((r a * realL d a b * r b + d.β * (if a = b then (d.ν a).re else 0) : ℝ) : ℂ) := by
    intro a b
    simp only [hH, hR, hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_diagonal,
      diagonal_mul, Matrix.map_apply, diagonal_apply]
    split_ifs <;> push_cast <;> ring
  have hHreal : RealSym H := by
    refine ⟨Matrix.IsHermitian.ext fun a b => ?_, fun a b => by rw [hHe, Complex.ofReal_im]⟩
    rw [hHe, hHe, Complex.star_def, Complex.conj_ofReal, hs a b]
    congr 1
    rcases eq_or_ne a b with h | h
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right h.symm, mul_comm (r b), mul_comm (r a), mul_right_comm]
  have hinv : (fieldPencil H 0 d.β d.ν)⁻¹ = d.G := inv_eq_left_inv hGM
  refine ⟨hβ, hm, H, 0, hHreal, ⟨isUnit_det_of_left_inverse hGM, fun x => ?_, hy⟩, hinv.symm⟩
  rw [hinv]
  exact hdiag x

/-! ### Operator bounds of the set kernel -/

/-- The Hilbert operator norm is nonnegative. -/
private theorem capStart_op_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

/-- An operator bound bounds the operator norm. -/
private theorem capStart_op_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) : opNorm M ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

/-- `𝒩_{F,S}(W)² ≥ 0`. -/
private theorem capStart_nonneg (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) : 0 ≤ setSemiSq d F S W :=
  capStart_op_nonneg _

/-- The entries of `1_FΓ_c(W)1_S`. -/
private theorem capStart_entry (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    (restr F * gammaC d W * restr S) x z =
      (((if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) : ℝ) : ℂ) := by
  rw [restr, restr, mul_diagonal, diagonal_mul, gammaC, of_apply]
  split_ifs <;> simp

/-- The norms of the entries of `1_FΓ_c(W)1_S`. -/
private theorem capStart_norm_entry (d : RespData l) (hm : 0 < d.m) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ‖(restr F * gammaC d W * restr S) x z‖ =
      (if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) := by
  rw [capStart_entry, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have : 0 ≤ ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) := by positivity
  split_ifs <;> simp [this]

/-- `𝒩_{F,S}(aW)² ≤ |a|²𝒩_{F,S}(W)²`. -/
private theorem capStart_smul (d : RespData l) (F S : Finset (Site l)) (a : ℂ)
    (W : Matrix (Site l) (Site l) ℂ) :
    setSemiSq d F S (a • W) ≤ ‖a‖ ^ 2 * setSemiSq d F S W := by
  refine capStart_op_le (mul_nonneg (sq_nonneg _) (capStart_nonneg d F S W)) fun v => ?_
  have e : restr F * gammaC d (a • W) * restr S =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • (restr F * gammaC d W * restr S) := by
    have e1 : gammaC d (a • W) = ((‖a‖ ^ 2 : ℝ) : ℂ) • gammaC d W := by
      ext x z
      simp only [gammaC, of_apply, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      push_cast
      ring
    rw [e1, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  have h := opNormLe_opNorm (restr F * gammaC d W * restr S) v
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by unfold setSemiSq; ring)

/-- The Hilbert–Schmidt bound: if the squared length of every column `z` of `Γ_c(W)` is at most
`c_zJ`, then `𝒩_{F,S}(W)² ≤ √(Jc(S))`. -/
private theorem capStart_hs (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (F S : Finset (Site l)) {J : ℝ} (hJ : 0 ≤ J)
    (hcol : ∀ z, ∑ x, (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ^ 2 ≤
      d.mass z * J) :
    setSemiSq d F S W ≤ Real.sqrt (J * ∑ x ∈ S, d.mass x) := by
  have hS : 0 ≤ ∑ x ∈ S, d.mass x := Finset.sum_nonneg fun x _ => (hc x).le
  refine capStart_op_le (Real.sqrt_nonneg _) fun v => ?_
  rw [Real.sq_sqrt (mul_nonneg hJ hS)]
  set G : Site l → Site l → ℝ := fun x z =>
    ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) with hG
  have hG0 : ∀ x z, 0 ≤ G x z := fun x z => by positivity
  have hpt : ∀ x, ‖((restr F * gammaC d W * restr S) *ᵥ v) x‖ ^ 2 ≤
      (∑ z, (if z ∈ S then G x z else 0) ^ 2) * ∑ z, ‖v z‖ ^ 2 := fun x => by
    have h1 : ‖((restr F * gammaC d W * restr S) *ᵥ v) x‖ ≤
        ∑ z, (if z ∈ S then G x z else 0) * ‖v z‖ := by
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, capStart_norm_entry d hm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hG0 x z
      simp only [hG] at this ⊢
      split_ifs <;> simp [this]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have e : ∀ x z, (if z ∈ S then G x z else 0) ^ 2 = if z ∈ S then G x z ^ 2 else 0 :=
    fun x z => by split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_comm]
  have e' : ∀ z, ∑ x, (if z ∈ S then G x z ^ 2 else 0) =
      if z ∈ S then ∑ x, G x z ^ 2 else 0 := fun z => by split_ifs <;> simp
  simp only [e']
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => by rw [mul_comm J]; exact hcol z

/-- The squared length of column `z` of `Γ_c(C)` is at most `c_zJ₀`. -/
private theorem capStart_col (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hsym : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖) (z : Site l) :
    ∑ x, (‖d.C x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ^ 2 ≤ d.mass z * d.J 0 := by
  have hle : ∑ b, d.mass b * d.rho z b ^ (2 * 0) * d.D z b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove z
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle (hc z).le)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hz := hc z
  have hx := hc x
  rw [RespData.D, ← hsym x z, mul_zero, pow_zero, mul_one, div_pow, mul_pow d.m,
    Real.sq_sqrt (mul_nonneg hx.le hz.le)]
  field_simp

/-- `𝒩_{F,S}(N_ω)² ≤ 𝒩_{F,S}(C_ω)²`, since `|N_ω| ≤ |C_ω|` entrywise. -/
private theorem capStart_N_le (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) (F S : Finset (Site l)) :
    setSemiSq d F S (passiveN d.C w) ≤ setSemiSq d F S (passiveC d.C w) := by
  refine setSemiSq_mono_entry d hm hβ hy F S fun x z => ?_
  rw [(capStart_entries d hroot hL w hw).2 x z, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

/-! ### The interpolation of the third test -/

/-- Interpolation of two bounds with weights `λ, 1 − λ`. -/
private theorem capStart_interp {Y a b lam : ℝ} (hY : 0 ≤ Y) (h1 : Y ≤ a) (h2 : Y ≤ b)
    (h0 : 0 ≤ lam) (h3 : lam ≤ 1) : Y ≤ a ^ lam * b ^ (1 - lam) := by
  have h4 : (Y : ℝ) = Y ^ lam * Y ^ (1 - lam) := by
    rcases hY.eq_or_lt with h | h
    · rw [← h]
      rcases h0.eq_or_lt with h' | h'
      · rw [← h', sub_zero, Real.zero_rpow one_ne_zero, mul_zero]
      · rw [Real.zero_rpow h'.ne', zero_mul]
    · rw [← Real.rpow_add h, add_sub_cancel, Real.rpow_one]
  calc Y = Y ^ lam * Y ^ (1 - lam) := h4
    _ ≤ a ^ lam * b ^ (1 - lam) :=
      mul_le_mul (Real.rpow_le_rpow hY h1 h0) (Real.rpow_le_rpow hY h2 (by linarith))
        (Real.rpow_nonneg hY _) (Real.rpow_nonneg (hY.trans h1) _)

/-- The exponent count of the third test: interpolating `ω²·2ρ^{1/2}` with `C_P/ω`, weight
`(1 − .08)/3` on the first. -/
private theorem capStart_exp {CP w r : ℝ} (hCP : 0 < CP) (hw : 1 ≤ w) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    (w ^ 2 * (2 * r ^ (1 / 2 : ℝ))) ^ (23 / 75 : ℝ) * (CP / w) ^ (1 - 23 / 75 : ℝ) ≤
      2 * max 1 CP * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) := by
  have hw0 : 0 < w := by linarith
  have e1 : (w ^ 2 * (2 * r ^ (1 / 2 : ℝ))) ^ (23 / 75 : ℝ) =
      w ^ (46 / 75 : ℝ) * (2 ^ (23 / 75 : ℝ) * r ^ (23 / 150 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two
      (Real.rpow_nonneg hr.le _), ← Real.rpow_natCast w 2, ← Real.rpow_mul hw0.le,
      ← Real.rpow_mul hr.le]
    norm_num
  have e2 : (CP / w) ^ (1 - 23 / 75 : ℝ) = CP ^ (52 / 75 : ℝ) * w ^ (-(52 / 75) : ℝ) := by
    rw [show (1 - 23 / 75 : ℝ) = 52 / 75 by norm_num, Real.div_rpow hCP.le hw0.le,
      Real.rpow_neg hw0.le, div_eq_mul_inv]
  have e3 : w ^ (46 / 75 : ℝ) * w ^ (-(52 / 75) : ℝ) = w ^ (-(0.08 : ℝ)) := by
    rw [← Real.rpow_add hw0]
    norm_num
  have h2 : (2 : ℝ) ^ (23 / 75 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (23 / 75 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h3 : CP ^ (52 / 75 : ℝ) ≤ max 1 CP := by
    calc CP ^ (52 / 75 : ℝ) ≤ (max 1 CP) ^ (52 / 75 : ℝ) :=
          Real.rpow_le_rpow hCP.le (le_max_right _ _) (by norm_num)
      _ ≤ (max 1 CP) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by norm_num)
      _ = max 1 CP := Real.rpow_one _
  have h4 : r ^ (23 / 150 : ℝ) ≤ r ^ (0.14 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have h5 : 0 ≤ w ^ (-(0.08 : ℝ)) := by positivity
  calc (w ^ 2 * (2 * r ^ (1 / 2 : ℝ))) ^ (23 / 75 : ℝ) * (CP / w) ^ (1 - 23 / 75 : ℝ)
      = (2 ^ (23 / 75 : ℝ) * CP ^ (52 / 75 : ℝ)) * (w ^ (46 / 75 : ℝ) * w ^ (-(52 / 75) : ℝ)) *
          r ^ (23 / 150 : ℝ) := by rw [e1, e2]; ring
    _ ≤ 2 * max 1 CP * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) := by
        rw [e3]
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3
          (Real.rpow_nonneg hCP.le _) zero_le_two) h5) h4 (Real.rpow_nonneg hr.le _) ?_
        exact mul_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one (le_max_left _ _))) h5

/-! ### The three tests at the start -/

/-- The three tests of §18.4 [sec:compressions] at the state before the first join, for either base
and with the ratio `.55`: from `J ≤ 𝔟^{.0033}`, the comparison of the widths and the Ward bound. The
constant `H_s` depends on `C_P` only. -/
theorem capStart_caps (CP CI Cb ϑ : ℝ) (hCP : 0 < CP) (hϑ : 0 < ϑ) : ∃ Hs : ℝ, 1 ≤ Hs ∧
    ∀ Ab H₀ H₁ H₂ : ℝ, 1 ≤ Ab → Hs ≤ H₀ → Hs ≤ H₁ → Hs ≤ H₂ → ∃ u₀ : ℝ,
    ∀ u 𝔟 Ξ : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → CapBase u 𝔟 Ξ →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), TrInputs d u 𝔟 CP CI Cb ϑ →
    d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) → ∀ vlo : ℝ, 0 < vlo → TrCaps d Ξ H₀ H₁ H₂ 0.55 vlo := by
  have hM : (1 : ℝ) ≤ max 1 CP := le_max_left _ _
  refine ⟨4 * max 1 CP, by linarith, fun Ab H₀ H₁ H₂ hAb h0 h1 h2 => ?_⟩
  obtain ⟨u₁, hbase⟩ := capStart_base Ab 1 hAb
  refine ⟨max (2 ^ (Ab / ϑ)) u₁, fun u 𝔟 Ξ hu h𝔟 h𝔟2 hub hΞ l _ d hd hJ vlo _ S => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨hΞ1, -, h𝔟Ξ, -⟩ := hbase u 𝔟 Ξ ((le_max_right _ _).trans hu) h𝔟 h𝔟2 hub hΞ
  have hΞ0 : 0 < Ξ := by linarith
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy1, -, hp, -⟩ := hd
  have hy := capStart_y hAb0 hϑ h𝔟 ((le_max_left _ _).trans hu) hub hy1
  have hc := capStart_mass d hm hβ hy
  obtain ⟨hward, hone⟩ := tr_ward d (capStart_root d hm hβ hy hroot hL hdiag) CP hp
  have hsym : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖ := fun x z => by
    rw [capStart_C d hroot hL]
    exact (capStart_entries d hroot hL 1 one_pos).1 x z
  set h := ∑ x ∈ S, d.mass x with hh
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun x _ => (hc x).le
  set r := trRho Ξ h with hr
  have hfloor := trRho_floor (h := h) hΞ1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hΞ0 _) hfloor.1
  have hr1 : r ≤ 1 := hfloor.2
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hJ2 : d.J 0 ≤ 2 * Ξ ^ (0.0035 : ℝ) := by
    refine hJ.trans ((Real.rpow_le_rpow h𝔟.le h𝔟Ξ (by norm_num)).trans ?_)
    rw [Real.mul_rpow zero_le_two hΞ0.le]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hΞ1 (by norm_num))
      (Real.rpow_nonneg hΞ0.le _) zero_le_two
    calc (2 : ℝ) ^ (0.0033 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  -- `X_1, Y_1 ≤ min(1, √(Jh)) ≤ 2ρ^{1/2}`
  have hhalf : ∀ F : Finset (Site l), setSemiSq d F S d.C ≤ 2 * r ^ (1 / 2 : ℝ) := fun F => by
    have hs : r ^ (1 / 2 : ℝ) = Real.sqrt r := (Real.sqrt_eq_rpow r).symm
    rw [hs]
    by_cases hcase : Ξ ^ (0.0035 : ℝ) * h ≤ 1
    · refine (capStart_hs d hm hc d.C F S hJ0 (capStart_col d hm hc hsym)).trans ?_
      have h3 : Ξ ^ (0.0035 : ℝ) * h ≤ r := by
        rw [hr, trRho]
        exact le_min hcase (le_max_left _ _)
      have h4 : d.J 0 * h ≤ 4 * r := by
        refine (mul_le_mul_of_nonneg_right hJ2 hh0).trans ?_
        linarith [hr0]
      refine (Real.sqrt_le_sqrt h4).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    · have h3 : r = 1 := by
        push Not at hcase
        rw [hr, trRho]
        exact min_eq_left (le_trans hcase.le (le_max_left _ _))
      rw [h3, Real.sqrt_one]
      exact (hone F S).trans (by norm_num)
  have hpow : ∀ e : ℝ, e ≤ 1 / 2 → r ^ (1 / 2 : ℝ) ≤ r ^ e := fun e he =>
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 he
  have hcap : ∀ (F : Finset (Site l)) (H e : ℝ), 4 * max 1 CP ≤ H → e ≤ 1 / 2 →
      setSemiSq d F S d.C ≤ 0.55 * H * r ^ e := fun F H e hH he => by
    refine (hhalf F).trans (mul_le_mul ?_ (hpow e he) (Real.rpow_nonneg hr0.le _) ?_)
    · linarith
    · linarith
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · exact hcap Finset.univ H₀ _ h0 (by norm_num)
  · exact hcap S H₁ _ h1 (by norm_num)
  · obtain ⟨k, rfl, -, -⟩ := hv
    set w := passiveWidth d.β ((2 : ℝ) ^ k) with hw
    have hw1 : 1 ≤ w := by
      rw [hw, passiveWidth]
      have : 0 ≤ (2 : ℝ) ^ k / d.β := div_nonneg (zpow_nonneg zero_le_two _) hβ.le
      linarith
    have hY1 := hward w hw1 S S
    have hY2 : setSemiSq d S S (passiveC d.C w) ≤ w ^ 2 * (2 * r ^ (1 / 2 : ℝ)) :=
      (tr_width d hm hβ hy hroot hL S w hw1).trans
        (mul_le_mul_of_nonneg_left (hhalf S) (sq_nonneg _))
    have h3 := capStart_interp (lam := 23 / 75) (capStart_nonneg d S S _) hY2 hY1 (by norm_num)
      (by norm_num)
    refine h3.trans ((capStart_exp hCP hw1 hr0 hr1).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hr0.le _)
    linarith

/-! ### All widths and sets -/

open scoped ComplexOrder in
/-- `2N_{ω'} − N_ω ⪰ 0` for `ω ≤ ω' ≤ 2ω`, by the multiplier `ω/(λ² + ω²)`. -/
private theorem capStart_pos (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w w' : ℝ) (hw : 0 < w) (h1 : w ≤ w') (h2 : w' ≤ 2 * w) :
    (passiveN d.C w).PosSemidef ∧
      (((2 : ℝ) : ℂ) • passiveN d.C w' - passiveN d.C w).PosSemidef := by
  have hw' : 0 < w' := lt_of_lt_of_le hw h1
  obtain ⟨hPw, hNw, -⟩ := capStart_passive d hroot hL w hw
  obtain ⟨hPw', hNw', -⟩ := capStart_passive d hroot hL w' hw'
  obtain ⟨hAh, -⟩ := capStart_herm d hL
  set A := (realL d).map Complex.ofReal with hA
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  set R' := A - (Complex.I * (w' : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR'
  have hu : IsUnit R.det := capStart_isUnit hAh hw.ne'
  have hu' : IsUnit R'.det := capStart_isUnit hAh hw'.ne'
  set P := passiveC d.C w with hP
  set P' := passiveC d.C w' with hP'
  constructor
  · rw [hNw]
    exact (posSemidef_self_mul_conjTranspose P).smul (by exact_mod_cast hw.le)
  have hcomm : Commute R R' := capStart_comm A w w'
  set Z : Matrix (Site l) (Site l) ℂ :=
    ((2 * w' - w : ℝ) : ℂ) • (A * Aᴴ) + ((w * w' * (2 * w - w') : ℝ) : ℂ) • 1 with hZ
  have hZpsd : Z.PosSemidef :=
    ((posSemidef_self_mul_conjTranspose A).smul (by
      exact_mod_cast (show (0 : ℝ) ≤ 2 * w' - w by linarith))).add
      (PosSemidef.one.smul (by
        exact_mod_cast mul_nonneg (mul_nonneg hw.le hw'.le)
          (show (0 : ℝ) ≤ 2 * w - w' by linarith)))
  have hsq : ∀ t : ℝ, (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) *
      (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))ᴴ =
        A * A + ((t : ℂ) ^ 2) • 1 := fun t => by
    rw [capStart_adj hAh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination (-(t : ℂ) ^ 2 * (1 : Matrix (Site l) (Site l) ℂ) a b) * Complex.I_sq
  have hRR : R * Rᴴ = A * A + ((w : ℂ) ^ 2) • 1 := by rw [hR, hsq]
  have hRR' : R' * R'ᴴ = A * A + ((w' : ℂ) ^ 2) • 1 := by rw [hR', hsq]
  have hZ' : Z = ((2 * w' : ℝ) : ℂ) • (R * Rᴴ) - (w : ℂ) • (R' * R'ᴴ) := by
    rw [hZ, hAh.eq, hRR, hRR']
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hY1 : P * P' * R = P' := by
    rw [hPw, hPw', Matrix.mul_assoc, (capStart_comm_left hcomm.symm hu').eq,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have hY2 : P * P' * R' = P := by
    rw [hPw, hPw', Matrix.mul_assoc, nonsing_inv_mul _ hu', Matrix.mul_one]
  have key : ((2 : ℝ) : ℂ) • passiveN d.C w' - passiveN d.C w = (P * P') * Z * (P * P')ᴴ := by
    have e1 : (P * P') * (R * Rᴴ) * (P * P')ᴴ = P' * P'ᴴ := by
      rw [show (P * P') * (R * Rᴴ) * (P * P')ᴴ = (P * P' * R) * ((P * P' * R)ᴴ) by
        rw [conjTranspose_mul (P * P') R]
        simp only [Matrix.mul_assoc], hY1]
    have e2 : (P * P') * (R' * R'ᴴ) * (P * P')ᴴ = P * Pᴴ := by
      rw [show (P * P') * (R' * R'ᴴ) * (P * P')ᴴ = (P * P' * R') * ((P * P' * R')ᴴ) by
        rw [conjTranspose_mul (P * P') R']
        simp only [Matrix.mul_assoc], hY2]
    rw [hZ', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, e1, e2, hNw, hNw', smul_smul, ← Complex.ofReal_mul]
  rw [key]
  exact hZpsd.mul_mul_conjTranspose_same _

/-- The least dyadic point above `v`: `v ≤ 2^k < 2v`. -/
private theorem capStart_dyad {v : ℝ} (hv : 0 < v) :
    ∃ k : ℤ, v ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 2 * v := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow hv (one_lt_two (α := ℝ))
  refine ⟨n + 1, h2, ?_⟩
  rw [zpow_add_one₀ two_ne_zero, mul_comm (2 : ℝ) v]
  exact mul_lt_mul_of_pos_right h1 two_pos

/-- The bound `𝒩_S(N_ω)² ≤ C₁ω^{−.08}ρ_Ξ(c(S))^{.14}` for every set and every width `ω ≥ 1`, from
the three tests of §18.4 [sec:compressions] with the factor two on the dyadic grid of extra widths
from `v_lo ≤ β`. -/
theorem capStart_sets (Ab CP CI Cb ϑ H₀ H₁ H₂ : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP) (hϑ : 0 < ϑ)
    (hH₀ : 1 ≤ H₀) (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) : ∃ C₁ u₀ : ℝ, 0 < C₁ ∧
    ∀ u 𝔟 Ξ : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → CapBase u 𝔟 Ξ →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), TrInputs d u 𝔟 CP CI Cb ϑ →
    d.β ≤ u ^ (-(1 / 2 : ℝ)) → ∀ vlo : ℝ, 0 < vlo → vlo ≤ d.β →
    TrCaps d Ξ H₀ H₁ H₂ 2 vlo → TrSets d Ξ C₁ := by
  have _ := hH₀
  have h2b : (0 : ℝ) < 2 ^ (0.08 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hA1 : (0 : ℝ) ≤ 8 * 2 ^ (0.08 : ℝ) * H₁ :=
    mul_nonneg (mul_nonneg (by norm_num) h2b.le) (by linarith)
  obtain ⟨u₁, hbase⟩ := capStart_base Ab 1 hAb
  refine ⟨CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂, max (max (2 ^ (Ab / ϑ)) 8) u₁, by linarith,
    fun u 𝔟 Ξ hu h𝔟 h𝔟2 hub hΞ l _ d hd hβ2 vlo hvlo hvlo' hcaps S w hw => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  simp only [max_le_iff] at hu
  obtain ⟨⟨huϑ, hu8⟩, hu1'⟩ := hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hΞ1, hΞu, -, -⟩ := hbase u 𝔟 Ξ hu1' h𝔟 h𝔟2 hub hΞ
  have hΞ0 : 0 < Ξ := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy1, -, hp, -⟩ := hd
  have hy := capStart_y hAb0 hϑ h𝔟 huϑ hub hy1
  obtain ⟨hward, -⟩ := tr_ward d (capStart_root d hm hβ hy hroot hL hdiag) CP hp
  set r := trRho Ξ (∑ x ∈ S, d.mass x) with hr
  have hfloor := trRho_floor (h := ∑ x ∈ S, d.mass x) hΞ1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hΞ0 _) hfloor.1
  have hr14 : 0 ≤ r ^ (0.14 : ℝ) := Real.rpow_nonneg hr0.le _
  have hw8 : 0 ≤ w ^ (-(0.08 : ℝ)) := Real.rpow_nonneg hw0.le _
  have hNP : setSemiSq d S S (passiveN d.C w) ≤ setSemiSq d S S (passiveC d.C w) :=
    capStart_N_le d hm hβ hy hroot hL w hw0 S S
  have hgoal : ∀ K : ℝ, K ≤ CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂ →
      setSemiSq d S S (passiveN d.C w) ≤ K * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) →
      setSemiSq d S S (passiveN d.C w) ≤
        (CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂) * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) :=
    fun K hK h => h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hw8) hr14)
  obtain ⟨-, hcap1, hcap2⟩ := hcaps S
  by_cases hbig : u ^ (0.002 : ℝ) ≤ w
  · -- above the cutoff: the Ward bound
    refine hgoal CP (by linarith) (hNP.trans ?_)
    refine (hward w hw S S).trans ?_
    have h1 : w ^ (-(0.92 : ℝ)) ≤ r ^ (0.14 : ℝ) := by
      have h2 : w ^ (-(0.92 : ℝ)) ≤ (u ^ (0.002 : ℝ)) ^ (-(0.92 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu0 _) hbig (by norm_num)
      have h3 : (u ^ (0.002 : ℝ)) ^ (-(0.92 : ℝ)) ≤ (Ξ ^ (-(0.003 : ℝ))) ^ (0.14 : ℝ) := by
        have h4 : (u ^ (2 : ℝ)) ^ (-(0.00042 : ℝ)) ≤ Ξ ^ (-(0.00042 : ℝ)) := by
          refine Real.rpow_le_rpow_of_nonpos hΞ0 (hΞu.trans ?_) (by norm_num)
          rw [Real.rpow_two]
          nlinarith
        rw [← Real.rpow_mul hu0.le, ← Real.rpow_mul hΞ0.le,
          show -(0.003 : ℝ) * 0.14 = -0.00042 by norm_num]
        refine le_trans ?_ h4
        rw [← Real.rpow_mul hu0.le]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      exact (h2.trans h3).trans
        (Real.rpow_le_rpow (Real.rpow_nonneg hΞ0.le _) hfloor.1 (by norm_num))
    have e : CP / w = CP * w ^ (-(0.08 : ℝ)) * w ^ (-(0.92 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hw0,
        show -(0.08 : ℝ) + -(0.92) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hCP.le hw8)
  push Not at hbig
  by_cases hsmall : d.β * (w - 1) < vlo
  · -- below the grid: the comparison of the widths from `ω = 1`
    have hw2 : w < 2 := by
      have h : d.β * (w - 1) < d.β * 1 := by rw [mul_one]; exact lt_of_lt_of_le hsmall hvlo'
      have := lt_of_mul_lt_mul_left h hβ.le
      linarith
    refine hgoal (8 * 2 ^ (0.08 : ℝ) * H₁) (by linarith) (hNP.trans ?_)
    refine (tr_width d hm hβ hy hroot hL S w hw).trans ?_
    have h1 : (1 : ℝ) ≤ 2 ^ (0.08 : ℝ) * w ^ (-(0.08 : ℝ)) := by
      have h2 : (2 : ℝ) ^ (-(0.08 : ℝ)) ≤ w ^ (-(0.08 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hw0 hw2.le (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 h2b.le
      rwa [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero] at h3
    have h4 : w ^ 2 ≤ 4 := by nlinarith
    have h5 : 0 ≤ H₁ * r ^ (0.14 : ℝ) := mul_nonneg (by linarith) hr14
    calc w ^ 2 * setSemiSq d S S d.C ≤ 4 * (2 * H₁ * r ^ (0.14 : ℝ)) :=
          mul_le_mul h4 hcap1 (capStart_nonneg _ _ _ _) (by norm_num)
      _ = 8 * (H₁ * r ^ (0.14 : ℝ)) * 1 := by ring
      _ ≤ 8 * (H₁ * r ^ (0.14 : ℝ)) * (2 ^ (0.08 : ℝ) * w ^ (-(0.08 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) h5)
      _ = _ := by ring
  · -- on the grid: positive order between comparable widths
    push Not at hsmall
    set v := d.β * (w - 1) with hv
    have hv0 : 0 < v := lt_of_lt_of_le hvlo hsmall
    obtain ⟨k, hk1, hk2⟩ := capStart_dyad hv0
    set v' := (2 : ℝ) ^ k with hv'
    have hv'1 : v' ≤ 1 := by
      have h1 : v ≤ u ^ (-(1 / 2 : ℝ)) * u ^ (0.002 : ℝ) := by
        refine mul_le_mul hβ2 (by linarith) (by linarith) (Real.rpow_nonneg hu0.le _)
      have h2 : u ^ (-(1 / 2 : ℝ)) * u ^ (0.002 : ℝ) ≤ 1 / 2 := by
        rw [← Real.rpow_add hu0]
        have h3 : u ^ (-(1 / 2 : ℝ) + 0.002) ≤ (8 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)).trans
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hu8 (by norm_num))
        have h4 : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
            show (3 : ℝ) * -(1 / 3) = -1 by norm_num, Real.rpow_neg_one, one_div]
        exact h3.trans_eq h4
      linarith
    have hmem : v' ∈ dyadGrid vlo 1 := ⟨k, rfl, hsmall.trans hk1, hv'1⟩
    set w' := passiveWidth d.β v' with hw'
    have hww' : w ≤ w' := by
      rw [hw', passiveWidth]
      have : w - 1 ≤ v' / d.β := by
        rw [le_div_iff₀ hβ, mul_comm]
        exact hk1
      linarith
    have hw'2 : w' ≤ 2 * w := by
      rw [hw', passiveWidth]
      have : v' / d.β ≤ 2 * (w - 1) := by
        rw [div_le_iff₀ hβ]
        have : 2 * (w - 1) * d.β = 2 * v := by rw [hv]; ring
        linarith
      linarith
    have hw'0 : 0 < w' := lt_of_lt_of_le hw0 hww'
    obtain ⟨hpsd, hdiff⟩ := capStart_pos d hroot hL w w' hw0 hww' hw'2
    refine hgoal (8 * H₂) (by linarith) ?_
    have h1 := setSemiSq_mono_pos d hm hβ hy S hpsd hdiff
    have h2 := capStart_smul d S S ((2 : ℝ) : ℂ) (passiveN d.C w')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_two] at h2
    have h3 := capStart_N_le d hm hβ hy hroot hL w' hw'0 S S
    have h4 := hcap2 v' hmem
    have h5 : w' ^ (-(0.08 : ℝ)) ≤ w ^ (-(0.08 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hw0 hww' (by norm_num)
    have h6 : 0 ≤ 2 * H₂ := by linarith
    calc setSemiSq d S S (passiveN d.C w)
        ≤ 2 ^ 2 * setSemiSq d S S (passiveN d.C w') := h1.trans h2
      _ ≤ 2 ^ 2 * (2 * H₂ * w' ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)
      _ ≤ 2 ^ 2 * (2 * H₂ * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h5 h6) hr14) (by norm_num)
      _ = 8 * H₂ * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) := by ring

end AndersonEdge
