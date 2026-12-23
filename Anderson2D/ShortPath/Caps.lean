module

public import Anderson2D.PathWarm.TrSetsProb
public import Anderson2D.PathWarm.TrDriftProb

/-!
# The set bounds with the floor on a second base

(28.4) [low:M:4]: the start, the ratios on one stage and the set bounds with the floor of `ρ` on
the base `𝔟`, §28.2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm

noncomputable section

namespace Anderson2D.ShortPath

variable {l : ℕ} [NeZero l]

/-! ### The resolvents `(A − it)⁻¹` of a Hermitian `A` -/

/-- `‖(A − it)v‖² = ‖Av‖² + t²‖v‖²` for a Hermitian `A`. -/
private theorem caps_shift_sq {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ)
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
private theorem caps_isUnit {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) {t : ℝ}
    (ht : t ≠ 0) : IsUnit (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := caps_shift_sq hA t v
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
private theorem caps_adj {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))ᴴ =
      A - (Complex.I * ((-t : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq]
  congr 2
  simp [Complex.conj_ofReal]

/-! ### The passive matrices at `C⁻¹ = L − i` -/

/-- The complex form of a real symmetric `L` is Hermitian and symmetric. -/
private theorem caps_herm (d : RespData l) (hL : (realL d).IsSymm) :
    ((realL d).map Complex.ofReal).IsHermitian ∧
      ((realL d).map Complex.ofReal)ᵀ = (realL d).map Complex.ofReal := by
  have hs : ∀ a b, realL d b a = realL d a b := fun a b => hL.apply a b
  constructor
  · refine Matrix.IsHermitian.ext fun a b => ?_
    simp only [Matrix.map_apply, hs a b, Complex.star_def, Complex.conj_ofReal]
  · ext a b
    simp only [transpose_apply, Matrix.map_apply, hs a b]

/-- At `C⁻¹ = L − i` with `L` real symmetric: `C_ω = (L − iω)⁻¹`, `N_ω = ωC_ωC_ω*`, `C_ω` is
symmetric and `C = C_1`. -/
private theorem caps_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    passiveC d.C w = ((realL d).map Complex.ofReal -
        (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧
      passiveN d.C w = (w : ℂ) • (passiveC d.C w * (passiveC d.C w)ᴴ) ∧
      (passiveC d.C w)ᵀ = passiveC d.C w := by
  set A := (realL d).map Complex.ofReal with hA
  obtain ⟨hAh, hAs⟩ := caps_herm d hL
  rw [← hA] at hAh hAs
  have e : passiveC d.C w = (A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [passiveC, hroot, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  have hu := caps_isUnit hAh hw.ne'
  have hu' := caps_isUnit hAh (neg_ne_zero.2 hw.ne')
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  have hPh : (R⁻¹)ᴴ = (A - (Complex.I * ((-w : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [conjTranspose_nonsing_inv, hR, caps_adj hAh]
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
private theorem caps_C (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) : d.C = passiveC d.C 1 := by
  obtain ⟨hAh, -⟩ := caps_herm d hL
  have hu := caps_isUnit hAh (one_ne_zero (α := ℝ))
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

/-- `N_ω = Im C_ω` entrywise, and `Σ_z|C_{ω,xz}|² = (N_ω)_{xx}/ω`. -/
private theorem caps_entries (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    (∀ x z, ‖passiveC d.C w x z‖ = ‖passiveC d.C w z x‖) ∧
      (∀ x z, passiveN d.C w x z = (((passiveC d.C w x z).im : ℝ) : ℂ)) ∧
      ∀ x, (passiveN d.C w x x).re = w * ∑ z, ‖passiveC d.C w x z‖ ^ 2 := by
  obtain ⟨-, hN, hsym⟩ := caps_passive d hroot hL w hw
  have hs : ∀ x z, passiveC d.C w z x = passiveC d.C w x z := fun x z => by
    have := congrFun (congrFun hsym x) z
    simpa only [transpose_apply] using this
  refine ⟨fun x z => by rw [hs x z], fun x z => ?_, fun x => ?_⟩
  · rw [passiveN, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, hs x z, smul_eq_mul,
      Complex.star_def, Complex.sub_conj]
    have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast
    field_simp
  · have e : (passiveC d.C w * (passiveC d.C w)ᴴ) x x =
        ((∑ z, ‖passiveC d.C w x z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun z _ => by rw [conjTranspose_apply, Complex.star_def,
        Complex.mul_conj']
    rw [hN, Matrix.smul_apply, smul_eq_mul, e, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The column sums at width `ω ≥ 1` from `p_{ω,x} ≤ C_P`. -/
private theorem caps_row (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {CP : ℝ}
    (hP : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP)
    {w : ℝ} (hw : 1 ≤ w) (x : Site l) :
    ∑ z, ‖passiveC d.C w x z‖ ^ 2 ≤ CP / w * (d.m * d.mass x) := by
  have hw0 : 0 < w := by linarith
  have h := hP w hw x
  rw [div_le_iff₀ (mul_pos hm (hc x)), (caps_entries d hroot hL w hw0).2.2 x] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hw0, mul_comm]
  exact h

/-- The data of §21 at one state give a positive solution in the sense of `RootState`, at the energy
`0` and the matrix `H = RLR + β diag(Re ν)`, `R = diag √(βy)`. -/
private theorem caps_root (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) : RootState d := by
  obtain ⟨hAh, -⟩ := caps_herm d hL
  set A := (realL d).map Complex.ofReal with hA
  set B : Matrix (Site l) (Site l) ℂ := A - Complex.I • 1 with hB
  have hBu : IsUnit B.det := by
    have h := caps_isUnit hAh (one_ne_zero (α := ℝ))
    simpa only [Complex.ofReal_one, mul_one] using h
  have hCB : d.C = B⁻¹ := by
    have h1 := caps_C d hroot hL
    have h2 := (caps_passive d hroot hL 1 one_pos).1
    simp only [Complex.ofReal_one, mul_one] at h2
    exact h1.trans h2
  set s : Site l → ℝ := fun x => Real.sqrt d.β * Real.sqrt (d.y x) with hs
  have hs0 : ∀ x, 0 < s x := fun x => mul_pos (Real.sqrt_pos.2 hβ) (Real.sqrt_pos.2 (hy x))
  have hsq : ∀ x, s x * s x = d.β * d.y x := fun x => by
    simp only [hs]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ.le, Real.mul_self_sqrt (hy x).le]
  set S : Matrix (Site l) (Site l) ℂ := diagonal fun x => ((s x : ℝ) : ℂ) with hS
  set T : Matrix (Site l) (Site l) ℂ := diagonal fun x => (((s x)⁻¹ : ℝ) : ℂ) with hT
  have hST : S * T = 1 := by
    rw [hS, hT, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs0 x).ne', Complex.ofReal_one]
  have hTS : T * S = 1 := mul_eq_one_comm.1 hST
  have hC : d.C = S * d.G * S := by
    ext a b
    have hβs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [RespData.C, of_apply, hS, mul_diagonal, diagonal_mul, hs]
    push_cast
    linear_combination (-((Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ))) * hβs
  have hG : d.G = T * d.C * T := by
    rw [hC, show T * (S * d.G * S) * T = (T * S) * d.G * (S * T) by
      simp only [Matrix.mul_assoc], hTS, hST, Matrix.one_mul, Matrix.mul_one]
  have hSS : S * S = (d.β : ℂ) • diagonal (fun x => ((d.y x : ℝ) : ℂ)) := by
    rw [hS, diagonal_mul_diagonal, ← diagonal_smul]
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
  set H : Matrix (Site l) (Site l) ℂ :=
    S * A * S + (d.β : ℂ) • diagonal (fun x => (((d.ν x).re : ℝ) : ℂ)) with hH
  have hpen : fieldPencil H 0 d.β d.ν = S * B * S := by
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hSS,
      fieldPencil, hH, hνsplit, Complex.ofReal_zero, zero_smul, sub_zero, smul_add, smul_smul,
      smul_smul, mul_comm (d.β : ℂ)]
    abel
  have hinv : fieldPencil H 0 d.β d.ν * d.G = 1 := by
    rw [hpen, hG, hCB, show S * B * S * (T * B⁻¹ * T) = S * (B * ((S * T) * B⁻¹)) * T by
      simp only [Matrix.mul_assoc], hST, Matrix.one_mul, mul_nonsing_inv _ hBu, Matrix.mul_one, hST]
  have hGi : (fieldPencil H 0 d.β d.ν)⁻¹ = d.G := inv_eq_right_inv hinv
  have hHe : ∀ a b, H a b = ((s a * realL d a b * s b + if a = b then d.β * (d.ν a).re else 0 : ℝ) :
      ℂ) := fun a b => by
    rw [hH, Matrix.add_apply, hS, mul_diagonal, diagonal_mul, Matrix.smul_apply, diagonal_apply,
      hA, Matrix.map_apply]
    split_ifs <;> push_cast <;> simp
  refine ⟨hβ, hm, H, 0, ⟨Matrix.IsHermitian.ext fun a b => ?_, fun a b => ?_⟩,
    ⟨isUnit_det_of_right_inverse hinv, fun x => ?_, hy⟩, hGi.symm⟩
  · rw [hHe, hHe, Complex.star_def, Complex.conj_ofReal, hL.apply a b]
    congr 1
    rcases eq_or_ne a b with h | h
    · rw [h]
    · simp only [h, h.symm, ite_false]
      ring
  · rw [hHe, Complex.ofReal_im]
  · rw [hGi, hdiag]

/-! ### Operator bounds of the set kernel -/

/-- `𝒩_{F,S}(W)² ≥ 0`. -/
private theorem caps_nonneg (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) : 0 ≤ setSemiSq d F S W :=
  tsEvent_opNorm_nonneg _

/-- An operator bound bounds the operator norm. -/
private theorem caps_op_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) : opNorm M ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem caps_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- The norms of the entries of `1_FΓ_c(W)1_S`. -/
private theorem caps_norm_entry (d : RespData l) (hm : 0 < d.m) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ‖(restr F * gammaC d W * restr S) x z‖ =
      (if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) := by
  have e : (restr F * gammaC d W * restr S) x z =
      (((if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) : ℝ) : ℂ) := by
    rw [restr, restr, mul_diagonal, diagonal_mul, gammaC, of_apply]
    split_ifs <;> simp
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have : 0 ≤ ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) := by positivity
  split_ifs <;> simp [this]

/-- `𝒩_{F,S}(aW)² ≤ |a|²𝒩_{F,S}(W)²`. -/
private theorem caps_smul (d : RespData l) (F S : Finset (Site l)) (a : ℂ)
    (W : Matrix (Site l) (Site l) ℂ) :
    setSemiSq d F S (a • W) ≤ ‖a‖ ^ 2 * setSemiSq d F S W := by
  refine caps_op_le (mul_nonneg (sq_nonneg _) (caps_nonneg d F S W)) fun v => ?_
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

/-- The Schur test for `Γ_c(W)`: if `|W|` is symmetric and `Σ_z|W_{xz}|² ≤ tKc_x` for every `x`,
then `𝒩_{F,S}(W)² ≤ t` on all pairs of sets. -/
private theorem caps_schur (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) {t : ℝ} (ht : 0 ≤ t)
    (hrow : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ t * (d.m * d.mass x)) (F S : Finset (Site l)) :
    setSemiSq d F S W ≤ t := by
  refine caps_op_le ht fun v => ?_
  set G : Site l → Site l → ℝ := fun x z =>
    ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) with hG
  have hG0 : ∀ x z, 0 ≤ G x z := fun x z => by positivity
  have hs : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  have hGs : ∀ x, ∑ z, G x z * Real.sqrt (d.mass z) ≤ t * Real.sqrt (d.mass x) := fun x => by
    have e : ∀ z, G x z * Real.sqrt (d.mass z) =
        ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x)) := fun z => by
      have := hs z
      have := hs x
      simp only [hG]
      rw [Real.sqrt_mul (hc x).le]
      field_simp
    simp only [e]
    rw [← Finset.sum_div, div_le_iff₀ (mul_pos hm (hs x))]
    refine (hrow x).trans_eq ?_
    have := Real.mul_self_sqrt (hc x).le
    linear_combination (-(t * d.m)) * this
  have hGsym : ∀ x z, G x z = G z x := fun x z => by
    simp only [hG]
    rw [hW x z, mul_comm (d.mass x)]
  have hpt : ∀ x, ‖((restr F * gammaC d W * restr S) *ᵥ v) x‖ ^ 2 ≤
      (t * Real.sqrt (d.mass x)) * ∑ z, G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z)) := fun x => by
    have h1 : ‖((restr F * gammaC d W * restr S) *ᵥ v) x‖ ≤ ∑ z, G x z * ‖v z‖ := by
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, caps_norm_entry d hm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hG0 x z
      simp only [hG] at this ⊢
      split_ifs <;> simp [this]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z => Real.sqrt (G x z * Real.sqrt (d.mass z)))
      (fun z => Real.sqrt (G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z))))
    have e1 : ∀ z, Real.sqrt (G x z * Real.sqrt (d.mass z)) *
        Real.sqrt (G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z))) = G x z * ‖v z‖ := fun z => by
      have := hs z
      rw [← Real.sqrt_mul (mul_nonneg (hG0 x z) (hs z).le),
        show G x z * Real.sqrt (d.mass z) * (G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z))) =
          (G x z * ‖v z‖) ^ 2 by field_simp]
      exact Real.sqrt_sq (mul_nonneg (hG0 x z) (norm_nonneg _))
    have e2 : ∀ z, Real.sqrt (G x z * Real.sqrt (d.mass z)) ^ 2 =
        G x z * Real.sqrt (d.mass z) := fun z =>
      Real.sq_sqrt (mul_nonneg (hG0 x z) (hs z).le)
    have e3 : ∀ z, Real.sqrt (G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z))) ^ 2 =
        G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z)) := fun z =>
      Real.sq_sqrt (mul_nonneg (hG0 x z) (div_nonneg (sq_nonneg _) (hs z).le))
    simp only [e1, e2, e3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (hGs x) (Finset.sum_nonneg fun z _ =>
      mul_nonneg (hG0 x z) (div_nonneg (sq_nonneg _) (hs z).le)))
  calc ∑ a, ‖((restr F * gammaC d W * restr S) *ᵥ v) a‖ ^ 2
      ≤ ∑ x, (t * Real.sqrt (d.mass x)) * ∑ z, G x z * (‖v z‖ ^ 2 / Real.sqrt (d.mass z)) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = t * ∑ z, (‖v z‖ ^ 2 / Real.sqrt (d.mass z)) * ∑ x, G x z * Real.sqrt (d.mass x) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ t * ∑ z, (‖v z‖ ^ 2 / Real.sqrt (d.mass z)) * (t * Real.sqrt (d.mass z)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) ht
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (hs z).le)
        simp only [hGsym _ z]
        exact hGs z
    _ = t ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have := hs z
        field_simp

/-- The Hilbert–Schmidt bound: if the squared length of every column `z` of `Γ_c(W)` is at most
`c_zJ`, then `𝒩_{F,S}(W)² ≤ √(Jc(S))`. -/
private theorem caps_hs (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (F S : Finset (Site l)) {J : ℝ} (hJ : 0 ≤ J)
    (hcol : ∀ z, ∑ x, (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ^ 2 ≤
      d.mass z * J) :
    setSemiSq d F S W ≤ Real.sqrt (J * ∑ x ∈ S, d.mass x) := by
  have hS : 0 ≤ ∑ x ∈ S, d.mass x := Finset.sum_nonneg fun x _ => (hc x).le
  refine caps_op_le (Real.sqrt_nonneg _) fun v => ?_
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
      rw [norm_mul, caps_norm_entry d hm]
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

/-- The squared length of column `z` of `Γ_c(C)` is at most `c_zJ₀` (§21.3). -/
private theorem caps_col (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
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

/-! ### The two bases -/

/-- `𝔟 ≥ 1` once `1 ≤ 𝔪 ≤ 𝔟^{A_b}`. -/
private theorem caps_base {Ab 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (h𝔟 : 0 < 𝔟) (h𝔪 : 1 ≤ 𝔪)
    (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) : 1 ≤ 𝔟 := by
  by_contra h
  have h1 := Real.rpow_lt_one h𝔟.le (not_le.1 h) hAb
  linarith

/-- A negative power of `𝔟` is at most the corresponding power of `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem caps_pow {Ab 𝔪 𝔟 s : ℝ} (hAb : 0 < Ab) (h𝔟 : 0 < 𝔟) (h𝔪 : 0 < 𝔪)
    (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) (hs : 0 ≤ s) : 𝔟 ^ (-s) ≤ 𝔪 ^ (-(s / Ab)) := by
  have h1 := Real.rpow_le_rpow_of_nonpos h𝔪 h𝔪𝔟 (neg_nonpos.2 (div_nonneg hs hAb.le))
  rwa [← Real.rpow_mul h𝔟.le, show Ab * -(s / Ab) = -s by field_simp] at h1

/-- `y_x > 0` from `|y_x − 1| ≤ 𝔟^{−ϑ}` once `𝔪 ≥ 2^{A_b/ϑ}`. -/
private theorem caps_y {d : RespData l} {Ab ϑ 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (hϑ : 0 < ϑ)
    (h𝔟 : 0 < 𝔟) (h𝔪 : 2 ^ (Ab / ϑ) ≤ 𝔪) (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab)
    (hy : ∀ x, |d.y x - 1| ≤ 𝔟 ^ (-ϑ)) : ∀ x, 0 < d.y x := by
  have h1 : 2 ^ (1 / ϑ) ≤ 𝔟 := by
    have h2 : (2 ^ (1 / ϑ)) ^ Ab ≤ 𝔟 ^ Ab := by
      rw [← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
      exact h𝔪.trans h𝔪𝔟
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

/-- The floor of `ρ` on base `𝔟 ≤ 2𝔪`: `ρ_𝔟(h)^s ≥ 𝔪^{−.00084}` for `0 ≤ s ≤ .14`. -/
private theorem caps_low {𝔪 𝔟 h s : ℝ} (h𝔪 : 2 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) (h𝔟2 : 𝔟 ≤ 2 * 𝔪) (hs : 0 ≤ s)
    (hs1 : s ≤ 0.14) : 𝔪 ^ (-(0.00084 : ℝ)) ≤ trRho 𝔟 h ^ s := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h1 : 𝔟 ^ (-(0.00042 : ℝ)) ≤ trRho 𝔟 h ^ s := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_pos_of_pos h𝔟0 _).le (trRho_floor h𝔟).1 hs)
    rw [← Real.rpow_mul h𝔟0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔟 (by linarith)
  have h2 : (2 * 𝔪) ^ (-(0.00042 : ℝ)) ≤ 𝔟 ^ (-(0.00042 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟2 (by norm_num)
  have h3 : 𝔪 ^ (-(0.00084 : ℝ)) ≤ (2 * 𝔪) ^ (-(0.00042 : ℝ)) := by
    rw [Real.mul_rpow zero_le_two h𝔪0.le,
      show (-(0.00084 : ℝ)) = -0.00042 + -0.00042 by norm_num, Real.rpow_add h𝔪0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos two_pos h𝔪 (by norm_num))
      (Real.rpow_nonneg h𝔪0.le _)
  exact h3.trans (h2.trans h1)

/-! ### The start -/

/-- Interpolation of two bounds with weights `λ, 1 − λ`. -/
private theorem caps_interp {Y a b lam : ℝ} (hY : 0 ≤ Y) (h1 : Y ≤ a) (h2 : Y ≤ b)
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

/-- The exponent count of §21.3: interpolating `ω²·2ρ^{1/2}` with `C_P/ω`, weight
`(1 − .08)/3` on the first. -/
private theorem caps_interp_count {CP w r : ℝ} (hCP : 0 < CP) (hw : 1 ≤ w) (hr : 0 < r)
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

/-- The start with the floor of `ρ` on base `𝔟`. -/
theorem caps_start (CP CI Cb ϑ : ℝ) (hCP : 0 < CP) (hϑ : 0 < ϑ) : ∃ Hs : ℝ, 1 ≤ Hs ∧
    ∀ Ab H₀ H₁ H₂ : ℝ, 1 ≤ Ab → Hs ≤ H₀ → Hs ≤ H₁ → Hs ≤ H₂ → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), TrInputs d 𝔪 𝔟 CP CI Cb ϑ →
    d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) → ∀ vlo : ℝ, 0 < vlo → TrCaps d 𝔟 H₀ H₁ H₂ 0.55 vlo := by
  have hM : (1 : ℝ) ≤ max 1 CP := le_max_left _ _
  refine ⟨4 * max 1 CP, by linarith, fun Ab H₀ H₁ H₂ hAb h0 h1 h2 => ⟨2 ^ (Ab / ϑ),
    fun 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 l _ d hd hJ vlo _ S => ?_⟩⟩
  have hAb0 : 0 < Ab := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := (Real.one_le_rpow one_le_two (div_nonneg hAb0.le hϑ.le)).trans h𝔪
  have h𝔟1 : 1 ≤ 𝔟 := caps_base hAb0 h𝔟 h𝔪1 h𝔪𝔟
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy1, -, hp, -⟩ := hd
  have hy := caps_y hAb0 hϑ h𝔟 h𝔪 h𝔪𝔟 hy1
  have hc := caps_mass d hm hβ hy
  have hsym : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖ := fun x z => by
    rw [caps_C d hroot hL]
    exact (caps_entries d hroot hL 1 one_pos).1 x z
  have hward := tr_ward d (caps_root d hm hβ hy hroot hL hdiag) CP hp
  set h := ∑ x ∈ S, d.mass x with hh
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun x _ => (hc x).le
  set r := trRho 𝔟 h with hr
  have hfloor := trRho_floor (h := h) h𝔟1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟 _) hfloor.1
  have hr1 : r ≤ 1 := hfloor.2
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hJ2 : d.J 0 ≤ 𝔟 ^ (0.0035 : ℝ) :=
    hJ.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1 (by norm_num))
  -- `X_1, Y_1 ≤ min(1, √(Jh)) ≤ 2ρ^{1/2}`
  have hhalf : ∀ F : Finset (Site l), setSemiSq d F S d.C ≤ 2 * r ^ (1 / 2 : ℝ) := fun F => by
    have hs : r ^ (1 / 2 : ℝ) = Real.sqrt r := (Real.sqrt_eq_rpow r).symm
    rw [hs]
    have hsr := Real.sqrt_nonneg r
    by_cases hcase : 𝔟 ^ (0.0035 : ℝ) * h ≤ 1
    · refine (caps_hs d hm hc d.C F S hJ0 (caps_col d hm hc hsym)).trans ?_
      have h3 : 𝔟 ^ (0.0035 : ℝ) * h ≤ r := by
        rw [hr, trRho]
        exact le_min hcase (le_max_left _ _)
      have h4 : d.J 0 * h ≤ r := (mul_le_mul_of_nonneg_right hJ2 hh0).trans h3
      exact (Real.sqrt_le_sqrt h4).trans (by linarith)
    · have h3 : r = 1 := by
        push Not at hcase
        rw [hr, trRho]
        exact min_eq_left (le_trans hcase.le (le_max_left _ _))
      rw [h3, Real.sqrt_one]
      exact (hward.2 F S).trans (by norm_num)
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
    have hY1 := hward.1 w hw1 S S
    have hY2 : setSemiSq d S S (passiveC d.C w) ≤ w ^ 2 * (2 * r ^ (1 / 2 : ℝ)) :=
      (tr_width d hm hβ hy hroot hL S w hw1).trans
        (mul_le_mul_of_nonneg_left (hhalf S) (sq_nonneg _))
    have h3 := caps_interp (lam := 23 / 75) (caps_nonneg d S S _) hY2 hY1 (by norm_num)
      (by norm_num)
    refine h3.trans ((caps_interp_count hCP hw1 hr0 hr1).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hr0.le _)
    linarith

/-! ### The kernel of `Γ_c(W)` -/

omit [NeZero l] in
/-- `1_S v` in coordinates. -/
private theorem caps_restr_mulVec (S : Finset (Site l)) [Fintype (Site l)] (v : Site l → ℂ)
    (x : Site l) : (restr S *ᵥ v) x = if x ∈ S then v x else 0 := by
  rw [restr, mulVec_diagonal]
  split_ifs <;> simp

/-- `1_Ω = 1`. -/
private theorem caps_restr_univ : restr (Finset.univ : Finset (Site l)) = 1 := by
  simp [restr]

/-- `Γ_c(W)` is Hermitian when `|W|` is symmetric. -/
private theorem caps_gamma_herm (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
    (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) : (gammaC d W)ᴴ = gammaC d W := by
  ext x z
  simp only [conjTranspose_apply, gammaC, of_apply, Complex.star_def, Complex.conj_ofReal]
  rw [hW z x, mul_comm (d.mass z)]

/-- `Γ_c(W)` applied to a real vector. -/
private theorem caps_gamma_mulVec (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℝ) (x : Site l) :
    (gammaC d W *ᵥ fun z => (f z : ℂ)) x =
      ((∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z : ℝ) : ℂ) := by
  simp only [mulVec, dotProduct, gammaC, of_apply]
  push_cast
  rfl

/-- `|Γ_c(W)v| ≤ Γ_c(W)f` entrywise when `|v| ≤ f`. -/
private theorem caps_gamma_abs (d : RespData l) (hm : 0 < d.m)
    (W : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) (f : Site l → ℝ) (h : ∀ z, ‖v z‖ ≤ f z)
    (x : Site l) : ‖(gammaC d W *ᵥ v) x‖ ≤
      ∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z := by
  rw [mulVec, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have h0 : 0 ≤ ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) := by positivity
  rw [norm_mul, gammaC, of_apply, Complex.norm_real, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (h z) h0

/-- The first norm in field coordinates: if `Σ_x|W_{xz}|² ≤ tKc_z` for every `z`, then
`Σ_x √c_x (Γ_c(W)f)_x ≤ t Σ_z √c_z f_z` for `f ≥ 0`. -/
private theorem caps_first (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) {t : ℝ}
    (hrow : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ t * (d.m * d.mass x)) (f : Site l → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ x, Real.sqrt (d.mass x) *
        ∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z ≤
      t * ∑ z, Real.sqrt (d.mass z) * f z := by
  have hs : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  have e : ∀ x, Real.sqrt (d.mass x) *
      (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z) =
      ‖W z x‖ ^ 2 * (f z / (d.m * Real.sqrt (d.mass z))) := fun x => by
    have := hs z
    have := hs x
    rw [Real.sqrt_mul (hc x).le, hW x z]
    field_simp
  simp only [e]
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (hrow z)
    (div_nonneg (hf z) (mul_pos hm (hs z)).le)).trans_eq ?_
  have h1 := Real.mul_self_sqrt (hc z).le
  have := hs z
  field_simp
  rw [sq, h1]
  ring

/-- Cauchy–Schwarz on `S`: `Σ_z √c_z f_z ≤ √(c(S)) ‖f‖₂` for `f` supported in `S`. -/
private theorem caps_cs (c f : Site l → ℝ) (hc : ∀ x, 0 ≤ c x) (S : Finset (Site l))
    (hS : ∀ x, x ∉ S → f x = 0) :
    ∑ z, Real.sqrt (c z) * f z ≤ Real.sqrt (∑ x ∈ S, c x) * Real.sqrt (∑ x, f x ^ 2) := by
  have e : ∑ z, Real.sqrt (c z) * f z = ∑ z ∈ S, Real.sqrt (c z) * f z :=
    (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hS x hx, mul_zero]).symm
  rw [e]
  refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
  simp only [Real.sq_sqrt (hc _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) fun x _ _ => sq_nonneg _)) (Real.sqrt_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- `‖1_SΓ_c(W)²1_S‖ = ‖Γ_c(W)1_S‖²`. -/
private theorem caps_gram (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
    (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) (S : Finset (Site l)) :
    opNorm (restr S * (gammaC d W * gammaC d W) * restr S) = setSemiSq d Finset.univ S W ^ 2 := by
  have hS : (restr S)ᴴ = restr S := by
    rw [restr, diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have e : restr S * (gammaC d W * gammaC d W) * restr S =
      (gammaC d W * restr S)ᴴ * (gammaC d W * restr S) := by
    rw [conjTranspose_mul, hS, caps_gamma_herm d W hW]
    simp only [Matrix.mul_assoc]
  rw [setSemiSq, caps_restr_univ, Matrix.one_mul, e, lateSmoothSteps_opNorm_eq,
    lateSmoothSteps_opNorm_eq, l2_opNorm_conjTranspose_mul_self, sq]

/-- `|v|1_S` has squared length at most that of `v`. -/
private theorem caps_cut (S : Finset (Site l)) (v : Site l → ℂ) :
    ∑ x, (if x ∈ S then ‖v x‖ else 0) ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · simp

/-- The first ratio input of §21.3: `‖𝒦_1²1_S‖ ≤ X_1(S)/8 + C_Pt√c(S)` when the column sums of
`|C|²` are at most `tKc`. -/
private theorem caps_twice (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hW : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖) {CP t : ℝ} (hCP : 0 ≤ CP) (ht : 0 ≤ t)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 ≤ t * (d.m * d.mass x))
    (hker : ∀ f : Site l → ℝ,
      fieldNorm 2 d.mass (pKer d *ᵥ f) ≤ CP * fieldNorm 1 d.mass f + fieldNorm 2 d.mass f / 8)
    (S : Finset (Site l)) :
    opNorm (gammaC d d.C * gammaC d d.C * restr S) ≤
      setSemiSq d Finset.univ S d.C / 8 + CP * t * Real.sqrt (∑ x ∈ S, d.mass x) := by
  have hs : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  have hX := caps_nonneg d Finset.univ S d.C
  have hsS := Real.sqrt_nonneg (∑ x ∈ S, d.mass x)
  have hCt : 0 ≤ CP * t * Real.sqrt (∑ x ∈ S, d.mass x) := by positivity
  refine (tsEvent_opNorm_le_iff _ (by linarith)).2 fun v => ?_
  set f : Site l → ℝ := fun z => if z ∈ S then ‖v z‖ else 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by simp only [hf]; split_ifs; exacts [norm_nonneg _, le_rfl]
  have hfS : ∀ x, x ∉ S → f x = 0 := fun x hx => by simp [hf, hx]
  set k : Site l → Site l → ℝ := fun x z =>
    ‖d.C x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) with hk
  have hk0 : ∀ x z, 0 ≤ k x z := fun x z => by positivity
  set g : Site l → ℝ := fun x => ∑ z, k x z * f z with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun z _ => mul_nonneg (hk0 x z) (hf0 z)
  set φ : Site l → ℝ := fun x => g x / Real.sqrt (d.mass x) with hφ
  have h2norm : ∀ u : Site l → ℝ, fieldNorm 2 d.mass (fun x => u x / Real.sqrt (d.mass x)) =
      Real.sqrt (∑ x, u x ^ 2) := fun u => by
    rw [fieldNorm, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hs x
    have h1 := Real.sq_sqrt (hc x).le
    rw [Real.rpow_two, sq_abs, div_pow, h1]
    field_simp [(hc x).ne']
  have hφ2 : fieldNorm 2 d.mass φ = Real.sqrt (∑ x, g x ^ 2) := h2norm g
  have hφ1 : fieldNorm 1 d.mass φ = ∑ x, Real.sqrt (d.mass x) * g x := by
    rw [fieldNorm, div_one, Real.rpow_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hs x
    have h1 := Real.mul_self_sqrt (hc x).le
    rw [Real.rpow_one, abs_of_nonneg (div_nonneg (hg0 x) (hs x).le)]
    field_simp
    rw [sq, h1, mul_comm]
  have hKφ : pKer d *ᵥ φ = fun x => (∑ z, k x z * g z) / Real.sqrt (d.mass x) := by
    funext x
    rw [mulVec, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 := hs x
    have h2 := hs z
    have h3 := Real.sq_sqrt (hc x).le
    have h4 := (hc x).ne'
    have h5 := (hc z).ne'
    simp only [pKer, of_apply, RespData.P, RespData.D, hφ, hk]
    rw [Real.sqrt_mul (hc x).le]
    field_simp
    rw [h3]
    ring
  have h1 := hker φ
  rw [hKφ, h2norm, hφ2, hφ1] at h1
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (∑ x, f x ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have h2 : ∑ x, Real.sqrt (d.mass x) * g x ≤ t * (Real.sqrt (∑ x ∈ S, d.mass x) * s) := by
    refine (caps_first d hm hc d.C hW hrow f hf0).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rw [hsdef]
    exact caps_cs d.mass f (fun x => (hc x).le) S hfS
  have h3 : Real.sqrt (∑ x, g x ^ 2) ≤ setSemiSq d Finset.univ S d.C * s := by
    have h4 := opNormLe_opNorm (restr Finset.univ * gammaC d d.C * restr S) (fun z => (f z : ℂ))
    have e : ∀ x, ((restr Finset.univ * gammaC d d.C * restr S) *ᵥ fun z => (f z : ℂ)) x =
        ((g x : ℝ) : ℂ) := fun x => by
      have h5 : restr S *ᵥ (fun z => (f z : ℂ)) = fun z => (f z : ℂ) := by
        funext z
        rw [caps_restr_mulVec]
        split_ifs with hz
        · rfl
        · simp [hfS z hz]
      rw [caps_restr_univ, Matrix.one_mul, ← mulVec_mulVec, h5, caps_gamma_mulVec]
    simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (tsEvent_opNorm_nonneg _), hsdef]
    rfl
  have h6 : Real.sqrt (∑ x, (∑ z, k x z * g z) ^ 2) ≤
      (setSemiSq d Finset.univ S d.C / 8 + CP * t * Real.sqrt (∑ x ∈ S, d.mass x)) * s := by
    have h7 := mul_le_mul_of_nonneg_left h2 hCP
    linarith
  have h8 : ∑ x, (∑ z, k x z * g z) ^ 2 ≤
      ((setSemiSq d Finset.univ S d.C / 8 + CP * t * Real.sqrt (∑ x ∈ S, d.mass x)) * s) ^ 2 := by
    have h9 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)] at h9
  have h10 : s ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
    rw [hsdef, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]
    exact caps_cut S v
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h8.trans ?_)
  · rw [Matrix.mul_assoc, ← mulVec_mulVec]
    refine pow_le_pow_left₀ (norm_nonneg _) (caps_gamma_abs d hm d.C _ g (fun y => ?_) x) 2
    rw [← mulVec_mulVec]
    refine caps_gamma_abs d hm d.C _ f (fun z => ?_) y
    rw [caps_restr_mulVec]
    simp only [hf]
    split_ifs <;> simp
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h10 (sq_nonneg _)

/-- The facts of §21 read by the ratios at one node, once `𝔟^{−ϑ} ≤ .002`. -/
private theorem caps_node {d : RespData l} {𝔪 𝔟 CP CI Cb ϑ : ℝ} (hCP : 0 < CP) (h𝔪 : 1 ≤ 𝔪)
    (hδ : 𝔟 ^ (-ϑ) ≤ 0.002) (h : TrInputs d 𝔪 𝔟 CP CI Cb ϑ) :
    RootState d ∧ (∀ x, |d.y x - 1| ≤ 0.002) ∧ (∀ x, 0 < d.mass x) ∧ passiveC d.C 1 = d.C ∧
      Real.sqrt (d.J 0 / d.m) ≤ 𝔪 ^ (-(0.0345 : ℝ)) ∧
      (∀ S : Finset (Site l), opNorm (gammaC d d.C * gammaC d d.C * restr S) ≤
        setSemiSq d Finset.univ S d.C / 8 + CP * CP * Real.sqrt (∑ x ∈ S, d.mass x)) ∧
      ∀ S : Finset (Site l), opNorm (restr S * (gammaC d d.C * gammaC d d.C) * restr S) =
        setSemiSq d Finset.univ S d.C ^ 2 := by
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy1, hε, hp, -, hker, -⟩ := h
  have hy2 : ∀ x, |d.y x - 1| ≤ 0.002 := fun x => (hy1 x).trans hδ
  have hy : ∀ x, 0 < d.y x := fun x => by
    have := (abs_le.1 (hy2 x)).1
    linarith
  have hc := caps_mass d hm hβ hy
  have hC1 := (caps_C d hroot hL).symm
  have hsym : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖ := fun x z => by
    rw [← hC1]
    exact (caps_entries d hroot hL 1 one_pos).1 x z
  refine ⟨caps_root d hm hβ hy hroot hL hdiag, hy2, hc, hC1, ?_, fun S => ?_,
    fun S => caps_gram d _ hsym S⟩
  · refine (Real.sqrt_le_sqrt hε).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    norm_num
  · refine caps_twice d hm hc hsym hCP.le hCP.le (fun x => ?_) hker S
    have h1 := caps_row d hm hc hroot hL hp le_rfl x
    rwa [hC1, div_one] at h1

/-- (21.9) [tr:ratios] for the cutoff mass on any base `B ≥ 1`: `ρ(h)^s ≤ 1.01 e^{sT}ρ(h')^s` when
`K` is common, `β = β'e^T`, and both fields are within `.002` of one. -/
private theorem caps_rho {d d' : RespData l} {B T s : ℝ} (hB : 1 ≤ B) (hT : 0 ≤ T)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hm : 0 < d'.m) (hβ : 0 < d'.β) (hmm : d.m = d'.m)
    (hββ : d.β = d'.β * Real.exp T) (hy : ∀ x, |d.y x - 1| ≤ 0.002)
    (hy' : ∀ x, |d'.y x - 1| ≤ 0.002) (S : Finset (Site l)) :
    ∑ x ∈ S, d.mass x ≤ 1.01 * Real.exp T * ∑ x ∈ S, d'.mass x ∧
      trRho B (∑ x ∈ S, d.mass x) ^ s ≤
        1.01 * Real.exp (s * T) * trRho B (∑ x ∈ S, d'.mass x) ^ s := by
  have hB0 : 0 < B := by linarith
  have he : 1 ≤ Real.exp T := Real.one_le_exp hT
  have h1 : ∑ x ∈ S, d.mass x ≤ 1.01 * Real.exp T * ∑ x ∈ S, d'.mass x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hy x)
    obtain ⟨b1, b2⟩ := abs_le.1 (hy' x)
    have h2 : d.y x ^ 2 ≤ 1.01 * d'.y x ^ 2 := by nlinarith
    have h3 : 0 < d'.β / d'.m * Real.exp T := mul_pos (div_pos hβ hm) (Real.exp_pos _)
    calc d.mass x = d'.β / d'.m * Real.exp T * d.y x ^ 2 := by
          rw [RespData.mass, RespData.h, hββ, hmm]; ring
      _ ≤ d'.β / d'.m * Real.exp T * (1.01 * d'.y x ^ 2) := mul_le_mul_of_nonneg_left h2 h3.le
      _ = 1.01 * Real.exp T * d'.mass x := by rw [RespData.mass, RespData.h]; ring
  refine ⟨h1, ?_⟩
  have hr : ∀ h, 0 < trRho B h := fun h =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) (trRho_floor hB).1
  have h2 : trRho B (∑ x ∈ S, d.mass x) ≤
      1.01 * Real.exp T * trRho B (∑ x ∈ S, d'.mass x) :=
    (trRho_mono hB0.le h1).trans (trRho_mul_le hB0 (by nlinarith))
  refine (Real.rpow_le_rpow (hr _).le h2 hs).trans ?_
  rw [Real.mul_rpow (by positivity) (hr _).le, Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
    ← Real.exp_mul, mul_comm T s]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (Real.rpow_nonneg (hr _).le _)
  calc (1.01 : ℝ) ^ s ≤ 1.01 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
    _ = 1.01 := Real.rpow_one _

/-- The width of an extra width `v > 0` along the clock: `ω' ≤ e^Tω` and
`ω^{−.08} ≤ e^{.08T}ω'^{−.08}` when `β = β'e^T`. -/
private theorem caps_width {β β' v T : ℝ} (hv : 0 < v) (hβ : 0 < β') (hT : 0 ≤ T)
    (h : β = β' * Real.exp T) :
    1 ≤ passiveWidth β v ∧ passiveWidth β v ≤ passiveWidth β' v ∧
      passiveWidth β' v ≤ Real.exp T * passiveWidth β v ∧
      passiveWidth β v ^ (-(0.08 : ℝ)) ≤
        Real.exp (0.08 * T) * passiveWidth β' v ^ (-(0.08 : ℝ)) := by
  have he : 1 ≤ Real.exp T := Real.one_le_exp hT
  have hβ1 : 0 < β := by rw [h]; exact mul_pos hβ (Real.exp_pos _)
  have h1 : 1 ≤ passiveWidth β v := by
    rw [passiveWidth]
    have := (div_pos hv hβ1).le
    linarith
  have e1 : v / β' = Real.exp T * (v / β) := by
    rw [h]
    have := (Real.exp_pos T).ne'
    field_simp
  have h3 : passiveWidth β' v ≤ Real.exp T * passiveWidth β v := by
    rw [passiveWidth, passiveWidth, e1]
    linarith
  have h2 : passiveWidth β v ≤ passiveWidth β' v := by
    rw [passiveWidth, passiveWidth, e1]
    have := mul_le_mul_of_nonneg_right he (div_pos hv hβ1).le
    linarith
  refine ⟨h1, h2, h3, ?_⟩
  have h4 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < passiveWidth β' v) h3
    (by norm_num : -(0.08 : ℝ) ≤ 0)
  rw [Real.mul_rpow (Real.exp_pos _).le (by linarith), ← Real.exp_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (0.08 * T)).le
  rw [← mul_assoc, ← Real.exp_add, show 0.08 * T + T * -0.08 = 0 by ring, Real.exp_zero,
    one_mul] at h5
  exact h5

/-! ### Damped sums on the nodes -/

/-- The nodes are ordered. -/
private theorem caps_mono {t : ℕ → ℝ} {a b : ℕ} (ht : ∀ i, a ≤ i → i < b → t i ≤ t (i + 1))
    {r i : ℕ} (h1 : a ≤ r) (h2 : r ≤ i) (h3 : i ≤ b) : t r ≤ t i := by
  induction i, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (ht n (by omega) (by omega))

/-- The damped sum against `e^{γ(t_i − t_r)}`, `γ < 1`:
`Σ_{a≤r<i} e^{−(t_i−t_{r+1})}(t_{r+1} − t_r)e^{γ(t_i−t_r)} ≤ e^δ(1 − e^{−(1−γ)(t_i−t_a)})/(1 − γ)`
for steps of length at most `δ`. -/
private theorem caps_damp {t : ℕ → ℝ} {a i : ℕ} {δ γ : ℝ} (hai : a ≤ i) (hγ : γ < 1)
    (ht : ∀ r, a ≤ r → r < i → t r ≤ t (r + 1) ∧ t (r + 1) - t r ≤ δ) :
    ∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
        Real.exp (γ * (t i - t r)) ≤
      Real.exp δ / (1 - γ) * (1 - Real.exp (-(1 - γ) * (t i - t a))) := by
  have hγ1 : 0 < 1 - γ := by linarith
  have hterm : ∀ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
      Real.exp (γ * (t i - t r)) ≤ Real.exp δ / (1 - γ) *
        (Real.exp (-(1 - γ) * (t i - t (r + 1))) - Real.exp (-(1 - γ) * (t i - t r))) := by
    intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hr
    obtain ⟨h3, h4⟩ := ht r h1 h2
    obtain ⟨u, hu⟩ : ∃ u, u = t i - t (r + 1) := ⟨_, rfl⟩
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = t (r + 1) - t r := ⟨_, rfl⟩
    have hΔ0 : 0 ≤ Δ := by linarith
    have hΔδ : Δ ≤ δ := by linarith
    have e1 : t i - t r = u + Δ := by linarith
    rw [e1, ← hu, ← hΔ]
    have h5 : (1 - γ) * Δ * Real.exp (-((1 - γ) * Δ)) ≤ 1 - Real.exp (-((1 - γ) * Δ)) := by
      have h6 := Real.add_one_le_exp ((1 - γ) * Δ)
      have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-((1 - γ) * Δ))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h7
      linarith
    have e2 : Real.exp (-(1 - γ) * u) - Real.exp (-(1 - γ) * (u + Δ)) =
        Real.exp (-(1 - γ) * u) * (1 - Real.exp (-((1 - γ) * Δ))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have e3 : Real.exp (-u) * Δ * Real.exp (γ * (u + Δ)) =
        Real.exp (-(1 - γ) * u) * Δ * Real.exp (γ * Δ) := by
      rw [mul_right_comm, ← Real.exp_add, mul_right_comm (Real.exp (-(1 - γ) * u)),
        ← Real.exp_add]
      congr 2
      ring
    have h8 : Real.exp (γ * Δ) ≤ Real.exp δ * Real.exp (-((1 - γ) * Δ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    rw [e2, e3]
    have hE := (Real.exp_pos (-(1 - γ) * u)).le
    calc Real.exp (-(1 - γ) * u) * Δ * Real.exp (γ * Δ)
        ≤ Real.exp (-(1 - γ) * u) * Δ * (Real.exp δ * Real.exp (-((1 - γ) * Δ))) :=
          mul_le_mul_of_nonneg_left h8 (mul_nonneg hE hΔ0)
      _ = Real.exp δ / (1 - γ) * (Real.exp (-(1 - γ) * u) *
            ((1 - γ) * Δ * Real.exp (-((1 - γ) * Δ)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hE)
            (div_nonneg (Real.exp_pos _).le hγ1.le)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun r => Real.exp (-(1 - γ) * (t i - t r))) hai]
  simp

/-- The scalar convolution of the first ratio: a sequence with
`x_r ≤ e^{−(t_r−t_a)}x_a + Σ_{s<r}(damped)(x_s/8 + e) + e` satisfies
`x_i ≤ e^{−.87(t_i−t_a)}x_a + 3e`. -/
private theorem caps_grow {t x p : ℕ → ℝ} {a i : ℕ} {δ e : ℝ} (hai : a ≤ i)
    (ht : ∀ r, a ≤ r → r < i → t r ≤ t (r + 1) ∧ t (r + 1) - t r ≤ δ) (hδ : Real.exp δ ≤ 1.01)
    (he : 0 ≤ e) (hxa : 0 ≤ x a)
    (hp : ∀ r, a ≤ r → r < i → p r ≤ x r / 8 + e)
    (hx : ∀ r, a ≤ r → r ≤ i → x r ≤ Real.exp (-(t r - t a)) * x a +
      (∑ s ∈ Finset.Ico a r, Real.exp (-(t r - t (s + 1))) * (t (s + 1) - t s) * p s) + e) :
    x i ≤ Real.exp (-(0.87 * (t i - t a))) * x a + 3 * e := by
  have key : ∀ r, a ≤ r → r ≤ i → x r ≤ Real.exp (-(0.87 * (t r - t a))) * x a + 3 * e := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro h1 h2
      have ht' : ∀ s, a ≤ s → s < r → t s ≤ t (s + 1) ∧ t (s + 1) - t s ≤ δ :=
        fun s hs hs' => ht s hs (by omega)
      refine (hx r h1 h2).trans ?_
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = t r - t a := ⟨_, rfl⟩
      have hτ0 : 0 ≤ τ := by
        have := caps_mono (fun j hj hj' => (ht' j hj hj').1) le_rfl h1 le_rfl
        linarith
      have hsum : ∑ s ∈ Finset.Ico a r, Real.exp (-(t r - t (s + 1))) * (t (s + 1) - t s) * p s ≤
          Real.exp (-(0.87 * τ)) * x a / 8 * (∑ s ∈ Finset.Ico a r,
            Real.exp (-(t r - t (s + 1))) * (t (s + 1) - t s) * Real.exp (0.87 * (t r - t s))) +
          11 / 8 * e * ∑ s ∈ Finset.Ico a r,
            Real.exp (-(t r - t (s + 1))) * (t (s + 1) - t s) * Real.exp (0 * (t r - t s)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hs
        have hw : 0 ≤ Real.exp (-(t r - t (s + 1))) * (t (s + 1) - t s) :=
          mul_nonneg (Real.exp_pos _).le (by linarith [(ht' s h3 h4).1])
        have h5 := ih s h4 h3 (by omega)
        have h6 := hp s h3 (by omega)
        have e1 : Real.exp (-(0.87 * (t s - t a))) =
            Real.exp (-(0.87 * τ)) * Real.exp (0.87 * (t r - t s)) := by
          rw [← Real.exp_add]
          congr 1
          rw [hτ]
          ring
        have h7 : p s ≤ Real.exp (-(0.87 * τ)) * Real.exp (0.87 * (t r - t s)) * x a / 8 +
            11 / 8 * e := by
          rw [e1] at h5
          linarith
        refine (mul_le_mul_of_nonneg_left h7 hw).trans_eq ?_
        rw [zero_mul, Real.exp_zero]
        ring
      have h1' := caps_damp (γ := 0.87) h1 (by norm_num) ht'
      have h0' := caps_damp (γ := 0) h1 (by norm_num) ht'
      rw [← hτ] at h1' h0' ⊢
      obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(0.13 * τ)) := ⟨_, rfl⟩
      have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
      have hE1 : E ≤ 1 := by rw [hE]; exact Real.exp_le_one_iff.2 (by nlinarith)
      have e2 : Real.exp (-(1 - 0.87) * τ) = E := by rw [hE]; congr 1; ring
      have e3 : Real.exp (-τ) = Real.exp (-(0.87 * τ)) * E := by
        rw [hE, ← Real.exp_add]; congr 1; ring
      have hA0 : 0 ≤ Real.exp (-(0.87 * τ)) * x a := mul_nonneg (Real.exp_pos _).le hxa
      have hδ0 : 0 < Real.exp δ := Real.exp_pos _
      rw [e2] at h1'
      have h8 : Real.exp δ / (1 - 0.87) * (1 - E) ≤ 8 * (1 - E) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [div_le_iff₀ (by norm_num)]
        linarith
      have h9 : Real.exp δ / (1 - 0) * (1 - Real.exp (-(1 - 0) * τ)) ≤ 1.01 := by
        have h12 := Real.exp_pos (-(1 - 0) * τ)
        refine le_trans (mul_le_of_le_one_right (by positivity) (by linarith)) ?_
        rwa [sub_zero, div_one]
      have h10 := mul_le_mul_of_nonneg_left (h1'.trans h8)
        (by linarith : 0 ≤ Real.exp (-(0.87 * τ)) * x a / 8)
      have h11 := mul_le_mul_of_nonneg_left (h0'.trans h9) (by linarith : 0 ≤ 11 / 8 * e)
      rw [e3]
      nlinarith [hsum, h10, h11]
  exact key i hai le_rfl

/-- One damped step of the second and third ratios. -/
private theorem caps_step {t p : ℕ → ℝ} {a i : ℕ} {δ g y ya A P e e' : ℝ} (hai : a ≤ i)
    (ht : ∀ r, a ≤ r → r < i → t r ≤ t (r + 1) ∧ t (r + 1) - t r ≤ δ) (hδ : Real.exp δ ≤ 1.01)
    (hg : g < 1) (hP : 0 ≤ P) (he : 0 ≤ e)
    (hya : ya ≤ A * Real.exp (g * (t i - t a)))
    (hp : ∀ r, a ≤ r → r < i → p r ≤ P * Real.exp (g * (t i - t r)) + e)
    (hy : y ≤ Real.exp (-(t i - t a)) * ya +
      (∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) * p r) + e') :
    y ≤ A * Real.exp (-((1 - g) * (t i - t a))) + P * (1.01 / (1 - g)) + 1.01 * e + e' := by
  have hg1 : 0 < 1 - g := by linarith
  have h1 : Real.exp (-(t i - t a)) * ya ≤ A * Real.exp (-((1 - g) * (t i - t a))) := by
    refine (mul_le_mul_of_nonneg_left hya (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h2 : ∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) * p r ≤
      P * (∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
        Real.exp (g * (t i - t r))) +
      e * ∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) *
        Real.exp (0 * (t i - t r)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 hr
    have hw : 0 ≤ Real.exp (-(t i - t (r + 1))) * (t (r + 1) - t r) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [(ht r h3 h4).1])
    refine (mul_le_mul_of_nonneg_left (hp r h3 h4) hw).trans_eq ?_
    rw [zero_mul, Real.exp_zero]
    ring
  have hbd : ∀ γ : ℝ, γ < 1 → ∑ r ∈ Finset.Ico a i, Real.exp (-(t i - t (r + 1))) *
      (t (r + 1) - t r) * Real.exp (γ * (t i - t r)) ≤ 1.01 / (1 - γ) := fun γ hγ => by
    have hγ1 : 0 < 1 - γ := by linarith
    refine (caps_damp hai hγ ht).trans ?_
    have h3 := Real.exp_pos (-(1 - γ) * (t i - t a))
    have h4 : 0 ≤ Real.exp δ / (1 - γ) := div_nonneg (Real.exp_pos _).le hγ1.le
    calc Real.exp δ / (1 - γ) * (1 - Real.exp (-(1 - γ) * (t i - t a)))
        ≤ Real.exp δ / (1 - γ) * 1 := mul_le_mul_of_nonneg_left (by linarith) h4
      _ ≤ 1.01 / (1 - γ) := by rw [mul_one]; exact div_le_div_of_nonneg_right hδ hγ1.le
  have h5 := mul_le_mul_of_nonneg_left (hbd g hg) hP
  have h6 := mul_le_mul_of_nonneg_left (hbd 0 (by norm_num)) he
  rw [sub_zero, div_one] at h6
  linarith

/-! ### The three ratios on a stage -/

/-- `√h ≤ B^{−.00175}ρ_B(h)^{.07}` when `ρ_B(h) < 1`, on any base `B ≥ 1`. -/
private theorem caps_sqrt {B h : ℝ} (hB : 1 ≤ B) (h1 : trRho B h ≠ 1) :
    Real.sqrt h ≤ B ^ (-(0.00175 : ℝ)) * trRho B h ^ (0.07 : ℝ) := by
  have hB0 : 0 < B := by linarith
  have hfl := trRho_floor (h := h) hB
  have hr0 : 0 < trRho B h := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hfl.1
  have h2 : B ^ (0.0035 : ℝ) * h ≤ trRho B h := by
    by_contra hcon
    push Not at hcon
    apply h1
    refine le_antisymm hfl.2 ?_
    by_contra h3
    push Not at h3
    have h4 : max (B ^ (0.0035 : ℝ) * h) (B ^ (-(0.003 : ℝ))) ≤ trRho B h := by
      rcases min_choice 1 (max (B ^ (0.0035 : ℝ) * h) (B ^ (-(0.003 : ℝ)))) with h5 | h5
      · rw [trRho, h5] at h3
        exact absurd h3 (lt_irrefl _)
      · exact h5.ge
    exact absurd ((le_max_left _ _).trans h4) (not_le.2 hcon)
  have e1 : B ^ (-(0.0035 : ℝ)) * B ^ (0.0035 : ℝ) = 1 := by
    rw [← Real.rpow_add hB0]
    norm_num
  have h3 : h ≤ B ^ (-(0.0035 : ℝ)) * trRho B h := by
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hB0 (-(0.0035 : ℝ))).le
    rwa [← mul_assoc, e1, one_mul] at h4
  refine (Real.sqrt_le_sqrt h3).trans ?_
  rw [Real.sqrt_mul (Real.rpow_pos_of_pos hB0 _).le]
  refine mul_le_mul (le_of_eq ?_) ?_ (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hB0 _).le
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB0.le]
    norm_num
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hfl.2 (by norm_num)

/-- `e^{−γτ} ≤ e^{−.78τ}` for `γ ≥ .78`, `τ ≥ 0`. -/
private theorem caps_decay {g τ : ℝ} (hg : 0.78 ≤ g) (hτ : 0 ≤ τ) :
    Real.exp (-(g * τ)) ≤ Real.exp (-(0.78 * τ)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- The rows of the ratios: `1.01e^{−.78τ} + .06` is at most `2` for `τ ≥ 0` and at most `.55`
for `τ ≥ 1`. -/
private theorem caps_factor {τ : ℝ} (hτ : 0 ≤ τ) :
    1.01 * Real.exp (-(0.78 * τ)) + 0.06 ≤ 2 ∧
      (1 ≤ τ → 1.01 * Real.exp (-(0.78 * τ)) + 0.06 ≤ 0.55) := by
  constructor
  · have : Real.exp (-(0.78 * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  · intro h
    have h1 : Real.exp (-(0.78 * τ)) ≤ Real.exp (-(0.78 : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.78 by norm_num)
    have h3 : Real.exp (-(0.78 : ℝ)) ≤ 0.48 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      refine le_trans ?_ h2
      norm_num
    linarith

set_option maxHeartbeats 1000000 in
-- the three ratios share the facts at the nodes, the clock and the scale conditions
/-- The three ratios of §21.3 on one stage with the floor of `ρ` on base `𝔟`, with the scale
conditions explicit: `C` is the constant of (21.10) [tr:square] and `L₂` the width above which the
drift is used. The ratio `q` is allowed at elapsed time `τ` once `.55 ≤ q` and
`1.01e^{−.78τ} + .06 ≤ q`. -/
private theorem caps_stage {CP CI Cb CE C L₁ L₂ ϑ H₀ H₁ H₂ 𝔪 𝔟 : ℝ} (hCP : 0 < CP)
    (hCE : 0 < CE) (hC : 0 < C) (hL₂ : 1 ≤ L₂)
    (hL₂' : (C + 2 * CE) * L₂ ^ (-(1 / 2 : ℝ)) ≤ 0.03)
    (hH₀ : 2 ≤ H₀) (hH₁ : 200 * H₀ ^ 2 ≤ H₁) (hH₂ : 4 * H₁ * (Real.exp L₁ * L₂) ^ 3 ≤ H₂)
    (hH₂1 : 1 ≤ H₂)
    (hsq : ∀ H₂ 𝔪 w : ℝ, 1 ≤ H₂ → 1 ≤ 𝔪 → 1 ≤ w → ∀ (l : ℕ) [NeZero l] (d : RespData l),
      RootState d → (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) →
      (∀ S : Finset (Site l), setSemiSq d S S (passiveC d.C w) ≤
        2 * H₂ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) →
      ∀ S : Finset (Site l),
        opNorm (restr S * (gammaC d (passiveC d.C w) * gammaC d (passiveC d.C w)) * restr S) ≤
          C * (H₂ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) / w)
    (hB : 1 ≤ 𝔟) (hB2 : 𝔟 ≤ 2 * 𝔪)
    (c1 : 2 ≤ 𝔪) (c2 : 𝔟 ^ (-ϑ) ≤ 0.002) (c3 : Real.exp 𝔪⁻¹ ≤ 1.01)
    (c4 : CE * (2 + CP) * ((1 + Real.log 𝔪) * 𝔪 ^ (-(0.0345 : ℝ))) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)))
    (c5 : CE * 𝔪 ^ (-(0.01 : ℝ)) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)))
    (c6 : CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔟 ^ (-(0.00175 : ℝ))) ≤ 0.001)
    (c7 : CP * 𝔪 ^ (-(0.00184 : ℝ)) ≤ 0.55 * 𝔪 ^ (-(0.001 : ℝ)))
    {l : ℕ} [NeZero l] {D : ℕ → RespData l} {t : ℕ → ℝ} {a b : ℕ} {vlo : ℝ} (hab : a ≤ b)
    (ht : ∀ i, a ≤ i → i < b → t i ≤ t (i + 1) ∧ t (i + 1) - t i ≤ 𝔪⁻¹) (htL : t b - t a ≤ L₁)
    (hD : ∀ i, a ≤ i → i ≤ b → TrInputs (D i) 𝔪 𝔟 CP CI Cb ϑ ∧ (D i).m = (D a).m ∧
      (D i).β = (D a).β * Real.exp (-(t i - t a)))
    (hdr : ∀ v ∈ insert 0 (dyadGrid vlo 1), ∀ i, a ≤ i → i ≤ b →
      passiveWidth (D i).β v ≤ 𝔪 ^ (0.002 : ℝ) → TrDrift D t a i 𝔪 CE v)
    (hcap : TrCaps (D a) 𝔟 H₀ H₁ H₂ 1 vlo) {i : ℕ} (hi : a ≤ i) (hib : i ≤ b) {q : ℝ}
    (hq1 : 0.55 ≤ q) (hq2 : 1.01 * Real.exp (-(0.78 * (t i - t a))) + 0.06 ≤ q) :
    TrCaps (D i) 𝔟 H₀ H₁ H₂ q vlo := by
  have c1' : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg c1'
  have hH₁1 : 1 ≤ H₁ := by nlinarith
  -- the facts at every node
  have hmono : ∀ r j, a ≤ r → r ≤ j → j ≤ b → t r ≤ t j := fun r j h1 h2 h3 =>
    caps_mono (fun k hk hk' => (ht k hk hk').1) h1 h2 h3
  have hN := fun r (h1 : a ≤ r) (h2 : r ≤ b) => caps_node hCP c1' c2 (hD r h1 h2).1
  have hW := fun r (h1 : a ≤ r) (h2 : r ≤ b) =>
    tr_ward (D r) (hN r h1 h2).1 CP (hD r h1 h2).1.2.2.2.2.2.2.2.1
  have hm : ∀ r, a ≤ r → r ≤ b → 0 < (D r).m := fun r h1 h2 => (hD r h1 h2).1.1
  have hβ : ∀ r, a ≤ r → r ≤ b → 0 < (D r).β := fun r h1 h2 => (hD r h1 h2).1.2.1
  have hmass : ∀ r, a ≤ r → r ≤ b → ∀ S : Finset (Site l), 0 ≤ ∑ x ∈ S, (D r).mass x :=
    fun r h1 h2 S => Finset.sum_nonneg fun x _ => ((hN r h1 h2).2.2.1 x).le
  have hββ : ∀ r j, a ≤ r → r ≤ j → j ≤ b → (D r).β = (D j).β * Real.exp (t j - t r) :=
    fun r j h1 h2 h3 => by
      rw [(hD r h1 (h2.trans h3)).2.2, (hD j (h1.trans h2) h3).2.2, mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have hρ : ∀ r j, a ≤ r → r ≤ j → j ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ S : Finset (Site l),
      ∑ x ∈ S, (D r).mass x ≤ 1.01 * Real.exp (t j - t r) * ∑ x ∈ S, (D j).mass x ∧
      trRho 𝔟 (∑ x ∈ S, (D r).mass x) ^ s ≤
        1.01 * Real.exp (s * (t j - t r)) * trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ s :=
    fun r j h1 h2 h3 s hs hs1 S =>
      caps_rho hB (by linarith [hmono r j h1 h2 h3]) hs hs1 (hm j (h1.trans h2) h3)
        (hβ j (h1.trans h2) h3)
        (((hD r h1 (h2.trans h3)).2.1).trans ((hD j (h1.trans h2) h3).2.1).symm)
        (hββ r j h1 h2 h3) (hN r h1 (h2.trans h3)).2.1 (hN j (h1.trans h2) h3).2.1 S
  have hrpos : ∀ h s : ℝ, 0 < trRho 𝔟 h ^ s := fun h s => Real.rpow_pos_of_pos
    (lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟0 _) (trRho_floor hB).1) _
  have hlow1 : 𝔪 ^ (-(0.001 : ℝ)) ≤ 𝔪 ^ (-(0.00084 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le c1' (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η, η = 𝔪 ^ (-(0.001 : ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos h𝔪0 _
  rw [← hη] at c4 c5 c7 hlow1
  have hlow : ∀ h s : ℝ, 0 ≤ s → s ≤ 0.14 → η ≤ trRho 𝔟 h ^ s := fun h s hs hs1 =>
    hlow1.trans (caps_low c1 hB hB2 hs hs1)
  -- the errors of the drift
  have herr : ∀ r, a ≤ r → r ≤ b →
      CE * (2 + CP) * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)) ≤ 0.001 * η :=
    fun r h1 h2 => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hN r h1 h2).2.2.2.2.1 (by linarith)) (by positivity)) c4
  have he0 : ∀ r, 0 ≤ Real.sqrt ((D r).J 0 / (D r).m) := fun r => Real.sqrt_nonneg _
  have hstep : ∀ j, j ≤ b → ∀ r, a ≤ r → r < j → t r ≤ t (r + 1) ∧ t (r + 1) - t r ≤ 𝔪⁻¹ :=
    fun j hj r h1 h2 => ht r h1 (by omega)
  have hw0 : ∀ r, passiveWidth (D r).β 0 = 1 := fun r => by simp [passiveWidth]
  have h1𝔪 : 1 ≤ 𝔪 ^ (0.002 : ℝ) := Real.one_le_rpow c1' (by norm_num)
  have hdr0 := fun j (h1 : a ≤ j) (h2 : j ≤ b) =>
    hdr 0 (Set.mem_insert _ _) j h1 h2 (by rw [hw0]; exact h1𝔪)
  simp only [TrDrift, hw0, lt_irrefl, ite_false, add_zero] at hdr0
  -- the first ratio
  have R1 : ∀ j, a ≤ j → j ≤ b → ∀ q : ℝ, 0.55 ≤ q →
      1.01 * Real.exp (-(0.78 * (t j - t a))) + 0.06 ≤ q → ∀ S : Finset (Site l),
      setSemiSq (D j) Finset.univ S (D j).C ≤
        q * H₀ * trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ (0.07 : ℝ) := by
    intro j hj hjb q hq1 hq2 S
    by_cases hρ1 : trRho 𝔟 (∑ x ∈ S, (D j).mass x) = 1
    · rw [hρ1, Real.one_rpow, mul_one]
      refine ((hW j hj hjb).2 _ _).trans ?_
      nlinarith
    obtain ⟨R, hR⟩ : ∃ R, R = trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ (0.07 : ℝ) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; exact hrpos _ _
    have hηR : η ≤ R := by rw [hR]; exact hlow _ _ (by norm_num) (by norm_num)
    have hτ0 : 0 ≤ t j - t a := by linarith [hmono a j le_rfl hj hjb]
    have hg := caps_grow (x := fun r => setSemiSq (D r) Finset.univ S (D r).C)
      (p := fun r => opNorm (gammaC (D r) (D r).C * gammaC (D r) (D r).C * restr S) +
        CE * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)))
      (e := 0.002 * R) hj (hstep j hjb) c3 (by positivity) (caps_nonneg _ _ _ _)
      (fun r h1 h2 => ?_) (fun r h1 h2 => ?_)
    · have h3 := (hcap S).1
      have h4 := (hρ a j le_rfl hj hjb 0.07 (by norm_num) (by norm_num) S).2
      rw [← hR] at h4 ⊢
      have h5 : setSemiSq (D a) Finset.univ S (D a).C ≤
          H₀ * (1.01 * Real.exp (0.07 * (t j - t a)) * R) := by
        refine h3.trans ?_
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left h4 (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-(0.87 * (t j - t a)))).le
      have e1 : Real.exp (-(0.87 * (t j - t a))) *
          (H₀ * (1.01 * Real.exp (0.07 * (t j - t a)) * R)) =
          H₀ * R * (1.01 * Real.exp (-(0.8 * (t j - t a)))) := by
        have : Real.exp (-(0.8 * (t j - t a))) =
            Real.exp (-(0.87 * (t j - t a))) * Real.exp (0.07 * (t j - t a)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [this]
        ring
      rw [e1] at h6
      have h7 := caps_decay (g := 0.8) (by norm_num) hτ0
      have hHR : 0 < H₀ * R := by positivity
      have h8 : H₀ * R * (1.01 * Real.exp (-(0.8 * (t j - t a))) + 0.06) ≤ H₀ * R * q :=
        mul_le_mul_of_nonneg_left (by linarith) hHR.le
      nlinarith
    · -- the square at width one
      have hrb : r ≤ b := by omega
      have h3 := (hN r h1 hrb).2.2.2.2.2.1 S
      have h4 : CP * CP * Real.sqrt (∑ x ∈ S, (D r).mass x) ≤ 0.001 * R := by
        have h5 := (hρ r j h1 h2.le hjb 0 le_rfl zero_le_one S).1
        have h6 : ∑ x ∈ S, (D r).mass x ≤
            1.01 * Real.exp L₁ * ∑ x ∈ S, (D j).mass x := by
          refine h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 ?_) (by norm_num)) (hmass j hj hjb S))
          linarith [hmono a r le_rfl h1 hrb, hmono j b hj hjb le_rfl]
        have h7 := caps_sqrt hB hρ1
        rw [← hR] at h7
        have h8 : Real.sqrt (∑ x ∈ S, (D r).mass x) ≤
            Real.sqrt (1.01 * Real.exp L₁) * (𝔟 ^ (-(0.00175 : ℝ)) * R) := by
          refine (Real.sqrt_le_sqrt h6).trans ?_
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _)
        calc CP * CP * Real.sqrt (∑ x ∈ S, (D r).mass x)
            ≤ CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * (𝔟 ^ (-(0.00175 : ℝ)) * R)) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔟 ^ (-(0.00175 : ℝ))) * R := by ring
          _ ≤ 0.001 * R := mul_le_mul_of_nonneg_right c6 hR0.le
      have h5 := herr r h1 hrb
      have h6 : 0 ≤ CE * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)) :=
        mul_nonneg hCE.le (mul_nonneg (by linarith) (he0 r))
      have h7 := mul_nonneg hCP.le h6
      change _ ≤ setSemiSq (D r) Finset.univ S (D r).C / 8 + 0.002 * R
      nlinarith
    · have h3 := (hdr0 r h1 (h2.trans hjb) S).1
      rw [(hN r h1 (h2.trans hjb)).2.2.2.1, (hN a le_rfl hab).2.2.2.1] at h3
      refine h3.trans (add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun s hs => ?_)) ?_)
      · obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hs
        rw [(hN s h4 (by omega)).2.2.2.1]
      · nlinarith
  -- the second ratio
  have R2 : ∀ j, a ≤ j → j ≤ b → ∀ q : ℝ,
      1.01 * Real.exp (-(0.78 * (t j - t a))) + 0.06 ≤ q → ∀ S : Finset (Site l),
      setSemiSq (D j) S S (D j).C ≤
        q * H₁ * trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := by
    intro j hj hjb q hq2 S
    obtain ⟨R, hR⟩ : ∃ R, R = trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; exact hrpos _ _
    have hηR : η ≤ R := by rw [hR]; exact hlow _ _ (by norm_num) (by norm_num)
    have hτ0 : 0 ≤ t j - t a := by linarith [hmono a j le_rfl hj hjb]
    have h3 := (hdr0 j hj hjb S).2
    rw [(hN j hj hjb).2.2.2.1, (hN a le_rfl hab).2.2.2.1] at h3
    have h4 := caps_step (g := 0.14) (A := 1.01 * (H₁ * R)) (P := 4.04 * H₀ ^ 2 * R)
      (e := 0.001 * R) hj (hstep j hjb) c3 (by norm_num) (by positivity) (by positivity)
      ?_ (fun r h1 h2 => ?_) h3
    · rw [← hR]
      have h7 := caps_decay (g := 1 - 0.14) (by norm_num) hτ0
      have hHR : 0 < H₁ * R := by positivity
      have h8 := mul_le_mul_of_nonneg_left h7 hHR.le
      have h9 : H₁ * R * (1.01 * Real.exp (-(0.78 * (t j - t a))) + 0.06) ≤ H₁ * R * q :=
        mul_le_mul_of_nonneg_left hq2 hHR.le
      have h10 : 4.04 * H₀ ^ 2 * R * (1.01 / (1 - 0.14)) ≤ 0.03 * (H₁ * R) := by
        have h11 := mul_le_mul_of_nonneg_right hH₁ hR0.le
        have h12 : (1.01 / (1 - 0.14) : ℝ) ≤ 1.2 := by norm_num
        have h13 : 0 ≤ 4.04 * H₀ ^ 2 * R := by positivity
        have h14 := mul_le_mul_of_nonneg_left h12 h13
        nlinarith
      have h11 : R ≤ H₁ * R := le_mul_of_one_le_left hR0.le hH₁1
      nlinarith
    · have h5 := (hcap S).2.1
      have h6 := (hρ a j le_rfl hj hjb 0.14 (by norm_num) (by norm_num) S).2
      rw [← hR] at h6
      refine h5.trans ((mul_le_mul_of_nonneg_left h6 (by linarith)).trans_eq (by ring))
    · have hrb : r ≤ b := by omega
      have hτr : 0 ≤ t r - t a := by linarith [hmono a r le_rfl h1 hrb]
      rw [(hN r h1 hrb).2.2.2.1, (hN r h1 hrb).2.2.2.2.2.2 S]
      have h5 := R1 r h1 hrb 2 (by norm_num) (caps_factor hτr).1 S
      have h6 := pow_le_pow_left₀ (caps_nonneg _ _ _ _) h5 2
      have h7 := (hρ r j h1 h2.le hjb 0.14 (by norm_num) (by norm_num) S).2
      rw [← hR] at h7
      have e1 : (trRho 𝔟 (∑ x ∈ S, (D r).mass x) ^ (0.07 : ℝ)) ^ 2 =
          trRho 𝔟 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (lt_of_lt_of_le
          (Real.rpow_pos_of_pos h𝔟0 _) (trRho_floor hB).1).le]
        norm_num
      have h8 : setSemiSq (D r) Finset.univ S (D r).C ^ 2 ≤
          4.04 * H₀ ^ 2 * R * Real.exp (0.14 * (t j - t r)) := by
        refine h6.trans ?_
        rw [mul_pow, e1]
        refine (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans_eq ?_
        ring
      have h9 := (hW r h1 hrb).2 S S
      have h10 := herr r h1 hrb
      have h11 : 0 ≤ CE * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)) :=
        mul_nonneg hCE.le (mul_nonneg (by linarith) (he0 r))
      have h12 := mul_nonneg hCP.le h11
      have h13 := mul_le_of_le_one_right h11 h9
      have h14 : CE * Real.sqrt ((D r).J 0 / (D r).m) ≤
          CE * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (he0 r) (by linarith)) hCE.le
      nlinarith
  -- the third ratio
  have R3 : ∀ v ∈ dyadGrid vlo 1, ∀ j, a ≤ j → j ≤ b → ∀ q : ℝ, 0.55 ≤ q →
      1.01 * Real.exp (-(0.78 * (t j - t a))) + 0.06 ≤ q → ∀ S : Finset (Site l),
      setSemiSq (D j) S S (passiveC (D j).C (passiveWidth (D j).β v)) ≤
        q * H₂ * passiveWidth (D j).β v ^ (-(0.08 : ℝ)) *
          trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := by
    intro v hv
    have hv0 : 0 < v := by
      obtain ⟨k, rfl, -, -⟩ := hv
      positivity
    have hwd := fun r j (h1 : a ≤ r) (h2 : r ≤ j) (h3 : j ≤ b) =>
      caps_width hv0 (hβ j (h1.trans h2) h3) (by linarith [hmono r j h1 h2 h3])
        (hββ r j h1 h2 h3)
    have hw1 : ∀ r, a ≤ r → r ≤ b → 1 ≤ passiveWidth (D r).β v := fun r h1 h2 =>
      (hwd r r h1 le_rfl h2).1
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hjb q hq1 hq2 S
      have hτ0 : 0 ≤ t j - t a := by linarith [hmono a j le_rfl hj hjb]
      obtain ⟨w, hw⟩ : ∃ w, w = passiveWidth (D j).β v := ⟨_, rfl⟩
      have hwj : 1 ≤ w := by rw [hw]; exact hw1 j hj hjb
      have hwpos : 0 < w := by linarith
      obtain ⟨R, hR⟩ : ∃ R, R = trRho 𝔟 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := ⟨_, rfl⟩
      have hR0 : 0 < R := by rw [hR]; exact hrpos _ _
      obtain ⟨B, hBdef⟩ : ∃ B, B = w ^ (-(0.08 : ℝ)) := ⟨_, rfl⟩
      have hB0 : 0 < B := by rw [hBdef]; exact Real.rpow_pos_of_pos hwpos _
      rcases lt_or_ge (𝔪 ^ (0.002 : ℝ)) w with hcut | hcut
      · -- beyond the cutoff: the unrestricted bound
        refine ((hW j hj hjb).1 _ (hw1 j hj hjb) S S).trans ?_
        rw [← hw, ← hR, ← hBdef]
        have h1 : w ^ (-(0.92 : ℝ)) ≤ 𝔪 ^ (-(0.00184 : ℝ)) := by
          refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hcut.le
            (by norm_num)).trans_eq ?_
          rw [← Real.rpow_mul h𝔪0.le]
          norm_num
        have h2 : CP / w = CP * w ^ (-(0.92 : ℝ)) * B := by
          rw [hBdef, mul_assoc, ← Real.rpow_add hwpos, show -(0.92 : ℝ) + -0.08 = -1 by norm_num,
            Real.rpow_neg_one, div_eq_mul_inv]
        have h3 : η ≤ R := by
          rw [hR]; exact hlow _ _ (by norm_num) le_rfl
        have h4 : CP * w ^ (-(0.92 : ℝ)) ≤ q * H₂ * R := by
          have h5 := mul_le_mul_of_nonneg_left h1 hCP.le
          have h6 : 0.55 * 1 ≤ q * H₂ := mul_le_mul hq1 hH₂1 zero_le_one (by linarith)
          have h7 := mul_le_mul_of_nonneg_right h6 hR0.le
          linarith
        rw [h2]
        refine (mul_le_mul_of_nonneg_right h4 hB0.le).trans_eq (by ring)
      rcases lt_or_ge (passiveWidth (D a).β v) L₂ with hsmall | hlarge
      · -- a bounded width: (21.6) and the second ratio
        obtain ⟨hTm, hTβ, hTroot, hTL, -⟩ := (hD j hj hjb).1
        have hy : ∀ x, 0 < (D j).y x := fun x => by
          have := (abs_le.1 ((hN j hj hjb).2.1 x)).1
          linarith
        have h1 := tr_width (D j) hTm hTβ hy hTroot hTL S _ (hw1 j hj hjb)
        have h2 := R2 j hj hjb 2 (caps_factor hτ0).1 S
        rw [← hR] at h2
        rw [← hw] at h1 ⊢
        rw [← hR, ← hBdef]
        obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp L₁ * L₂ := ⟨_, rfl⟩
        have h3 : w ≤ Z := by
          rw [hw, hZ]
          refine (hwd a j le_rfl hj hjb).2.2.1.trans (mul_le_mul (Real.exp_le_exp.2 ?_)
            hsmall.le (by linarith [hw1 a le_rfl hab]) (Real.exp_pos _).le)
          linarith [hmono j b hj hjb le_rfl]
        have h4 : w ^ 2 ≤ Z ^ 3 * B := by
          have h5 : w * B ≥ 1 := by
            rw [hBdef]
            nth_rewrite 1 [← Real.rpow_one w]
            rw [← Real.rpow_add hwpos]
            exact Real.one_le_rpow hwj (by norm_num)
          have h6 : w ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hwpos.le h3 3
          have h7 := mul_le_mul_of_nonneg_right h6 hB0.le
          nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg w)]
        rw [← hZ] at hH₂
        have h5 : w ^ 2 * (2 * H₁ * R) ≤ Z ^ 3 * B * (2 * H₁ * R) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        have h6 : 4 * H₁ * Z ^ 3 * (B * R) ≤ H₂ * (B * R) :=
          mul_le_mul_of_nonneg_right hH₂ (by positivity)
        have h7 : 0.55 * (H₂ * (B * R)) ≤ q * (H₂ * (B * R)) :=
          mul_le_mul_of_nonneg_right hq1 (by positivity)
        have h8 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)
        have h9 : 0 ≤ H₂ * (B * R) := by positivity
        nlinarith
      -- large widths up to the cutoff: the drift and (21.10)
      have h3 := (hdr v (Set.mem_insert_of_mem _ hv) j hj hjb (hw ▸ hcut) S).2
      simp only [hv0, ite_true] at h3
      obtain ⟨K, hK⟩ : ∃ K, K = H₂ * B * R := ⟨_, rfl⟩
      have hK0 : 0 < K := by rw [hK]; positivity
      have hηK : η ≤ K := by
        have h4 : 𝔪 ^ (-(0.00016 : ℝ)) ≤ B := by
          rw [hBdef]
          refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hwpos hcut (by norm_num))
          rw [← Real.rpow_mul h𝔪0.le]
          norm_num
        have h5 : 𝔪 ^ (-(0.00084 : ℝ)) ≤ R := by
          rw [hR]; exact caps_low c1 hB hB2 (by norm_num) le_rfl
        have h6 : η ≤ 𝔪 ^ (-(0.00016 : ℝ)) * 𝔪 ^ (-(0.00084 : ℝ)) := by
          rw [hη, ← Real.rpow_add h𝔪0]
          exact Real.rpow_le_rpow_of_exponent_le c1' (by norm_num)
        have h7 := mul_le_mul h4 h5 (Real.rpow_pos_of_pos h𝔪0 _).le hB0.le
        have h8 : B * R ≤ H₂ * (B * R) := le_mul_of_one_le_left (by positivity) hH₂1
        rw [hK, mul_assoc]
        linarith
      have hratio : ∀ r, a ≤ r → r ≤ j → H₂ * passiveWidth (D r).β v ^ (-(0.08 : ℝ)) *
          trRho 𝔟 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) ≤
          1.01 * K * Real.exp (0.22 * (t j - t r)) := fun r h1 h2 => by
        have h4 := (hwd r j h1 h2 hjb).2.2.2
        have h5 := (hρ r j h1 h2 hjb 0.14 (by norm_num) (by norm_num) S).2
        rw [← hw, ← hBdef] at h4
        rw [← hR] at h5
        have h6 := mul_le_mul h4 h5 (hrpos _ _).le (by positivity)
        have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ H₂)
        rw [mul_assoc]
        refine h7.trans_eq ?_
        rw [show 0.22 * (t j - t r) = 0.08 * (t j - t r) + 0.14 * (t j - t r) by ring,
          Real.exp_add, hK]
        ring
      have hL20 : 0 < L₂ := by linarith
      have h4 := caps_step (g := 0.22) (A := 1.01 * K) (P := 0.0303 * K)
        (e := 0.001 * K) hj (hstep j hjb) c3 (by norm_num) (by positivity) (by positivity)
        ?_ (fun r h1 h2 => ?_) h3
      · rw [← hw, ← hBdef, ← hR]
        have h9 : K * (1.01 * Real.exp (-(0.78 * (t j - t a))) + 0.06) ≤ K * q :=
          mul_le_mul_of_nonneg_left hq2 hK0.le
        have e1 : (1 - 0.22 : ℝ) = 0.78 := by norm_num
        rw [e1] at h4
        have h12 : (1.01 / 0.78 : ℝ) ≤ 1.3 := by norm_num
        have h14 := mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ 0.0303 * K)
        have e2 : q * H₂ * B * R = K * q := by rw [hK]; ring
        rw [e2, hw]
        nlinarith
      · refine ((hcap S).2.2 v hv).trans ?_
        rw [one_mul]
        exact hratio a le_rfl hj
      · -- one step
        have hrb : r ≤ b := by omega
        have hτr : 0 ≤ t r - t a := by linarith [hmono a r le_rfl h1 hrb]
        have hdouble := ih r h2 h1 hrb 2 (by norm_num) (caps_factor hτr).1
        have h5 := hsq H₂ 𝔟 _ hH₂1 hB (hw1 r h1 hrb) l (D r) (hN r h1 hrb).1
          (hD r h1 hrb).1.2.2.2.2.2.2.2.1 hdouble S
        have h6 := hdouble S
        have h7 := hratio r h1 h2.le
        have h8 := (hW r h1 hrb).1 _ (hw1 r h1 hrb) S S
        have h9 := herr r h1 hrb
        obtain ⟨u, hu⟩ : ∃ u, u = passiveWidth (D r).β v := ⟨_, rfl⟩
        have hu1 : 1 ≤ u := by rw [hu]; exact hw1 r h1 hrb
        have hu0 : 0 < u := by linarith
        have huL : L₂ ≤ u := by rw [hu]; exact hlarge.trans (hwd a r le_rfl h1 hrb).2.1
        rw [← hu] at h5 h6 h7 h8 ⊢
        obtain ⟨Dr, hDr⟩ : ∃ Dr, Dr = H₂ * u ^ (-(0.08 : ℝ)) *
          trRho 𝔟 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) := ⟨_, rfl⟩
        have hDr0 : 0 < Dr := by
          rw [hDr]
          exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hu0 _)) (hrpos _ _)
        have e6 : 2 * H₂ * u ^ (-(0.08 : ℝ)) * trRho 𝔟 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) =
            2 * Dr := by rw [hDr]; ring
        rw [e6] at h6
        rw [← hDr] at h5 h7
        obtain ⟨z, hz⟩ : ∃ z, z = setSemiSq (D r) S S (passiveC (D r).C u) := ⟨_, rfl⟩
        have hz0 : 0 ≤ z := by rw [hz]; exact caps_nonneg _ _ _ _
        rw [← hz] at h6 h8 ⊢
        obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = L₂ ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
        have hΛ0 : 0 < Λ := by rw [hΛ]; exact Real.rpow_pos_of_pos hL20 _
        have huΛ : u ^ (-(1 / 2 : ℝ)) ≤ Λ := by
          rw [hΛ]; exact Real.rpow_le_rpow_of_nonpos hL20 huL (by norm_num)
        have hu2 : u⁻¹ ≤ Λ := by
          refine le_trans ?_ huΛ
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        rw [← hΛ] at hL₂'
        have h10 : C * Dr / u ≤ C * Dr * Λ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hu2 (by positivity)
        have h11 : CE * (u ^ (-(1 / 2 : ℝ)) * z) ≤ CE * (Λ * (2 * Dr)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul huΛ h6 hz0 hΛ0.le) hCE.le
        have hzP : z ≤ CP := h8.trans (div_le_self hCP.le hu1)
        obtain ⟨ε, hε⟩ : ∃ ε, ε = (1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m) :=
          ⟨_, rfl⟩
        have hε0 : 0 ≤ ε := by rw [hε]; exact mul_nonneg (by linarith) (he0 r)
        have h12 : Real.sqrt ((D r).J 0 / (D r).m) ≤ ε := by
          rw [hε]; exact le_mul_of_one_le_left (he0 r) (by linarith)
        rw [← hε] at h9 ⊢
        have h13 : CE * (ε * z) ≤ CE * (ε * CP) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzP hε0) hCE.le
        have h14 := mul_le_mul_of_nonneg_left h12 hCE.le
        have h15 : 0 ≤ CE * ε := mul_nonneg hCE.le hε0
        have h16 : (C + 2 * CE) * Λ * Dr ≤ 0.03 * Dr := mul_le_mul_of_nonneg_right hL₂' hDr0.le
        nlinarith
  refine fun S => ⟨R1 i hi hib q hq1 hq2 S, R2 i hi hib q hq2 S, fun v hv => ?_⟩
  exact R3 v hv i hi hib q hq1 hq2 S

/-- A negative power beats a constant: `K𝔪^{−s} ≤ e` for large `𝔪`. -/
private theorem caps_ev (K : ℝ) {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, K * 𝔪 ^ (-s) ≤ e := by
  have h := (tendsto_rpow_neg_atTop hs).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds he)

/-- The scale conditions of the ratios hold for large `𝔪`, with the threshold after `C_P`, `C_E`,
`L₁` and the exponents `u = ϑ/A_b`, `v = .00175/A_b`. -/
private theorem caps_scale (CP CE L₁ : ℝ) {u v : ℝ} (hCP : 0 < CP) (hCE : 0 < CE) (hu : 0 < u)
    (hv : 0 < v) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → 2 ≤ 𝔪 ∧ 𝔪 ^ (-u) ≤ 0.002 ∧ Real.exp 𝔪⁻¹ ≤ 1.01 ∧
      CE * (2 + CP) * ((1 + Real.log 𝔪) * 𝔪 ^ (-(0.0345 : ℝ))) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)) ∧
      CE * 𝔪 ^ (-(0.01 : ℝ)) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)) ∧
      CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔪 ^ (-v)) ≤ 0.001 ∧
      CP * 𝔪 ^ (-(0.00184 : ℝ)) ≤ 0.55 * 𝔪 ^ (-(0.001 : ℝ)) := by
  have hexp : ∀ᶠ 𝔪 : ℝ in Filter.atTop, Real.exp 𝔪⁻¹ ≤ 1.01 := by
    have h := (Real.continuous_exp.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Real.exp_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨𝔪₀, h⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (2 : ℝ)).and
    ((caps_ev 1 hu (by norm_num : (0 : ℝ) < 0.002)).and (hexp.and
    ((caps_ev (CE * (2 + CP) * 101) (by norm_num : (0 : ℝ) < 0.0235)
      (by norm_num : (0 : ℝ) < 0.001)).and
    ((caps_ev CE (by norm_num : (0 : ℝ) < 0.009) (by norm_num : (0 : ℝ) < 0.001)).and
    ((caps_ev (CP * CP * Real.sqrt (1.01 * Real.exp L₁)) hv (by norm_num : (0 : ℝ) < 0.001)).and
    (caps_ev CP (by norm_num : (0 : ℝ) < 0.00084) (by norm_num : (0 : ℝ) < 0.55))))))))
  refine ⟨𝔪₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h 𝔪 h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have h1' : 1 ≤ 𝔪 := by linarith
  have split : ∀ s s' : ℝ, 𝔪 ^ (-(s + s')) = 𝔪 ^ (-s) * 𝔪 ^ (-s') := fun s s' => by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  refine ⟨h1, by rwa [one_mul] at h2, h3, ?_, ?_, by rwa [← mul_assoc], ?_⟩
  · have hlog : 1 + Real.log 𝔪 ≤ 101 * 𝔪 ^ (0.01 : ℝ) := by
      have h8 := Real.log_le_rpow_div h0.le (by norm_num : (0 : ℝ) < 0.01)
      have h9 : 1 ≤ 𝔪 ^ (0.01 : ℝ) := Real.one_le_rpow h1' (by norm_num)
      have h10 : 𝔪 ^ (0.01 : ℝ) / 0.01 = 100 * 𝔪 ^ (0.01 : ℝ) := by ring
      linarith
    have h8 : 0 < 𝔪 ^ (-(0.0345 : ℝ)) := Real.rpow_pos_of_pos h0 _
    have e1 : 𝔪 ^ (0.01 : ℝ) * 𝔪 ^ (-(0.0345 : ℝ)) =
        𝔪 ^ (-(0.0235 : ℝ)) * 𝔪 ^ (-(0.001 : ℝ)) := by
      rw [← Real.rpow_add h0, ← Real.rpow_add h0]
      norm_num
    calc CE * (2 + CP) * ((1 + Real.log 𝔪) * 𝔪 ^ (-(0.0345 : ℝ)))
        ≤ CE * (2 + CP) * (101 * 𝔪 ^ (0.01 : ℝ) * 𝔪 ^ (-(0.0345 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog h8.le) (by positivity)
      _ = CE * (2 + CP) * 101 * 𝔪 ^ (-(0.0235 : ℝ)) * 𝔪 ^ (-(0.001 : ℝ)) := by
          rw [mul_assoc 101, e1]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h0.le _)
  · rw [show (0.01 : ℝ) = 0.009 + 0.001 by norm_num, split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg h0.le _)
  · rw [show (0.00184 : ℝ) = 0.00084 + 0.001 by norm_num, split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg h0.le _)

/-- The ratios on one stage with the floor of `ρ` on base `𝔟`; the drift is a hypothesis. -/
theorem caps_ratios (Ab CP CI Cb CE L₁ ϑ Hs : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP) (hCE : 0 < CE)
    (hL₁ : 0 < L₁) (hϑ : 0 < ϑ) :
    ∃ H₀ H₁ H₂ 𝔪₀ : ℝ, Hs ≤ H₀ ∧ Hs ≤ H₁ ∧ Hs ≤ H₂ ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (D : ℕ → RespData l) (t : ℕ → ℝ) (a b : ℕ) (vlo : ℝ), a ≤ b → 0 < vlo →
    (∀ i, a ≤ i → i < b → t i ≤ t (i + 1) ∧ t (i + 1) - t i ≤ 𝔪⁻¹) → t b - t a ≤ L₁ →
    (∀ i, a ≤ i → i ≤ b → TrInputs (D i) 𝔪 𝔟 CP CI Cb ϑ ∧ (D i).m = (D a).m ∧
      (D i).β = (D a).β * Real.exp (-(t i - t a)) ∧ (D i).β ≤ 𝔪 ^ (-(1 / 2 : ℝ))) →
    (∀ v ∈ insert 0 (dyadGrid vlo 1), ∀ i, a ≤ i → i ≤ b →
      passiveWidth (D i).β v ≤ 𝔪 ^ (0.002 : ℝ) → TrDrift D t a i 𝔪 CE v) →
    TrCaps (D a) 𝔟 H₀ H₁ H₂ 1 vlo →
    (∀ i, a ≤ i → i ≤ b → TrCaps (D i) 𝔟 H₀ H₁ H₂ 2 vlo) ∧
      ∀ i, a ≤ i → i ≤ b → 1 ≤ t i - t a → TrCaps (D i) 𝔟 H₀ H₁ H₂ 0.55 vlo := by
  obtain ⟨C, hC, hsq⟩ := tr_square CP hCP
  -- `H₀`, then `H₁`, then `L₂`, then `H₂`
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : ℝ, H₀ = max 2 Hs := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = max (200 * H₀ ^ 2) Hs := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂, hL₂'⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    (caps_ev (C + 2 * CE) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 0.03))).exists
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : ℝ, H₂ = max (max 1 Hs) (4 * H₁ * (Real.exp L₁ * L₂) ^ 3) := ⟨_, rfl⟩
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨𝔪₀, hscale⟩ := caps_scale CP CE L₁ hCP hCE (div_pos hϑ hAb0)
    (div_pos (by norm_num : (0 : ℝ) < 0.00175) hAb0)
  refine ⟨H₀, H₁, H₂, 𝔪₀, by rw [hH₀]; exact le_max_right _ _, by rw [hH₁]; exact le_max_right _ _,
    by rw [hH₂]; exact (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ D t a b vlo hab _ ht htL hD hdr hcap
  have _ := hL₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hscale 𝔪 h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hB : 1 ≤ 𝔟 := caps_base hAb0 h𝔟 (by linarith) h𝔪𝔟
  have c2' : 𝔟 ^ (-ϑ) ≤ 0.002 := (caps_pow hAb0 h𝔟 h𝔪0 h𝔪𝔟 hϑ.le).trans c2
  have c6' : CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔟 ^ (-(0.00175 : ℝ))) ≤ 0.001 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (caps_pow hAb0 h𝔟 h𝔪0 h𝔪𝔟 (by norm_num)) (Real.sqrt_nonneg _))
      (mul_nonneg hCP.le hCP.le)) c6
  have key : ∀ i, a ≤ i → i ≤ b → ∀ q : ℝ, 0.55 ≤ q →
      1.01 * Real.exp (-(0.78 * (t i - t a))) + 0.06 ≤ q → TrCaps (D i) 𝔟 H₀ H₁ H₂ q vlo :=
    fun i h1 h2 q hq1 hq2 => caps_stage hCP hCE hC hL₂ hL₂'
      (by rw [hH₀]; exact le_max_left _ _) (by rw [hH₁]; exact le_max_left _ _)
      (by rw [hH₂]; exact le_max_right _ _)
      (by rw [hH₂]; exact (le_max_left _ _).trans (le_max_left _ _)) hsq hB h𝔟2 c1 c2' c3 c4 c5
      c6' c7 hab ht htL (fun i h1 h2 => ⟨(hD i h1 h2).1, (hD i h1 h2).2.1, (hD i h1 h2).2.2.1⟩)
      hdr hcap h1 h2 hq1 hq2
  have hτ : ∀ i, a ≤ i → i ≤ b → 0 ≤ t i - t a := fun i h1 h2 => by
    linarith [caps_mono (fun k hk hk' => (ht k hk hk').1) le_rfl h1 h2]
  exact ⟨fun i h1 h2 => key i h1 h2 2 (by norm_num) (caps_factor (hτ i h1 h2)).1,
    fun i h1 h2 h3 => key i h1 h2 0.55 le_rfl ((caps_factor (hτ i h1 h2)).2 h3)⟩

/-! ### The set bounds from the caps -/

/-- `𝒩_{F,S}(N_ω)² ≤ 𝒩_{F,S}(C_ω)²`, since `|N_ω| ≤ |C_ω|` entrywise. -/
private theorem caps_N_le (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) (F S : Finset (Site l)) :
    setSemiSq d F S (passiveN d.C w) ≤ setSemiSq d F S (passiveC d.C w) := by
  refine setSemiSq_mono_entry d hm hβ hy F S fun x z => ?_
  rw [(caps_entries d hroot hL w hw).2.1 x z, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

/-- The resolvents at two shifts commute. -/
private theorem caps_comm (A : Matrix (Site l) (Site l) ℂ) (s t : ℝ) :
    Commute (A - (Complex.I * (s : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))
      (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) :=
  ((Commute.refl A).sub_right ((Commute.one_right A).smul_right _)).sub_left
    (((Commute.one_left A).smul_left _).sub_right
      (((Commute.one_left (1 : Matrix (Site l) (Site l) ℂ)).smul_left _).smul_right _))

/-- An invertible matrix commutes through: `M⁻¹N = NM⁻¹` when `MN = NM`. -/
private theorem caps_comm_left {M N : Matrix (Site l) (Site l) ℂ} (h : Commute M N)
    (hM : IsUnit M.det) : Commute M⁻¹ N := by
  have h1 : M⁻¹ * (M * N) * M⁻¹ = M⁻¹ * (N * M) * M⁻¹ := by rw [h.eq]
  rw [← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM, Matrix.one_mul] at h1
  rw [← Matrix.mul_assoc M⁻¹ N, Matrix.mul_assoc (M⁻¹ * N), mul_nonsing_inv _ hM,
    Matrix.mul_one] at h1
  exact h1.symm

open scoped ComplexOrder in
/-- `2N_{ω'} − N_ω ⪰ 0` for `ω ≤ ω' ≤ 2ω`, by the multiplier `ω/(λ² + ω²)`. -/
private theorem caps_pos (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w w' : ℝ) (hw : 0 < w) (h1 : w ≤ w') (h2 : w' ≤ 2 * w) :
    (passiveN d.C w).PosSemidef ∧
      (((2 : ℝ) : ℂ) • passiveN d.C w' - passiveN d.C w).PosSemidef := by
  have hw' : 0 < w' := lt_of_lt_of_le hw h1
  obtain ⟨hPw, hNw, -⟩ := caps_passive d hroot hL w hw
  obtain ⟨hPw', hNw', -⟩ := caps_passive d hroot hL w' hw'
  obtain ⟨hAh, -⟩ := caps_herm d hL
  set A := (realL d).map Complex.ofReal with hA
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  set R' := A - (Complex.I * (w' : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR'
  have hu : IsUnit R.det := caps_isUnit hAh hw.ne'
  have hu' : IsUnit R'.det := caps_isUnit hAh hw'.ne'
  set P := passiveC d.C w with hP
  set P' := passiveC d.C w' with hP'
  constructor
  · rw [hNw]
    exact (posSemidef_self_mul_conjTranspose P).smul (by exact_mod_cast hw.le)
  have hcomm : Commute R R' := caps_comm A w w'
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
    rw [caps_adj hAh]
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
    rw [hPw, hPw', Matrix.mul_assoc, (caps_comm_left hcomm.symm hu').eq,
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
private theorem caps_dyad {v : ℝ} (hv : 0 < v) :
    ∃ k : ℤ, v ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 2 * v := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow hv (one_lt_two (α := ℝ))
  refine ⟨n + 1, h2, ?_⟩
  rw [zpow_add_one₀ two_ne_zero, mul_comm (2 : ℝ) v]
  exact mul_lt_mul_of_pos_right h1 two_pos

/-- (28.4) [low:M:4] at base `𝔟` from the caps. -/
theorem caps_sets (Ab CP CI Cb ϑ H₀ H₁ H₂ : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP) (hϑ : 0 < ϑ)
    (hH₀ : 1 ≤ H₀) (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) : ∃ C₁ 𝔪₀ : ℝ, 0 < C₁ ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), TrInputs d 𝔪 𝔟 CP CI Cb ϑ →
    d.β ≤ 𝔪 ^ (-(1 / 2 : ℝ)) → ∀ vlo : ℝ, 0 < vlo → vlo ≤ d.β →
    TrCaps d 𝔟 H₀ H₁ H₂ 2 vlo → TrSets d 𝔟 C₁ := by
  have _ := hH₀
  have h2b : (0 : ℝ) < 2 ^ (0.08 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hA1 : (0 : ℝ) ≤ 8 * 2 ^ (0.08 : ℝ) * H₁ :=
    mul_nonneg (mul_nonneg (by norm_num) h2b.le) (by linarith)
  refine ⟨CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂, max (2 ^ (Ab / ϑ)) 8, by linarith,
    fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ d hd hβ2 vlo hvlo hvlo' hcaps S w hw => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  have h𝔪8 : 8 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟1 : 1 ≤ 𝔟 := caps_base hAb0 h𝔟 h𝔪1 h𝔪𝔟
  have hw0 : 0 < w := by linarith
  obtain ⟨hm, hβ, hroot, hL, -, hy1, -, hp, -⟩ := hd
  have hy := caps_y hAb0 hϑ h𝔟 ((le_max_left _ _).trans h𝔪) h𝔪𝔟 hy1
  have hc := caps_mass d hm hβ hy
  have hward : ∀ u : ℝ, 1 ≤ u → ∀ F G : Finset (Site l),
      setSemiSq d F G (passiveC d.C u) ≤ CP / u := fun u hu F G => by
    have hu0 : 0 < u := by linarith
    refine caps_schur d hm hc _ (caps_entries d hroot hL u hu0).1 (div_nonneg hCP.le hu0.le)
      (caps_row d hm hc hroot hL hp hu) F G
  set r := trRho 𝔟 (∑ x ∈ S, d.mass x) with hr
  have hfloor := trRho_floor (h := ∑ x ∈ S, d.mass x) h𝔟1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟 _) hfloor.1
  have hr14 : 0 ≤ r ^ (0.14 : ℝ) := Real.rpow_nonneg hr0.le _
  have hw8 : 0 ≤ w ^ (-(0.08 : ℝ)) := Real.rpow_nonneg hw0.le _
  have hNP : setSemiSq d S S (passiveN d.C w) ≤ setSemiSq d S S (passiveC d.C w) :=
    caps_N_le d hm hβ hy hroot hL w hw0 S S
  have hgoal : ∀ K : ℝ, K ≤ CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂ →
      setSemiSq d S S (passiveN d.C w) ≤ K * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) →
      setSemiSq d S S (passiveN d.C w) ≤
        (CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂) * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) :=
    fun K hK h => h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hw8) hr14)
  obtain ⟨-, hcap1, hcap2⟩ := hcaps S
  by_cases hbig : 𝔪 ^ (0.002 : ℝ) ≤ w
  · -- above the cutoff: the Ward bound
    refine hgoal CP (by linarith) (hNP.trans ((hward w hw S S).trans ?_))
    have h1 : w ^ (-(0.92 : ℝ)) ≤ r ^ (0.14 : ℝ) := by
      have h2 : w ^ (-(0.92 : ℝ)) ≤ (𝔪 ^ (0.002 : ℝ)) ^ (-(0.92 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hbig (by norm_num)
      have h3 : (𝔪 ^ (0.002 : ℝ)) ^ (-(0.92 : ℝ)) ≤ 𝔪 ^ (-(0.00084 : ℝ)) := by
        rw [← Real.rpow_mul h𝔪0.le]
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      exact (h2.trans h3).trans (caps_low (by linarith) h𝔟1 h𝔟2 (by norm_num) le_rfl)
    have e : CP / w = CP * w ^ (-(0.08 : ℝ)) * w ^ (-(0.92 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hw0,
        show -(0.08 : ℝ) + -(0.92) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hCP.le hw8)
  push Not at hbig
  by_cases hsmall : d.β * (w - 1) < vlo
  · -- below the grid: (21.6) [tr:width] from `ω = 1`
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
          mul_le_mul h4 hcap1 (caps_nonneg _ _ _ _) (by norm_num)
      _ = 8 * (H₁ * r ^ (0.14 : ℝ)) * 1 := by ring
      _ ≤ 8 * (H₁ * r ^ (0.14 : ℝ)) * (2 ^ (0.08 : ℝ) * w ^ (-(0.08 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) h5)
      _ = _ := by ring
  · -- on the grid: positive order between comparable widths
    push Not at hsmall
    set v := d.β * (w - 1) with hv
    have hv0 : 0 < v := lt_of_lt_of_le hvlo hsmall
    obtain ⟨k, hk1, hk2⟩ := caps_dyad hv0
    set v' := (2 : ℝ) ^ k with hv'
    have hv'1 : v' ≤ 1 := by
      have h1 : v ≤ 𝔪 ^ (-(1 / 2 : ℝ)) * 𝔪 ^ (0.002 : ℝ) := by
        refine mul_le_mul hβ2 (by linarith) (by linarith) (Real.rpow_nonneg h𝔪0.le _)
      have h2 : 𝔪 ^ (-(1 / 2 : ℝ)) * 𝔪 ^ (0.002 : ℝ) ≤ 1 / 2 := by
        rw [← Real.rpow_add h𝔪0]
        have h3 : 𝔪 ^ (-(1 / 2 : ℝ) + 0.002) ≤ (8 : ℝ) ^ (-(1 / 3 : ℝ)) :=
          (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)).trans
            (Real.rpow_le_rpow_of_nonpos (by norm_num) h𝔪8 (by norm_num))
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
    obtain ⟨hpsd, hdiff⟩ := caps_pos d hroot hL w w' hw0 hww' hw'2
    refine hgoal (8 * H₂) (by linarith) ?_
    have h1 := setSemiSq_mono_pos d hm hβ hy S hpsd hdiff
    have h2 := caps_smul d S S ((2 : ℝ) : ℂ) (passiveN d.C w')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_two] at h2
    have h3 := caps_N_le d hm hβ hy hroot hL w' hw'0 S S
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

end Anderson2D.ShortPath
