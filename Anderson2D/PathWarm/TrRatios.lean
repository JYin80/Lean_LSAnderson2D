module

public import Anderson2D.PathWarm.TrSets
public import Anderson2D.PathWarm.TrWidth
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.PathWarm.Free
public import Anderson2D.PathWarm.TsNode
public import Anderson2D.PathWarm.TsCells
public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.Scalar
public import Anderson2D.Stage.ScalarNode
public import Anderson2D.Stage.StepBundle
public import Anderson2D.Stage.CellsJoin
public import Anderson2D.Return.JumpRest
public import Anderson2D.Return.CommonJumpRank
public import Anderson2D.Evol.ComparisonStep
public import Anderson2D.Evol.Passive
public import Anderson2D.PathWarm.TrDriftProb
public import Anderson2D.PathWarm.TsClean
public import Anderson2D.Stage.SmoothWindow

/-!
# The ratios along a stage

(21.9) [tr:ratios], (21.10) [tr:square] and the first contact of §21.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### The resolvents `(A − it)⁻¹` of a Hermitian `A` -/

/-- `‖(A − it)v‖² = ‖Av‖² + t²‖v‖²` for a Hermitian `A`. -/
private theorem trRatios_shift_sq {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ)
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
private theorem trRatios_isUnit {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) {t : ℝ}
    (ht : t ≠ 0) : IsUnit (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := trRatios_shift_sq hA t v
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
private theorem trRatios_adj {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))ᴴ =
      A - (Complex.I * ((-t : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq]
  congr 2
  simp [Complex.conj_ofReal]

/-! ### The passive matrices at `C⁻¹ = L − i` -/

/-- The complex form of a real symmetric `L` is Hermitian and symmetric. -/
private theorem trRatios_herm (d : RespData l) (hL : (realL d).IsSymm) :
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
private theorem trRatios_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    passiveC d.C w = ((realL d).map Complex.ofReal -
        (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧
      passiveN d.C w = (w : ℂ) • (passiveC d.C w * (passiveC d.C w)ᴴ) ∧
      (passiveC d.C w)ᵀ = passiveC d.C w := by
  set A := (realL d).map Complex.ofReal with hA
  obtain ⟨hAh, hAs⟩ := trRatios_herm d hL
  rw [← hA] at hAh hAs
  have e : passiveC d.C w = (A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [passiveC, hroot, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  have hu := trRatios_isUnit hAh hw.ne'
  have hu' := trRatios_isUnit hAh (neg_ne_zero.2 hw.ne')
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  have hPh : (R⁻¹)ᴴ = (A - (Complex.I * ((-w : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [conjTranspose_nonsing_inv, hR, trRatios_adj hAh]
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
private theorem trRatios_C (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) : d.C = passiveC d.C 1 := by
  obtain ⟨hAh, -⟩ := trRatios_herm d hL
  have hu := trRatios_isUnit hAh (one_ne_zero (α := ℝ))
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
private theorem trRatios_entries (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    (∀ x z, ‖passiveC d.C w x z‖ = ‖passiveC d.C w z x‖) ∧
      (∀ x z, passiveN d.C w x z = (((passiveC d.C w x z).im : ℝ) : ℂ)) ∧
      ∀ x, (passiveN d.C w x x).re = w * ∑ z, ‖passiveC d.C w x z‖ ^ 2 := by
  obtain ⟨-, hN, hsym⟩ := trRatios_passive d hroot hL w hw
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

/-- The data of §21 at a positive solution: `K, β, y > 0`, `C⁻¹ = L − i` with `L` real symmetric,
and `ν = diag G`. -/
private theorem trRatios_rootState (d : RespData l) (hd : RootState d) :
    0 < d.m ∧ 0 < d.β ∧ (∀ x, 0 < d.y x) ∧
      d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) ∧
      (realL d).IsSymm ∧ ∀ x, d.ν x = d.G x x := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ x, 0 < d.y x := fun x => hν.2.2 x
  have hdiag : ∀ x, d.ν x = d.G x x := fun x => by
    rw [hG]
    exact hν.2.1 x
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
  set K0 : Matrix (Site l) (Site l) ℂ :=
    H - (E : ℂ) • 1 - (d.β : ℂ) • diagonal (fun x => (((d.ν x).re : ℝ) : ℂ)) with hK0
  set A : Matrix (Site l) (Site l) ℂ := T * K0 * T with hA
  have hC : d.C = S * d.G * S := by
    ext a b
    have hβs : ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    simp only [RespData.C, of_apply, hS, mul_diagonal, diagonal_mul, hs]
    push_cast
    linear_combination (-((Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ))) * hβs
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
  have hM : fieldPencil H E d.β d.ν = S * (A - Complex.I • 1) * S := by
    have h1 : S * A * S = K0 := by
      rw [hA, show S * (T * K0 * T) * S = (S * T) * K0 * (T * S) by
        simp only [Matrix.mul_assoc], hST, hTS, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hSS, fieldPencil, hνsplit, hK0, smul_add, smul_smul, smul_smul, mul_comm (d.β : ℂ)]
    abel
  have hAT : A - Complex.I • 1 = T * fieldPencil H E d.β d.ν * T := by
    rw [hM, show T * (S * (A - Complex.I • 1) * S) * T =
      (T * S) * (A - Complex.I • 1) * (S * T) by simp only [Matrix.mul_assoc], hTS, hST,
      Matrix.one_mul, Matrix.mul_one]
  have hCA : d.C * (A - Complex.I • 1) = 1 := by
    have hGM : d.G * fieldPencil H E d.β d.ν = 1 := by
      rw [hG]
      exact nonsing_inv_mul _ hν.1
    rw [hC, hAT, show S * d.G * S * (T * fieldPencil H E d.β d.ν * T) =
      S * (d.G * ((S * T) * fieldPencil H E d.β d.ν)) * T by simp only [Matrix.mul_assoc],
      hST, Matrix.one_mul, hGM, Matrix.mul_one, hST]
  have hinv : d.C⁻¹ = A - Complex.I • 1 := inv_eq_right_inv hCA
  have hAe : ∀ a b, A a b = (((s a)⁻¹ : ℝ) : ℂ) * K0 a b * (((s b)⁻¹ : ℝ) : ℂ) := fun a b => by
    rw [hA, hT, mul_diagonal, diagonal_mul]
  have hHsym : ∀ a b, H a b = H b a := fun a b => by
    have h := hH.1.apply a b
    rw [← h]
    exact Complex.conj_eq_iff_im.2 (hH.2 b a)
  have hK0sym : ∀ a b, K0 a b = K0 b a := fun a b => by
    simp only [hK0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hHsym a b]
    rcases eq_or_ne a b with h | h
    · rw [h]
    · simp [h, h.symm]
  have hK0re : ∀ a b, (K0 a b).im = 0 := fun a b => by
    simp only [hK0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      diagonal_apply]
    split_ifs <;> simp [hH.2 a b]
  have hAre : ∀ a b, (A a b).im = 0 := fun a b => by
    rw [hAe, Complex.im_mul_ofReal, Complex.im_ofReal_mul, hK0re, mul_zero, zero_mul]
  have hAreal : ∀ a b, (((A a b).re : ℝ) : ℂ) = A a b := fun a b =>
    Complex.ext (by simp) (by simp [hAre a b])
  have hR : ∀ a b, realL d a b = (A a b).re := fun a b => by
    simp only [realL, of_apply, hinv, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Complex.sub_re]
    split_ifs <;> simp
  have hmap : (realL d).map Complex.ofReal = A := by
    ext a b
    rw [Matrix.map_apply, hR, hAreal]
  refine ⟨hm, hβ, hy, by rw [hmap]; exact hinv, ?_, hdiag⟩
  refine Matrix.IsSymm.ext fun a b => ?_
  rw [hR, hR, hAe, hAe, hK0sym a b]
  congr 1
  ring

/-! ### The kernel of `Γ_c(W)` -/

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem trRatios_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- `𝒩_{F,S}(W)² ≥ 0`. -/
private theorem trRatios_nonneg (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) : 0 ≤ setSemiSq d F S W :=
  tsEvent_opNorm_nonneg _

omit [NeZero l] in
/-- `1_S v` in coordinates. -/
private theorem trRatios_restr_mulVec (S : Finset (Site l)) [Fintype (Site l)] (v : Site l → ℂ)
    (x : Site l) : (restr S *ᵥ v) x = if x ∈ S then v x else 0 := by
  rw [restr, mulVec_diagonal]
  split_ifs <;> simp

/-- `1_Ω = 1`. -/
private theorem trRatios_restr_univ : restr (Finset.univ : Finset (Site l)) = 1 := by
  simp [restr]

/-- `Γ_c(W)` is Hermitian when `|W|` is symmetric. -/
private theorem trRatios_gamma_herm (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
    (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) : (gammaC d W)ᴴ = gammaC d W := by
  ext x z
  simp only [conjTranspose_apply, gammaC, of_apply, Complex.star_def, Complex.conj_ofReal]
  rw [hW z x, mul_comm (d.mass z)]

/-- `Γ_c(W)` applied to a real vector. -/
private theorem trRatios_gamma_mulVec (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
    (f : Site l → ℝ) (x : Site l) :
    (gammaC d W *ᵥ fun z => (f z : ℂ)) x =
      ((∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z : ℝ) : ℂ) := by
  simp only [mulVec, dotProduct, gammaC, of_apply]
  push_cast
  rfl

/-- `|Γ_c(W)v| ≤ Γ_c(W)f` entrywise when `|v| ≤ f`. -/
private theorem trRatios_gamma_abs (d : RespData l) (hm : 0 < d.m)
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
private theorem trRatios_first (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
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
private theorem trRatios_cs (c f : Site l → ℝ) (hc : ∀ x, 0 ≤ c x) (S : Finset (Site l))
    (hS : ∀ x, x ∉ S → f x = 0) :
    ∑ z, Real.sqrt (c z) * f z ≤ Real.sqrt (∑ x ∈ S, c x) * Real.sqrt (∑ x, f x ^ 2) := by
  have e : ∑ z, Real.sqrt (c z) * f z = ∑ z ∈ S, Real.sqrt (c z) * f z :=
    (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by rw [hS x hx, mul_zero]).symm
  rw [e]
  refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
  simp only [Real.sq_sqrt (hc _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) fun x _ _ => sq_nonneg _)) (Real.sqrt_nonneg _)

/-- On `F`: `Σ_{x∈F}(Γ_c(W)f)_x² ≤ (𝒩_{T,T}(W)²)²‖f‖²` for `f` supported in `T ⊇ F`. -/
private theorem trRatios_block (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
    (F T : Finset (Site l)) (hF : F ⊆ T) (f : Site l → ℝ) (hT : ∀ x, x ∉ T → f x = 0) :
    ∑ x ∈ F, (∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z) ^ 2 ≤
      setSemiSq d T T W ^ 2 * ∑ x, f x ^ 2 := by
  have h := opNormLe_opNorm (restr T * gammaC d W * restr T) (fun z => (f z : ℂ))
  have e : ∀ x, ((restr T * gammaC d W * restr T) *ᵥ fun z => (f z : ℂ)) x =
      if x ∈ T then ((∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z : ℝ) : ℂ)
      else 0 := fun x => by
    have h1 : restr T *ᵥ (fun z => (f z : ℂ)) = fun z => (f z : ℂ) := by
      funext z
      rw [trRatios_restr_mulVec]
      split_ifs with hz
      · rfl
      · simp [hT z hz]
    rw [← mulVec_mulVec, h1, ← mulVec_mulVec, trRatios_restr_mulVec, trRatios_gamma_mulVec]
  simp only [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  refine le_trans ?_ h
  refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ F) fun x _ _ => sq_nonneg _)
  rw [ite_eq_left (hF hx), Complex.norm_real, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.L2Operator in
/-- `‖1_SΓ_c(W)²1_S‖ = ‖Γ_c(W)1_S‖²`. -/
private theorem trRatios_gram (d : RespData l) (W : Matrix (Site l) (Site l) ℂ)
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
    rw [conjTranspose_mul, hS, trRatios_gamma_herm d W hW]
    simp only [Matrix.mul_assoc]
  rw [setSemiSq, trRatios_restr_univ, Matrix.one_mul, e, lateSmoothSteps_opNorm_eq,
    lateSmoothSteps_opNorm_eq, l2_opNorm_conjTranspose_mul_self, sq]

/-- `|v|1_S` has squared length at most that of `v`. -/
private theorem trRatios_cut (S : Finset (Site l)) (v : Site l → ℂ) :
    ∑ x, (if x ∈ S then ‖v x‖ else 0) ^ 2 ≤ ∑ x, ‖v x‖ ^ 2 := by
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · simp

/-- An operator bound for `Γ_c(W)1_S` from nonnegative vectors supported in `S`. -/
private theorem trRatios_semi_le (d : RespData l) (hm : 0 < d.m)
    (W : Matrix (Site l) (Site l) ℂ) (S : Finset (Site l)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ f : Site l → ℝ, (∀ x, 0 ≤ f x) → (∀ x, x ∉ S → f x = 0) →
      ∑ x, (∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z) ^ 2 ≤
        t * ∑ x, f x ^ 2) :
    setSemiSq d Finset.univ S W ^ 2 ≤ t := by
  have h1 : setSemiSq d Finset.univ S W ≤ Real.sqrt t := by
    refine (tsEvent_opNorm_le_iff _ (Real.sqrt_nonneg _)).2 fun v => ?_
    rw [Real.sq_sqrt ht, trRatios_restr_univ, Matrix.one_mul]
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) ((h (fun z => if z ∈ S then ‖v z‖ else 0)
      (fun x => by split_ifs; exacts [norm_nonneg _, le_rfl])
      (fun x hx => by simp [hx])).trans (mul_le_mul_of_nonneg_left (trRatios_cut S v) ht))
    rw [← mulVec_mulVec]
    refine pow_le_pow_left₀ (norm_nonneg _) (trRatios_gamma_abs d hm W _ _ (fun z => ?_) x) 2
    rw [trRatios_restr_mulVec]
    split_ifs <;> simp
  calc setSemiSq d Finset.univ S W ^ 2 ≤ Real.sqrt t ^ 2 :=
        pow_le_pow_left₀ (trRatios_nonneg _ _ _ _) h1 2
    _ = t := Real.sq_sqrt ht

/-! ### (21.10) [tr:square] -/

/-- (21.10) [tr:square] at one kernel: `|W|` symmetric with `Σ_z|W_{xz}|² ≤ (C_P/ω)Kc_x`,
`𝒩_{T,T}(W)² ≤ 2Hρ(c(T))^θ` for every set, `D = Hρ(c(S))^θ`. -/
private theorem trRatios_square (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) {CP w H 𝔪 : ℝ}
    (hCP : 0 < CP) (hw : 0 < w) (hH : 0 < H) (h𝔪 : 1 ≤ 𝔪)
    (hrow : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ CP / w * (d.m * d.mass x))
    (hward : ∀ F S : Finset (Site l), setSemiSq d F S W ≤ CP / w)
    (hcap : ∀ S : Finset (Site l),
      setSemiSq d S S W ≤ 2 * H * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) (S : Finset (Site l)) :
    setSemiSq d Finset.univ S W ^ 2 ≤
      (CP ^ 2 + 8) * (H * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) / w := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set h := ∑ x ∈ S, d.mass x with hh
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun x _ => (hc x).le
  have hr0 : 0 < trRho 𝔪 h :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) (trRho_floor h𝔪).1
  obtain ⟨D, hD⟩ : ∃ D, D = H * trRho 𝔪 h ^ (0.14 : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; exact mul_pos hH (Real.rpow_pos_of_pos hr0 _)
  rw [← hD]
  rcases le_or_gt 1 (w * D) with hbig | hsmall
  · -- the unrestricted bound
    have h1 := pow_le_pow_left₀ (trRatios_nonneg _ _ _ _) (hward Finset.univ S) 2
    refine h1.trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hw]
    have h2 : CP ^ 2 ≤ CP ^ 2 * (w * D) := le_mul_of_one_le_right (sq_nonneg _) hbig
    nlinarith [mul_le_mul_of_nonneg_right h2 hw.le, mul_pos (mul_pos hw hD0) hw]
  refine trRatios_semi_le d hm W S (by positivity) fun f hf hfS => ?_
  set g : Site l → ℝ := fun x =>
    ∑ z, ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) * f z with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun z _ =>
    mul_nonneg (by positivity) (hf z)
  have hs : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (∑ x, f x ^ 2) := ⟨_, rfl⟩
  have hF0 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hs2 : s ^ 2 = ∑ x, f x ^ 2 := by rw [hsdef]; exact Real.sq_sqrt hF0
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  rcases hs0.eq_or_lt with hsz | hspos
  · -- the zero vector
    have hz : ∀ x, f x = 0 := fun x => by
      have h1 : ∑ x, f x ^ 2 = 0 := by rw [← hs2, ← hsz]; norm_num
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (f b)).1 h1 x
        (Finset.mem_univ x)
      simpa using this
    simp [hz]
  have hhpos : 0 < h := by
    rcases hh0.eq_or_lt with h1 | h1
    · exfalso
      have hz : ∀ x, f x = 0 := fun x => by
        by_cases hx : x ∈ S
        · have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => (hc b).le).1 h1.symm x hx
          exact absurd this (hc x).ne'
        · exact hfS x hx
      have : s ^ 2 = 0 := by rw [hs2]; simp [hz]
      nlinarith
    · exact h1
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  -- the first norm of the output
  have hfirst : ∑ x, Real.sqrt (d.mass x) * g x ≤ CP / w * (Real.sqrt h * s) := by
    refine (trRatios_first d hm hc W hW hrow f hf).trans
      (mul_le_mul_of_nonneg_left ?_ (div_pos hCP hw).le)
    rw [hsdef]
    exact trRatios_cs d.mass f (fun x => (hc x).le) S hfS
  obtain ⟨q, hq⟩ : ∃ q, q = (w * D)⁻¹ := ⟨_, rfl⟩
  have hwD : 0 < w * D := mul_pos hw hD0
  have hq1 : 1 ≤ q := by rw [hq]; exact (one_le_inv₀ hwD).2 hsmall.le
  have hq0 : 0 < q := by linarith
  -- the threshold
  obtain ⟨T, hT⟩ : ∃ T, T = CP * s / (w * q * Real.sqrt h) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  set F : Finset (Site l) := Finset.univ.filter fun x => T * Real.sqrt (d.mass x) < g x with hFdef
  have hmassF : ∑ x ∈ F, d.mass x ≤ q * h := by
    have h1 : T * ∑ x ∈ F, d.mass x ≤ CP / w * (Real.sqrt h * s) := by
      refine le_trans ?_ hfirst
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ F) fun x _ _ => mul_nonneg (hs x).le (hg0 x))
      have h2 : T * Real.sqrt (d.mass x) < g x := (Finset.mem_filter.1 hx).2
      have h3 := mul_le_mul_of_nonneg_left h2.le (hs x).le
      have h4 := Real.mul_self_sqrt (hc x).le
      calc T * d.mass x = Real.sqrt (d.mass x) * (T * Real.sqrt (d.mass x)) := by
            linear_combination (-T) * h4
        _ ≤ _ := h3
    have h2 : CP / w * (Real.sqrt h * s) = T * (q * h) := by
      rw [hT]
      have h4 := Real.sq_sqrt hh0
      field_simp
      exact h4
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 hT0
  have hFS : ∑ x ∈ F ∪ S, d.mass x ≤ (1 + q) * h := by
    have h1 := Finset.sum_union_inter (s₁ := F) (s₂ := S) (f := d.mass)
    have h2 : 0 ≤ ∑ x ∈ F ∩ S, d.mass x := Finset.sum_nonneg fun x _ => (hc x).le
    linarith
  have hY : setSemiSq d (F ∪ S) (F ∪ S) W ^ 2 ≤ 8 * D / w := by
    have h1 : trRho 𝔪 (∑ x ∈ F ∪ S, d.mass x) ^ (0.14 : ℝ) ≤
        (1 + q) ^ (0.14 : ℝ) * trRho 𝔪 h ^ (0.14 : ℝ) := by
      rw [← Real.mul_rpow (by linarith) hr0.le]
      exact Real.rpow_le_rpow
        (lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) (trRho_floor h𝔪).1).le
        ((trRho_mono h𝔪0.le hFS).trans (trRho_mul_le h𝔪0 (by linarith))) (by norm_num)
    have h2 : setSemiSq d (F ∪ S) (F ∪ S) W ≤ 2 * D * (1 + q) ^ (0.14 : ℝ) := by
      refine (hcap (F ∪ S)).trans ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq ?_)
      rw [hD]
      ring
    have h3 : ((1 + q) ^ (0.14 : ℝ)) ^ 2 ≤ 2 * q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      calc (1 + q) ^ ((0.14 : ℝ) * ((2 : ℕ) : ℝ)) ≤ (1 + q) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ 2 * q := by rw [Real.rpow_one]; linarith
    calc setSemiSq d (F ∪ S) (F ∪ S) W ^ 2 ≤ (2 * D * (1 + q) ^ (0.14 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (trRatios_nonneg _ _ _ _) h2 2
      _ = 4 * D ^ 2 * ((1 + q) ^ (0.14 : ℝ)) ^ 2 := by ring
      _ ≤ 4 * D ^ 2 * (2 * q) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 8 * D / w := by
          rw [hq]
          field_simp
          ring
  have hpartF : ∑ x ∈ F, g x ^ 2 ≤ 8 * D / w * s ^ 2 := by
    rw [hs2]
    refine (trRatios_block d W F (F ∪ S) Finset.subset_union_left f fun x hx =>
      hfS x fun h1 => hx (Finset.mem_union_right _ h1)).trans
      (mul_le_mul_of_nonneg_right hY hF0)
  have hpartC : ∑ x ∈ Fᶜ, g x ^ 2 ≤ CP ^ 2 * D / w * s ^ 2 := by
    have h1 : ∑ x ∈ Fᶜ, g x ^ 2 ≤ T * ∑ x, Real.sqrt (d.mass x) * g x := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun x _ _ => mul_nonneg hT0.le (mul_nonneg (hs x).le (hg0 x)))
      have h2 : g x ≤ T * Real.sqrt (d.mass x) := by
        by_contra hcon
        exact (Finset.mem_compl.1 hx) (Finset.mem_filter.2 ⟨Finset.mem_univ x, not_le.1 hcon⟩)
      calc g x ^ 2 = g x * g x := sq _
        _ ≤ T * Real.sqrt (d.mass x) * g x := mul_le_mul_of_nonneg_right h2 (hg0 x)
        _ = _ := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_left hfirst hT0.le).trans_eq ?_)
    rw [hT, hq]
    field_simp
  rw [← hs2, ← Finset.sum_add_sum_compl F]
  calc (∑ x ∈ F, g x ^ 2) + ∑ x ∈ Fᶜ, g x ^ 2
      ≤ 8 * D / w * s ^ 2 + CP ^ 2 * D / w * s ^ 2 := add_le_add hpartF hpartC
    _ = (CP ^ 2 + 8) * D / w * s ^ 2 := by ring

/-- The column sums at width `ω ≥ 1` from `p_{ω,x} ≤ C_P`. -/
private theorem trRatios_row (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) {CP : ℝ}
    (hP : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP)
    {w : ℝ} (hw : 1 ≤ w) (x : Site l) :
    ∑ z, ‖passiveC d.C w x z‖ ^ 2 ≤ CP / w * (d.m * d.mass x) := by
  have hw0 : 0 < w := by linarith
  have h := hP w hw x
  rw [div_le_iff₀ (mul_pos hm (hc x)), (trRatios_entries d hroot hL w hw0).2.2 x] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hw0, mul_comm]
  exact h

/-- (21.10) [tr:square]: from the doubled third bound of (21.5) [tr:caps] for every set,
`X_ω(S)² = ‖1_S𝒦_ω²1_S‖ ≤ C D/ω` with `D = H₂ω^{−b}ρ^θ`, `C` independent of `H₂`. -/
theorem tr_square (CP : ℝ) (hCP : 0 < CP) : ∃ C : ℝ, 0 < C ∧ ∀ H₂ 𝔪 w : ℝ, 1 ≤ H₂ → 1 ≤ 𝔪 →
    1 ≤ w → ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d →
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) →
    (∀ S : Finset (Site l), setSemiSq d S S (passiveC d.C w) ≤
      2 * H₂ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) →
    ∀ S : Finset (Site l),
      opNorm (restr S * (gammaC d (passiveC d.C w) * gammaC d (passiveC d.C w)) * restr S) ≤
        C * (H₂ * w ^ (-(0.08 : ℝ)) * trRho 𝔪 (∑ x ∈ S, d.mass x) ^ (0.14 : ℝ)) / w := by
  refine ⟨CP ^ 2 + 8, by positivity, fun H₂ 𝔪 w hH₂ h𝔪 hw l _ d hd hP hcap S => ?_⟩
  have hw0 : 0 < w := by linarith
  obtain ⟨hm, hβ, hy, hroot, hL, -⟩ := trRatios_rootState d hd
  have hc := trRatios_mass d hm hβ hy
  have hsym := (trRatios_entries d hroot hL w hw0).1
  rw [trRatios_gram d _ hsym S]
  refine trRatios_square d hm hc _ hsym hCP hw0 (mul_pos (by linarith)
    (Real.rpow_pos_of_pos hw0 _)) h𝔪 (trRatios_row d hm hc hroot hL hP hw)
    ((tr_ward d hd CP hP).1 w hw) (fun T => (hcap T).trans_eq (by ring)) S

/-! ### One node of a stage -/

/-- The data of §21 at one state give a positive solution in the sense of `RootState`, at the energy
`0` and the matrix `H = RLR + β diag(Re ν)`, `R = diag √(βy)`. -/
private theorem trRatios_root (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) : RootState d := by
  obtain ⟨hAh, -⟩ := trRatios_herm d hL
  set A := (realL d).map Complex.ofReal with hA
  set B : Matrix (Site l) (Site l) ℂ := A - Complex.I • 1 with hB
  have hBu : IsUnit B.det := by
    have h := trRatios_isUnit hAh (one_ne_zero (α := ℝ))
    simpa only [Complex.ofReal_one, mul_one] using h
  have hCB : d.C = B⁻¹ := by
    have h1 := trRatios_C d hroot hL
    have h2 := (trRatios_passive d hroot hL 1 one_pos).1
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

/-- The first ratio input of §21.3: `‖𝒦_1²1_S‖ ≤ X_1(S)/8 + C_Pt√c(S)` when the column sums of
`|C|²` are at most `tKc`. -/
private theorem trRatios_twice (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hW : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖) {CP t : ℝ} (hCP : 0 ≤ CP) (ht : 0 ≤ t)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 ≤ t * (d.m * d.mass x))
    (hker : ∀ f : Site l → ℝ,
      fieldNorm 2 d.mass (pKer d *ᵥ f) ≤ CP * fieldNorm 1 d.mass f + fieldNorm 2 d.mass f / 8)
    (S : Finset (Site l)) :
    opNorm (gammaC d d.C * gammaC d d.C * restr S) ≤
      setSemiSq d Finset.univ S d.C / 8 + CP * t * Real.sqrt (∑ x ∈ S, d.mass x) := by
  have hs : ∀ x, 0 < Real.sqrt (d.mass x) := fun x => Real.sqrt_pos.2 (hc x)
  have hX := trRatios_nonneg d Finset.univ S d.C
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
    refine (trRatios_first d hm hc d.C hW hrow f hf0).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rw [hsdef]
    exact trRatios_cs d.mass f (fun x => (hc x).le) S hfS
  have h3 : Real.sqrt (∑ x, g x ^ 2) ≤ setSemiSq d Finset.univ S d.C * s := by
    have h4 := opNormLe_opNorm (restr Finset.univ * gammaC d d.C * restr S) (fun z => (f z : ℂ))
    have e : ∀ x, ((restr Finset.univ * gammaC d d.C * restr S) *ᵥ fun z => (f z : ℂ)) x =
        ((g x : ℝ) : ℂ) := fun x => by
      have h5 : restr S *ᵥ (fun z => (f z : ℂ)) = fun z => (f z : ℂ) := by
        funext z
        rw [trRatios_restr_mulVec]
        split_ifs with hz
        · rfl
        · simp [hfS z hz]
      rw [trRatios_restr_univ, Matrix.one_mul, ← mulVec_mulVec, h5, trRatios_gamma_mulVec]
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
    exact trRatios_cut S v
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (h8.trans ?_)
  · rw [Matrix.mul_assoc, ← mulVec_mulVec]
    refine pow_le_pow_left₀ (norm_nonneg _) (trRatios_gamma_abs d hm d.C _ g (fun y => ?_) x) 2
    rw [← mulVec_mulVec]
    refine trRatios_gamma_abs d hm d.C _ f (fun z => ?_) y
    rw [trRatios_restr_mulVec]
    simp only [hf]
    split_ifs <;> simp
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h10 (sq_nonneg _)

/-- The facts of §21 read by the ratios at one node, once `𝔟^{−ϑ} ≤ .002`. -/
private theorem trRatios_node {d : RespData l} {𝔪 𝔟 CP CI Cb ϑ : ℝ} (hCP : 0 < CP) (h𝔪 : 1 ≤ 𝔪)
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
  have hc := trRatios_mass d hm hβ hy
  have hC1 := (trRatios_C d hroot hL).symm
  have hsym : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖ := fun x z => by
    rw [← hC1]
    exact (trRatios_entries d hroot hL 1 one_pos).1 x z
  refine ⟨trRatios_root d hm hβ hy hroot hL hdiag, hy2, hc, hC1, ?_, fun S => ?_,
    fun S => trRatios_gram d _ hsym S⟩
  · refine (Real.sqrt_le_sqrt hε).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    norm_num
  · refine trRatios_twice d hm hc hsym hCP.le hCP.le (fun x => ?_) hker S
    have h1 := trRatios_row d hm hc hroot hL hp le_rfl x
    rwa [hC1, div_one] at h1

/-- (21.9) [tr:ratios] for the cutoff mass: `ρ(h)^s ≤ 1.01 e^{sT}ρ(h')^s` when `K` is common,
`β = β'e^T`, and both fields are within `.002` of one. -/
private theorem trRatios_rho {d d' : RespData l} {𝔪 T s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hT : 0 ≤ T)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hm : 0 < d'.m) (hβ : 0 < d'.β) (hmm : d.m = d'.m)
    (hββ : d.β = d'.β * Real.exp T) (hy : ∀ x, |d.y x - 1| ≤ 0.002)
    (hy' : ∀ x, |d'.y x - 1| ≤ 0.002) (S : Finset (Site l)) :
    ∑ x ∈ S, d.mass x ≤ 1.01 * Real.exp T * ∑ x ∈ S, d'.mass x ∧
      trRho 𝔪 (∑ x ∈ S, d.mass x) ^ s ≤
        1.01 * Real.exp (s * T) * trRho 𝔪 (∑ x ∈ S, d'.mass x) ^ s := by
  have h𝔪0 : 0 < 𝔪 := by linarith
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
  have hr : ∀ h, 0 < trRho 𝔪 h := fun h =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) (trRho_floor h𝔪).1
  have h2 : trRho 𝔪 (∑ x ∈ S, d.mass x) ≤
      1.01 * Real.exp T * trRho 𝔪 (∑ x ∈ S, d'.mass x) :=
    (trRho_mono h𝔪0.le h1).trans (trRho_mul_le h𝔪0 (by nlinarith))
  refine (Real.rpow_le_rpow (hr _).le h2 hs).trans ?_
  rw [Real.mul_rpow (by positivity) (hr _).le, Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
    ← Real.exp_mul, mul_comm T s]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (Real.rpow_nonneg (hr _).le _)
  calc (1.01 : ℝ) ^ s ≤ 1.01 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
    _ = 1.01 := Real.rpow_one _

/-- The width of an extra width `v > 0` along the clock: `ω' ≤ e^Tω` and
`ω^{−.08} ≤ e^{.08T}ω'^{−.08}` when `β = β'e^T`. -/
private theorem trRatios_width {β β' v T : ℝ} (hv : 0 < v) (hβ : 0 < β') (hT : 0 ≤ T)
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
private theorem trRatios_mono {t : ℕ → ℝ} {a b : ℕ} (ht : ∀ i, a ≤ i → i < b → t i ≤ t (i + 1))
    {r i : ℕ} (h1 : a ≤ r) (h2 : r ≤ i) (h3 : i ≤ b) : t r ≤ t i := by
  induction i, h2 using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (ht n (by omega) (by omega))

/-- The damped sum against `e^{γ(t_i − t_r)}`, `γ < 1`:
`Σ_{a≤r<i} e^{−(t_i−t_{r+1})}(t_{r+1} − t_r)e^{γ(t_i−t_r)} ≤ e^δ(1 − e^{−(1−γ)(t_i−t_a)})/(1 − γ)`
for steps of length at most `δ`. -/
private theorem trRatios_damp {t : ℕ → ℝ} {a i : ℕ} {δ γ : ℝ} (hai : a ≤ i) (hγ : γ < 1)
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
private theorem trRatios_grow {t x p : ℕ → ℝ} {a i : ℕ} {δ e : ℝ} (hai : a ≤ i)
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
        have := trRatios_mono (fun j hj hj' => (ht' j hj hj').1) le_rfl h1 le_rfl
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
      have h1' := trRatios_damp (γ := 0.87) h1 (by norm_num) ht'
      have h0' := trRatios_damp (γ := 0) h1 (by norm_num) ht'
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
private theorem trRatios_step {t p : ℕ → ℝ} {a i : ℕ} {δ g y ya A P e e' : ℝ} (hai : a ≤ i)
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
    refine (trRatios_damp hai hγ ht).trans ?_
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

/-- `ρ(h)^s ≥ 𝔪^{−.00042}` for `0 ≤ s ≤ .14`. -/
private theorem trRatios_low {𝔪 h s : ℝ} (h𝔪 : 1 ≤ 𝔪) (hs : 0 ≤ s) (hs1 : s ≤ 0.14) :
    𝔪 ^ (-(0.00042 : ℝ)) ≤ trRho 𝔪 h ^ s := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_pos_of_pos h𝔪0 _).le (trRho_floor h𝔪).1 hs)
  rw [← Real.rpow_mul h𝔪0.le]
  exact Real.rpow_le_rpow_of_exponent_le h𝔪 (by linarith)

/-- `√h ≤ 𝔪^{−.00175}ρ(h)^{.07}` when `ρ(h) < 1`. -/
private theorem trRatios_sqrt {𝔪 h : ℝ} (h𝔪 : 1 ≤ 𝔪) (h1 : trRho 𝔪 h ≠ 1) :
    Real.sqrt h ≤ 𝔪 ^ (-(0.00175 : ℝ)) * trRho 𝔪 h ^ (0.07 : ℝ) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hfl := trRho_floor (h := h) h𝔪
  have hr0 : 0 < trRho 𝔪 h := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) hfl.1
  have h2 : 𝔪 ^ (0.0035 : ℝ) * h ≤ trRho 𝔪 h := by
    by_contra hcon
    push Not at hcon
    apply h1
    refine le_antisymm hfl.2 ?_
    by_contra h3
    push Not at h3
    have h4 : max (𝔪 ^ (0.0035 : ℝ) * h) (𝔪 ^ (-(0.003 : ℝ))) ≤ trRho 𝔪 h := by
      rcases min_choice 1 (max (𝔪 ^ (0.0035 : ℝ) * h) (𝔪 ^ (-(0.003 : ℝ)))) with h5 | h5
      · rw [trRho, h5] at h3
        exact absurd h3 (lt_irrefl _)
      · exact h5.ge
    exact absurd ((le_max_left _ _).trans h4) (not_le.2 hcon)
  have e1 : 𝔪 ^ (-(0.0035 : ℝ)) * 𝔪 ^ (0.0035 : ℝ) = 1 := by
    rw [← Real.rpow_add h𝔪0]
    norm_num
  have h3 : h ≤ 𝔪 ^ (-(0.0035 : ℝ)) * trRho 𝔪 h := by
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos h𝔪0 (-(0.0035 : ℝ))).le
    rwa [← mul_assoc, e1, one_mul] at h4
  refine (Real.sqrt_le_sqrt h3).trans ?_
  rw [Real.sqrt_mul (Real.rpow_pos_of_pos h𝔪0 _).le]
  refine mul_le_mul (le_of_eq ?_) ?_ (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos h𝔪0 _).le
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔪0.le]
    norm_num
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hfl.2 (by norm_num)

/-- `e^{−γτ} ≤ e^{−.78τ}` for `γ ≥ .78`, `τ ≥ 0`. -/
private theorem trRatios_exp {g τ : ℝ} (hg : 0.78 ≤ g) (hτ : 0 ≤ τ) :
    Real.exp (-(g * τ)) ≤ Real.exp (-(0.78 * τ)) :=
  Real.exp_le_exp.2 (by nlinarith)

/-- The rows of the ratios: `1.01e^{−.78τ} + .06` is at most `2` for `τ ≥ 0` and at most `.55`
for `τ ≥ 1`. -/
private theorem trRatios_factor {τ : ℝ} (hτ : 0 ≤ τ) :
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
/-- The three ratios of §21.3 on one stage, with the scale conditions explicit: `C` is the constant
of (21.10) [tr:square] and `L₂` the width above which the drift is used. The ratio `q` is allowed at
elapsed time `τ` once `.55 ≤ q` and `1.01e^{−.78τ} + .06 ≤ q`. -/
private theorem trRatios_stage {CP CI Cb CE C L₁ L₂ ϑ H₀ H₁ H₂ 𝔪 𝔟 : ℝ} (hCP : 0 < CP)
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
    (c1 : 1 ≤ 𝔪) (c2 : 𝔟 ^ (-ϑ) ≤ 0.002) (c3 : Real.exp 𝔪⁻¹ ≤ 1.01)
    (c4 : CE * (2 + CP) * ((1 + Real.log 𝔪) * 𝔪 ^ (-(0.0345 : ℝ))) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)))
    (c5 : CE * 𝔪 ^ (-(0.01 : ℝ)) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)))
    (c6 : CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔪 ^ (-(0.00175 : ℝ))) ≤ 0.001)
    (c7 : CP * 𝔪 ^ (-(0.00184 : ℝ)) ≤ 0.55 * 𝔪 ^ (-(0.00042 : ℝ)))
    {l : ℕ} [NeZero l] {D : ℕ → RespData l} {t : ℕ → ℝ} {a b : ℕ} {vlo : ℝ} (hab : a ≤ b)
    (ht : ∀ i, a ≤ i → i < b → t i ≤ t (i + 1) ∧ t (i + 1) - t i ≤ 𝔪⁻¹) (htL : t b - t a ≤ L₁)
    (hD : ∀ i, a ≤ i → i ≤ b → TrInputs (D i) 𝔪 𝔟 CP CI Cb ϑ ∧ (D i).m = (D a).m ∧
      (D i).β = (D a).β * Real.exp (-(t i - t a)))
    (hdr : ∀ v ∈ insert 0 (dyadGrid vlo 1), ∀ i, a ≤ i → i ≤ b →
      passiveWidth (D i).β v ≤ 𝔪 ^ (0.002 : ℝ) → TrDrift D t a i 𝔪 CE v)
    (hcap : TrCaps (D a) 𝔪 H₀ H₁ H₂ 1 vlo) {i : ℕ} (hi : a ≤ i) (hib : i ≤ b) {q : ℝ}
    (hq1 : 0.55 ≤ q) (hq2 : 1.01 * Real.exp (-(0.78 * (t i - t a))) + 0.06 ≤ q) :
    TrCaps (D i) 𝔪 H₀ H₁ H₂ q vlo := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog : 0 ≤ Real.log 𝔪 := Real.log_nonneg c1
  have hH₁1 : 1 ≤ H₁ := by nlinarith
  -- the facts at every node
  have hmono : ∀ r j, a ≤ r → r ≤ j → j ≤ b → t r ≤ t j := fun r j h1 h2 h3 =>
    trRatios_mono (fun k hk hk' => (ht k hk hk').1) h1 h2 h3
  have hN := fun r (h1 : a ≤ r) (h2 : r ≤ b) => trRatios_node hCP c1 c2 (hD r h1 h2).1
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
      trRho 𝔪 (∑ x ∈ S, (D r).mass x) ^ s ≤
        1.01 * Real.exp (s * (t j - t r)) * trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ s :=
    fun r j h1 h2 h3 s hs hs1 S =>
      trRatios_rho c1 (by linarith [hmono r j h1 h2 h3]) hs hs1 (hm j (h1.trans h2) h3)
        (hβ j (h1.trans h2) h3)
        (((hD r h1 (h2.trans h3)).2.1).trans ((hD j (h1.trans h2) h3).2.1).symm)
        (hββ r j h1 h2 h3) (hN r h1 (h2.trans h3)).2.1 (hN j (h1.trans h2) h3).2.1 S
  have hrpos : ∀ h s : ℝ, 0 < trRho 𝔪 h ^ s := fun h s => Real.rpow_pos_of_pos
    (lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) (trRho_floor c1).1) _
  have hlow1 : 𝔪 ^ (-(0.001 : ℝ)) ≤ 𝔪 ^ (-(0.00042 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le c1 (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η, η = 𝔪 ^ (-(0.001 : ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos h𝔪0 _
  rw [← hη] at c4 c5 hlow1
  have hlow : ∀ h s : ℝ, 0 ≤ s → s ≤ 0.14 → η ≤ trRho 𝔪 h ^ s := fun h s hs hs1 =>
    hlow1.trans (trRatios_low c1 hs hs1)
  -- the errors of the drift
  have herr : ∀ r, a ≤ r → r ≤ b →
      CE * (2 + CP) * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)) ≤ 0.001 * η :=
    fun r h1 h2 => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hN r h1 h2).2.2.2.2.1 (by linarith)) (by positivity)) c4
  have he0 : ∀ r, 0 ≤ Real.sqrt ((D r).J 0 / (D r).m) := fun r => Real.sqrt_nonneg _
  have hstep : ∀ j, j ≤ b → ∀ r, a ≤ r → r < j → t r ≤ t (r + 1) ∧ t (r + 1) - t r ≤ 𝔪⁻¹ :=
    fun j hj r h1 h2 => ht r h1 (by omega)
  have hw0 : ∀ r, passiveWidth (D r).β 0 = 1 := fun r => by simp [passiveWidth]
  have h1𝔪 : 1 ≤ 𝔪 ^ (0.002 : ℝ) := Real.one_le_rpow c1 (by norm_num)
  have hdr0 := fun j (h1 : a ≤ j) (h2 : j ≤ b) =>
    hdr 0 (Set.mem_insert _ _) j h1 h2 (by rw [hw0]; exact h1𝔪)
  simp only [TrDrift, hw0, lt_irrefl, ite_false, add_zero] at hdr0
  -- the first ratio
  have R1 : ∀ j, a ≤ j → j ≤ b → ∀ q : ℝ, 0.55 ≤ q →
      1.01 * Real.exp (-(0.78 * (t j - t a))) + 0.06 ≤ q → ∀ S : Finset (Site l),
      setSemiSq (D j) Finset.univ S (D j).C ≤
        q * H₀ * trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ (0.07 : ℝ) := by
    intro j hj hjb q hq1 hq2 S
    by_cases hρ1 : trRho 𝔪 (∑ x ∈ S, (D j).mass x) = 1
    · rw [hρ1, Real.one_rpow, mul_one]
      refine ((hW j hj hjb).2 _ _).trans ?_
      nlinarith
    obtain ⟨R, hR⟩ : ∃ R, R = trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ (0.07 : ℝ) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; exact hrpos _ _
    have hηR : η ≤ R := by rw [hR]; exact hlow _ _ (by norm_num) (by norm_num)
    have hτ0 : 0 ≤ t j - t a := by linarith [hmono a j le_rfl hj hjb]
    have hg := trRatios_grow (x := fun r => setSemiSq (D r) Finset.univ S (D r).C)
      (p := fun r => opNorm (gammaC (D r) (D r).C * gammaC (D r) (D r).C * restr S) +
        CE * ((1 + Real.log 𝔪) * Real.sqrt ((D r).J 0 / (D r).m)))
      (e := 0.002 * R) hj (hstep j hjb) c3 (by positivity) (trRatios_nonneg _ _ _ _)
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
      have h7 := trRatios_exp (g := 0.8) (by norm_num) hτ0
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
        have h7 := trRatios_sqrt c1 hρ1
        rw [← hR] at h7
        have h8 : Real.sqrt (∑ x ∈ S, (D r).mass x) ≤
            Real.sqrt (1.01 * Real.exp L₁) * (𝔪 ^ (-(0.00175 : ℝ)) * R) := by
          refine (Real.sqrt_le_sqrt h6).trans ?_
          rw [Real.sqrt_mul (by positivity)]
          exact mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _)
        calc CP * CP * Real.sqrt (∑ x ∈ S, (D r).mass x)
            ≤ CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * (𝔪 ^ (-(0.00175 : ℝ)) * R)) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔪 ^ (-(0.00175 : ℝ))) * R := by ring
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
        q * H₁ * trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := by
    intro j hj hjb q hq2 S
    obtain ⟨R, hR⟩ : ∃ R, R = trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; exact hrpos _ _
    have hηR : η ≤ R := by rw [hR]; exact hlow _ _ (by norm_num) (by norm_num)
    have hτ0 : 0 ≤ t j - t a := by linarith [hmono a j le_rfl hj hjb]
    have h3 := (hdr0 j hj hjb S).2
    rw [(hN j hj hjb).2.2.2.1, (hN a le_rfl hab).2.2.2.1] at h3
    have h4 := trRatios_step (g := 0.14) (A := 1.01 * (H₁ * R)) (P := 4.04 * H₀ ^ 2 * R)
      (e := 0.001 * R) hj (hstep j hjb) c3 (by norm_num) (by positivity) (by positivity)
      ?_ (fun r h1 h2 => ?_) h3
    · rw [← hR]
      have h7 := trRatios_exp (g := 1 - 0.14) (by norm_num) hτ0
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
      have h5 := R1 r h1 hrb 2 (by norm_num) (trRatios_factor hτr).1 S
      have h6 := pow_le_pow_left₀ (trRatios_nonneg _ _ _ _) h5 2
      have h7 := (hρ r j h1 h2.le hjb 0.14 (by norm_num) (by norm_num) S).2
      rw [← hR] at h7
      have e1 : (trRho 𝔪 (∑ x ∈ S, (D r).mass x) ^ (0.07 : ℝ)) ^ 2 =
          trRho 𝔪 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (lt_of_lt_of_le
          (Real.rpow_pos_of_pos h𝔪0 _) (trRho_floor c1).1).le]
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
          trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := by
    intro v hv
    have hv0 : 0 < v := by
      obtain ⟨k, rfl, -, -⟩ := hv
      positivity
    have hwd := fun r j (h1 : a ≤ r) (h2 : r ≤ j) (h3 : j ≤ b) =>
      trRatios_width hv0 (hβ j (h1.trans h2) h3) (by linarith [hmono r j h1 h2 h3])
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
      obtain ⟨R, hR⟩ : ∃ R, R = trRho 𝔪 (∑ x ∈ S, (D j).mass x) ^ (0.14 : ℝ) := ⟨_, rfl⟩
      have hR0 : 0 < R := by rw [hR]; exact hrpos _ _
      obtain ⟨B, hB⟩ : ∃ B, B = w ^ (-(0.08 : ℝ)) := ⟨_, rfl⟩
      have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos hwpos _
      rcases lt_or_ge (𝔪 ^ (0.002 : ℝ)) w with hcut | hcut
      · -- beyond the cutoff: the unrestricted bound
        refine ((hW j hj hjb).1 _ (hw1 j hj hjb) S S).trans ?_
        rw [← hw, ← hR, ← hB]
        have h1 : w ^ (-(0.92 : ℝ)) ≤ 𝔪 ^ (-(0.00184 : ℝ)) := by
          refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hcut.le
            (by norm_num)).trans_eq ?_
          rw [← Real.rpow_mul h𝔪0.le]
          norm_num
        have h2 : CP / w = CP * w ^ (-(0.92 : ℝ)) * B := by
          rw [hB, mul_assoc, ← Real.rpow_add hwpos, show -(0.92 : ℝ) + -0.08 = -1 by norm_num,
            Real.rpow_neg_one, div_eq_mul_inv]
        have h3 : 𝔪 ^ (-(0.00042 : ℝ)) ≤ R := by
          rw [hR]; exact trRatios_low c1 (by norm_num) le_rfl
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
        have h2 := R2 j hj hjb 2 (trRatios_factor hτ0).1 S
        rw [← hR] at h2
        rw [← hw] at h1 ⊢
        rw [← hR, ← hB]
        obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp L₁ * L₂ := ⟨_, rfl⟩
        have h3 : w ≤ Z := by
          rw [hw, hZ]
          refine (hwd a j le_rfl hj hjb).2.2.1.trans (mul_le_mul (Real.exp_le_exp.2 ?_)
            hsmall.le (by linarith [hw1 a le_rfl hab]) (Real.exp_pos _).le)
          linarith [hmono j b hj hjb le_rfl]
        have h4 : w ^ 2 ≤ Z ^ 3 * B := by
          have h5 : w * B ≥ 1 := by
            rw [hB]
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
          rw [hB]
          refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hwpos hcut (by norm_num))
          rw [← Real.rpow_mul h𝔪0.le]
          norm_num
        have h5 : 𝔪 ^ (-(0.00042 : ℝ)) ≤ R := by
          rw [hR]; exact trRatios_low c1 (by norm_num) le_rfl
        have h6 : η ≤ 𝔪 ^ (-(0.00016 : ℝ)) * 𝔪 ^ (-(0.00042 : ℝ)) := by
          rw [hη, ← Real.rpow_add h𝔪0]
          exact Real.rpow_le_rpow_of_exponent_le c1 (by norm_num)
        have h7 := mul_le_mul h4 h5 (Real.rpow_pos_of_pos h𝔪0 _).le hB0.le
        have h8 : B * R ≤ H₂ * (B * R) := le_mul_of_one_le_left (by positivity) hH₂1
        rw [hK, mul_assoc]
        linarith
      have hratio : ∀ r, a ≤ r → r ≤ j → H₂ * passiveWidth (D r).β v ^ (-(0.08 : ℝ)) *
          trRho 𝔪 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) ≤
          1.01 * K * Real.exp (0.22 * (t j - t r)) := fun r h1 h2 => by
        have h4 := (hwd r j h1 h2 hjb).2.2.2
        have h5 := (hρ r j h1 h2 hjb 0.14 (by norm_num) (by norm_num) S).2
        rw [← hw, ← hB] at h4
        rw [← hR] at h5
        have h6 := mul_le_mul h4 h5 (hrpos _ _).le (by positivity)
        have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ H₂)
        rw [mul_assoc]
        refine h7.trans_eq ?_
        rw [show 0.22 * (t j - t r) = 0.08 * (t j - t r) + 0.14 * (t j - t r) by ring,
          Real.exp_add, hK]
        ring
      have hL20 : 0 < L₂ := by linarith
      have h4 := trRatios_step (g := 0.22) (A := 1.01 * K) (P := 0.0303 * K)
        (e := 0.001 * K) hj (hstep j hjb) c3 (by norm_num) (by positivity) (by positivity)
        ?_ (fun r h1 h2 => ?_) h3
      · rw [← hw, ← hB, ← hR]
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
        have hdouble := ih r h2 h1 hrb 2 (by norm_num) (trRatios_factor hτr).1
        have h5 := hsq H₂ 𝔪 _ hH₂1 c1 (hw1 r h1 hrb) l (D r) (hN r h1 hrb).1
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
          trRho 𝔪 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) := ⟨_, rfl⟩
        have hDr0 : 0 < Dr := by
          rw [hDr]
          exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hu0 _)) (hrpos _ _)
        have e6 : 2 * H₂ * u ^ (-(0.08 : ℝ)) * trRho 𝔪 (∑ x ∈ S, (D r).mass x) ^ (0.14 : ℝ) =
            2 * Dr := by rw [hDr]; ring
        rw [e6] at h6
        rw [← hDr] at h5 h7
        obtain ⟨z, hz⟩ : ∃ z, z = setSemiSq (D r) S S (passiveC (D r).C u) := ⟨_, rfl⟩
        have hz0 : 0 ≤ z := by rw [hz]; exact trRatios_nonneg _ _ _ _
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
private theorem trRatios_ev (K : ℝ) {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    ∀ᶠ 𝔪 : ℝ in Filter.atTop, K * 𝔪 ^ (-s) ≤ e := by
  have h := (tendsto_rpow_neg_atTop hs).const_mul K
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds he)

/-- The scale conditions of the ratios hold for large `𝔪`, with the threshold after `C_P`, `C_E`,
`L₁`, `ϑ`, `A_b`. -/
private theorem trRatios_scale (CP CE L₁ : ℝ) {u : ℝ} (hCP : 0 < CP) (hCE : 0 < CE) (hu : 0 < u) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → 1 ≤ 𝔪 ∧ 𝔪 ^ (-u) ≤ 0.002 ∧ Real.exp 𝔪⁻¹ ≤ 1.01 ∧
      CE * (2 + CP) * ((1 + Real.log 𝔪) * 𝔪 ^ (-(0.0345 : ℝ))) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)) ∧
      CE * 𝔪 ^ (-(0.01 : ℝ)) ≤ 0.001 * 𝔪 ^ (-(0.001 : ℝ)) ∧
      CP * CP * (Real.sqrt (1.01 * Real.exp L₁) * 𝔪 ^ (-(0.00175 : ℝ))) ≤ 0.001 ∧
      CP * 𝔪 ^ (-(0.00184 : ℝ)) ≤ 0.55 * 𝔪 ^ (-(0.00042 : ℝ)) := by
  have hexp : ∀ᶠ 𝔪 : ℝ in Filter.atTop, Real.exp 𝔪⁻¹ ≤ 1.01 := by
    have h := (Real.continuous_exp.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Real.exp_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨𝔪₀, h⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (1 : ℝ)).and
    ((trRatios_ev 1 hu (by norm_num : (0 : ℝ) < 0.002)).and (hexp.and
    ((trRatios_ev (CE * (2 + CP) * 101) (by norm_num : (0 : ℝ) < 0.0235)
      (by norm_num : (0 : ℝ) < 0.001)).and
    ((trRatios_ev CE (by norm_num : (0 : ℝ) < 0.009) (by norm_num : (0 : ℝ) < 0.001)).and
    ((trRatios_ev (CP * CP * Real.sqrt (1.01 * Real.exp L₁)) (by norm_num : (0 : ℝ) < 0.00175)
      (by norm_num : (0 : ℝ) < 0.001)).and
    (trRatios_ev CP (by norm_num : (0 : ℝ) < 0.00142) (by norm_num : (0 : ℝ) < 0.55))))))))
  refine ⟨𝔪₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h 𝔪 h𝔪
  have h0 : 0 < 𝔪 := by linarith
  have split : ∀ s s' : ℝ, 𝔪 ^ (-(s + s')) = 𝔪 ^ (-s) * 𝔪 ^ (-s') := fun s s' => by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  refine ⟨h1, by rwa [one_mul] at h2, h3, ?_, ?_, by rwa [← mul_assoc], ?_⟩
  · have hlog : 1 + Real.log 𝔪 ≤ 101 * 𝔪 ^ (0.01 : ℝ) := by
      have h8 := Real.log_le_rpow_div h0.le (by norm_num : (0 : ℝ) < 0.01)
      have h9 : 1 ≤ 𝔪 ^ (0.01 : ℝ) := Real.one_le_rpow h1 (by norm_num)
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
  · rw [show (0.00184 : ℝ) = 0.00142 + 0.00042 by norm_num, split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg h0.le _)

/-- §21.3: `H₀, H₁, H₂` can be fixed in this order after the stage length `L₁`, `C_P` and `C_E`
such that, on a stage of length at most `L₁` with the inputs (21.4), the clock
`β_i = β_ae^{−(t_i−t_a)}`, the integrated drift and the caps (21.5) [tr:caps] at its start, the caps
hold with factor `2` at every node and with ratio `.55` at every node of elapsed time `≥ 1`. -/
theorem tr_ratios (Ab CP CI Cb CE L₁ ϑ Hs : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP) (hCE : 0 < CE)
    (hL₁ : 0 < L₁) (hϑ : 0 < ϑ) :
    ∃ H₀ H₁ H₂ 𝔪₀ : ℝ, Hs ≤ H₀ ∧ Hs ≤ H₁ ∧ Hs ≤ H₂ ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (D : ℕ → RespData l) (t : ℕ → ℝ) (a b : ℕ) (vlo : ℝ), a ≤ b → 0 < vlo →
    (∀ i, a ≤ i → i < b → t i ≤ t (i + 1) ∧ t (i + 1) - t i ≤ 𝔪⁻¹) → t b - t a ≤ L₁ →
    (∀ i, a ≤ i → i ≤ b → TrInputs (D i) 𝔪 𝔟 CP CI Cb ϑ ∧ (D i).m = (D a).m ∧
      (D i).β = (D a).β * Real.exp (-(t i - t a)) ∧ (D i).β ≤ 𝔪 ^ (-(1 / 2 : ℝ))) →
    (∀ v ∈ insert 0 (dyadGrid vlo 1), ∀ i, a ≤ i → i ≤ b →
      passiveWidth (D i).β v ≤ 𝔪 ^ (0.002 : ℝ) → TrDrift D t a i 𝔪 CE v) →
    TrCaps (D a) 𝔪 H₀ H₁ H₂ 1 vlo →
    (∀ i, a ≤ i → i ≤ b → TrCaps (D i) 𝔪 H₀ H₁ H₂ 2 vlo) ∧
      ∀ i, a ≤ i → i ≤ b → 1 ≤ t i - t a → TrCaps (D i) 𝔪 H₀ H₁ H₂ 0.55 vlo := by
  obtain ⟨C, hC, hsq⟩ := tr_square CP hCP
  -- `H₀`, then `H₁`, then `L₂`, then `H₂`
  obtain ⟨H₀, hH₀⟩ : ∃ H₀ : ℝ, H₀ = max 2 Hs := ⟨_, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : ℝ, H₁ = max (200 * H₀ ^ 2) Hs := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂, hL₂'⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    (trRatios_ev (C + 2 * CE) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 0.03))).exists
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : ℝ, H₂ = max (max 1 Hs) (4 * H₁ * (Real.exp L₁ * L₂) ^ 3) := ⟨_, rfl⟩
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨𝔪₀, hscale⟩ := trRatios_scale CP CE L₁ hCP hCE (div_pos hϑ hAb0)
  refine ⟨H₀, H₁, H₂, 𝔪₀, by rw [hH₀]; exact le_max_right _ _, by rw [hH₁]; exact le_max_right _ _,
    by rw [hH₂]; exact (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 l _ D t a b vlo hab _ ht htL hD hdr hcap
  have _ := hL₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hscale 𝔪 h𝔪
  have c2' : 𝔟 ^ (-ϑ) ≤ 0.002 := by
    refine le_trans ?_ c2
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 𝔪) h𝔪𝔟
      (neg_nonpos.2 (div_pos hϑ hAb0).le)
    rwa [← Real.rpow_mul h𝔟.le, show Ab * -(ϑ / Ab) = -ϑ by field_simp] at h1
  have key : ∀ i, a ≤ i → i ≤ b → ∀ q : ℝ, 0.55 ≤ q →
      1.01 * Real.exp (-(0.78 * (t i - t a))) + 0.06 ≤ q → TrCaps (D i) 𝔪 H₀ H₁ H₂ q vlo :=
    fun i h1 h2 q hq1 hq2 => trRatios_stage hCP hCE hC hL₂ hL₂'
      (by rw [hH₀]; exact le_max_left _ _) (by rw [hH₁]; exact le_max_left _ _)
      (by rw [hH₂]; exact le_max_right _ _)
      (by rw [hH₂]; exact (le_max_left _ _).trans (le_max_left _ _)) hsq c1 c2' c3 c4 c5 c6 c7 hab
      ht htL (fun i h1 h2 => ⟨(hD i h1 h2).1, (hD i h1 h2).2.1, (hD i h1 h2).2.2.1⟩) hdr hcap
      h1 h2 hq1 hq2
  have hτ : ∀ i, a ≤ i → i ≤ b → 0 ≤ t i - t a := fun i h1 h2 => by
    linarith [trRatios_mono (fun k hk hk' => (ht k hk hk').1) le_rfl h1 h2]
  exact ⟨fun i h1 h2 => key i h1 h2 2 (by norm_num) (trRatios_factor (hτ i h1 h2)).1,
    fun i h1 h2 h3 => key i h1 h2 0.55 le_rfl ((trRatios_factor (hτ i h1 h2)).2 h3)⟩

end Anderson2D.PathWarm
