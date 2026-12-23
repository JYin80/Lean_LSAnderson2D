module

public import Anderson2D.PathWarm.TrSets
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
public import Anderson2D.PathWarm.TsClean
public import Anderson2D.Stage.SmoothWindow

/-!
# Widths, the start and the set bounds from the caps

(21.6) [tr:width], the Ward bound, the caps (21.5) [tr:caps] at the start, and (21.2) [tr:sets] from
the caps.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds of the set kernel -/

/-- The Hilbert operator norm is nonnegative. -/
private theorem trWidth_op_nonneg (M : Matrix (Site l) (Site l) ℂ) : 0 ≤ opNorm M :=
  Real.sInf_nonneg fun _ h => h.1

/-- An operator bound bounds the operator norm. -/
private theorem trWidth_op_le {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) : opNorm M ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

/-- `𝒩_{F,S}(W)² ≥ 0`. -/
private theorem trWidth_nonneg (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) : 0 ≤ setSemiSq d F S W :=
  trWidth_op_nonneg _

/-- The masses of a state with `K, β, y > 0` are positive. -/
private theorem trWidth_mass (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x) (x : Site l) : 0 < d.mass x :=
  mul_pos (div_pos hβ hm) (pow_pos (hy x) 2)

/-- The entries of `1_FΓ_c(W)1_S`. -/
private theorem trWidth_entry (d : RespData l) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    (restr F * gammaC d W * restr S) x z =
      (((if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) : ℝ) : ℂ) := by
  rw [restr, restr, mul_diagonal, diagonal_mul, gammaC, of_apply]
  split_ifs <;> simp

/-- The norms of the entries of `1_FΓ_c(W)1_S`. -/
private theorem trWidth_norm_entry (d : RespData l) (hm : 0 < d.m) (F S : Finset (Site l))
    (W : Matrix (Site l) (Site l) ℂ) (x z : Site l) :
    ‖(restr F * gammaC d W * restr S) x z‖ =
      (if x ∈ F then 1 else 0) * (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) *
        (if z ∈ S then 1 else 0) := by
  rw [trWidth_entry, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have : 0 ≤ ‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z)) := by positivity
  split_ifs <;> simp [this]

/-- `𝒩_{F,S}(aW)² ≤ |a|²𝒩_{F,S}(W)²`. -/
private theorem trWidth_smul (d : RespData l) (F S : Finset (Site l)) (a : ℂ)
    (W : Matrix (Site l) (Site l) ℂ) :
    setSemiSq d F S (a • W) ≤ ‖a‖ ^ 2 * setSemiSq d F S W := by
  refine trWidth_op_le (mul_nonneg (sq_nonneg _) (trWidth_nonneg d F S W)) fun v => ?_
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
private theorem trWidth_schur (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (hW : ∀ x z, ‖W x z‖ = ‖W z x‖) {t : ℝ} (ht : 0 ≤ t)
    (hrow : ∀ x, ∑ z, ‖W x z‖ ^ 2 ≤ t * (d.m * d.mass x)) (F S : Finset (Site l)) :
    setSemiSq d F S W ≤ t := by
  refine trWidth_op_le ht fun v => ?_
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
      rw [norm_mul, trWidth_norm_entry d hm]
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
private theorem trWidth_hs (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (W : Matrix (Site l) (Site l) ℂ) (F S : Finset (Site l)) {J : ℝ} (hJ : 0 ≤ J)
    (hcol : ∀ z, ∑ x, (‖W x z‖ ^ 2 / (d.m * Real.sqrt (d.mass x * d.mass z))) ^ 2 ≤
      d.mass z * J) :
    setSemiSq d F S W ≤ Real.sqrt (J * ∑ x ∈ S, d.mass x) := by
  have hS : 0 ≤ ∑ x ∈ S, d.mass x := Finset.sum_nonneg fun x _ => (hc x).le
  refine trWidth_op_le (Real.sqrt_nonneg _) fun v => ?_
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
      rw [norm_mul, trWidth_norm_entry d hm]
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
private theorem trWidth_col (d : RespData l) (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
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

/-! ### The resolvents `(A − it)⁻¹` of a Hermitian `A` -/

/-- `‖(A − it)v‖² = ‖Av‖² + t²‖v‖²` for a Hermitian `A`. -/
private theorem trWidth_shift_sq {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ)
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
private theorem trWidth_isUnit {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) {t : ℝ}
    (ht : t ≠ 0) : IsUnit (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := trWidth_shift_sq hA t v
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
private theorem trWidth_adj {A : Matrix (Site l) (Site l) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))ᴴ =
      A - (Complex.I * ((-t : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) := by
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hA.eq]
  congr 2
  simp [Complex.conj_ofReal]

/-- The resolvents at two shifts commute. -/
private theorem trWidth_comm (A : Matrix (Site l) (Site l) ℂ) (s t : ℝ) :
    Commute (A - (Complex.I * (s : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))
      (A - (Complex.I * (t : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ)) :=
  ((Commute.refl A).sub_right ((Commute.one_right A).smul_right _)).sub_left
    (((Commute.one_left A).smul_left _).sub_right
      (((Commute.one_left (1 : Matrix (Site l) (Site l) ℂ)).smul_left _).smul_right _))

/-- An invertible matrix commutes through: `M⁻¹N = NM⁻¹` when `MN = NM`. -/
private theorem trWidth_comm_left {M N : Matrix (Site l) (Site l) ℂ} (h : Commute M N)
    (hM : IsUnit M.det) : Commute M⁻¹ N := by
  have h1 : M⁻¹ * (M * N) * M⁻¹ = M⁻¹ * (N * M) * M⁻¹ := by rw [h.eq]
  rw [← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM, Matrix.one_mul] at h1
  rw [← Matrix.mul_assoc M⁻¹ N, Matrix.mul_assoc (M⁻¹ * N), mul_nonsing_inv _ hM,
    Matrix.mul_one] at h1
  exact h1.symm

/-- The squared `ℓ²` norm of `Mv` is the form of `M*M`. -/
private theorem trWidth_sq (M : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    ((∑ a, ‖(M *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  have h : ∀ u : Site l → ℂ, ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, Complex.star_def,
      Complex.conj_mul']
  rw [h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- Equal Gram matrices give equal lengths. -/
private theorem trWidth_gram {M N : Matrix (Site l) (Site l) ℂ} (h : Mᴴ * M = Nᴴ * N)
    (v : Site l → ℂ) : ∑ a, ‖(M *ᵥ v) a‖ ^ 2 = ∑ a, ‖(N *ᵥ v) a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [trWidth_sq, trWidth_sq, h]

/-! ### The passive matrices at `C⁻¹ = L − i` -/

/-- The complex form of a real symmetric `L` is Hermitian and symmetric. -/
private theorem trWidth_herm (d : RespData l) (hL : (realL d).IsSymm) :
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
private theorem trWidth_passive (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    passiveC d.C w = ((realL d).map Complex.ofReal -
        (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ ∧
      passiveN d.C w = (w : ℂ) • (passiveC d.C w * (passiveC d.C w)ᴴ) ∧
      (passiveC d.C w)ᵀ = passiveC d.C w := by
  set A := (realL d).map Complex.ofReal with hA
  obtain ⟨hAh, hAs⟩ := trWidth_herm d hL
  rw [← hA] at hAh hAs
  have e : passiveC d.C w = (A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [passiveC, hroot, sub_sub, ← add_smul]
    congr 3
    push_cast
    ring
  have hu := trWidth_isUnit hAh hw.ne'
  have hu' := trWidth_isUnit hAh (neg_ne_zero.2 hw.ne')
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  have hPh : (R⁻¹)ᴴ = (A - (Complex.I * ((-w : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ))⁻¹ := by
    rw [conjTranspose_nonsing_inv, hR, trWidth_adj hAh]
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
private theorem trWidth_C (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) : d.C = passiveC d.C 1 := by
  obtain ⟨hAh, -⟩ := trWidth_herm d hL
  have hu := trWidth_isUnit hAh (one_ne_zero (α := ℝ))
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
private theorem trWidth_entries (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) :
    (∀ x z, ‖passiveC d.C w x z‖ = ‖passiveC d.C w z x‖) ∧
      (∀ x z, passiveN d.C w x z = (((passiveC d.C w x z).im : ℝ) : ℂ)) ∧
      ∀ x, (passiveN d.C w x x).re = w * ∑ z, ‖passiveC d.C w x z‖ ^ 2 := by
  obtain ⟨-, hN, hsym⟩ := trWidth_passive d hroot hL w hw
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

/-- `𝒩_{F,S}(N_ω)² ≤ 𝒩_{F,S}(C_ω)²`, since `|N_ω| ≤ |C_ω|` entrywise. -/
private theorem trWidth_N_le (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w : ℝ) (hw : 0 < w) (F S : Finset (Site l)) :
    setSemiSq d F S (passiveN d.C w) ≤ setSemiSq d F S (passiveC d.C w) := by
  refine setSemiSq_mono_entry d hm hβ hy F S fun x z => ?_
  rw [(trWidth_entries d hroot hL w hw).2.1 x z, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

/-- The Ward bound at width `ω ≥ 1` from `p_{ω,x} ≤ C_P`. -/
private theorem trWidth_ward_w (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (CP : ℝ)
    (hP : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP)
    (w : ℝ) (hw : 1 ≤ w) (F S : Finset (Site l)) :
    setSemiSq d F S (passiveC d.C w) ≤ CP / w := by
  have hw0 : 0 < w := by linarith
  have hc := trWidth_mass d hm hβ hy
  obtain ⟨hs, -, hrow⟩ := trWidth_entries d hroot hL w hw0
  have h0 : 0 ≤ CP := by
    have h := hP w hw 0
    refine le_trans (div_nonneg ?_ (mul_pos hm (hc 0)).le) h
    rw [hrow]
    exact mul_nonneg hw0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine trWidth_schur d hm hc _ hs (div_nonneg h0 hw0.le) (fun x => ?_) F S
  have h := hP w hw x
  rw [div_le_iff₀ (mul_pos hm (hc x)), hrow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hw0, mul_comm]
  exact h

/-- `‖𝒦_1‖ ≤ 1`: at `ω = 1` the diagonal `ν = diag G` gives `p_{1,x} = 1`. -/
private theorem trWidth_ward_one (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β)
    (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (hdiag : ∀ x, d.ν x = d.G x x) (F S : Finset (Site l)) :
    setSemiSq d F S d.C ≤ 1 := by
  have hc := trWidth_mass d hm hβ hy
  obtain ⟨hs, hN, hrow⟩ := trWidth_entries d hroot hL 1 one_pos
  have hC := trWidth_C d hroot hL
  rw [hC]
  refine trWidth_schur d hm hc _ hs zero_le_one (fun x => le_of_eq ?_) F S
  have h1 := hrow x
  rw [one_mul] at h1
  rw [one_mul, ← h1, hN, Complex.ofReal_re, ← hC]
  have e : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
    have hsq : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    rw [hdiag x]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (d.β : ℂ) * d.G x x * hsq
  rw [e, Complex.im_ofReal_mul]
  change d.β * d.y x * d.y x = d.m * (d.β / d.m * d.y x ^ 2)
  field_simp

/-- The data of §21 at a positive solution: `K, β, y > 0`, `C⁻¹ = L − i` with `L` real symmetric,
and `ν = diag G`. -/
private theorem trWidth_rootState (d : RespData l) (hd : RootState d) :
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

/-! ### The four statements -/

/-- (21.6) [tr:width]: `Y_ω(S) ≤ ω²Y_1(S)`. -/
theorem tr_width (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ x, 0 < d.y x)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (S : Finset (Site l)) (w : ℝ) (hw : 1 ≤ w) :
    setSemiSq d S S (passiveC d.C w) ≤ w ^ 2 * setSemiSq d S S d.C := by
  have hw0 : 0 < w := by linarith
  have hC1 := trWidth_C d hroot hL
  obtain ⟨hAh, -⟩ := trWidth_herm d hL
  set A := (realL d).map Complex.ofReal with hA
  set R := A - (Complex.I * ((1 : ℝ) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  set Rw := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hRw
  have hC : d.C = R⁻¹ := hC1.trans (trWidth_passive d hroot hL 1 one_pos).1
  have hP : passiveC d.C w = Rw⁻¹ := (trWidth_passive d hroot hL w hw0).1
  have huR : IsUnit R.det := trWidth_isUnit hAh one_ne_zero
  have huw : IsUnit Rw.det := trWidth_isUnit hAh hw0.ne'
  have hRinv : d.C⁻¹ = R := by
    rw [hroot, hR, Complex.ofReal_one, mul_one]
  have huC : IsUnit d.C.det := by
    rw [hC]
    exact isUnit_nonsing_inv_det _ huR
  have hsymC : ∀ x z, d.C z x = d.C x z := fun x z => by
    have h := (trWidth_passive d hroot hL 1 one_pos).2.2
    rw [← hC1] at h
    have := congrFun (congrFun h x) z
    simpa only [transpose_apply] using this
  set X := passiveC d.C w * d.C with hX
  have hXdef : X = Rw⁻¹ * d.C := by rw [hX, hP]
  -- the resolvent identity `C_ω = C + i(ω − 1)C_ωC`
  have hres : passiveC d.C w = d.C + (Complex.I * ((w - 1 : ℝ) : ℂ)) • X := by
    have hdiff : R - Rw = (Complex.I * ((w - 1 : ℝ) : ℂ)) •
        (1 : Matrix (Site l) (Site l) ℂ) := by
      rw [hR, hRw]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    have h1 : Rw⁻¹ * (R - Rw) * R⁻¹ = Rw⁻¹ - R⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ huR,
        Matrix.mul_one, nonsing_inv_mul _ huw, Matrix.one_mul]
    rw [hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h1
    rw [hXdef, hP, hC, h1]
    abel
  -- `𝒩_S(C_ωC) ≤ 𝒩_S(C)` by (21.3) [tr:sand]
  have key : setSemiSq d S S X ≤ setSemiSq d S S d.C := by
    set N := d.C * d.Cᴴ with hNdef
    open scoped ComplexOrder in
    have hNpsd : N.PosSemidef := posSemidef_self_mul_conjTranspose _
    open scoped MatrixOrder ComplexOrder in
    obtain ⟨Y, hYY, hYh⟩ : ∃ Y : Matrix (Site l) (Site l) ℂ, Y * Y = N ∧ Y.IsHermitian :=
      ⟨CFC.sqrt N, CFC.sqrt_mul_sqrt_self N hNpsd.nonneg,
        (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg N)).isHermitian⟩
    have huCH : IsUnit (d.Cᴴ).det := by
      rw [det_conjTranspose]
      exact huC.star
    have huN : IsUnit N.det := by
      rw [hNdef, det_mul]
      exact huC.mul huCH
    have huY : IsUnit Y.det := by
      have h := huN
      rw [← hYY, det_mul] at h
      exact isUnit_of_mul_isUnit_left h
    set T := Y⁻¹ * X * Y⁻¹ with hT
    have hYT : Y * T * Y = X := by
      rw [hT, show Y * (Y⁻¹ * X * Y⁻¹) * Y = (Y * Y⁻¹) * X * (Y⁻¹ * Y) by
        simp only [Matrix.mul_assoc], mul_nonsing_inv _ huY, nonsing_inv_mul _ huY,
        Matrix.one_mul, Matrix.mul_one]
    have hT1 : OpNormLe T 1 := by
      intro v
      rw [one_pow, one_mul]
      set u := Y⁻¹ *ᵥ v with hu
      have hv : v = Y *ᵥ u := by
        rw [hu, mulVec_mulVec, mul_nonsing_inv _ huY, one_mulVec]
      have hTv : T *ᵥ v = Y⁻¹ *ᵥ (X *ᵥ u) := by
        rw [hT, hu, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      -- `‖v‖ = ‖C*u‖`
      have h1 : ∑ a, ‖v a‖ ^ 2 = ∑ a, ‖(d.Cᴴ *ᵥ u) a‖ ^ 2 := by
        rw [hv]
        refine trWidth_gram ?_ u
        rw [hYh.eq, hYY, conjTranspose_conjTranspose]
      -- `‖Tv‖ = ‖C⁻¹C_ωCu‖ = ‖C_ωu‖`
      have h2 : ∑ a, ‖(T *ᵥ v) a‖ ^ 2 = ∑ a, ‖(Rw⁻¹ *ᵥ u) a‖ ^ 2 := by
        have hgram : (Y⁻¹)ᴴ * Y⁻¹ = (d.C⁻¹)ᴴ * d.C⁻¹ := by
          rw [conjTranspose_nonsing_inv, hYh.eq, ← Matrix.mul_inv_rev, hYY, hNdef,
            Matrix.mul_inv_rev, conjTranspose_nonsing_inv]
        rw [hTv, trWidth_gram hgram]
        have h3 : d.C⁻¹ *ᵥ (X *ᵥ u) = Rw⁻¹ *ᵥ u := by
          rw [mulVec_mulVec]
          congr 1
          have hcm : Commute R Rw⁻¹ :=
            (trWidth_comm_left (trWidth_comm A w 1) huw).symm
          rw [hRinv, hXdef, hC, ← Matrix.mul_assoc, hcm.eq, Matrix.mul_assoc,
            mul_nonsing_inv _ huR, Matrix.mul_one]
        rw [h3]
      -- `‖C_ωu‖ ≤ ‖C*u‖`
      have h4 : ∑ a, ‖(Rw⁻¹ *ᵥ u) a‖ ^ 2 ≤ ∑ a, ‖(d.Cᴴ *ᵥ u) a‖ ^ 2 := by
        set Rm := A - (Complex.I * (((-1 : ℝ)) : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hRm
        have huRm : IsUnit Rm.det := trWidth_isUnit hAh (by norm_num)
        have hCH : d.Cᴴ = Rm⁻¹ := by
          rw [hC, conjTranspose_nonsing_inv, hR, trWidth_adj hAh]
        obtain ⟨z, hz⟩ : ∃ z : Site l → ℂ, z = d.Cᴴ *ᵥ u := ⟨_, rfl⟩
        rw [← hz]
        have huz : u = Rm *ᵥ z := by
          rw [hz, hCH, mulVec_mulVec, mul_nonsing_inv _ huRm, one_mulVec]
        obtain ⟨r, hr⟩ : ∃ r : Site l → ℂ, r = Rw⁻¹ *ᵥ z := ⟨_, rfl⟩
        have hzr : z = Rw *ᵥ r := by
          rw [hr, mulVec_mulVec, mul_nonsing_inv _ huw, one_mulVec]
        have hcm : Commute Rw⁻¹ Rm := trWidth_comm_left (trWidth_comm A w (-1)) huw
        have h5 : Rw⁻¹ *ᵥ u = Rm *ᵥ r := by
          calc Rw⁻¹ *ᵥ u = Rw⁻¹ *ᵥ (Rm *ᵥ z) := by rw [← huz]
            _ = Rm *ᵥ r := by rw [hr, mulVec_mulVec, mulVec_mulVec, hcm.eq]
        rw [h5, hzr, hRm, hRw, trWidth_shift_sq hAh, trWidth_shift_sq hAh]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        nlinarith
      rw [h2, h1]
      exact h4
    have h := tr_sand d hm hβ hy S S Y T hYh 1 zero_le_one hT1
    rw [hYT, one_pow, one_mul, Real.mul_self_sqrt (trWidth_nonneg d S S (Y * Y)), hYY] at h
    refine h.trans (setSemiSq_mono_entry d hm hβ hy S S fun x z => ?_)
    have hNC : N = passiveN d.C 1 := by
      rw [(trWidth_passive d hroot hL 1 one_pos).2.1, ← hC1, hNdef, Complex.ofReal_one, one_smul]
    rw [hNC, (trWidth_entries d hroot hL 1 one_pos).2.1 x z, Complex.norm_real, Real.norm_eq_abs,
      ← hC1]
    exact Complex.abs_im_le_norm _
  -- the triangle inequality
  have h1 := setSemiSq_add d hm hβ hy S S d.C ((Complex.I * ((w - 1 : ℝ) : ℂ)) • X)
  rw [← hres] at h1
  have h2 : setSemiSq d S S ((Complex.I * ((w - 1 : ℝ) : ℂ)) • X) ≤
      (w - 1) ^ 2 * setSemiSq d S S d.C := by
    refine (trWidth_smul d S S _ _).trans (mul_le_mul ?_ key (trWidth_nonneg _ _ _ _)
      (sq_nonneg _))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : Real.sqrt (setSemiSq d S S (passiveC d.C w)) ≤
      w * Real.sqrt (setSemiSq d S S d.C) := by
    have h4 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ w - 1)] at h4
    linarith
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [mul_pow, Real.sq_sqrt (trWidth_nonneg _ _ _ _), Real.sq_sqrt (trWidth_nonneg _ _ _ _)] at h5

/-- The Ward bound of §21.1: `‖𝒦_ω‖ ≤ C_P/ω`, and `‖𝒦_1‖ ≤ 1`. -/
theorem tr_ward (d : RespData l) (hd : RootState d) (CP : ℝ)
    (hP : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) :
    (∀ w : ℝ, 1 ≤ w → ∀ F S : Finset (Site l), setSemiSq d F S (passiveC d.C w) ≤ CP / w) ∧
      ∀ F S : Finset (Site l), setSemiSq d F S d.C ≤ 1 := by
  obtain ⟨hm, hβ, hy, hroot, hL, hdiag⟩ := trWidth_rootState d hd
  exact ⟨fun w hw F S => trWidth_ward_w d hm hβ hy hroot hL CP hP w hw F S,
    fun F S => trWidth_ward_one d hm hβ hy hroot hL hdiag F S⟩

/-- `y_x > 0` from `|y_x − 1| ≤ 𝔟^{−ϑ}` once `𝔪 ≥ 2^{A_b/ϑ}`. -/
private theorem trWidth_y {d : RespData l} {Ab ϑ 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (hϑ : 0 < ϑ)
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

/-- Interpolation of two bounds with weights `λ, 1 − λ`. -/
private theorem trWidth_interp {Y a b lam : ℝ} (hY : 0 ≤ Y) (h1 : Y ≤ a) (h2 : Y ≤ b)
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
private theorem trWidth_exp {CP w r : ℝ} (hCP : 0 < CP) (hw : 1 ≤ w) (hr : 0 < r) (hr1 : r ≤ 1) :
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

/-- The caps (21.5) [tr:caps] at `s₀` before correction, with fixed slack, from
`J ≤ 𝔟^{.0033}` ((19.4) [ts:flow]), (21.6) [tr:width] and the Ward bound. -/
theorem tr_start (CP CI Cb ϑ : ℝ) (hCP : 0 < CP) (hϑ : 0 < ϑ) : ∃ Hs : ℝ, 1 ≤ Hs ∧
    ∀ Ab H₀ H₁ H₂ : ℝ, 1 ≤ Ab → Hs ≤ H₀ → Hs ≤ H₁ → Hs ≤ H₂ → ∃ 𝔪₀ : ℝ,
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), TrInputs d 𝔪 𝔟 CP CI Cb ϑ →
    d.J 0 ≤ 𝔟 ^ (0.0033 : ℝ) → ∀ vlo : ℝ, 0 < vlo → TrCaps d 𝔪 H₀ H₁ H₂ 0.55 vlo := by
  have hM : (1 : ℝ) ≤ max 1 CP := le_max_left _ _
  refine ⟨4 * max 1 CP, by linarith, fun Ab H₀ H₁ H₂ hAb h0 h1 h2 => ⟨2 ^ (Ab / ϑ),
    fun 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 h𝔪𝔟 l _ d hd hJ vlo _ S => ?_⟩⟩
  have hAb0 : 0 < Ab := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := (Real.one_le_rpow one_le_two (div_nonneg hAb0.le hϑ.le)).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  obtain ⟨hm, hβ, hroot, hL, hdiag, hy1, -, hp, -⟩ := hd
  have hy := trWidth_y hAb0 hϑ h𝔟 h𝔪 h𝔪𝔟 hy1
  have hc := trWidth_mass d hm hβ hy
  have hsym : ∀ x z, ‖d.C x z‖ = ‖d.C z x‖ := fun x z => by
    rw [trWidth_C d hroot hL]
    exact (trWidth_entries d hroot hL 1 one_pos).1 x z
  set h := ∑ x ∈ S, d.mass x with hh
  have hh0 : 0 ≤ h := Finset.sum_nonneg fun x _ => (hc x).le
  set r := trRho 𝔪 h with hr
  have hfloor := trRho_floor (h := h) h𝔪1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) hfloor.1
  have hr1 : r ≤ 1 := hfloor.2
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b).le (by simp)) (sq_nonneg _)
  have hJ2 : d.J 0 ≤ 2 * 𝔪 ^ (0.0035 : ℝ) := by
    refine hJ.trans ((Real.rpow_le_rpow h𝔟.le h𝔟2 (by norm_num)).trans ?_)
    rw [Real.mul_rpow zero_le_two h𝔪0.le]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num))
      (Real.rpow_nonneg h𝔪0.le _) zero_le_two
    calc (2 : ℝ) ^ (0.0033 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  -- `X_1, Y_1 ≤ min(1, √(Jh)) ≤ 2ρ^{1/2}`
  have hhalf : ∀ F : Finset (Site l), setSemiSq d F S d.C ≤ 2 * r ^ (1 / 2 : ℝ) := fun F => by
    have hs : r ^ (1 / 2 : ℝ) = Real.sqrt r := (Real.sqrt_eq_rpow r).symm
    rw [hs]
    by_cases hcase : 𝔪 ^ (0.0035 : ℝ) * h ≤ 1
    · refine (trWidth_hs d hm hc d.C F S hJ0 (trWidth_col d hm hc hsym)).trans ?_
      have h3 : 𝔪 ^ (0.0035 : ℝ) * h ≤ r := by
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
      exact (trWidth_ward_one d hm hβ hy hroot hL hdiag F S).trans (by norm_num)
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
    have hY1 := trWidth_ward_w d hm hβ hy hroot hL CP hp w hw1 S S
    have hY2 : setSemiSq d S S (passiveC d.C w) ≤ w ^ 2 * (2 * r ^ (1 / 2 : ℝ)) :=
      (tr_width d hm hβ hy hroot hL S w hw1).trans
        (mul_le_mul_of_nonneg_left (hhalf S) (sq_nonneg _))
    have h3 := trWidth_interp (lam := 23 / 75) (trWidth_nonneg d S S _) hY2 hY1 (by norm_num)
      (by norm_num)
    refine h3.trans ((trWidth_exp hCP hw1 hr0 hr1).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hr0.le _)
    linarith

open scoped ComplexOrder in
/-- `2N_{ω'} − N_ω ⪰ 0` for `ω ≤ ω' ≤ 2ω`, by the multiplier `ω/(λ² + ω²)`. -/
private theorem trWidth_pos (d : RespData l)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hL : (realL d).IsSymm) (w w' : ℝ) (hw : 0 < w) (h1 : w ≤ w') (h2 : w' ≤ 2 * w) :
    (passiveN d.C w).PosSemidef ∧
      (((2 : ℝ) : ℂ) • passiveN d.C w' - passiveN d.C w).PosSemidef := by
  have hw' : 0 < w' := lt_of_lt_of_le hw h1
  obtain ⟨hPw, hNw, -⟩ := trWidth_passive d hroot hL w hw
  obtain ⟨hPw', hNw', -⟩ := trWidth_passive d hroot hL w' hw'
  obtain ⟨hAh, -⟩ := trWidth_herm d hL
  set A := (realL d).map Complex.ofReal with hA
  set R := A - (Complex.I * (w : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR
  set R' := A - (Complex.I * (w' : ℂ)) • (1 : Matrix (Site l) (Site l) ℂ) with hR'
  have hu : IsUnit R.det := trWidth_isUnit hAh hw.ne'
  have hu' : IsUnit R'.det := trWidth_isUnit hAh hw'.ne'
  set P := passiveC d.C w with hP
  set P' := passiveC d.C w' with hP'
  constructor
  · rw [hNw]
    exact (posSemidef_self_mul_conjTranspose P).smul (by exact_mod_cast hw.le)
  have hcomm : Commute R R' := trWidth_comm A w w'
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
    rw [trWidth_adj hAh]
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
    rw [hPw, hPw', Matrix.mul_assoc, (trWidth_comm_left hcomm.symm hu').eq,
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
private theorem trWidth_dyad {v : ℝ} (hv : 0 < v) :
    ∃ k : ℤ, v ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 2 * v := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow hv (one_lt_two (α := ℝ))
  refine ⟨n + 1, h2, ?_⟩
  rw [zpow_add_one₀ two_ne_zero, mul_comm (2 : ℝ) v]
  exact mul_lt_mul_of_pos_right h1 two_pos

/-- (21.2) [tr:sets] at every width and set from the caps (21.5) [tr:caps] with the permitted
factor two on the dyadic grid of extra widths from `v_lo ≤ β`. -/
theorem trSets_of_caps (Ab CP CI Cb ϑ H₀ H₁ H₂ : ℝ) (hAb : 1 ≤ Ab) (hCP : 0 < CP) (hϑ : 0 < ϑ)
    (hH₀ : 1 ≤ H₀) (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) : ∃ C₁ 𝔪₀ : ℝ, 0 < C₁ ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l] (d : RespData l), TrInputs d 𝔪 𝔟 CP CI Cb ϑ →
    d.β ≤ 𝔪 ^ (-(1 / 2 : ℝ)) → ∀ vlo : ℝ, 0 < vlo → vlo ≤ d.β →
    TrCaps d 𝔪 H₀ H₁ H₂ 2 vlo → TrSets d 𝔪 C₁ := by
  have _ := hH₀
  have h2b : (0 : ℝ) < 2 ^ (0.08 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hA1 : (0 : ℝ) ≤ 8 * 2 ^ (0.08 : ℝ) * H₁ :=
    mul_nonneg (mul_nonneg (by norm_num) h2b.le) (by linarith)
  refine ⟨CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂, max (2 ^ (Ab / ϑ)) 8, by linarith,
    fun 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 l _ d hd hβ2 vlo hvlo hvlo' hcaps S w hw => ?_⟩
  have hAb0 : 0 < Ab := by linarith
  have h𝔪8 : 8 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨hm, hβ, hroot, hL, -, hy1, -, hp, -⟩ := hd
  have hy := trWidth_y hAb0 hϑ h𝔟 ((le_max_left _ _).trans h𝔪) h𝔪𝔟 hy1
  set r := trRho 𝔪 (∑ x ∈ S, d.mass x) with hr
  have hfloor := trRho_floor (h := ∑ x ∈ S, d.mass x) h𝔪1
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔪0 _) hfloor.1
  have hr14 : 0 ≤ r ^ (0.14 : ℝ) := Real.rpow_nonneg hr0.le _
  have hw8 : 0 ≤ w ^ (-(0.08 : ℝ)) := Real.rpow_nonneg hw0.le _
  have hNP : setSemiSq d S S (passiveN d.C w) ≤ setSemiSq d S S (passiveC d.C w) :=
    trWidth_N_le d hm hβ hy hroot hL w hw0 S S
  have hgoal : ∀ K : ℝ, K ≤ CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂ →
      setSemiSq d S S (passiveN d.C w) ≤ K * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) →
      setSemiSq d S S (passiveN d.C w) ≤
        (CP + 8 * 2 ^ (0.08 : ℝ) * H₁ + 8 * H₂) * w ^ (-(0.08 : ℝ)) * r ^ (0.14 : ℝ) :=
    fun K hK h => h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hw8) hr14)
  obtain ⟨-, hcap1, hcap2⟩ := hcaps S
  by_cases hbig : 𝔪 ^ (0.002 : ℝ) ≤ w
  · -- above the cutoff: the Ward bound
    refine hgoal CP (by linarith) (hNP.trans ?_)
    refine (trWidth_ward_w d hm hβ hy hroot hL CP hp w hw S S).trans ?_
    have h1 : w ^ (-(0.92 : ℝ)) ≤ r ^ (0.14 : ℝ) := by
      have h2 : w ^ (-(0.92 : ℝ)) ≤ (𝔪 ^ (0.002 : ℝ)) ^ (-(0.92 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h𝔪0 _) hbig (by norm_num)
      have h3 : (𝔪 ^ (0.002 : ℝ)) ^ (-(0.92 : ℝ)) ≤ (𝔪 ^ (-(0.003 : ℝ))) ^ (0.14 : ℝ) := by
        rw [← Real.rpow_mul h𝔪0.le, ← Real.rpow_mul h𝔪0.le]
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      exact (h2.trans h3).trans
        (Real.rpow_le_rpow (Real.rpow_nonneg h𝔪0.le _) hfloor.1 (by norm_num))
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
          mul_le_mul h4 hcap1 (trWidth_nonneg _ _ _ _) (by norm_num)
      _ = 8 * (H₁ * r ^ (0.14 : ℝ)) * 1 := by ring
      _ ≤ 8 * (H₁ * r ^ (0.14 : ℝ)) * (2 ^ (0.08 : ℝ) * w ^ (-(0.08 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) h5)
      _ = _ := by ring
  · -- on the grid: positive order between comparable widths
    push Not at hsmall
    set v := d.β * (w - 1) with hv
    have hv0 : 0 < v := lt_of_lt_of_le hvlo hsmall
    obtain ⟨k, hk1, hk2⟩ := trWidth_dyad hv0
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
    obtain ⟨hpsd, hdiff⟩ := trWidth_pos d hroot hL w w' hw0 hww' hw'2
    refine hgoal (8 * H₂) (by linarith) ?_
    have h1 := setSemiSq_mono_pos d hm hβ hy S hpsd hdiff
    have h2 := trWidth_smul d S S ((2 : ℝ) : ℂ) (passiveN d.C w')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_two] at h2
    have h3 := trWidth_N_le d hm hβ hy hroot hL w' hw'0 S S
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

end Anderson2D.PathWarm
