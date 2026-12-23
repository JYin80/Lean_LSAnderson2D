module

public import Anderson2D.Stage.Tests
public import Anderson2D.Stage.ProcessJoin
public import Anderson2D.Stage.StartTests
public import Anderson2D.Stage.StartProb
public import Anderson2D.Stage.Window

/-!
# Scalar estimates of the stage process

The positive solution at the nodes of the stage process, the deterministic state lemmas of
§14.1 (Ward structure, (14.7) [wa:scalar], the inverse on fields, the `𝒱` line, the injection
estimate, (14.5) [wa:power]), the scalar part of (14.2) [wa:ordinary] and the cooperative
barrier.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- The positive solution at a state: `β > 0`, `K > 0`, and the resolvent is the inverse of the
pencil of (4.2) at a positive root `ν` for a real symmetric matrix `H` and an energy `E`. -/
def RootState (d : RespData l) : Prop :=
  0 < d.β ∧ 0 < d.m ∧ ∃ (H : Matrix (Site l) (Site l) ℂ) (E : ℝ),
    RealSym H ∧ IsPositiveRoot H E d.β d.ν ∧ d.G = (fieldPencil H E d.β d.ν)⁻¹

/-! ### The Ward structure of a positive solution -/

/-- The Ward identities of a positive solution: positive field and masses, a complex symmetric
normal `C` with `C − Cᴴ = 2i C Cᴴ`, the row sums `∑_b |C_ab|² = Kc_a`, an invertible `C` and
`Im C_aa = Kc_a`. -/
private theorem rs_ward (d : RespData l) (hd : RootState d) :
    (∀ a, 0 < d.y a) ∧ (∀ a, 0 < d.mass a) ∧ d.Cᵀ = d.C ∧
      d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) ∧ d.C * d.Cᴴ = d.Cᴴ * d.C ∧
      (∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a) ∧ IsUnit d.C.det ∧
      (∀ a, (d.C a a).im = d.m * d.mass a) := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hy : ∀ a, 0 < d.y a := fun a => hν.2.2 a
  have hh : 0 < d.h := div_pos hβ hm
  have hmass : ∀ a, 0 < d.mass a := fun a => mul_pos hh (pow_pos (hy a) 2)
  have hmh : d.m * d.h = d.β := mul_div_cancel₀ d.β hm.ne'
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  have hsym : d.Cᵀ = d.C := by
    ext a b
    simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
    ring
  have hHs : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian :=
    hH.1.sub (isHermitian_one.smul (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E))
  have hGK : (H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
      diagonal (fun z => (d.β : ℂ) * d.ν z)) * d.G = 1 := by
    have e : fieldPencil H E d.β d.ν = H - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ) -
        diagonal (fun z => (d.β : ℂ) * d.ν z) := by
      rw [fieldPencil, ← diagonal_smul]
      rfl
    rw [← e, hG]
    exact mul_nonsing_inv _ hν.1
  have him : ∀ z, ((d.β : ℂ) * d.ν z).im = d.β * d.y z := fun z => Complex.im_ofReal_mul _ _
  have hW := Ward.normalized_resolvent hHs hGK fun z => by
    rw [him]
    exact (mul_pos hβ (hy z)).le
  have hCR : (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) * d.G *
      (diagonal fun z => (Real.sqrt ((d.β : ℂ) * d.ν z).im : ℂ)) = d.C := by
    ext a b
    have hsq : (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) = (d.β : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ.le]
    rw [mul_diagonal, diagonal_mul, him, him, Real.sqrt_mul hβ.le, Real.sqrt_mul hβ.le]
    simp only [RespData.C, of_apply]
    push_cast
    linear_combination (Real.sqrt (d.y a) : ℂ) * d.G a b * (Real.sqrt (d.y b) : ℂ) * hsq
  simp only [hCR] at hW
  obtain ⟨hcol, hnormal⟩ := hW
  have hcomm : d.Cᴴ * d.C = d.C * d.Cᴴ := hnormal.star_comm_self.eq
  have hskew : d.C - d.Cᴴ = (2 * Complex.I) • (d.Cᴴ * d.C) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose] at hcol
    ext a b
    rw [Matrix.smul_apply, ← hcol, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hskew' : d.C - d.Cᴴ = (2 * Complex.I) • (d.C * d.Cᴴ) := by rw [← hcomm]; exact hskew
  have hdiag : ∀ a, (d.C a a).im = d.m * d.mass a := fun a => by
    have hGa : d.G a a = d.ν a := by
      rw [hG]
      exact (hν.2.1 a).symm
    have hsq : (Real.sqrt (d.y a) : ℂ) * (Real.sqrt (d.y a) : ℂ) = (d.y a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
    have hCa : d.C a a = ((d.β * d.y a : ℝ) : ℂ) * d.ν a := by
      simp only [RespData.C, of_apply, hGa]
      push_cast
      linear_combination (d.β : ℂ) * d.ν a * hsq
    rw [hCa, Complex.im_ofReal_mul]
    change d.β * d.y a * d.y a = d.m * (d.h * d.y a ^ 2)
    rw [← mul_assoc, hmh]
    ring
  have hrow : ∀ a, ∑ b, ‖d.C a b‖ ^ 2 = d.m * d.mass a := fun a => by
    have e : (d.C * d.Cᴴ) a a = ((∑ b, ‖d.C a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]
      push_cast
      exact Finset.sum_congr rfl fun b _ => by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj']
    have e2 := congrArg Complex.im (congrFun (congrFun hskew' a) a)
    rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, e, smul_eq_mul] at e2
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat] at e2
    rw [← hdiag a]
    linarith
  have hdet : IsUnit d.C.det := by
    have hGd : IsUnit d.G.det := by
      rw [hG]
      exact isUnit_nonsing_inv_det _ hν.1
    have hR : d.C = diagonal (fun a => ((d.β * Real.sqrt (d.y a) : ℝ) : ℂ)) * d.G *
        diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
      ext a b
      simp only [RespData.C, mul_diagonal, diagonal_mul, of_apply]
      push_cast
      ring
    rw [hR, det_mul, det_mul, det_diagonal, det_diagonal]
    refine ((IsUnit.mk0 _ ?_).mul hGd).mul (IsUnit.mk0 _ ?_)
    · rw [Finset.prod_ne_zero_iff]
      intro a _
      exact Complex.ofReal_ne_zero.mpr (mul_pos hβ (Real.sqrt_pos.mpr (hy a))).ne'
    · rw [Finset.prod_ne_zero_iff]
      intro a _
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hy a)).ne'
  exact ⟨hy, hmass, hsym, hskew', hcomm.symm, hrow, hdet, hdiag⟩

/-- The absorption identity: for a Hermitian `H` and a diagonal `D`,
`−Im ⟨v, (H − D)v⟩ = Σ_z Im D_z |v_z|²`. -/
private theorem rs_absorb (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (v : Site l → ℂ) :
    -(star v ⬝ᵥ ((H - diagonal D) *ᵥ v)).im = ∑ z, (D z).im * ‖v z‖ ^ 2 := by
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [sub_mulVec, dotProduct_sub, Complex.sub_im, h0, zero_sub, neg_neg, dotProduct,
    Complex.im_sum]
  simp_rw [mulVec_diagonal]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

/-- A Hermitian matrix minus a diagonal of imaginary parts at least `c ≥ 0` is bounded below:
`c‖v‖ ≤ ‖(H − D)v‖`. -/
private theorem rs_lower (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (c : ℝ) (hD : ∀ z, c ≤ (D z).im) (v : Site l → ℂ) :
    c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ≤
      ‖(WithLp.toLp 2 ((H - diagonal D) *ᵥ v) : EuclideanSpace ℂ (Site l))‖ := by
  set V := (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l)) with hV
  set W := (WithLp.toLp 2 ((H - diagonal D) *ᵥ v) : EuclideanSpace ℂ (Site l)) with hW
  have hlow : ‖V‖ * (c * ‖V‖) ≤ ‖V‖ * ‖W‖ := by
    calc ‖V‖ * (c * ‖V‖) = ∑ z, c * ‖v z‖ ^ 2 := by
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
          ring
      _ ≤ ∑ z, (D z).im * ‖v z‖ ^ 2 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hD z) (sq_nonneg _)
      _ = -(star v ⬝ᵥ ((H - diagonal D) *ᵥ v)).im := (rs_absorb H hH D v).symm
      _ ≤ ‖star v ⬝ᵥ ((H - diagonal D) *ᵥ v)‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ = ‖inner ℂ V W‖ := by rw [hV, hW, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
      _ ≤ ‖V‖ * ‖W‖ := norm_inner_le_norm _ _
  rcases (norm_nonneg V).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left hlow h

/-- A Hermitian matrix minus a diagonal with positive imaginary parts is invertible. -/
private theorem rs_isUnit (H : Matrix (Site l) (Site l) ℂ) (hH : H.IsHermitian)
    (D : Site l → ℂ) (hD : ∀ z, 0 < (D z).im) : IsUnit (H - diagonal D).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hs := rs_absorb H hH D v
  rw [hMv, dotProduct_zero, Complex.zero_im, neg_zero] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (hD z).le (sq_nonneg ‖v z‖)).mp hs.symm
  apply hv
  funext z
  have := hz z (Finset.mem_univ z)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hD z).ne'
  · simpa using h

/-- For a Hermitian `L` and `w > 0`, `(L − iw)⁻¹` is a contraction of norm `1/w`. -/
private theorem rs_resolvent_le {L : Matrix (Site l) (Site l) ℂ} (hL : L.IsHermitian) {w : ℝ}
    (hw : 0 < w) : OpNormLe ((L - diagonal fun _ => Complex.I * (w : ℂ))⁻¹) (1 / w) := by
  set D : Site l → ℂ := fun _ => Complex.I * (w : ℂ) with hD
  have hDim : ∀ z, 0 < (D z).im := fun z => by simpa [hD] using hw
  have hdet := rs_isUnit L hL D hDim
  intro x
  set u := (L - diagonal D)⁻¹ *ᵥ x with hu
  have hAu : (L - diagonal D) *ᵥ u = x := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 := rs_lower L hL D w (fun z => by simp [hD]) u
  rw [hAu] at h1
  have e1 : ∀ v : Site l → ℂ, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ ^ 2 =
      ∑ a, ‖v a‖ ^ 2 := fun v => EuclideanSpace.norm_sq_eq _
  have h2 : (w * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Site l))‖) ^ 2 ≤
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Site l))‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, e1, e1] at h2
  have h3 : ∑ a, ‖u a‖ ^ 2 ≤ (1 / w) ^ 2 * ∑ a, ‖x a‖ ^ 2 := by
    have : (1 / w) ^ 2 * (w ^ 2 * ∑ a, ‖u a‖ ^ 2) ≤ (1 / w) ^ 2 * ∑ a, ‖x a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ∑ a, ‖u a‖ ^ 2 = (1 / w) ^ 2 * (w ^ 2 * ∑ a, ‖u a‖ ^ 2) := by field_simp
      _ ≤ _ := this
  exact h3

/-- At a positive solution `C⁻¹ = L − i` with `L` Hermitian, so `C_ω = (L − iω)⁻¹`. -/
private theorem rs_passive (d : RespData l) (hd : RootState d) (w : ℝ) (hw : 1 ≤ w) :
    OpNormLe (passiveC d.C w) (1 / w) := by
  obtain ⟨-, -, -, hskew, -, -, hdet, -⟩ := rs_ward d hd
  set X := d.C⁻¹ with hX
  have hXC : X * d.C = 1 := nonsing_inv_mul _ hdet
  have hXH : Xᴴ = X + (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
    have h1 : Xᴴ - X = (2 * Complex.I) • (1 : Matrix (Site l) (Site l) ℂ) := by
      have hCX : d.Cᴴ * Xᴴ = 1 := by rw [← conjTranspose_mul, hXC, conjTranspose_one]
      have e := congrArg (fun M => X * M * Xᴴ) hskew
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc X d.C, hXC, Matrix.one_mul, Matrix.mul_assoc X d.Cᴴ] at e
      rw [hCX, Matrix.mul_one] at e
      simpa only [Matrix.mul_assoc, hCX, Matrix.mul_one, Matrix.one_mul] using e
    rw [← h1]
    abel
  have hL : (X + Complex.I • (1 : Matrix (Site l) (Site l) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_add, hXH, conjTranspose_smul, conjTranspose_one]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_I]
    ring
  have hw0 : 0 < w := by linarith
  have e : passiveC d.C w = ((X + Complex.I • (1 : Matrix (Site l) (Site l) ℂ)) -
      diagonal fun _ => Complex.I * (w : ℂ))⁻¹ := by
    unfold passiveC
    congr 1
    ext a b
    by_cases h : a = b
    · subst h
      simp [diagonal_apply_eq]
      ring
    · simp [h, hX]
  rw [e]
  exact rs_resolvent_le hL hw0

/-- `P_xz = |C_xz|²/(Kc_x)`. -/
private theorem rs_P_eq (d : RespData l) (hm : 0 < d.m) (hmass : ∀ a, 0 < d.mass a) (x z : Site l) :
    d.P x z = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := by
  have := (hmass z).ne'
  have := (hmass x).ne'
  have := hm.ne'
  rw [RespData.P, RespData.D]
  field_simp

/-- The weighted Laplacian form: `2⟨f, 𝓛f⟩ = Σ_{xz} T⁰_xz (f_x − f_z)²` when `T⁰` is symmetric with
row sums `c`. -/
private theorem rs_lap_form (d : RespData l) (hT : ∀ x z, d.T0 x z = d.T0 z x)
    (hrow : ∀ x, ∑ z, d.T0 x z = d.mass x) (f : Site l → ℝ) :
    2 * (f ⬝ᵥ (d.Lap *ᵥ f)) = ∑ x, ∑ z, d.T0 x z * (f x - f z) ^ 2 := by
  have e1 : ∑ x, ∑ z, d.T0 x z * (f x - f z) ^ 2 = ∑ x, ∑ z, (d.T0 x z * f x ^ 2 -
      2 * (d.T0 x z * (f x * f z)) + d.T0 x z * f z ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  have hA : ∑ x, ∑ z, d.T0 x z * f x ^ 2 = ∑ x, d.mass x * f x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hrow x]
  have hB : ∑ x, ∑ z, d.T0 x z * f z ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by
      rw [← Finset.sum_mul, ← hrow z]
      exact congrArg (· * f z ^ 2) (Finset.sum_congr rfl fun x _ => hT x z)
  have hC : f ⬝ᵥ (d.Lap *ᵥ f) =
      (∑ x, d.mass x * f x ^ 2) - ∑ x, ∑ z, d.T0 x z * (f x * f z) := by
    simp only [dotProduct, mulVec, RespData.Lap, Matrix.sub_apply, of_apply, diagonal_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun z _ => by ring
  rw [e1, hC]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hA, hB]
  ring

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal is Hermitian. -/
private theorem bs_herm {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    (respHam' H0 Z).IsHermitian :=
  hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (Z x)))

omit [NeZero l] in
/-- A real symmetric base matrix shifted by a real diagonal has real entries. -/
private theorem bs_real {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) (Z : Site l → ℝ) :
    ∀ x z, (respHam' H0 Z x z).im = 0 := by
  intro x z
  rw [respHam', Matrix.add_apply, Complex.add_im]
  have h2 : (diagonal (fun x => ((Z x : ℝ) : ℂ)) x z).im = 0 := by
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  rw [hH.2 x z, h2, add_zero]

/-! ### The corrected process is a positive solution -/

section Roots

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The base matrix before the first join is the hopping matrix. -/
private theorem sr_stageBase_zero {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) :
    stageBase Y c ω 0 = hopping l := by
  ext x z
  simp [stageBase]

/-- A continuation step returns a positive root at its state. -/
private theorem sr_contStep_root {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : contStep E γ ρ p ν₀ = some ν) : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν := by
  unfold contStep at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.exists.choose_spec.1

/-- A step with base `H₀` returns a positive root for `H₀ + diag(Z)` at its state. -/
private theorem sr_baseStep_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  unfold baseStep at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.exists.choose_spec.1

/-- The §13 root is a positive root at each node where it exists. -/
private theorem sr_rootPath_root {E γ ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} : ∀ (i : ℕ) {ν : Site l → ℂ}, rootPath E γ ρ m g ω i = some ν →
      IsPositiveRoot (respHam (gridX g γ i ω)) E (remVar γ (gridTime g i)) ν
  | 0, _, h => by
    have h' := sr_contStep_root h
    exact h'
  | i + 1, _, h => by
    rw [rootPath] at h
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
    have h' := sr_contStep_root h2
    exact h'

/-- A stage run after at least one step is a positive root at its node. -/
private theorem sr_baseRun_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {k₀ : ℕ} {ν₀ : Option (Site l → ℂ)} (r : ℕ) {ν : Site l → ℂ}
    (h : baseRun H0 E γ ρ g ω k₀ ν₀ (r + 1) = some ν) :
    IsPositiveRoot (respHam' H0 (gridX g γ (k₀ + r + 1) ω)) E
      (remVar γ (gridTime g (k₀ + r + 1))) ν := by
  rw [baseRun] at h
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
  have h' := sr_baseStep_root h2
  exact h'

/-- The incoming root at join `j` is a positive root for the base `H₀^{(j)}` at node `k_j`. -/
private theorem sr_stagePreRoot_root {κ : Type*} {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {c : StageCorr l (GridSpace (Site l) n Ωs) κ} {k : ℕ → ℕ} (hk : StrictMono k)
    {ω : GridSpace (Site l) n Ωs} : ∀ (j : ℕ) {ν : Site l → ℂ},
      stagePreRoot E 𝔪 𝔟 ρ m g c k ω j = some ν →
      IsPositiveRoot (respHam' (stageBase m.im c ω j) (gridX g (1 / 𝔪) (k j) ω)) E
        (remVar (1 / 𝔪) (gridTime g (k j))) ν
  | 0, _, h => by
    rw [sr_stageBase_zero]
    exact sr_rootPath_root (k 0) h
  | j + 1, _, h => by
    obtain ⟨r, hr⟩ : ∃ r, k (j + 1) - k j = r + 1 :=
      ⟨k (j + 1) - k j - 1, by have := hk (Nat.lt_add_one j); omega⟩
    have hn : k j + r + 1 = k (j + 1) := by have := hk (Nat.lt_add_one j); omega
    simp only [stagePreRoot, hr] at h
    have := sr_baseRun_root r h
    rwa [hn] at this

/-- The last join of a node of stage `j` is `j`. -/
private theorem sr_lastJoin_eq {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

end Roots

/-! #### Real symmetry of the base matrices -/

/-- The hopping matrix is Hermitian. -/
private theorem sr_hopping_herm : (hopping l).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h₁ : ∀ e : Site l, (x = y + e) ↔ (y = x - e) := fun e => by
    constructor <;> rintro rfl <;> abel
  have h₂ : ∀ e : Site l, (x = y - e) ↔ (y = x + e) := fun e => by
    constructor <;> rintro rfl <;> abel
  simp only [hopping, Matrix.of_apply, star_add, apply_ite star, star_one, star_zero, h₁, h₂]
  ring

/-- The hopping matrix has real entries. -/
private theorem sr_hopping_real : ∀ x z : Site l, (hopping l x z).im = 0 := by
  intro x z
  simp only [hopping, Matrix.of_apply]
  split_ifs <;> simp

/-- The installation of a symmetric matrix is symmetric. -/
private theorem sr_install_symm (V Ψ : Matrix (Site l) (Site l) ℝ) (hΨ : Ψᵀ = Ψ) :
    (install V Ψ)ᵀ = install V Ψ := by
  have hW : (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V := by
    have h : IsSelfAdjoint (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V) := cfc_predicate _ V
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact h.star_eq
  simp only [install, transpose_mul, hW, hΨ, Matrix.mul_assoc]

/-- The installed correction is symmetric. -/
private theorem sr_corrE_symm {Ω κ : Type*} (c : StageCorr l Ω κ) (j : ℕ) (ω : Ω) :
    (stageCorrE c j ω)ᵀ = stageCorrE c j ω := by
  classical
  unfold stageCorrE
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun i _ => sr_install_symm _ _ ?_
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- The base matrices are real symmetric. -/
private theorem sr_stageBase_realSym {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ) :
    RealSym (stageBase Y c ω j) := by
  have hS : ((∑ j' ∈ Finset.range j, stageCorrE c j' ω)ᵀ) = ∑ j' ∈ Finset.range j,
      stageCorrE c j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => sr_corrE_symm c j' ω
  refine ⟨?_, fun x z => ?_⟩
  · refine sr_hopping_herm.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBase, sr_hopping_real]

/-- Scaling a matrix by a nonzero real scales its inverse by the reciprocal. -/
private theorem sr_inv_smul {Y : ℝ} (hY : Y ≠ 0) (A : Matrix (Site l) (Site l) ℂ) :
    ((Y : ℂ) • A)⁻¹ = ((Y⁻¹ : ℝ) : ℂ) • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have : Invertible (Y : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hY)
    rw [Matrix.inv_smul A _ hA, invOf_eq_inv]
    push_cast
    rfl
  · have h : ¬ IsUnit ((Y : ℂ) • A).det := by
      rw [Matrix.det_smul]
      exact fun h => hA (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

omit [NeZero l] in
/-- Scaling the state by `Y`: the pencil of `(Y H, Y E, Y²β, ν/Y)` is `Y` times the pencil of
`(H, E, β, ν)`. -/
private theorem sr_pencil_scale (A : Matrix (Site l) (Site l) ℂ) (E β Y : ℝ) (ν : Site l → ℂ)
    (hY : Y ≠ 0) :
    fieldPencil ((Y : ℂ) • A) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil A E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      diagonal_apply_eq, smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- The state (11.1) for a real symmetric base at a positive root is a positive solution. -/
private theorem sr_baseData_rootState (H0 : Matrix (Site l) (Site l) ℂ) (hH : RealSym H0)
    (E γ Y : ℝ) (hγ : 0 < γ) (hY : 0 < Y) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    RootState (baseData H0 E γ Y p ν) := by
  have hb : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hY0 : Y ≠ 0 := hY.ne'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
  have hscale := sr_pencil_scale (respHam' H0 p.1) E (remVar γ p.2) Y ν hY0
  have hHerm := bs_herm hH p.1
  refine ⟨by change 0 < Y ^ 2 * remVar γ p.2; positivity,
    by change 0 < 1 / (γ * Y); positivity, (Y : ℂ) • respHam' H0 p.1, Y * E, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · refine Matrix.IsHermitian.ext fun x z => ?_
    have := hHerm.apply x z
    simp only [Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, this]
  · intro x z
    rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, bs_real hH p.1 x z, mul_zero]
  · change IsUnit (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ))).det
    rw [hscale, Matrix.det_smul]
    exact IsUnit.mul (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hY')) hν.1
  · intro x
    change ν x / (Y : ℂ) = (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
      (fun x => ν x / (Y : ℂ)))⁻¹ x x
    rw [hscale, sr_inv_smul hY0, Matrix.smul_apply, smul_eq_mul, ← hν.2.1 x]
    push_cast
    field_simp
  · intro x
    change 0 < (ν x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (hν.2.2 x) hY
  · change ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹ =
      (fieldPencil ((Y : ℂ) • respHam' H0 p.1) (Y * E) (Y ^ 2 * remVar γ p.2)
        (fun x => ν x / (Y : ℂ)))⁻¹
    rw [hscale, sr_inv_smul hY0]

/-- The continued state of Proposition 9 [co:jump] at a positive solution with `t < 1` is a
positive solution at the level of the data: its resolvent is invertible, its field is the
diagonal of its resolvent, and the field has positive imaginary part. -/
private theorem sr_jump_root (d : RespData l) (hd : RootState d)
    (ℰ : Matrix (Site l) (Site l) ℝ) (t : ℝ) (ht : t < 1)
    (hroot : d.C⁻¹ = (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ))
    (hok : JumpOk d ℰ t) :
    IsUnit (jumpState d ℰ t).G.det ∧ (∀ x, (jumpState d ℰ t).ν x = (jumpState d ℰ t).G x x) ∧
      ∀ x, 0 < ((jumpState d ℰ t).ν x).im := by
  classical
  obtain ⟨hy, hmass, -, -, -, -, hdet, hdiag⟩ := rs_ward d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hGν : ∀ x, d.G x x = d.ν x := fun x => by
    rw [hG]
    exact (hν.2.1 x).symm
  set u := hok.exists.choose with hu
  have hspec := hok.exists.choose_spec
  have hub : ∀ x, ‖u x‖ ≤ t := hspec.1
  have hfix : fieldMap (realL d) 1 (jumpPhi d ℰ) (jumpW d) u = u := hspec.2
  have hjs : jumpState d ℰ t =
      ⟨d.m, d.β, (diagonal (jumpRinv d)).map Complex.ofReal *
        (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ *
        (diagonal (jumpRinv d)).map Complex.ofReal,
        fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    rw [jumpState, dite_eq_left_of_eq_true (eq_true hok)]
  have hres : CommonJump.resolvent (realL d) = d.C := by
    rw [CommonJump.resolvent, ← hroot]
    exact Matrix.nonsing_inv_nonsing_inv _ hdet
  set Pi := CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u with hPi
  have hw : ∀ x, jumpW d x = d.m * d.mass x := fun x => by
    simp only [jumpW, RespData.mass, RespData.h]
    field_simp
  have hw0 : ∀ x, 0 < jumpW d x := fun x => by
    simp only [jumpW]
    exact mul_pos hβ (pow_pos (hy x) 2)
  have hwc : ∀ x, ((jumpW d x : ℝ) : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hw0 x).ne'
  have hfixx : ∀ x, (Pi⁻¹ - d.C) x x = (jumpW d x : ℂ) * u x := fun x => by
    have h1 := congrFun hfix x
    simp only [fieldMap, hres] at h1
    rw [div_eq_iff (hwc x)] at h1
    rw [h1]
    ring
  -- the fixed point has `‖u‖ ≤ t < 1`, so the pencil is invertible
  have hPiu : IsUnit Pi.det := by
    by_contra hn
    obtain ⟨x⟩ : Nonempty (Site l) := inferInstance
    have h1 := hfixx x
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.sub_apply, Matrix.zero_apply] at h1
    have h2 := congrArg Complex.im h1
    rw [Complex.sub_im, Complex.zero_im, hdiag x, Complex.im_ofReal_mul, ← hw x] at h2
    have h3 : (u x).im = -1 := by
      have hne := (hw0 x).ne'
      have h5 : jumpW d x * ((u x).im + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h hne
      · linarith
    have h4 : |(u x).im| ≤ ‖u x‖ := Complex.abs_im_le_norm _
    rw [h3] at h4
    have := hub x
    norm_num at h4
    linarith
  have hDr : IsUnit (diagonal (fun x => ((jumpRinv d x : ℝ) : ℂ))).det := by
    rw [det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro x _
    rw [jumpRinv]
    exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 (mul_pos hβ (hy x))).ne')
  have hGdef : (jumpState d ℰ t).G =
      diagonal (fun x => ((jumpRinv d x : ℝ) : ℂ)) * Pi⁻¹ *
        diagonal (fun x => ((jumpRinv d x : ℝ) : ℂ)) := by
    rw [hjs, Matrix.diagonal_map (by simp)]
  have hνdef : ∀ x, (jumpState d ℰ t).ν x = d.ν x + (d.y x : ℂ) * u x := fun x => by
    rw [hjs]
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hGdef, det_mul, det_mul]
    exact (hDr.mul (isUnit_nonsing_inv_det _ hPiu)).mul hDr
  · rw [hνdef, hGdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h1 : Pi⁻¹ x x = d.C x x + (jumpW d x : ℂ) * u x := by
      have := hfixx x
      rw [Matrix.sub_apply] at this
      linear_combination this
    have hsq : (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) = (d.y x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
    have hCa : d.C x x = ((d.β * d.y x : ℝ) : ℂ) * d.ν x := by
      simp only [RespData.C, of_apply, hGν]
      push_cast
      linear_combination (d.β : ℂ) * d.ν x * hsq
    have hr : ((jumpRinv d x : ℝ) : ℂ) * ((jumpRinv d x : ℝ) : ℂ) = ((d.β * d.y x : ℝ) : ℂ)⁻¹ := by
      rw [jumpRinv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (mul_pos hβ (hy x)).le]
      push_cast
      rfl
    have hbc : ((d.β * d.y x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos hβ (hy x)).ne'
    have hyc : (d.y x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    have hβc : (d.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    calc d.ν x + (d.y x : ℂ) * u x
        = ((jumpRinv d x : ℝ) : ℂ) * ((jumpRinv d x : ℝ) : ℂ) * (Pi⁻¹ x x) := by
          rw [hr, h1, hCa]
          simp only [jumpW]
          push_cast at hbc ⊢
          field_simp
      _ = _ := by ring
  · rw [hνdef, Complex.add_im, Complex.im_ofReal_mul]
    have h1 : (d.ν x).im = d.y x := rfl
    have h2 : -1 < (u x).im := by
      have h3 : |(u x).im| ≤ ‖u x‖ := Complex.abs_im_le_norm _
      have h4 := hub x
      have h5 := neg_abs_le (u x).im
      linarith
    rw [h1]
    have := hy x
    nlinarith

section Nodes

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The corrected process of Proposition 8 is the positive solution at every successful node: at
the incoming state of a join, and at every node from `k₀` on (after the correction at a join). -/
theorem stage_rootState (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟) (ω : GridSpace (Site l) n Ωs) :
    (∀ j, (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome →
      RootState (stagePre E 𝔪 𝔟 ρ m g c k ω j)) ∧
    ∀ i, k 0 ≤ i → (stageRoot E 𝔪 𝔟 ρ m g c k ω i).isSome →
      RootState (stageData E 𝔪 𝔟 ρ m g c k ω i) := by
  let _ : ∀ k, MeasurableSpace (Ωs k) := fun _ => ⊤
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have ht : tStar 𝔟 < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg h𝔟 ?_
    norm_num [bcExp, kwExp]
  -- the incoming state at a join
  have hpre : ∀ j, (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome →
      RootState (stagePre E 𝔪 𝔟 ρ m g c k ω j) := by
    intro j hj
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hj
    have hroot := sr_stagePreRoot_root (𝔟 := 𝔟) (ρ := ρ) (c := c) hk j hν
    have hpre' : stagePre E 𝔪 𝔟 ρ m g c k ω j = baseData (stageBase m.im c ω j) E (1 / 𝔪) m.im
        (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) ν := by
      simp only [stagePre, stagePreOf, hν, Option.getD_some]
    rw [hpre']
    exact sr_baseData_rootState _ (sr_stageBase_realSym _ c ω j) E (1 / 𝔪) m.im hγ hY _ ν hroot
  refine ⟨hpre, fun i hi hiS => ?_⟩
  have hk0 : ¬ i < k 0 := not_lt.2 hi
  set J := lastJoin k i with hJdef
  have hJ : k J ≤ i := Nat.findGreatest_spec (P := fun j => k j ≤ i) (Nat.zero_le i) hi
  rcases hJ.eq_or_lt with h | h
  · -- a join node
    clear_value J
    obtain ⟨j, rfl⟩ : ∃ j, k j = i := ⟨J, h⟩
    have hk0' : ¬ k j < k 0 := hk0
    have hlj := sr_lastJoin_eq hk (le_refl (k j)) (hk (Nat.lt_add_one j))
    simp only [stageRoot, hk0', ↓reduceIte, hlj, Nat.sub_self, baseRun] at hiS
    have hpre_some : (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome := by
      cases hν : stagePreRoot E 𝔪 𝔟 ρ m g c k ω j with
      | none => simp [stagePost, hν] at hiS
      | some _ => rfl
    obtain ⟨ν₀, hν⟩ := Option.isSome_iff_exists.1 hpre_some
    have hJok : JumpOk (stagePreOf E 𝔪 m g c k ω j (some ν₀)) (stageCorrE c j ω) (tStar 𝔟) := by
      by_contra hn
      simp [stagePost, hν, hn] at hiS
    have hok : JumpOk (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟) := by
      rw [stagePre, hν]
      exact hJok
    have hd := hpre j hpre_some
    have hroot := (stagePre_root E 𝔪 𝔟 ρ m g c k hk h𝔪 hY ω j hpre_some).2
    obtain ⟨hGu, hνG, hIm⟩ := sr_jump_root _ hd _ _ ht hroot hok
    have hjoin := stageData_join E 𝔪 𝔟 ρ m g c k hk h𝔪 hY ω j hpre_some hok
    have hpost : stagePost E 𝔪 𝔟 m g c k ω j (some ν₀) = some (fun x => (m.im : ℂ) *
        (jumpState (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟)).ν x) := by
      simp only [stagePost, Option.bind_some, hJok, ↓reduceIte, stagePre, hν]
    have hSR : stageRoot E 𝔪 𝔟 ρ m g c k ω (k j) = some (fun x => (m.im : ℂ) *
        (jumpState (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟)).ν x) := by
      simp only [stageRoot, hk0', ↓reduceIte, hlj, Nat.sub_self, baseRun, hν]
      exact hpost
    have hSD : stageData E 𝔪 𝔟 ρ m g c k ω (k j) =
        baseData (stageBase m.im c ω (j + 1)) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) (fun x => (m.im : ℂ) *
            (jumpState (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟)).ν x) := by
      simp only [stageData, hk0', ↓reduceIte, hlj, hSR, Option.getD_some]
    set d := stagePre E 𝔪 𝔟 ρ m g c k ω j with hddef
    set Hn := stageBase m.im c ω (j + 1) with hHn
    set pj := (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) with hpj
    set νn : Site l → ℂ := fun x => (m.im : ℂ) * (jumpState d (stageCorrE c j ω) (tStar 𝔟)).ν x
      with hνn
    have hEq : baseData Hn E (1 / 𝔪) m.im pj νn = jumpState d (stageCorrE c j ω) (tStar 𝔟) := by
      rw [← hSD]
      exact hjoin
    set P' := fieldPencil (respHam' Hn pj.1) E (remVar (1 / 𝔪) pj.2) νn with hP'
    have hGeq : ((m.im⁻¹ : ℝ) : ℂ) • P'⁻¹ = (jumpState d (stageCorrE c j ω) (tStar 𝔟)).G :=
      congrArg RespData.G hEq
    have hPinv : P'⁻¹ = (m.im : ℂ) • (jumpState d (stageCorrE c j ω) (tStar 𝔟)).G := by
      rw [← hGeq, smul_smul]
      push_cast
      rw [mul_inv_cancel₀ hYc, one_smul]
    have hunit : IsUnit P'.det := by
      by_contra hn
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero] at hGeq
      rw [← hGeq] at hGu
      simp at hGu
    have hproot : IsPositiveRoot (respHam' Hn pj.1) E (remVar (1 / 𝔪) pj.2) νn := by
      refine ⟨hunit, fun x => ?_, fun x => ?_⟩
      · rw [hPinv, Matrix.smul_apply, smul_eq_mul, ← hνG x]
      · change 0 < ((m.im : ℂ) * (jumpState d (stageCorrE c j ω) (tStar 𝔟)).ν x).im
        rw [Complex.im_ofReal_mul]
        exact mul_pos hY (hIm x)
    rw [hSD]
    exact sr_baseData_rootState Hn (sr_stageBase_realSym _ c ω (j + 1)) E (1 / 𝔪) m.im hγ hY pj νn
      hproot
  · -- a node inside a stage
    obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hiS
    have hν0 := hν
    simp only [stageRoot, hk0, ↓reduceIte] at hν
    obtain ⟨r, hr⟩ : ∃ r, i - k J = r + 1 := ⟨i - k J - 1, by omega⟩
    rw [hr] at hν
    have hroot := sr_baseRun_root r hν
    have hi' : k J + r + 1 = i := by omega
    rw [hi'] at hroot
    simp only [stageData, hk0, ↓reduceIte]
    rw [hν0, Option.getD_some]
    exact sr_baseData_rootState _ (sr_stageBase_realSym _ c ω (J + 1)) E (1 / 𝔪) m.im hγ hY _ ν
      hroot

end Nodes

/-- The Ward structure at a positive solution: `𝒫` is a `c`-reversible Markov kernel with
`|𝒬| = 𝒫`, positive masses, `𝓛 ⪰ 0`, and `‖C_ω‖ ≤ 1/ω` for `ω ≥ 1`. -/
theorem field_markov (d : RespData l) (hd : RootState d) :
    (∀ x z, 0 ≤ d.P x z) ∧ (∀ x, ∑ z, d.P x z = 1) ∧
    (∀ x z, d.mass x * d.P x z = d.mass z * d.P z x) ∧
    (∀ x z, ‖d.Qd x z‖ = d.P x z) ∧ (∀ x, 0 < d.mass x) ∧
    LoewnerLe 0 d.Lap ∧ ∀ w : ℝ, 1 ≤ w → OpNormLe (passiveC d.C w) (1 / w) := by
  obtain ⟨hy, hmass, hsym, -, -, hrow, -⟩ := rs_ward d hd
  have hm := hd.2.1
  have hβ := hd.1
  have hP := rs_P_eq d hm hmass
  have hCsym : ∀ x z, d.C z x = d.C x z := fun x z => by
    have := congrFun (congrFun hsym x) z
    simpa only [transpose_apply] using this
  have hnorm : ∀ x z, ‖d.C z x‖ = ‖d.C x z‖ := fun x z => by rw [hCsym x z]
  refine ⟨fun x z => ?_, fun x => ?_, fun x z => ?_, fun x z => ?_, hmass, ?_,
    fun w hw => rs_passive d hd w hw⟩
  · rw [hP]
    have := mul_pos hm (hmass x)
    positivity
  · simp_rw [hP]
    rw [← Finset.sum_div, hrow x]
    exact div_self (mul_pos hm (hmass x)).ne'
  · rw [hP, hP, hnorm x z]
    have := (mul_pos hm (hmass x)).ne'
    have := (mul_pos hm (hmass z)).ne'
    have := (hmass x).ne'
    have := (hmass z).ne'
    field_simp
  · have hyx := hy x
    have hyz := hy z
    have hCn : ‖d.C x z‖ ^ 2 = d.β ^ 2 * d.y x * d.y z * ‖d.G x z‖ ^ 2 := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hyx.le, Real.sq_sqrt hyz.le]
      ring
    have hmx : d.m * d.mass x = d.β * d.y x ^ 2 := by
      simp only [RespData.mass, RespData.h]
      field_simp
    rw [hP, hCn, hmx]
    simp only [RespData.Qd, of_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ, abs_of_pos (div_pos hyz hyx)]
    field_simp
  · intro f
    have hT : ∀ x z, d.T0 x z = d.T0 z x := fun x z => by simp only [RespData.T0, hnorm x z]
    have hTrow : ∀ x, ∑ z, d.T0 x z = d.mass x := fun x => by
      simp only [RespData.T0]
      rw [← Finset.sum_div, hrow x]
      field_simp
    have key := rs_lap_form d hT hTrow f
    have h0 : 0 ≤ ∑ x, ∑ z, d.T0 x z * (f x - f z) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ =>
        mul_nonneg (div_nonneg (sq_nonneg _) hm.le) (sq_nonneg _)
    rw [zero_mulVec, dotProduct_zero]
    linarith


/-- (14.7) [wa:scalar], the unweighted estimates of (13.8) [cl:mixed] at a positive solution:
`‖C‖⁴_{2→4,c} ≤ 2Kε^{1/3}` and `‖C‖_mix ≲ K^{1/2}ε^{1/6}`, `ε = J₀/K`, with a universal
constant. -/
theorem wa_scalar : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d →
    (∀ x : Site l → ℂ, wNorm 4 d.mass (d.C *ᵥ x) ^ 4 ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * wNorm 2 d.mass x ^ 4) ∧
    MixLe d.mass d.C (C * Real.sqrt d.m * (d.J 0 / d.m) ^ (1 / 6 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := cl_mixed
  refine ⟨C, hC, fun l _ d ⟨hβ, hm, H, E, hH, hroot, hG⟩ => ?_⟩
  exact h l H E d hH.1 hH.2 hβ hm hroot hG

/-! ### The inverse on fields -/

/-- Neumann decomposition: `f = Σ_{n<N} 𝒬ⁿ (1 − 𝒬) f + 𝒬ᴺ f`. -/
private theorem fi_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ) (f : ι → ℂ)
    (N : ℕ) : f = (∑ n ∈ Finset.range N, (Q ^ n) *ᵥ ((1 - Q) *ᵥ f)) + (Q ^ N) *ᵥ f := by
  have h : ∑ n ∈ Finset.range N, (Q ^ n) *ᵥ ((1 - Q) *ᵥ f) = (1 - Q ^ N) *ᵥ f := by
    rw [← geom_sum_mul_neg, ← mulVec_mulVec, ← Matrix.sum_mulVec]
  rw [h, sub_mulVec, one_mulVec, sub_add_cancel]

/-- The inverse of `I − 𝒬` on the supremum norm when `|𝒬| ≤ 𝒫` with `𝒫` stochastic,
`‖𝒬‖_{L²(c)} ≤ 1/4` and `Σ c ≤ R² c_x`: `‖f‖_∞ ≤ (log₄ R + 3)‖(I − 𝒬)f‖_∞`. -/
private theorem fi_sup_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    {P : Matrix ι ι ℝ} {c : ι → ℝ} {R : ℝ} (hc : ∀ x, 0 < c x) (hQP : ∀ x z, ‖Q x z‖ ≤ P x z)
    (hP : ∀ x, ∑ z, P x z = 1)
    (hQ2 : ∀ f : ι → ℂ, ∑ x, c x * ‖(Q *ᵥ f) x‖ ^ 2 ≤ 1 / 16 * ∑ x, c x * ‖f x‖ ^ 2)
    (hR : 1 ≤ R) (hsum : ∀ x, ∑ z, c z ≤ R ^ 2 * c x) (f : ι → ℂ) {B : ℝ}
    (hB : ∀ x, ‖((1 - Q) *ᵥ f) x‖ ≤ B) (x : ι) :
    ‖f x‖ ≤ (Real.logb 4 R + 3) * B := by
  set g := (1 - Q) *ᵥ f with hg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hP0 : ∀ x z, 0 ≤ P x z := fun x z => (norm_nonneg _).trans (hQP x z)
  -- the supremum bound is preserved by `𝒬`
  have hsup : ∀ (h : ι → ℂ) (b : ℝ), (∀ y, ‖h y‖ ≤ b) → ∀ y, ‖(Q *ᵥ h) y‖ ≤ b := by
    intro h b hh y
    calc ‖(Q *ᵥ h) y‖ = ‖∑ z, Q y z * h z‖ := rfl
      _ ≤ ∑ z, ‖Q y z * h z‖ := norm_sum_le _ _
      _ ≤ ∑ z, P y z * b := Finset.sum_le_sum fun z _ => by
          rw [norm_mul]
          exact mul_le_mul (hQP y z) (hh z) (norm_nonneg _) (hP0 y z)
      _ = b := by rw [← Finset.sum_mul, hP y, one_mul]
  have hpow_sup : ∀ n y, ‖((Q ^ n) *ᵥ g) y‖ ≤ B := by
    intro n
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      intro y
      rw [pow_succ', ← mulVec_mulVec]
      exact hsup _ _ ih y
  -- the weighted `L²` bound of the powers
  have hpow_L2 : ∀ (n : ℕ) (h : ι → ℂ), ∑ y, c y * ‖((Q ^ n) *ᵥ h) y‖ ^ 2 ≤
      (1 / 16) ^ n * ∑ y, c y * ‖h y‖ ^ 2 := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (hQ2 _).trans (mul_le_mul_of_nonneg_left (ih h) (by norm_num))
  have hpt : ∀ (h : ι → ℂ) (y : ι), c y * ‖h y‖ ^ 2 ≤ ∑ z, c z * ‖h z‖ ^ 2 := fun h y =>
    Finset.single_le_sum (f := fun z => c z * ‖h z‖ ^ 2)
      (fun z _ => mul_nonneg (hc z).le (sq_nonneg _)) (Finset.mem_univ y)
  -- the number of powers paid at the supremum norm
  set n₀ : ℕ := ⌈Real.logb 4 R⌉₊ with hn₀
  have hlog0 : 0 ≤ Real.logb 4 R := Real.logb_nonneg (by norm_num) hR
  have hn₀le : (n₀ : ℝ) ≤ Real.logb 4 R + 1 := (Nat.ceil_lt_add_one hlog0).le
  have hRc4 : R ^ 2 ≤ 16 ^ n₀ := by
    have h1 : Real.logb 4 R ≤ n₀ := Nat.le_ceil _
    have hR4 : R ≤ 4 ^ n₀ := by
      calc R = 4 ^ Real.logb 4 R := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ 4 ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 4 ^ n₀ := Real.rpow_natCast _ _
    calc R ^ 2 ≤ (4 ^ n₀) ^ 2 := pow_le_pow_left₀ (by linarith) hR4 2
      _ = 16 ^ n₀ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- powers beyond `n₀` decay geometrically at the supremum norm
  have htail_g : ∀ m y, ‖((Q ^ (n₀ + m)) *ᵥ g) y‖ ≤ (1 / 2) ^ m * B := by
    intro m y
    have h1 := (hpt _ y).trans (hpow_L2 (n₀ + m) g)
    have h2 : ∑ z, c z * ‖g z‖ ^ 2 ≤ B ^ 2 * (R ^ 2 * c y) := by
      calc ∑ z, c z * ‖g z‖ ^ 2 ≤ ∑ z, c z * B ^ 2 := Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2) (hc z).le
        _ = B ^ 2 * ∑ z, c z := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ B ^ 2 * (R ^ 2 * c y) := mul_le_mul_of_nonneg_left (hsum y) (sq_nonneg _)
    have hcy := (hc y).le
    have h3 : c y * ‖((Q ^ (n₀ + m)) *ᵥ g) y‖ ^ 2 ≤ c y * ((1 / 2) ^ m * B) ^ 2 := by
      calc c y * ‖((Q ^ (n₀ + m)) *ᵥ g) y‖ ^ 2 ≤ (1 / 16) ^ (n₀ + m) * (B ^ 2 * (R ^ 2 * c y)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / 16) ^ (n₀ + m) * (B ^ 2 * (16 ^ n₀ * c y)) := by gcongr
        _ = (1 / 16) ^ m * (B ^ 2 * c y) := by
            rw [pow_add]
            have : (1 / 16 : ℝ) ^ n₀ * 16 ^ n₀ = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination (B ^ 2 * c y * (1 / 16) ^ m) * this
        _ ≤ (1 / 4) ^ m * (B ^ 2 * c y) := by
            gcongr
            norm_num
        _ = c y * ((1 / 2) ^ m * B) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
              show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
            ring
    have h4 := le_of_mul_le_mul_left h3 (hc y)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  -- the sum of the first `n₀ + M` terms
  have hhead : ∀ M, ∑ n ∈ Finset.range (n₀ + M), ‖((Q ^ n) *ᵥ g) x‖ ≤ (n₀ + 2) * B := by
    intro M
    rw [Finset.sum_range_add]
    have h1 : ∑ n ∈ Finset.range n₀, ‖((Q ^ n) *ᵥ g) x‖ ≤ n₀ * B := by
      calc _ ≤ ∑ n ∈ Finset.range n₀, B := Finset.sum_le_sum fun n _ => hpow_sup n x
        _ = n₀ * B := by simp
    have h2 : ∑ m ∈ Finset.range M, ‖((Q ^ (n₀ + m)) *ᵥ g) x‖ ≤ 2 * B := by
      calc _ ≤ ∑ m ∈ Finset.range M, (1 / 2) ^ m * B :=
            Finset.sum_le_sum fun m _ => htail_g m x
        _ = (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * B := by rw [Finset.sum_mul]
        _ ≤ 2 * B := mul_le_mul_of_nonneg_right (sum_geometric_two_le M) hB0
    linarith
  -- the remainder `𝒬ᴺ f` is small for large `N`
  set K : ℝ := (∑ z, c z * ‖f z‖ ^ 2) / c x with hK
  have hK0 : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun z _ =>
    mul_nonneg (hc z).le (sq_nonneg _)) (hc x).le
  have hrem : ∀ N, ‖((Q ^ N) *ᵥ f) x‖ ^ 2 ≤ (1 / 16) ^ N * K := by
    intro N
    have h1 := (hpt _ x).trans (hpow_L2 N f)
    rw [hK, mul_div_assoc', le_div_iff₀ (hc x), mul_comm]
    exact h1
  have hmain : ∀ M, ‖f x‖ ≤ (n₀ + 2) * B + ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ := by
    intro M
    calc ‖f x‖ = ‖((∑ n ∈ Finset.range (n₀ + M), (Q ^ n) *ᵥ g) + (Q ^ (n₀ + M)) *ᵥ f) x‖ := by
          rw [← fi_decomp Q f (n₀ + M)]
      _ ≤ (∑ n ∈ Finset.range (n₀ + M), ‖((Q ^ n) *ᵥ g) x‖) + ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ := by
          rw [Pi.add_apply, Finset.sum_apply]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
      _ ≤ (n₀ + 2) * B + ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ := by linarith [hhead M]
  have hfin : ‖f x‖ ≤ (n₀ + 2) * B := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε ^ 2 / (K + 1) by positivity)
      (show (1 / 16 : ℝ) < 1 by norm_num)
    have h1 : ‖((Q ^ (n₀ + M)) *ᵥ f) x‖ ^ 2 < ε ^ 2 := by
      calc _ ≤ (1 / 16) ^ (n₀ + M) * K := hrem _
        _ ≤ (1 / 16) ^ M * K := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hK0
        _ ≤ (1 / 16) ^ M * (K + 1) := by gcongr; linarith
        _ < ε ^ 2 / (K + 1) * (K + 1) := by gcongr
        _ = ε ^ 2 := by field_simp
    have h2 := (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp h1
    linarith [hmain M]
  calc ‖f x‖ ≤ (n₀ + 2) * B := hfin
    _ ≤ (Real.logb 4 R + 3) * B := mul_le_mul_of_nonneg_right (by linarith) hB0

/-- The number of sites of the torus is `l²`. -/
private theorem fi_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The inverse on fields at a positive solution with `‖Q‖ ≤ 1/4` and `y ∈ [1 − Δ, 1 + Δ]`,
`Δ ≤ 1/2`: `I − 𝒬` is invertible and `‖(I − 𝒬)⁻¹‖_{∞→∞} ≤ 3 + log₄(3l)`. -/
theorem field_inverse (d : RespData l) (hd : RootState d)
    (hQ : OpNormLe (analyticQ d.G d.β) (1 / 4)) (Δ : ℝ) (hΔ : Δ ≤ 1 / 2)
    (hy : ∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) :
    IsUnit (1 - d.Qd).det ∧ CFieldSupLe d.S (3 + Real.logb 4 (3 * l)) := by
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  have hd' : RootState d := ⟨hβ, hm, H, E, hH, hν, hG⟩
  obtain ⟨-, -, -, -, -, -, -, -, hdet, hbd⟩ := resp_markov hH.1 hH.2 d hm hβ hν hG
    (q := 1 / 4) ⟨by norm_num, by norm_num⟩ hQ
  refine ⟨hdet, fun f x => ?_⟩
  obtain ⟨hP0, hP1, -, hQP, hmass, -, -⟩ := field_markov d hd'
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hy12 : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := fun x => ⟨by linarith [(hy x).1],
    by linarith [(hy x).2]⟩
  have hh : 0 < d.h := div_pos hβ hm
  have hsum : ∀ x, ∑ z, d.mass z ≤ (3 * (l : ℝ)) ^ 2 * d.mass x := fun x => by
    have h1 : ∀ z, d.mass z ≤ d.h * (9 / 4) := fun z => by
      rw [RespData.mass]
      have := hy12 z
      have hy0 : 0 ≤ d.y z := by linarith
      have : d.y z ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ hy0 this.2 2
      nlinarith
    have h2 : d.h * (1 / 4) ≤ d.mass x := by
      rw [RespData.mass]
      have := (hy12 x).1
      have : (1 / 2 : ℝ) ^ 2 ≤ d.y x ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
      nlinarith
    calc ∑ z, d.mass z ≤ ∑ _z : Site l, d.h * (9 / 4) := Finset.sum_le_sum fun z _ => h1 z
      _ = (l : ℝ) ^ 2 * (d.h * (9 / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, fi_card]
      _ = (3 * (l : ℝ)) ^ 2 * (d.h * (1 / 4)) := by ring
      _ ≤ (3 * (l : ℝ)) ^ 2 * d.mass x := by gcongr
  have hQ2 : ∀ f : Site l → ℂ, ∑ x, d.mass x * ‖(d.Qd *ᵥ f) x‖ ^ 2 ≤
      1 / 16 * ∑ x, d.mass x * ‖f x‖ ^ 2 := fun f => by
    have := hbd f
    norm_num at this
    linarith
  set B : ℝ := ⨆ z, ‖f z‖ with hB
  have hfB : ∀ z, ‖f z‖ ≤ B := fun z => le_ciSup (f := fun z => ‖f z‖) (Finite.bddAbove_range _) z
  set u := d.S *ᵥ f with hu
  have hSu : (1 - d.Qd) *ᵥ u = f := by
    rw [hu, mulVec_mulVec, RespData.S, mul_nonsing_inv _ hdet, one_mulVec]
  have h := fi_sup_le (Q := d.Qd) (P := pKer d) (c := d.mass) (R := 3 * (l : ℝ)) hmass
    (fun x z => (hQP x z).le) hP1 hQ2 (by linarith) hsum u (B := B)
    (fun y => by rw [hSu]; exact hfB y) x
  linarith [h]

/-! ### The `𝒱` line -/

/-- The Euclidean norm of a vector `v : Site l → ℂ`. -/
def scalar_norm (v : Site l → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖

private theorem scalar_norm_sq (v : Site l → ℂ) :
    scalar_norm v ^ 2 = ∑ a, ‖v a‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

private theorem scalar_norm_nonneg (v : Site l → ℂ) : 0 ≤ scalar_norm v := norm_nonneg _

private theorem scalar_norm_add (v w : Site l → ℂ) :
    scalar_norm (v + w) ≤ scalar_norm v + scalar_norm w :=
  norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l)) (WithLp.toLp 2 w)

/-- `OpNormLe` as a bound on Euclidean norms. -/
private theorem opNormLe_iff {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t) :
    OpNormLe M t ↔ ∀ x, scalar_norm (M *ᵥ x) ≤ t * scalar_norm x := by
  constructor
  · intro h x
    have := h x
    rw [← scalar_norm_sq, ← scalar_norm_sq, ← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (scalar_norm_nonneg _) (mul_nonneg ht (scalar_norm_nonneg _))
      two_ne_zero).mp this
  · intro h x
    have := pow_le_pow_left₀ (scalar_norm_nonneg _) (h x) 2
    rwa [mul_pow, scalar_norm_sq, scalar_norm_sq] at this

/-- Sums of operators. -/
private theorem opNormLe_add {A B : Matrix (Site l) (Site l) ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : OpNormLe A a) (hB : OpNormLe B b) : OpNormLe (A + B) (a + b) := by
  rw [opNormLe_iff (add_nonneg ha hb)]
  intro x
  rw [add_mulVec]
  calc scalar_norm (A *ᵥ x + B *ᵥ x)
      ≤ scalar_norm (A *ᵥ x) + scalar_norm (B *ᵥ x) := scalar_norm_add _ _
    _ ≤ a * scalar_norm x + b * scalar_norm x :=
        add_le_add ((opNormLe_iff ha).mp hA x) ((opNormLe_iff hb).mp hB x)
    _ = (a + b) * scalar_norm x := by ring

/-- A diagonal matrix of bounded entries. -/
private theorem opNormLe_diagonal {v : Site l → ℂ} {t : ℝ} (hv : ∀ a, ‖v a‖ ≤ t) :
    OpNormLe (diagonal v) t := by
  intro x
  simp only [mulVec_diagonal, norm_mul, mul_pow]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hv a) 2) (sq_nonneg _)

/-- Monotonicity of the operator bound. -/
private theorem opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (htt : t ≤ t') : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `log₄(3 l) ≤ 1 + log l` for `l ≥ 1`. -/
private theorem logb_three_le {l : ℕ} (hl : 1 ≤ l) :
    Real.logb 4 (3 * (l : ℝ)) ≤ 1 + Real.log l := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog4 : 1 ≤ Real.log 4 := by
    have h := Real.exp_one_lt_d9
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith
  have hl0 : 0 ≤ Real.log l := Real.log_nonneg hl'
  have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.logb, Real.log_mul (by norm_num) (by positivity), div_le_iff₀ (by linarith)]
  nlinarith

/-- The `𝒱` line of (14.2) [wa:ordinary] from (13.9) [cl:basic] and the inverse on fields:
`‖v‖_∞ + ‖𝒱‖ ≤ C(1 + log l)√ε` under the hypotheses of `field_inverse`. -/
theorem ord_basic : ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) [NeZero l] (d : RespData l), RootState d →
    OpNormLe (analyticQ d.G d.β) (1 / 4) → ∀ Δ : ℝ, Δ ≤ 1 / 2 →
    (∀ x, 1 - Δ ≤ d.y x ∧ d.y x ≤ 1 + Δ) →
    (∀ x, ‖d.v x‖ ≤ C * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)) ∧
    OpNormLe d.Vc (C * (1 + Real.log l) * Real.sqrt (d.J 0 / d.m)) := by
  refine ⟨20, by norm_num, fun l _ d hd hQ Δ hΔ hy => ?_⟩
  obtain ⟨hdet, hsup⟩ := field_inverse d hd hQ Δ hΔ hy
  have hd' := hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  obtain ⟨hy0, hmass, hsym, -, -, hrow, -⟩ := rs_ward d hd'
  obtain ⟨-, -, hBop⟩ := resp_drift hH.1 hH.2 (q := 1 / 4) (J := d.J 0) d hm hβ hν hG
    ⟨by norm_num, by norm_num⟩ hQ le_rfl
  have h4 : (2 + 1 / 4 : ℝ) / (1 - 1 / 4) ^ 2 = 4 := by norm_num
  rw [h4] at hBop
  set s : ℝ := Real.sqrt (d.J 0 / d.m) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hCsym : ∀ x z, d.C z x = d.C x z := fun x z => by
    have := congrFun (congrFun hsym x) z
    simpa only [transpose_apply] using this
  -- the pointwise bound on `g`
  have hg : ∀ z, ‖d.gd z‖ ≤ 4 * s := fun z => by
    have hpos : 0 < d.m * d.mass z := mul_pos hm (hmass z)
    set col : Site l → ℂ := fun y => d.C y z with hcol
    have e : (d.C * d.B * d.C) z z = ∑ y, d.C z y * (d.B *ᵥ col) y := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    have hcol2 : ∑ y, ‖col y‖ ^ 2 = d.m * d.mass z := by
      rw [← hrow z]
      exact Finset.sum_congr rfl fun y _ => by rw [hcol, hCsym]
    have h1 : ‖(d.C * d.B * d.C) z z‖ ^ 2 ≤ (d.m * d.mass z * (4 * s)) ^ 2 := by
      rw [e]
      calc ‖∑ y, d.C z y * (d.B *ᵥ col) y‖ ^ 2
          ≤ (∑ y, ‖d.C z y‖ * ‖(d.B *ᵥ col) y‖) ^ 2 := by
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun y _ => norm_mul _ _))) 2
        _ ≤ (∑ y, ‖d.C z y‖ ^ 2) * ∑ y, ‖(d.B *ᵥ col) y‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (d.m * d.mass z) * ((4 * s) ^ 2 * (d.m * d.mass z)) := by
            rw [hrow z]
            refine mul_le_mul_of_nonneg_left ?_ hpos.le
            rw [← hcol2]
            exact hBop col
        _ = (d.m * d.mass z * (4 * s)) ^ 2 := by ring
    have h2 : ‖(d.C * d.B * d.C) z z‖ ≤ d.m * d.mass z * (4 * s) :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
    simp only [RespData.gd]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith
  have hgsup : (⨆ z, ‖d.gd z‖) ≤ 4 * s := ciSup_le hg
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hK : 3 + Real.logb 4 (3 * (l : ℝ)) ≤ 4 + Real.log l := by
    have := logb_three_le hl1
    linarith
  have hl0 : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl1)
  have hvb : ∀ x, ‖d.v x‖ ≤ 4 * s * (4 + Real.log l) := fun x => by
    calc ‖d.v x‖ ≤ (3 + Real.logb 4 (3 * (l : ℝ))) * ⨆ z, ‖d.gd z‖ := hsup d.gd x
      _ ≤ (4 + Real.log l) * (4 * s) :=
          mul_le_mul hK hgsup (Real.iSup_nonneg fun z => norm_nonneg _) (by linarith)
      _ = 4 * s * (4 + Real.log l) := by ring
  refine ⟨fun x => (hvb x).trans (by nlinarith), ?_⟩
  have hdiag : OpNormLe (diagonal d.v) (4 * s * (4 + Real.log l)) := opNormLe_diagonal hvb
  have hsum := opNormLe_add (by positivity) (by positivity) hdiag hBop
  refine opNormLe_mono (by positivity) hsum ?_
  nlinarith

/-! ### The injection estimate and the power bound -/

/-- `‖f‖_{L²(c)} = (Σ c f²)^{1/2}` for nonnegative weights. -/
private theorem fieldNorm_two {c : Site l → ℝ} (f : Site l → ℝ) :
    fieldNorm 2 c f = Real.sqrt (∑ x, c x * f x ^ 2) := by
  unfold fieldNorm
  rw [Real.sqrt_eq_rpow]
  norm_num [sq_abs]

/-- `‖f‖_{L¹(c)} = Σ c |f|`. -/
private theorem fieldNorm_one {c : Site l → ℝ} (f : Site l → ℝ) :
    fieldNorm 1 c f = ∑ x, c x * |f x| := by
  unfold fieldNorm
  simp

/-- The `L²(c)` norm is nonnegative. -/
private theorem fieldNorm_two_nonneg {c : Site l → ℝ} (f : Site l → ℝ) : 0 ≤ fieldNorm 2 c f := by
  rw [fieldNorm_two]
  exact Real.sqrt_nonneg _

/-- Cauchy–Schwarz for the weighted pairing: `Σ c f g ≤ ‖f‖_{L²(c)} ‖g‖_{L²(c)}`. -/
private theorem pair_le {c : Site l → ℝ} (hc : ∀ x, 0 ≤ c x) (f g : Site l → ℝ) :
    ∑ x, c x * f x * g x ≤ fieldNorm 2 c f * fieldNorm 2 c g := by
  rw [fieldNorm_two, fieldNorm_two]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => Real.sqrt (c x) * f x)
    (fun x => Real.sqrt (c x) * g x)
  have e : ∀ (u : Site l → ℝ), ∑ x, (Real.sqrt (c x) * u x) ^ 2 = ∑ x, c x * u x ^ 2 := fun u =>
    Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hc x)]
  rw [e f, e g] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
  have := Real.mul_self_sqrt (hc x)
  linear_combination (-(f x * g x)) * this

/-- The injection estimate (13.15) [cl:inj] with a fixed coefficient, from the last line of
(14.2) [wa:ordinary]: for `θ > ϵ`, `⟨f, 𝒫f⟩_c ≤ θ‖f‖²_{L²(c)} + C_P²‖f‖²_{L¹(c)}/(4(θ − ϵ))`. -/
theorem ord_inj (d : RespData l) (CP ϵ θ : ℝ) (hc : ∀ x, 0 < d.mass x) (hϵ : 0 ≤ ϵ)
    (hθ : ϵ < θ)
    (hsm : ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + ϵ * fieldNorm 2 d.mass f)
    (f : Site l → ℝ) :
    ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ θ * (∑ x, d.mass x * f x ^ 2) +
      CP ^ 2 / (4 * (θ - ϵ)) * (∑ x, d.mass x * |f x|) ^ 2 := by
  have _ := hϵ
  have hc0 : ∀ x, 0 ≤ d.mass x := fun x => (hc x).le
  have hpf : ∀ x, (pKer d *ᵥ f) x = ∑ b, d.P x b * f b := fun x => rfl
  have h1 : ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤
      fieldNorm 2 d.mass f * fieldNorm 2 d.mass (pKer d *ᵥ f) := by
    simpa only [hpf] using pair_le hc0 f (pKer d *ᵥ f)
  set N2 := fieldNorm 2 d.mass f with hN2
  set N1 := ∑ x, d.mass x * |f x| with hN1
  have hN2sq : N2 ^ 2 = ∑ x, d.mass x * f x ^ 2 := by
    rw [hN2, fieldNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc0 x) (sq_nonneg _))]
  have hN20 : 0 ≤ N2 := fieldNorm_two_nonneg f
  have h2 := hsm f
  rw [fieldNorm_one] at h2
  rw [← hN1] at h2
  have h3 : fieldNorm 2 d.mass f * fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      N2 * (CP * N1 + ϵ * N2) := mul_le_mul_of_nonneg_left h2 hN20
  have hδ : 0 < θ - ϵ := by linarith
  rw [← hN2sq]
  have h4 : N2 * (CP * N1 + ϵ * N2) ≤ θ * N2 ^ 2 + CP ^ 2 / (4 * (θ - ϵ)) * N1 ^ 2 := by
    have h5 : 0 ≤ (θ - ϵ) * N2 ^ 2 - CP * N1 * N2 + CP ^ 2 / (4 * (θ - ϵ)) * N1 ^ 2 := by
      have : (θ - ϵ) * N2 ^ 2 - CP * N1 * N2 + CP ^ 2 / (4 * (θ - ϵ)) * N1 ^ 2 =
          ((θ - ϵ) * N2 - CP * N1 / 2) ^ 2 / (θ - ϵ) := by
        field_simp
        ring
      rw [this]
      positivity
    nlinarith [h5]
  exact h1.trans (h3.trans h4)

/-- A power of a nonnegative matrix with unit row sums keeps both. -/
private theorem wp_pow_row {M : Matrix (Site l) (Site l) ℝ} (hM0 : ∀ x z, 0 ≤ M x z)
    (hM1 : ∀ x, ∑ z, M x z = 1) (i : ℕ) :
    (∀ x z, 0 ≤ (M ^ i) x z) ∧ ∀ x, ∑ z, (M ^ i) x z = 1 := by
  induction i with
  | zero =>
    refine ⟨fun x z => ?_, fun x => ?_⟩
    · simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ i ih =>
    refine ⟨fun x z => ?_, fun x => ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hM0 x y) (ih.1 y z)
    · rw [pow_succ']
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ih.2, mul_one, hM1]

/-- Reversibility passes to powers. -/
private theorem wp_pow_rev {M : Matrix (Site l) (Site l) ℝ} {c : Site l → ℝ}
    (hrev : ∀ x z, c x * M x z = c z * M z x) (i : ℕ) :
    ∀ x z, c x * (M ^ i) x z = c z * (M ^ i) z x := by
  induction i with
  | zero =>
    intro x z
    by_cases h : x = z
    · subst h; rfl
    · simp [h, Ne.symm h]
  | succ i ih =>
    intro x z
    have e1 : (M ^ (i + 1)) x z = ∑ y, M x y * (M ^ i) y z := by rw [pow_succ', Matrix.mul_apply]
    have e2 : (M ^ (i + 1)) z x = ∑ y, (M ^ i) z y * M y x := by rw [pow_succ, Matrix.mul_apply]
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc c x * (M x y * (M ^ i) y z) = (c x * M x y) * (M ^ i) y z := by ring
      _ = (c y * M y x) * (M ^ i) y z := by rw [hrev x y]
      _ = M y x * (c y * (M ^ i) y z) := by ring
      _ = M y x * (c z * (M ^ i) z y) := by rw [ih y z]
      _ = c z * ((M ^ i) z y * M y x) := by ring

/-- The `L²(c) → L^∞` bound for the powers of a reversible Markov kernel with the smoothing
line: `‖M^q‖ ≤ 2C_P + 1` once `ϵ^q ≤ c_x^{1/2}`. -/
private theorem wp_power {M : Matrix (Site l) (Site l) ℝ} {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    (hM0 : ∀ x z, 0 ≤ M x z) (hM1 : ∀ x, ∑ z, M x z = 1)
    (hrev : ∀ x z, c x * M x z = c z * M z x) {CP ϵ : ℝ} (hCP : 0 ≤ CP) (hϵ0 : 0 ≤ ϵ)
    (hϵ : ϵ ≤ 1 / 2)
    (hsm : ∀ f : Site l → ℝ, fieldNorm 2 c (M *ᵥ f) ≤ CP * fieldNorm 1 c f + ϵ * fieldNorm 2 c f)
    (q : ℕ) (hmin : ∀ x, ϵ ^ q ≤ Real.sqrt (c x)) (f : Site l → ℝ) (x : Site l) :
    |((M ^ q) *ᵥ f) x| ≤ (2 * CP + 1) * fieldNorm 2 c f := by
  have hc0 : ∀ x, 0 ≤ c x := fun x => (hc x).le
  set g : Site l → ℝ := fun z => if z = x then (c x)⁻¹ else 0 with hgdef
  have hg : ∀ i z, ((M ^ i) *ᵥ g) z = (M ^ i) z x / c x := fun i z => by
    simp only [mulVec, dotProduct, hgdef, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  have hL1 : ∀ i, fieldNorm 1 c ((M ^ i) *ᵥ g) = 1 := fun i => by
    rw [fieldNorm_one]
    have h0 := wp_pow_row hM0 hM1 i
    have : ∀ z, c z * |((M ^ i) *ᵥ g) z| = (M ^ i) x z := fun z => by
      rw [hg, abs_of_nonneg (div_nonneg (h0.1 z x) (hc x).le), ← mul_div_assoc,
        wp_pow_rev hrev i z x, mul_div_cancel_left₀ _ (hc x).ne']
    simp_rw [this]
    exact h0.2 x
  have hL20 : fieldNorm 2 c g = (Real.sqrt (c x))⁻¹ := by
    rw [fieldNorm_two]
    have : ∑ z, c z * g z ^ 2 = (c x)⁻¹ := by
      have hgx : g x = (c x)⁻¹ := by simp [hgdef]
      have e : ∀ z, c z * g z ^ 2 = if z = x then (c x)⁻¹ else 0 := fun z => by
        by_cases h : z = x
        · simp only [h, hgx, ite_true]
          field_simp [(hc x).ne']
        · simp [h, hgdef]
      simp_rw [e]
      simp
    rw [this, Real.sqrt_inv]
  have hstep : ∀ i, fieldNorm 2 c ((M ^ i) *ᵥ g) ≤
      CP * (∑ k ∈ Finset.range i, ϵ ^ k) + ϵ ^ i * (Real.sqrt (c x))⁻¹ := by
    intro i
    induction i with
    | zero => simp [hL20]
    | succ i ih =>
      have h1 := hsm ((M ^ i) *ᵥ g)
      rw [hL1 i, mulVec_mulVec, ← pow_succ'] at h1
      refine h1.trans ?_
      rw [Finset.sum_range_succ', pow_succ]
      have h2 := mul_le_mul_of_nonneg_left ih hϵ0
      simp only [pow_zero, mul_one]
      have e : ϵ * (CP * ∑ k ∈ Finset.range i, ϵ ^ k) = CP * ∑ k ∈ Finset.range i, ϵ ^ (k + 1) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      nlinarith [h2, e]
  have hgeo : ∑ k ∈ Finset.range q, ϵ ^ k ≤ 2 :=
    (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hϵ0 hϵ k).trans (sum_geometric_two_le q) |>.trans
      (by norm_num)
  have hsq := Real.sqrt_pos.mpr (hc x)
  have hq : fieldNorm 2 c ((M ^ q) *ᵥ g) ≤ 2 * CP + 1 := by
    refine (hstep q).trans ?_
    have h1 : CP * ∑ k ∈ Finset.range q, ϵ ^ k ≤ CP * 2 :=
      mul_le_mul_of_nonneg_left hgeo hCP
    have h2 : ϵ ^ q * (Real.sqrt (c x))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hsq]
      exact hmin x
    linarith
  have hdual : ∀ u : Site l → ℝ, ((M ^ q) *ᵥ u) x = ∑ z, c z * ((M ^ q) *ᵥ g) z * u z := by
    intro u
    have : ∀ z, c z * ((M ^ q) *ᵥ g) z * u z = (M ^ q) x z * u z := fun z => by
      rw [hg, ← mul_div_assoc, wp_pow_rev hrev q z x, mul_div_cancel_left₀ _ (hc x).ne']
    simp_rw [this]
    rfl
  have hnn := fieldNorm_two_nonneg (c := c) ((M ^ q) *ᵥ g)
  have hfn := fieldNorm_two_nonneg (c := c) f
  have hup : ((M ^ q) *ᵥ f) x ≤ (2 * CP + 1) * fieldNorm 2 c f := by
    rw [hdual]
    exact (pair_le hc0 _ f).trans (mul_le_mul_of_nonneg_right hq hfn)
  have hlow : -((M ^ q) *ᵥ f) x ≤ (2 * CP + 1) * fieldNorm 2 c f := by
    have h1 : ((M ^ q) *ᵥ (-f)) x = -((M ^ q) *ᵥ f) x := by simp [mulVec_neg]
    rw [← h1, hdual]
    have h2 : fieldNorm 2 c (-f) = fieldNorm 2 c f := by
      rw [fieldNorm_two, fieldNorm_two]
      simp
    refine (pair_le hc0 _ (-f)).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_right hq hfn
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- (14.5) [wa:power] at a positive solution: if `‖𝒫f‖_{L²(c)} ≤ C_P‖f‖_{L¹(c)} + ϵ‖f‖_{L²(c)}`
with `0 ≤ ϵ ≤ 1/2` and `ϵ^q ≤ c_x^{1/2}` at every site, then
`‖𝒫^q‖_{L²(c)→L^∞} ≤ 2C_P + 1`. -/
theorem wa_power (d : RespData l) (hd : RootState d) (CP ϵ : ℝ) (q : ℕ) (hCP : 0 ≤ CP)
    (hϵ0 : 0 ≤ ϵ) (hϵ : ϵ ≤ 1 / 2) (hq : 1 ≤ q)
    (hsm : ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
      CP * fieldNorm 1 d.mass f + ϵ * fieldNorm 2 d.mass f)
    (hmin : ∀ x, ϵ ^ q ≤ Real.sqrt (d.mass x)) :
    ∀ (f : Site l → ℝ) (x : Site l),
      |((pKer d ^ q) *ᵥ f) x| ≤ (2 * CP + 1) * fieldNorm 2 d.mass f := by
  have _ := hq
  obtain ⟨hP0, hP1, hrev, -, hmass, -, -⟩ := field_markov d hd
  intro f x
  exact wp_power hmass (M := pKer d) (fun x z => hP0 x z) hP1 hrev hCP hϵ0 hϵ hsm q hmin f x

/-- The power condition of (14.5) [wa:power] in the frame `𝔪 ≤ 𝔟^{A_b}`: at `ϵ = 𝔟^{−d/10⁴}`,
`ϵ ≤ 1/2`, and `ϵ^q ≤ c_x^{1/2}` for every `q ≥ ⌈3.2·10¹⁵A_b⌉` at every state with
`ℓ_s ≤ 𝔪^{31}` and `y ≥ 1/2`. -/
theorem wa_power_frame (Ab : ℝ) (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2 ∧
    ∀ q : ℕ, (⌈(3.2e15 : ℝ) * Ab⌉₊ : ℝ) ≤ q → ∀ (l : ℕ) [NeZero l] (d : RespData l),
      0 < d.h → 1 / Real.sqrt d.h ≤ 𝔪 ^ (31 : ℝ) → (∀ x, 1 / 2 ≤ d.y x) →
      ∀ x, (𝔟 ^ (-(dExp / 10000))) ^ q ≤ Real.sqrt (d.mass x) := by
  have hAb0 : 0 < Ab := by linarith
  have ha : dExp / 10000 = 1 / (10 : ℝ) ^ 14 := by norm_num [dExp]
  refine ⟨(2 : ℝ) ^ ((10 : ℝ) ^ 14 * Ab), fun 𝔪 𝔟 h𝔪 h𝔟 _ h𝔪𝔟 => ?_⟩
  have h2 : (2 : ℝ) ^ ((10 : ℝ) ^ 14) ≤ 𝔟 := by
    have h1 : ((2 : ℝ) ^ ((10 : ℝ) ^ 14)) ^ Ab ≤ 𝔟 ^ Ab := by
      rw [← Real.rpow_mul (by norm_num)]
      exact h𝔪.trans h𝔪𝔟
    exact (Real.rpow_le_rpow_iff (by positivity) h𝔟.le hAb0).mp h1
  have h𝔟1 : 1 ≤ 𝔟 := le_trans (Real.one_le_rpow (by norm_num) (by positivity)) h2
  have h𝔪2 : (2 : ℝ) ≤ 𝔪 := by
    refine le_trans ?_ h𝔪
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ ((10 : ℝ) ^ 14 * Ab) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by nlinarith [show (1 : ℝ) ≤ 10 ^ 14 by norm_num])
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hhalf : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 2 := by
    calc 𝔟 ^ (-(dExp / 10000)) ≤ ((2 : ℝ) ^ ((10 : ℝ) ^ 14)) ^ (-(dExp / 10000)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by rw [ha]; norm_num)
      _ = 1 / 2 := by
          rw [← Real.rpow_mul (by norm_num), ha]
          have : (10 : ℝ) ^ 14 * -(1 / (10 : ℝ) ^ 14) = -1 := by field_simp
          rw [this, Real.rpow_neg_one]
          norm_num
  refine ⟨hhalf, fun q hq l _ d hh hs hy x => ?_⟩
  -- the exponent of `𝔟` in `ϵ^q`
  have hq' : (3.2e15 : ℝ) * Ab ≤ q := (Nat.le_ceil _).trans hq
  have hexp : 32 * Ab ≤ (dExp / 10000) * q := by
    rw [ha]
    have : (3.2e15 : ℝ) * Ab * (1 / 10 ^ 14) = 32 * Ab := by ring
    calc 32 * Ab = (3.2e15 : ℝ) * Ab * (1 / 10 ^ 14) := this.symm
      _ ≤ q * (1 / 10 ^ 14) := by gcongr
      _ = _ := by ring
  have hpow : (𝔟 ^ (-(dExp / 10000))) ^ q ≤ 𝔪 ^ (-(32 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc 𝔟 ^ (-(dExp / 10000) * (q : ℝ)) ≤ 𝔟 ^ (-(32 * Ab)) :=
          Real.rpow_le_rpow_of_exponent_le h𝔟1 (by linarith)
      _ = (𝔟 ^ Ab) ^ (-(32 : ℝ)) := by
          rw [← Real.rpow_mul (by linarith)]
          ring_nf
      _ ≤ 𝔪 ^ (-(32 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by norm_num)
  -- the lower bound on the mass
  have hsqh : 𝔪 ^ (-(31 : ℝ)) ≤ Real.sqrt d.h := by
    have hsp := Real.sqrt_pos.mpr hh
    have := (one_div_le hsp (Real.rpow_pos_of_pos h𝔪0 31)).mp hs
    rwa [Real.rpow_neg h𝔪0.le, ← one_div]
  have hmass : Real.sqrt d.h / 2 ≤ Real.sqrt (d.mass x) := by
    have hy2 : (1 / 2 : ℝ) ≤ d.y x := hy x
    rw [RespData.mass, Real.sqrt_mul hh.le, Real.sqrt_sq (by linarith)]
    nlinarith [Real.sqrt_nonneg d.h]
  have h31 : 𝔪 ^ (-(32 : ℝ)) ≤ 𝔪 ^ (-(31 : ℝ)) / 2 := by
    have : 𝔪 ^ (-(32 : ℝ)) = 𝔪 ^ (-(31 : ℝ)) * 𝔪⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
      norm_num
    rw [this]
    have : 𝔪⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h𝔪2
    have hp : 0 < 𝔪 ^ (-(31 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
    nlinarith
  calc (𝔟 ^ (-(dExp / 10000))) ^ q ≤ 𝔪 ^ (-(32 : ℝ)) := hpow
    _ ≤ 𝔪 ^ (-(31 : ℝ)) / 2 := h31
    _ ≤ Real.sqrt d.h / 2 := by linarith
    _ ≤ Real.sqrt (d.mass x) := hmass

/-- The lines of (14.2) [wa:ordinary] proved by the scalar step: the field, the two form lines
and the analytic bound `‖Q‖ ≤ 𝔟^{−d/10⁴}`. -/
def ScalarLines (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Δ : ℝ) : Prop :=
  (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
  LoewnerLe ((1 - Δ) • refL d₀.Lap c₀ s) d.Lap ∧ LoewnerLe d.Lap ((1 + Δ) • refL d₀.Lap c₀ s) ∧
  OpNormLe (analyticQ d.G d.β) (𝔟 ^ (-(dExp / 10000)))

/-- The last line of (14.2) [wa:ordinary]:
`‖𝒫f‖_{L²(c)} ≤ C_P‖f‖_{L¹(c)} + 𝔟^{−d/10⁴}‖f‖_{L²(c)}`. -/
def SmoothLine (d : RespData l) (𝔟 CP : ℝ) : Prop :=
  ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
    CP * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f

/-- The lines of (14.2) [wa:ordinary] proved by the row step: `‖𝒬1‖_∞ ≤ Δ`, `J ≤ B`,
`B/K ≤ 𝔟^{−d/12}` and `‖𝒱‖ ≤ C(1 + Λ)√ε`. -/
def RowLines (d : RespData l) (𝔟 Λ B C Δ : ℝ) : Prop :=
  (∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ Δ) ∧
  d.J 0 ≤ B ∧ B ≤ d.m * 𝔟 ^ (-(dExp / 12)) ∧
  OpNormLe d.Vc (C * (1 + Λ) * Real.sqrt (d.J 0 / d.m))

/-- The scalar part of (14.2) [wa:ordinary]: every line of `Ordinary` except the mixed norm and
the two passive lines. -/
def OrdScalar (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Λ B CP C Δ : ℝ) : Prop :=
  (∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) ∧
  LoewnerLe ((1 - Δ) • refL d₀.Lap c₀ s) d.Lap ∧ LoewnerLe d.Lap ((1 + Δ) • refL d₀.Lap c₀ s) ∧
  OpNormLe (analyticQ d.G d.β) (𝔟 ^ (-(dExp / 10000))) ∧
  (∀ x, ‖(d.Qd *ᵥ fun _ => 1) x‖ ≤ Δ) ∧
  d.J 0 ≤ B ∧ B ≤ d.m * 𝔟 ^ (-(dExp / 12)) ∧
  OpNormLe d.Vc (C * (1 + Λ) * Real.sqrt (d.J 0 / d.m)) ∧
  ∀ f : Site l → ℝ, fieldNorm 2 d.mass (pKer d *ᵥ f) ≤
    CP * fieldNorm 1 d.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d.mass f

/-- `Ordinary` is its scalar part together with the mixed norm and the two passive lines. -/
theorem ordinary_split (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Λ A B CP C Δ : ℝ) :
    Ordinary d d₀ c₀ s m 𝔟 Λ A B CP C Δ ↔
      OrdScalar d d₀ c₀ s m 𝔟 Λ B CP C Δ ∧ (MixLe d.mass d.C (A ^ 2) ∧
        (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) ∧
        (∀ w : ℝ, 1 ≤ w → MixLe d.mass (passiveN d.C w) (CP * 𝔟 ^ aExp * A ^ 2))) := by
  unfold Ordinary OrdScalar
  tauto

/-- The scalar part of (14.2) is the conjunction of the lines of the three step units. -/
theorem ordScalar_split (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ) (𝔟 Λ B CP C Δ : ℝ) :
    OrdScalar d d₀ c₀ s m 𝔟 Λ B CP C Δ ↔
      ScalarLines d d₀ c₀ s m 𝔟 Δ ∧ SmoothLine d 𝔟 CP ∧ RowLines d 𝔟 Λ B C Δ := by
  unfold OrdScalar ScalarLines SmoothLine RowLines
  tauto

end Anderson2D.Stage
