module

public import AndersonEdge.Common.GramRun
public import AndersonEdge.Common.Span

/-!
# The retained span at the first time

§25.4 [sub:common-path-4]: the fourth norm of every direction at `s₁ = 80 log u`, and the choice of
the spectral space of low trace.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.RLists

noncomputable section

namespace AndersonEdge

/-! ### States at a positive root -/

/-- The Ward identity `‖RGw‖² = wᵀ(Im G)w` of §4 for a real `w` at a positive solution. -/
private theorem dirPrefix_ward {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    (w : Site l → ℝ) : Rq d (realVec w) = w ⬝ᵥ (d.G.map Complex.im *ᵥ w) := by
  obtain ⟨-, hβ, hy, hν, hL, hC⟩ := hd
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [nonsing_inv_apply_not_isUnit d.C hn] at hC
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hC
    simp at this
  set s : Site l → ℂ := fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ) with hs
  set L : Matrix (Site l) (Site l) ℂ := (Stage.realL d).map Complex.ofReal with hLc
  have hs0 : ∀ x, s x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCs : d.C = (d.β : ℂ) • (diagonal s * d.G * diagonal s) := by
    ext a b
    simp only [RespData.C, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, hs]
    ring
  set P : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • (diagonal s * d.C⁻¹ * diagonal s) with hP
  have h1 : P * d.G * diagonal s = diagonal s :=
    calc P * d.G * diagonal s
        = diagonal s * d.C⁻¹ * ((d.β : ℂ) • (diagonal s * d.G * diagonal s)) := by
          simp only [hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = diagonal s := by rw [← hCs, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hD : diagonal s * diagonal (fun x => (s x)⁻¹) = (1 : Matrix (Site l) (Site l) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => mul_inv_cancel₀ (hs0 x))
  have hPG : P * d.G = 1 := by
    have h2 := congrArg (fun M => M * diagonal (fun x => (s x)⁻¹)) h1
    simpa only [Matrix.mul_assoc (P * d.G), hD, Matrix.mul_one] using h2
  set H : Matrix (Site l) (Site l) ℂ := (d.β : ℂ) • (diagonal s * L * diagonal s) +
    diagonal (fun x => ((d.β * (d.ν x).re : ℝ) : ℂ)) with hH
  have hLH : L.IsHermitian := Matrix.IsHermitian.ext fun a b => by
    simp [hLc, hL.apply a b]
  have hsH : (diagonal s)ᴴ = diagonal s := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)
  have hHH : H.IsHermitian := by
    have h2 := isHermitian_mul_mul_conjTranspose (diagonal s) hLH
    rw [hsH] at h2
    exact (h2.smul (show IsSelfAdjoint (d.β : ℂ) from Complex.conj_ofReal _)).add
      (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal _))
  have hpen : fieldPencil H 0 d.β d.ν = P := by
    unfold fieldPencil
    rw [hP, hC]
    ext a b
    simp only [hH, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, mul_diagonal,
      diagonal_mul, smul_eq_mul, Complex.ofReal_zero, zero_mul, sub_zero]
    by_cases h : a = b
    · subst h
      have h2 : s a * s a = ((d.y a : ℝ) : ℂ) := by
        simp only [hs]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy a).le]
      have h3 : d.ν a = ((d.ν a).re : ℂ) + ((d.y a : ℝ) : ℂ) * Complex.I :=
        (Complex.re_add_im (d.ν a)).symm
      simp only [diagonal_apply_eq, Matrix.one_apply_eq, Complex.ofReal_mul]
      linear_combination (-(d.β : ℂ)) * h3 + (d.β : ℂ) * Complex.I * h2
    · simp [h]
  have hinv : P⁻¹ = d.G := inv_eq_right_inv hPG
  have hroot : IsPositiveRoot H 0 d.β d.ν :=
    ⟨by rw [hpen]; exact isUnit_det_of_right_inverse hPG,
      fun x => by rw [hpen, hinv]; exact hν x, hy⟩
  rw [Unif.dynGenR_ward_data hHH d hβ hroot (by rw [hpen, hinv]) (realVec w)]
  simp [dotProduct, mulVec, realVec, Complex.im_sum]

/-- The resolvent of a positive solution is symmetric. -/
private theorem dirPrefix_sym {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d) :
    d.Gᵀ = d.G := by
  obtain ⟨-, hβ, hy, -, hL, hC⟩ := hd
  have hu : IsUnit d.C.det := by
    by_contra hn
    rw [nonsing_inv_apply_not_isUnit d.C hn] at hC
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    have := congrArg (fun M => (M x x).im) hC
    simp at this
  set s : Site l → ℂ := fun x => ((Real.sqrt (d.y x) : ℝ) : ℂ) with hs
  have hs0 : ∀ x, s x ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hy x)).ne'
  have hCs : d.C = (d.β : ℂ) • (diagonal s * d.G * diagonal s) := by
    ext a b
    simp only [RespData.C, of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, hs]
    ring
  have hCi : (d.C⁻¹)ᵀ = d.C⁻¹ := by
    rw [hC, transpose_sub, transpose_smul, transpose_one, ← transpose_map, hL.eq]
  have hCT : d.Cᵀ = d.C := by
    have h1 : (d.Cᵀ)⁻¹ = d.C⁻¹ := by rw [← transpose_nonsing_inv]; exact hCi
    have h2 : IsUnit d.Cᵀ.det := by rwa [det_transpose]
    rw [← nonsing_inv_nonsing_inv d.Cᵀ h2, h1, nonsing_inv_nonsing_inv d.C hu]
  ext x z
  have h := congrFun (congrFun hCT x) z
  rw [transpose_apply, hCs] at h
  simp only [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul] at h
  rw [transpose_apply]
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hβ.ne') (mul_left_cancel₀ (hs0 x)
    (mul_left_cancel₀ (hs0 z) ?_))
  linear_combination h

/-- `diag Z` added to a real symmetric matrix is real symmetric. -/
private theorem dirPrefix_realSym {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) (Z : Site l → ℝ) : RealSym (respHam' H0 Z) := by
  refine ⟨hH.1.add (isHermitian_diagonal_of_self_adjoint _
    (funext fun x => Complex.conj_ofReal (Z x))), fun x z => ?_⟩
  rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
  by_cases h : x = z
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- The state at a point of the root domain of a real symmetric operator is a positive solution. -/
private theorem dirPrefix_src {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    (hH : RealSym H0) {E γ : ℝ} (hγ : 0 < γ) {p : (Site l → ℝ) × ℝ} (hp : p ∈ rootDomain' H0 E γ) :
    Stage.SrcRoot (stateData' H0 E γ p) := by
  obtain ⟨ν, q, hg⟩ := hp
  have hrf : rootField' H0 E γ p = ν := (rootField_eq' hH hg hγ).2
  have hroot := hg.1
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hRS : Stage.RootState (stateData' H0 E γ p) := by
    refine ⟨hβ, one_div_pos.2 hγ, respHam' H0 p.1, E, dirPrefix_realSym hH _, ?_, ?_⟩
    · simp only [stateData']
      rw [hrf]
      exact hroot
    · simp only [stateData', stateG']
  obtain ⟨hL, hC⟩ := Stage.conjPassiveCol_lap _ hRS
  obtain ⟨hβ', hm, H, E', -, hν, hG⟩ := hRS
  refine ⟨hm, hβ', fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]
    exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-! ### The two norms of a direction -/

/-- `D_a` is nonnegative. -/
private theorem dirPrefix_Rq_nonneg {l : ℕ} [NeZero l] (d : RespData l) (x : Site l → ℂ) :
    0 ≤ Rq d x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `B_a²` is nonnegative for nonnegative masses. -/
private theorem dirPrefix_Fq_nonneg {l : ℕ} [NeZero l] {d : RespData l} (hm : ∀ a, 0 ≤ d.mass a)
    (x : Site l → ℂ) : 0 ≤ Fq d x :=
  Finset.sum_nonneg fun a _ => div_nonneg (pow_nonneg (norm_nonneg _) 4) (hm a)

/-- `D_a` is homogeneous of degree two. -/
private theorem dirPrefix_Rq_smul {l : ℕ} [NeZero l] (d : RespData l) (c : ℝ) (w : Site l → ℝ) :
    Rq d (realVec (c • w)) = c ^ 2 * Rq d (realVec w) := by
  have h : realVec (c • w) = (c : ℂ) • realVec w := funext fun a => by simp [realVec]
  unfold Rq l2sq
  rw [h, mulVec_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `B_a²` is homogeneous of degree four. -/
private theorem dirPrefix_Fq_smul {l : ℕ} [NeZero l] (d : RespData l) (c : ℝ) (w : Site l → ℝ) :
    Fq d (realVec (c • w)) = c ^ 4 * Fq d (realVec w) := by
  have h : realVec (c • w) = (c : ℂ) • realVec w := funext fun a => by simp [realVec]
  unfold Fq fourthC
  rw [h, mulVec_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    (show Even 4 by decide).pow_abs, mul_div_assoc]

/-- `D_a` of a sum of real vectors. -/
private theorem dirPrefix_Rq_add {l : ℕ} [NeZero l] (d : RespData l) (v w : Site l → ℝ) :
    Rq d (realVec (v + w)) ≤ 2 * Rq d (realVec v) + 2 * Rq d (realVec w) := by
  have h : realVec (v + w) = realVec v + realVec w := funext fun a => by simp [realVec]
  unfold Rq l2sq
  rw [h, mulVec_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  refine (add_sq_le).trans_eq ?_
  ring

/-- `D_a` of a real vector is at most `max y` times the square of its `ℓ¹` norm. -/
private theorem dirPrefix_Rq_le {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d) {Y : ℝ}
    (hY : ∀ x, d.y x ≤ Y) (w : Site l → ℝ) : Rq d (realVec w) ≤ Y * (∑ x, |w x|) ^ 2 := by
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hν : ∀ x, d.ν x = d.G x x := hd.2.2.2.1
  have hY0 : 0 ≤ Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Site l))
    exact (hy x).le.trans (hY x)
  set M := Rmat d * d.G with hM
  set col : Site l → EuclideanSpace ℂ (Site l) := fun b => WithLp.toLp 2 fun a => M a b
    with hcoldef
  have hl2 : ∀ z : Site l → ℂ, l2sq z = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Site l))‖ ^ 2 :=
    fun z => by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hsum : (WithLp.toLp 2 (M *ᵥ realVec w) : EuclideanSpace ℂ (Site l)) =
      ∑ b, (w b : ℂ) • col b := by
    ext a
    simp [hcoldef, mulVec, dotProduct, realVec, mul_comm, WithLp.ofLp_sum, Finset.sum_apply]
  have hcol : ∀ b, ‖col b‖ ^ 2 = d.y b := by
    intro b
    have h1 : M *ᵥ realVec (Pi.single b 1) = fun a => M a b := by
      have h0 : realVec (Pi.single b (1 : ℝ)) = Pi.single b (1 : ℂ) := by
        funext a
        by_cases h : a = b <;> simp [realVec, h]
      rw [h0, mulVec_single_one]
      rfl
    have h2 := dirPrefix_ward hd (Pi.single b 1)
    unfold Rq at h2
    rw [← hM, h1, hl2] at h2
    refine h2.trans ?_
    simp [single_dotProduct, RespData.y, hν b]
  have hcol' : ∀ b, ‖col b‖ ≤ Real.sqrt Y := fun b =>
    Real.le_sqrt_of_sq_le ((hcol b).le.trans (hY b))
  have h1 : ‖∑ b, (w b : ℂ) • col b‖ ≤ (∑ b, |w b|) * Real.sqrt Y := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hcol' b) (abs_nonneg _)
  unfold Rq
  rw [← hM, hl2, hsum]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hY0, mul_comm]

/-- The masses of a positive solution are positive. -/
private theorem dirPrefix_mass {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    (a : Site l) : 0 < d.mass a :=
  mul_pos (div_pos hd.2.1 hd.1) (pow_pos (hd.2.2.1 a) 2)

/-- `B_a²` as the fourth power of the weighted `4`-norm. -/
private theorem dirPrefix_Fq_eq {l : ℕ} [NeZero l] {d : RespData l} (hm : ∀ a, 0 < d.mass a)
    (x : Site l → ℂ) : Fq d x = wNorm 4 d.mass ((Rmat d * d.G) *ᵥ x) ^ 4 := by
  rw [Unif.dynGenF_wNorm4_pow _ hm]
  exact Finset.sum_congr rfl fun a _ => by rw [div_eq_inv_mul]

/-- `B_a` as the square of the weighted `4`-norm. -/
private theorem dirPrefix_sqrtFq {l : ℕ} [NeZero l] {d : RespData l} (hm : ∀ a, 0 < d.mass a)
    (x : Site l → ℂ) : Real.sqrt (Fq d x) = wNorm 4 d.mass ((Rmat d * d.G) *ᵥ x) ^ 2 := by
  rw [dirPrefix_Fq_eq hm, show ∀ a : ℝ, a ^ 4 = (a ^ 2) ^ 2 from fun a => by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-- `B_a` of a sum of real vectors: the triangle inequality for the square root of `B_a`. -/
private theorem dirPrefix_sqrtFq_add {l : ℕ} [NeZero l] {d : RespData l}
    (hm : ∀ a, 0 < d.mass a) (v w : Site l → ℝ) :
    Real.sqrt (Fq d (realVec (v + w))) ≤
      2 * Real.sqrt (Fq d (realVec v)) + 2 * Real.sqrt (Fq d (realVec w)) := by
  have h : realVec (v + w) = realVec v + realVec w := funext fun a => by simp [realVec]
  simp only [dirPrefix_sqrtFq hm]
  rw [h, mulVec_add]
  have h1 := Probe.detect_wNorm_add 4 (by norm_num) d.mass hm ((Rmat d * d.G) *ᵥ realVec v)
    ((Rmat d * d.G) *ᵥ realVec w)
  have h2 : wNorm 4 d.mass ((Rmat d * d.G) *ᵥ realVec v + (Rmat d * d.G) *ᵥ realVec w) ≤
      wNorm 4 d.mass ((Rmat d * d.G) *ᵥ realVec v) +
        wNorm 4 d.mass ((Rmat d * d.G) *ᵥ realVec w) := h1
  refine (pow_le_pow_left₀ (Probe.detect_wNorm_nonneg 4 _ hm _) h2 2).trans
    (add_sq_le.trans_eq ?_)
  ring

/-- `B_a²` of a point source is at most `y² J₀`. -/
private theorem dirPrefix_col {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    (b : Site l) : Fq d (realVec (Pi.single b 1)) ≤ d.y b ^ 2 * d.J 0 := by
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  have hm : 0 < d.m := hd.1
  have hβ : 0 < d.β := hd.2.1
  have hsym : ∀ x z, d.G x z = d.G z x := fun x z => by
    have h := congrFun (congrFun (dirPrefix_sym hd) z) x
    rwa [transpose_apply] at h
  have hsq : ∀ x, Real.sqrt (d.y x) ^ 2 = d.y x := fun x => Real.sq_sqrt (hy x).le
  have hC : ∀ c, ‖d.C b c‖ ^ 2 = d.β ^ 2 * d.y b * d.y c * ‖d.G b c‖ ^ 2 := by
    intro c
    have h1 : ‖d.C b c‖ = d.β * Real.sqrt (d.y b) * ‖d.G b c‖ * Real.sqrt (d.y c) := by
      simp only [RespData.C, of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hβ, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [h1, mul_pow, mul_pow, mul_pow, hsq, hsq]
    ring
  have hJt : ∀ c, d.mass c * d.D b c ^ 2 = d.β * d.m * ‖d.G b c‖ ^ 4 / d.y b ^ 2 := by
    intro c
    have h1 := (hy b).ne'
    have h2 := (hy c).ne'
    simp only [RespData.D, hC, RespData.mass, RespData.h]
    field_simp
  have hJ : ∑ c, d.mass c * d.D b c ^ 2 ≤ d.J 0 := by
    have h1 := le_ciSup (Set.finite_range fun a : Site l =>
      ∑ c, d.mass c * d.rho a c ^ (2 * 0) * d.D a c ^ 2).bddAbove b
    simp only [mul_zero, pow_zero, mul_one] at h1
    simpa only [RespData.J, mul_zero, pow_zero, mul_one] using h1
  have hF : Fq d (realVec (Pi.single b 1)) = ∑ a, d.β * d.m * ‖d.G b a‖ ^ 4 := by
    have h0 : realVec (Pi.single b (1 : ℝ)) = Pi.single b (1 : ℂ) := by
      funext a
      by_cases h : a = b <;> simp [realVec, h]
    unfold Fq fourthC
    rw [h0, mulVec_single_one]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ((Rmat d * d.G).col b) a = ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * d.G a b := by
      rw [col_apply, Rmat, diagonal_mul]
    have h2 : ‖((Rmat d * d.G).col b) a‖ ^ 4 = (d.β * d.y a) ^ 2 * ‖d.G b a‖ ^ 4 := by
      rw [h1, hsym a b, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        Real.sq_sqrt (mul_pos hβ (hy a)).le]
    rw [h2]
    have h3 := (hy a).ne'
    simp only [RespData.mass, RespData.h]
    field_simp
  have h4 : ∑ c, d.mass c * d.D b c ^ 2 = (∑ a, d.β * d.m * ‖d.G b a‖ ^ 4) / d.y b ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => hJt c
  rw [hF, ← div_le_iff₀' (pow_pos (hy b) 2), ← h4]
  exact hJ

/-- `B_a²` of a real vector is at most `Y² K₀` times the fourth power of its `ℓ¹` norm. -/
private theorem dirPrefix_Fq_le {l : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    {Y K0 : ℝ} (hY : ∀ x, d.y x ≤ Y) (hK : 0 ≤ K0) (hJ : d.J 0 ≤ K0) (w : Site l → ℝ) :
    Fq d (realVec w) ≤ Y ^ 2 * K0 * (∑ x, |w x|) ^ 4 := by
  have hm := dirPrefix_mass hd
  have hy : ∀ x, 0 < d.y x := hd.2.2.1
  set M := Rmat d * d.G with hM
  set ρ : ℝ := Real.sqrt (Real.sqrt (Y ^ 2 * K0)) with hρ
  have hZ : 0 ≤ Y ^ 2 * K0 := mul_nonneg (sq_nonneg _) hK
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ4 : ρ ^ 4 = Y ^ 2 * K0 := by
    rw [hρ, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hZ]
  have hcol : ∀ b, wNorm 4 d.mass (fun a => M a b) ≤ ρ := by
    intro b
    have h0 : realVec (Pi.single b (1 : ℝ)) = Pi.single b (1 : ℂ) := by
      funext a
      by_cases h : a = b <;> simp [realVec, h]
    have h1 : M *ᵥ realVec (Pi.single b 1) = fun a => M a b := by
      rw [h0, mulVec_single_one]
      rfl
    have h2 := dirPrefix_col hd b
    rw [dirPrefix_Fq_eq hm, ← hM, h1] at h2
    refine (pow_le_pow_iff_left₀ (Probe.detect_wNorm_nonneg 4 _ hm _) hρ0 four_ne_zero).1 ?_
    rw [hρ4]
    refine h2.trans ((mul_le_mul_of_nonneg_left hJ (sq_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy b).le (hY b) 2) hK
  have h1 : wNorm 4 d.mass (M *ᵥ realVec w) ≤ ρ * ∑ x, |w x| := by
    have h2 : M *ᵥ realVec w = fun a => ∑ b, (w b : ℂ) * M a b := by
      funext a
      simp [mulVec, dotProduct, realVec, mul_comm]
    rw [h2, Finset.mul_sum]
    refine (Probe.detect_wNorm_sum Finset.univ 4 (by norm_num) d.mass hm
      (fun b a => (w b : ℂ) * M a b)).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Probe.detect_wNorm_smul 4 (by norm_num) d.mass hm, Complex.norm_real, Real.norm_eq_abs,
      mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (hcol b) (abs_nonneg _)
  rw [dirPrefix_Fq_eq hm, ← hM, ← hρ4, ← mul_pow]
  exact pow_le_pow_left₀ (Probe.detect_wNorm_nonneg 4 _ hm _) h1 4

/-- `D_a` and `B_a²` are measurable functions of the resolvent and the field. -/
private theorem dirPrefix_meas {α : Type*} [MeasurableSpace α] {l : ℕ} [NeZero l] (m β : ℝ)
    {G : α → Matrix (Site l) (Site l) ℂ} {ν : α → Site l → ℂ} (hG : Measurable G)
    (hν : Measurable ν) (ξ : Site l → ℂ) :
    (Measurable fun a => Rq ⟨m, β, G a, ν a⟩ ξ) ∧
      Measurable fun a => Fq ⟨m, β, G a, ν a⟩ ξ := by
  have hy : ∀ x, Measurable fun a => (ν a x).im := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hz : ∀ x, Measurable fun a =>
      ((Rmat (⟨m, β, G a, ν a⟩ : RespData l) * G a) *ᵥ ξ) x := by
    intro x
    simp only [mulVec, dotProduct, Rmat, diagonal_mul, RespData.y]
    refine Finset.measurable_sum _ fun z _ => ?_
    have h1 : Measurable fun a => G a x z :=
      (measurable_pi_apply z).comp ((measurable_pi_apply x).comp hG)
    exact ((Complex.measurable_ofReal.comp ((hy x).const_mul β).sqrt).mul h1).mul_const _
  constructor
  · unfold Rq l2sq
    exact Finset.measurable_sum _ fun x _ => (hz x).norm.pow_const 2
  · unfold Fq fourthC
    refine Finset.measurable_sum _ fun x _ => ((hz x).norm.pow_const 4).div ?_
    simp only [RespData.mass, RespData.h, RespData.y]
    exact ((hy x).pow_const 2).const_mul (β / m)

/-- The weights of the convolution of §25.4 [sub:common-path-4] have total at most `3`. -/
private theorem dirPrefix_weight (s : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (s (i + 1) - s i) * Real.exp (-((s K - s i) / 3)) ≤ 3 := by
  set e : ℕ → ℝ := fun i => Real.exp (-((s K - s i) / 3)) with he
  have h1 : ∀ i, (s (i + 1) - s i) * e i ≤ 3 * (e (i + 1) - e i) := by
    intro i
    have h2 : e (i + 1) = e i * Real.exp ((s (i + 1) - s i) / 3) := by
      simp only [he]
      rw [← Real.exp_add]
      ring_nf
    have h3 := Real.add_one_le_exp ((s (i + 1) - s i) / 3)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ e i from (Real.exp_pos _).le)
    rw [h2]
    linarith
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub e]
  have h5 : e K = 1 := by simp [he]
  have h6 : 0 ≤ e 0 := (Real.exp_pos _).le
  linarith

/-! ### The maximal inequality and the draws -/

/-- A one-sided maximal inequality for increments that are centred on the past and bounded, on an
event of the initial past. -/
private theorem dirPrefix_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝓕 : Filtration ℕ mΩ) (Δ : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (B t x : ℝ)
    (K : ℕ) (hΔ : ∀ j, Measurable[𝓕 (j + 1)] (Δ j)) (hB : ∀ j ω, |Δ j ω| ≤ B) (ht : 0 ≤ t)
    (htB : t * B ≤ 1) (hσ : ∀ j, 0 ≤ σ j) (h0 : ∀ j, P[Δ j | 𝓕 j] =ᵐ[P] 0)
    (h2 : ∀ j, P[fun ω => Δ j ω ^ 2 | 𝓕 j] ≤ᵐ[P] fun _ => σ j)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    P.real (A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω}) ≤
      Real.exp (-(t * x) + t ^ 2 * ∑ i ∈ Finset.range K, σ i) * P.real A := by
  set Z : ℕ → Ω → ℝ := fun j ω => A.indicator (fun _ => (1 : ℝ)) ω *
    Real.exp (t * (∑ i ∈ Finset.range j, Δ i ω) - t ^ 2 * ∑ i ∈ Finset.range j, σ i) with hZ
  have hAm : MeasurableSet A := 𝓕.le 0 _ hA
  have hΔm : ∀ j, Measurable (Δ j) := fun j => (hΔ j).mono (𝓕.le _) le_rfl
  have hZm : ∀ j, Measurable[𝓕 j] (Z j) := by
    intro j
    have h1 : Measurable[𝓕 j] (fun ω => ∑ i ∈ Finset.range j, Δ i ω) :=
      Finset.measurable_sum _ fun i hi =>
        (hΔ i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl
    have h3 : MeasurableSet[𝓕 j] A := 𝓕.mono (Nat.zero_le j) _ hA
    exact (measurable_const.indicator h3).mul
      (Real.measurable_exp.comp ((h1.const_mul t).sub measurable_const))
  have hnn : ∀ j ω, 0 ≤ Z j ω := fun j ω =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (Real.exp_pos _).le
  have hZb : ∀ j ω, ‖Z j ω‖ ≤ Real.exp (t * (j * B)) := by
    intro j ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn j ω)]
    have h1 : ∑ i ∈ Finset.range j, Δ i ω ≤ j * B :=
      (Finset.sum_le_sum (g := fun _ => B) fun i _ => (le_abs_self _).trans (hB i ω)).trans_eq
        (by simp)
    have h3 : 0 ≤ t ^ 2 * ∑ i ∈ Finset.range j, σ i :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hσ i)
    have h4 : A.indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) ω
    exact (mul_le_of_le_one_left (Real.exp_pos _).le h4).trans
      (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left h1 ht]))
  have hZi : ∀ j, Integrable (Z j) P := fun j =>
    Integrable.of_bound ((hZm j).mono (𝓕.le j) le_rfl).aestronglyMeasurable _
      (ae_of_all _ (hZb j))
  have hstep : ∀ j, P[Z (j + 1) | 𝓕 j] ≤ᵐ[P] Z j := by
    intro j
    set f : Ω → ℝ := fun ω => Z j ω * Real.exp (-(t ^ 2 * σ j)) with hf
    set G : Ω → ℝ := fun ω => Real.exp (t * Δ j ω) with hG
    have hfg : Z (j + 1) = f * G := by
      funext ω
      simp only [hZ, hf, hG, Pi.mul_apply, Finset.sum_range_succ]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    have htΔ : ∀ ω, |t * Δ j ω| ≤ 1 := fun ω => by
      rw [abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hB j ω) ht).trans htB
    have hGi : Integrable G P := by
      refine Integrable.of_bound ((hΔm j).const_mul t).exp.aestronglyMeasurable (Real.exp 1)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (htΔ ω))
    have hΔi : Integrable (Δ j) P :=
      Integrable.of_bound (hΔm j).aestronglyMeasurable B (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact hB j ω)
    have hΔ2 : Integrable (fun ω => Δ j ω ^ 2) P :=
      Integrable.of_bound ((hΔm j).pow_const 2).aestronglyMeasurable (B ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB j ω) 2)
    have hfm : StronglyMeasurable[𝓕 j] f := ((hZm j).mul_const _).stronglyMeasurable
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hfm (hfg ▸ hZi (j + 1)) hGi
    have hquad : P[G | 𝓕 j] ≤ᵐ[P] fun _ => Real.exp (t ^ 2 * σ j) := by
      set L : Ω → ℝ := (fun _ => (1 : ℝ)) + (t • Δ j + t ^ 2 • fun ω => Δ j ω ^ 2) with hL
      have hLi : Integrable L P := (integrable_const _).add ((hΔi.smul t).add (hΔ2.smul _))
      have h3 : G ≤ᵐ[P] L := ae_of_all _ fun ω => by
        have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (htΔ ω))).2
        simp only [hG, hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_pow] at h4
        linarith
      have h5 := condExp_mono (m := 𝓕 j) hGi hLi h3
      have h6 := condExp_add (μ := P) (integrable_const (1 : ℝ))
        ((hΔi.smul t).add (hΔ2.smul (t ^ 2))) (𝓕 j)
      have h7 := condExp_add (μ := P) (hΔi.smul t) (hΔ2.smul (t ^ 2)) (𝓕 j)
      have h8 := condExp_smul (μ := P) t (Δ j) (𝓕 j)
      have h9 := condExp_smul (μ := P) (t ^ 2) (fun ω => Δ j ω ^ 2) (𝓕 j)
      filter_upwards [h5, h6, h7, h8, h9, h0 j, h2 j] with ω e5 e6 e7 e8 e9 e0 e2
      rw [condExp_const (𝓕.le j)] at e6
      refine e5.trans ?_
      rw [hL, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, e0, Pi.zero_apply, mul_zero, zero_add]
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg t)]
    rw [hfg]
    filter_upwards [h1, hquad] with ω e1 e2
    rw [e1, Pi.mul_apply]
    refine (mul_le_mul_of_nonneg_left e2
      (mul_nonneg (hnn j ω) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsuper : Supermartingale Z 𝓕 P :=
    supermartingale_nat (fun j => (hZm j).stronglyMeasurable) hZi hstep
  set y : ℝ := Real.exp (t * x - t ^ 2 * ∑ i ∈ Finset.range K, σ i) with hy
  have hv := Anderson2D.Grid.ville_supermartingale 𝓕 Z hsuper hnn K y (Real.exp_pos _)
  have hZ0 : ∫ ω, Z 0 ω ∂P = P.real A := by
    have h1 : Z 0 = A.indicator 1 := by
      funext ω
      simp only [hZ, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, Real.exp_zero,
        mul_one]
      rfl
    rw [h1, integral_indicator_one hAm]
  have hsub : A ∩ {ω | ∃ J ≤ K, x ≤ ∑ i ∈ Finset.range J, Δ i ω} ⊆ {ω | ∃ j ≤ K, y ≤ Z j ω} := by
    rintro ω ⟨hω, J, hJ, hx⟩
    refine ⟨J, hJ, ?_⟩
    simp only [hZ, hy, Set.indicator_of_mem hω, one_mul]
    have h1 : ∑ i ∈ Finset.range J, σ i ≤ ∑ i ∈ Finset.range K, σ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ) fun i _ _ => hσ i
    exact Real.exp_le_exp.2
      (by linarith [mul_le_mul_of_nonneg_left hx ht,
        mul_le_mul_of_nonneg_left h1 (sq_nonneg t)])
  refine (measureReal_mono hsub).trans (hv.trans_eq ?_)
  rw [hZ0, hy, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  congr 2
  ring

/-- The draw leaves the box of side `x` with probability at most `2|ι|e^{−x²/2}`. -/
private theorem dirPrefix_gtail {ι : Type*} [Fintype ι] {x : ℝ} (hx : 0 ≤ x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤
      Fintype.card ι * (2 * Real.exp (-x ^ 2 / 2)) := by
  have hP : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have h1d : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | x < |t|} ≤
      2 * Real.exp (-x ^ 2 / 2) := by
    have hmgf : ∀ t : ℝ, ProbabilityTheory.mgf (fun s : ℝ => s)
        (ProbabilityTheory.gaussianReal 0 1) t = Real.exp (t ^ 2 / 2) := fun t => by
      simp [ProbabilityTheory.mgf_gaussianReal (p := ProbabilityTheory.gaussianReal 0 1)
        (X := fun s : ℝ => s) (μ := 0) (v := 1) ProbabilityTheory.HasLaw.id]
    have hup : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | x ≤ id t} ≤
        Real.exp (-x ^ 2 / 2) := by
      refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf x hx
        (ProbabilityTheory.integrable_exp_mul_gaussianReal x)).trans_eq ?_
      rw [hmgf, ← Real.exp_add]
      ring_nf
    have hlo : (ProbabilityTheory.gaussianReal 0 1).real {t : ℝ | id t ≤ -x} ≤
        Real.exp (-x ^ 2 / 2) := by
      refine (ProbabilityTheory.measure_le_le_exp_mul_mgf (-x) (neg_nonpos.2 hx)
        (ProbabilityTheory.integrable_exp_mul_gaussianReal (-x))).trans_eq ?_
      rw [hmgf, ← Real.exp_add]
      ring_nf
    have hsub : {t : ℝ | x < |t|} ⊆ {t : ℝ | x ≤ id t} ∪ {t : ℝ | id t ≤ -x} := by
      intro t (ht : x < |t|)
      rcases lt_abs.1 ht with h | h
      · exact Or.inl h.le
      · exact Or.inr (show t ≤ -x by linarith)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  have hunion : (gaussFreezeSet (ι := ι) x)ᶜ = ⋃ y : ι, {w : ι → ℝ | x < |w y|} := by
    ext w
    simp [gaussFreezeSet]
  have h2 : ∀ y : ι, (stdGauss ι).real {w : ι → ℝ | x < |w y|} ≤ 2 * Real.exp (-x ^ 2 / 2) := by
    intro y
    have hsite : MeasurePreserving (fun w : ι → ℝ => w y) (stdGauss ι)
        (ProbabilityTheory.gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => ProbabilityTheory.gaussianReal 0 1) y
    have hS : MeasurableSet {t : ℝ | x < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine le_trans (le_of_eq ?_) h1d
    exact congrArg ENNReal.toReal (hsite.measure_preimage hS.nullMeasurableSet)
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun y _ => h2 y).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A draw of a later step is independent of an event of the past. -/
private theorem dirPrefix_indep {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (k : Fin n) {A : Set (GridSpace ι n Ωs)} (hA : MeasurableSet[gridPast k] A)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (gridMeasure P).real (A ∩ {ω | ω.2.1 k ∈ S}) =
      (stdGauss ι).real S * (gridMeasure P).real A := by
  have hγ : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hμ : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
    unfold gridMeasure
    infer_instance
  have hAm : MeasurableSet A := gridPast_le _ _ hA
  set Y : GridSpace ι n Ωs → ℝ := A.indicator fun _ => 1 with hY
  set f : ℝ → (ι → ℝ) → ℝ := fun a w => a * S.indicator (fun _ => (1 : ℝ)) w with hf
  have hYm : Measurable[gridPast k] Y := by
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast k
    exact measurable_const.indicator hA
  have hfm : Measurable (Function.uncurry f) :=
    measurable_fst.mul ((measurable_const.indicator hS).comp measurable_snd)
  have hdraw : Measurable fun ω : GridSpace ι n Ωs => ω.2.1 k :=
    (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hind : (fun ω => f (Y ω) (ω.2.1 k)) =
      (A ∩ {ω | ω.2.1 k ∈ S}).indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω.2.1 k ∈ S <;> simp [hf, hY, h1, h2]
  have hm2 : MeasurableSet (A ∩ {ω | ω.2.1 k ∈ S}) := hAm.inter (hdraw hS)
  have hint : Integrable (fun ω => f (Y ω) (ω.2.1 k)) (gridMeasure P) := by
    rw [hind]
    exact (integrable_const _).indicator hm2
  have h := grid_freeze P k Y hYm f hfm hint
  have h1 := integral_congr_ae h
  rw [integral_condExp (gridPast_le _), hind] at h1
  have h2 : ∀ ω, ∫ w, f (Y ω) w ∂stdGauss ι = (stdGauss ι).real S * Y ω := fun ω => by
    simp only [hf]
    rw [integral_const_mul, mul_comm]
    congr 1
    exact integral_indicator_one hS
  simp only [h2] at h1
  rw [integral_const_mul, hY] at h1
  rw [integral_indicator (hm2), integral_indicator hAm] at h1
  simpa using h1

/-- The Gaussian tail of the box `v^{−1/12}` for a variance `v ≤ V^{−96}`. -/
private theorem dirPrefix_boxexp {v V : ℝ} (hv : 0 < v) (hV : 10 ≤ V) (hvV : v ≤ V ^ (-(96 : ℝ))) :
    Real.exp (-(v ^ (-(1 / 12) : ℝ)) ^ 2 / 2) ≤ v * Real.exp (-(V ^ 16 / 4)) := by
  have hV0 : 0 < V := by linarith
  set y : ℝ := v ^ (-(1 / 6) : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hv _
  have h1 : (v ^ (-(1 / 12) : ℝ)) ^ 2 = y := by
    rw [hy, ← Real.rpow_mul_natCast hv.le]
    norm_num
  have h2 : V ^ 16 ≤ y := by
    have h3 := Real.rpow_le_rpow_of_nonpos hv hvV (show (-(1 / 6) : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hV0.le] at h3
    rw [← Real.rpow_natCast V 16]
    refine le_of_eq_of_le ?_ h3
    norm_num
  have hy2304 : 2304 ≤ y := by
    refine le_trans ?_ h2
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hV 16)
  have h4 : Real.log y ≤ 2 * Real.sqrt y := by
    have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at h5
    linarith
  have h6 : 48 ≤ Real.sqrt y := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have h7 : 6 * Real.log y ≤ y / 4 := by
    have h8 := Real.mul_self_sqrt hy0.le
    have h9 := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg y)
    linarith
  have hvy : Real.log v = -(6 * Real.log y) := by
    rw [hy, Real.log_rpow hv]
    ring
  have h10 : Real.exp (-(6 * Real.log y)) = v := by
    rw [← hvy, Real.exp_log hv]
  rw [h1]
  conv_rhs => rw [← h10, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- All draws of the interval stay in their boxes, except on an event of relative size `e^{−u}`. -/
private theorem dirPrefix_freeze {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {k₀ K : ℕ} (hKn : k₀ + K ≤ n) {u V : ℝ} (hV : 10 ≤ V) (huV : u ≤ V)
    (hcard : (Fintype.card ι : ℝ) = V) (var : ℕ → ℝ)
    (hv : ∀ j < K, 0 < var j ∧ var j ≤ V ^ (-(96 : ℝ))) (hvs : ∑ j ∈ Finset.range K, var j ≤ 1)
    {E' : Set (GridSpace ι n Ωs)} (hE' : MeasurableSet[gridPast k₀] E') :
    (gridMeasure P).real (⋃ j ∈ Finset.range K,
        E' ∩ {ω | drawAt ω (k₀ + j) ∉ gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))}) ≤
      Real.exp (-u) * (gridMeasure P).real E' := by
  have hV0 : 0 < V := by linarith
  have hjn : ∀ j, j < K → k₀ + j < n := fun j hj => by omega
  have hSm : ∀ j, MeasurableSet (gaussFreezeSet (ι := ι) (var j ^ (-(1 / 12) : ℝ))) := by
    intro j
    have e1 : gaussFreezeSet (ι := ι) (var j ^ (-(1 / 12) : ℝ)) =
        ⋂ x, {z : ι → ℝ | |z x| ≤ var j ^ (-(1 / 12) : ℝ)} := by
      ext z
      simp [gaussFreezeSet]
    rw [e1]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply x)) measurable_const
  have h1 : ∀ j ∈ Finset.range K,
      (gridMeasure P).real (E' ∩ {ω | drawAt ω (k₀ + j) ∉
          gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))}) ≤
        2 * V * Real.exp (-(V ^ 16 / 4)) * (gridMeasure P).real E' * var j := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have e1 : {ω : GridSpace ι n Ωs | drawAt ω (k₀ + j) ∉
          gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))} =
        {ω | ω.2.1 ⟨k₀ + j, hjn j hj'⟩ ∈ (gaussFreezeSet (var j ^ (-(1 / 12) : ℝ)))ᶜ} := by
      ext ω
      have e2 : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, hjn j hj'⟩ := dite_eq_left (hjn j hj')
      simp only [Set.mem_ofPred_eq, e2, Set.mem_compl_iff]
    have h2 := dirPrefix_indep P ⟨k₀ + j, hjn j hj'⟩ (A := E')
      (gridPast_mono (Nat.le_add_right k₀ j) _ hE') (hSm j).compl
    rw [e1, h2]
    have h3 := dirPrefix_gtail (ι := ι)
      (show (0 : ℝ) ≤ var j ^ (-(1 / 12) : ℝ) from Real.rpow_nonneg (hv j hj').1.le _)
    have h4 := dirPrefix_boxexp (hv j hj').1 hV (hv j hj').2
    rw [hcard] at h3
    have h5 : (stdGauss ι).real (gaussFreezeSet (var j ^ (-(1 / 12) : ℝ)))ᶜ ≤
        2 * V * Real.exp (-(V ^ 16 / 4)) * var j := by
      refine h3.trans ?_
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * V by linarith)
      linear_combination h6
    refine (mul_le_mul_of_nonneg_right h5 measureReal_nonneg).trans_eq ?_
    ring
  have h6 : 2 * V * Real.exp (-(V ^ 16 / 4)) ≤ Real.exp (-u) := by
    have h7 : 2 * V ≤ Real.exp (2 * V) := by
      linarith [Real.add_one_le_exp (2 * V)]
    have h8 : 12 * V ≤ V ^ 16 := by
      have h9 : 12 ≤ V ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hV 15)
      rw [pow_succ V 15]
      exact mul_le_mul_of_nonneg_right h9 hV0.le
    refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h10 : 0 ≤ 2 * V * Real.exp (-(V ^ 16 / 4)) * (gridMeasure P).real E' :=
    mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) measureReal_nonneg
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hvs h10).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right h6 measureReal_nonneg

/-! ### One step of the comparison -/

/-- One step for `B = (F + η²)^{1/2}` against the comparison `W' = e^{−h/3}W + h(C_rD + η)` of
§25.4 [sub:common-path-4]: the increment of `B/W` is small, its second moment is `O(h/u)`, and its
mean is nonpositive for `W ≤ B`. -/
private theorem dirPrefix_step {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} (hS : MeasurableSet S)
    {F : (ι → ℝ) → ℝ} (hFm : Measurable F) (hF : ∀ z, 0 ≤ F z)
    {F₀ D rF bF Cr Y u V h W η B W' : ℝ} (hu : 10 ≤ u) (hCr : 0 < Cr)
    (huC : 12 * (Cr * Y + 2) ≤ u) (hV : u ^ 80 ≤ V) (hh : 0 < h) (hhV : h ≤ V⁻¹)
    (hη : η = u⁻¹ ^ 10) (hB : B = Real.sqrt (F₀ + η ^ 2))
    (hW' : W' = Real.exp (-(h / 3)) * W + h * (Cr * D + η)) (hW : u⁻¹ ^ 7 ≤ W) (hF₀ : 0 ≤ F₀)
    (hD : 0 ≤ D) (hDY : D ≤ Y) (hR : B ≤ 3 * W) (hclose : ∀ z ∈ S, |F z - F₀| ≤ V⁻¹)
    (h1 : |(∫ z, S.indicator (fun z => F z - F₀) z ∂stdGauss ι) - h * rF| ≤ h * V⁻¹)
    (h2 : |(∫ z, S.indicator (fun z => (F z - F₀) ^ 2) z ∂stdGauss ι) - h * bF| ≤ h * V⁻¹)
    (hr : rF ≤ -(2 / 3 * F₀) + Cr * Real.sqrt F₀ * D) (hb : bF ≤ Cr / u * F₀ ^ 2)
    {φ : (ι → ℝ) → ℝ}
    (hφ : φ = fun z => B * (1 / W' - 1 / W) +
      S.indicator (fun z => (Real.sqrt (F z + η ^ 2) - B) / W') z) :
    Measurable φ ∧ (∀ z, |φ z| ≤ u⁻¹ ^ 10) ∧
      ∫ z, (φ z - ∫ w, φ w ∂stdGauss ι) ^ 2 ∂stdGauss ι ≤ h * ((36 * Cr + 4) / u) ∧
      (W ≤ B → ∫ z, φ z ∂stdGauss ι ≤ 0) := by
  have hγ : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hu0 : 0 < u := by linarith
  set t : ℝ := u⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hu0
  have hut : u * t = 1 := mul_inv_cancel₀ hu0.ne'
  have ht10 : t ≤ 1 / 10 := by
    rw [ht, one_div]
    exact inv_anti₀ (by norm_num) hu
  have ht1 : t ≤ 1 := by linarith
  have hη0 : 0 < η := hη ▸ pow_pos ht0 10
  have hW0 : 0 < W := lt_of_lt_of_le (pow_pos ht0 7) hW
  have hBsq : B ^ 2 = F₀ + η ^ 2 := by
    rw [hB, Real.sq_sqrt (add_nonneg hF₀ (sq_nonneg _))]
  have hB0' : 0 ≤ B := hB ▸ Real.sqrt_nonneg _
  have hηB : η ≤ B := by
    rw [hB]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left hF₀)
  have hB0 : 0 < B := lt_of_lt_of_le hη0 hηB
  have hV0 : 0 < V := lt_of_lt_of_le (pow_pos hu0 80) hV
  have hVi : V⁻¹ ≤ t ^ 80 := by
    rw [ht, inv_pow]
    exact inv_anti₀ (pow_pos hu0 80) hV
  have hVi0 : 0 ≤ V⁻¹ := inv_nonneg.2 hV0.le
  have hh80 : h ≤ t ^ 80 := hhV.trans hVi
  have hh1 : h ≤ 1 := hh80.trans (pow_le_one₀ ht0.le ht1)
  have hexp1 : 1 - h / 3 ≤ Real.exp (-(h / 3)) := by
    linarith [Real.add_one_le_exp (-(h / 3))]
  have hexp2 : Real.exp (-(h / 3)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hinner : 0 ≤ Cr * D + η := add_nonneg (mul_nonneg hCr.le hD) hη0.le
  have hW'half : W / 2 ≤ W' := by
    rw [hW']
    have h3 : W / 2 ≤ Real.exp (-(h / 3)) * W := by
      have h4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ Real.exp (-(h / 3)) by linarith)
        hW0.le
      linarith
    exact h3.trans (le_add_of_nonneg_right (mul_nonneg hh.le hinner))
  have hW'0 : 0 < W' := lt_of_lt_of_le (half_pos hW0) hW'half
  set c : ℝ := B * (1 / W' - 1 / W) with hc
  set G : (ι → ℝ) → ℝ := S.indicator (fun z => (Real.sqrt (F z + η ^ 2) - B) / W') with hG
  have hφG : ∀ z, φ z = c + G z := fun z => by rw [hφ]
  -- the difference of the square roots
  have hsqz : ∀ z, Real.sqrt (F z + η ^ 2) ^ 2 = F z + η ^ 2 := fun z =>
    Real.sq_sqrt (add_nonneg (hF z) (sq_nonneg _))
  have hdiff : ∀ z, |Real.sqrt (F z + η ^ 2) - B| ≤ |F z - F₀| / B := by
    intro z
    rw [le_div_iff₀ hB0]
    have h3 : F z - F₀ =
        (Real.sqrt (F z + η ^ 2) - B) * (Real.sqrt (F z + η ^ 2) + B) := by
      linear_combination -(hsqz z) + hBsq
    rw [h3, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hB0')]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hconc : ∀ z, Real.sqrt (F z + η ^ 2) - B ≤ (F z - F₀) / (2 * B) := by
    intro z
    rw [le_div_iff₀ (mul_pos two_pos hB0)]
    have h3 : F z - F₀ = (Real.sqrt (F z + η ^ 2) - B) ^ 2 +
        (Real.sqrt (F z + η ^ 2) - B) * (2 * B) := by
      linear_combination -(hsqz z) + hBsq
    rw [h3]
    exact le_add_of_nonneg_left (sq_nonneg _)
  -- the size of the two parts
  have hcb : |c| ≤ t ^ 10 / 2 := by
    have h3 : c = B / W * ((W - W') / W') := by
      rw [hc]
      field_simp
    have h4 : |W - W'| ≤ h * W / 3 + h * (Cr * D + η) := by
      have h5 : W - W' = (1 - Real.exp (-(h / 3))) * W - h * (Cr * D + η) := by
        rw [hW']
        ring
      have h6 : 0 ≤ (1 - Real.exp (-(h / 3))) * W := mul_nonneg (by linarith) hW0.le
      have h7 : (1 - Real.exp (-(h / 3))) * W ≤ h * W / 3 := by
        have := mul_le_mul_of_nonneg_right (show 1 - Real.exp (-(h / 3)) ≤ h / 3 by linarith)
          hW0.le
        linarith
      rw [h5]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h6, abs_of_nonneg (mul_nonneg hh.le hinner)]
      linarith
    have h8 : B / W ≤ 3 := (div_le_iff₀ hW0).2 (by linarith)
    have h9 : |(W - W') / W'| ≤ (h * W / 3 + h * (Cr * D + η)) / (W / 2) := by
      rw [abs_div, abs_of_pos hW'0]
      exact div_le_div₀ (le_trans (abs_nonneg _) h4) h4 (half_pos hW0) hW'half
    have h10 : |c| ≤ 3 * ((h * W / 3 + h * (Cr * D + η)) / (W / 2)) := by
      rw [h3, abs_mul, abs_of_nonneg (div_nonneg hB0' hW0.le)]
      exact mul_le_mul h8 h9 (abs_nonneg _) (by norm_num)
    have h11 : 3 * ((h * W / 3 + h * (Cr * D + η)) / (W / 2)) =
        2 * h + 6 * h * (Cr * D + η) * W⁻¹ := by
      field_simp
      ring
    have h12 : W⁻¹ ≤ u ^ 7 := by
      refine (inv_anti₀ (pow_pos ht0 7) hW).trans_eq ?_
      rw [ht, inv_pow, inv_inv]
    have h13 : Cr * D + η ≤ Cr * Y + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hDY hCr.le) (hη ▸ pow_le_one₀ ht0.le ht1)
    have h14 : 6 * h * (Cr * D + η) * W⁻¹ ≤ 6 * h * (Cr * Y + 1) * u ^ 7 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h13 (by linarith)) h12 (inv_nonneg.2 hW0.le)
        (mul_nonneg (by linarith) (by nlinarith))
    have hu7 : (1 : ℝ) ≤ u ^ 7 := one_le_pow₀ (by linarith)
    have h15 : 2 * h + 6 * h * (Cr * Y + 1) * u ^ 7 ≤ 6 * (Cr * Y + 2) * (h * u ^ 7) := by
      have h16 : 2 * h ≤ 6 * h * u ^ 7 := by
        have := mul_le_mul_of_nonneg_left hu7 (show 0 ≤ 2 * h by linarith)
        have h17 : 0 ≤ h * u ^ 7 := mul_nonneg hh.le (pow_nonneg hu0.le 7)
        linarith
      linarith
    have h18 : h * u ^ 7 ≤ t ^ 73 := by
      refine (mul_le_mul_of_nonneg_right hh80 (pow_nonneg hu0.le 7)).trans_eq ?_
      have : t ^ 80 * u ^ 7 = t ^ 73 * (u * t) ^ 7 := by ring
      rw [this, hut, one_pow, mul_one]
    have h19 : 6 * (Cr * Y + 2) * (h * u ^ 7) ≤ u / 2 * t ^ 73 :=
      mul_le_mul (by linarith) h18 (mul_nonneg hh.le (pow_nonneg hu0.le 7)) (by linarith)
    have h20 : u / 2 * t ^ 73 = t ^ 72 / 2 := by
      have : u / 2 * t ^ 73 = (u * t) * t ^ 72 / 2 := by ring
      rw [this, hut, one_mul]
    have h21 : t ^ 72 ≤ t ^ 10 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    linarith
  have hGS : ∀ z ∈ S, G z = (Real.sqrt (F z + η ^ 2) - B) / W' := fun z hz => by
    rw [hG, Set.indicator_of_mem hz]
  have hGn : ∀ z ∉ S, G z = 0 := fun z hz => by rw [hG, Set.indicator_of_notMem hz]
  have hGb : ∀ z, |G z| ≤ t ^ 10 / 2 := by
    intro z
    by_cases hz : z ∈ S
    swap
    · rw [hGn z hz, abs_zero]
      exact div_nonneg (pow_nonneg ht0.le _) two_pos.le
    rw [hGS z hz, abs_div, abs_of_pos hW'0]
    have h3 : |Real.sqrt (F z + η ^ 2) - B| ≤ V⁻¹ / η :=
      (hdiff z).trans (div_le_div₀ hVi0 (hclose z hz) hη0 hηB)
    have h4 : t ^ 7 / 2 ≤ W' := (div_le_div_of_nonneg_right hW two_pos.le).trans hW'half
    have h5 : V⁻¹ / η ≤ t ^ 70 := by
      rw [div_le_iff₀ hη0, hη, ← pow_add]
      exact hVi
    refine (div_le_div₀ (pow_nonneg ht0.le 70) (h3.trans h5) (half_pos (pow_pos ht0 7)) h4).trans ?_
    have h6 : t ^ 70 / (t ^ 7 / 2) = 2 * t ^ 63 := by
      field_simp
    rw [h6]
    have h7 : t ^ 63 = t ^ 10 * t ^ 53 := by rw [← pow_add]
    have h8 : t ^ 53 ≤ 1 / 4 := by
      have h9 : t ^ 53 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      rw [pow_one] at h9
      linarith
    have h10 := mul_le_mul_of_nonneg_left h8 (pow_nonneg ht0.le 10)
    rw [h7]
    linarith
  have hGm : Measurable G :=
    Measurable.indicator (((hFm.add_const _).sqrt.sub_const _).div_const _) hS
  have hφm : Measurable φ := by
    have : φ = fun z => c + G z := funext hφG
    rw [this]
    exact measurable_const.add hGm
  have hint : ∀ (g : (ι → ℝ) → ℝ) (C : ℝ), Measurable g → (∀ z, |g z| ≤ C) →
      Integrable g (stdGauss ι) := fun g C hg hC =>
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hC z)
  have hGi : Integrable G (stdGauss ι) := hint G _ hGm hGb
  set I : ℝ := ∫ z, G z ∂stdGauss ι with hI
  have hmean : ∫ z, φ z ∂stdGauss ι = c + I := by
    rw [integral_congr_ae (ae_of_all _ hφG), integral_add (integrable_const _) hGi,
      integral_const, probReal_univ, one_smul]
  refine ⟨hφm, fun z => ?_, ?_, ?_⟩
  · rw [hφG]
    refine (abs_add_le _ _).trans ?_
    linarith [hGb z]
  · have hG2i : Integrable (fun z => G z ^ 2) (stdGauss ι) := by
      refine hint _ ((t ^ 10 / 2) ^ 2) (hGm.pow_const 2) fun z => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGb z) 2
    have e1 : ∫ z, (φ z - ∫ w, φ w ∂stdGauss ι) ^ 2 ∂stdGauss ι =
        ∫ z, G z ^ 2 ∂stdGauss ι - I ^ 2 := by
      have e2 : ∀ z, (φ z - ∫ w, φ w ∂stdGauss ι) ^ 2 = G z ^ 2 - 2 * I * G z + I ^ 2 := by
        intro z
        rw [hmean, hφG]
        ring
      simp only [e2]
      rw [integral_add (f := fun z => G z ^ 2 - 2 * I * G z) (hG2i.sub (hGi.const_mul _))
          (integrable_const _), integral_sub hG2i (hGi.const_mul _), integral_const_mul,
        integral_const, probReal_univ, one_smul, ← hI]
      ring
    rw [e1]
    refine (sub_le_self _ (sq_nonneg I)).trans ?_
    have hFb : ∀ z, |S.indicator (fun z => (F z - F₀) ^ 2) z| ≤ V⁻¹ ^ 2 := by
      intro z
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hclose z hz) 2
      · rw [Set.indicator_of_notMem hz, abs_zero]
        positivity
    have hFi : Integrable (S.indicator fun z => (F z - F₀) ^ 2) (stdGauss ι) :=
      hint _ _ (((hFm.sub_const _).pow_const 2).indicator hS) hFb
    have h3 : ∀ z, G z ^ 2 ≤ S.indicator (fun z => (F z - F₀) ^ 2) z / (B * W') ^ 2 := by
      intro z
      by_cases hz : z ∈ S
      swap
      · rw [hGn z hz, Set.indicator_of_notMem hz, zero_div, zero_pow two_ne_zero]
      rw [hGS z hz, Set.indicator_of_mem hz, div_pow, mul_pow, ← div_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (hdiff z) 2
      rwa [sq_abs, div_pow, sq_abs] at h4
    have h5 : ∫ z, G z ^ 2 ∂stdGauss ι ≤
        (∫ z, S.indicator (fun z => (F z - F₀) ^ 2) z ∂stdGauss ι) / (B * W') ^ 2 := by
      rw [← integral_div]
      exact integral_mono hG2i (hFi.div_const _) h3
    refine h5.trans ?_
    have h6 : ∫ z, S.indicator (fun z => (F z - F₀) ^ 2) z ∂stdGauss ι ≤
        h * (Cr * t * B ^ 4 + V⁻¹) := by
      have h7 := (abs_le.1 h2).2
      have h8 : F₀ ≤ B ^ 2 := by
        rw [hBsq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have h9 : bF ≤ Cr * t * B ^ 4 := by
        refine hb.trans ?_
        have h10 := pow_le_pow_left₀ hF₀ h8 2
        rw [← pow_mul] at h10
        rw [div_eq_mul_inv, ← ht]
        exact mul_le_mul_of_nonneg_left h10 (mul_nonneg hCr.le ht0.le)
      have h11 := mul_le_mul_of_nonneg_left h9 hh.le
      linarith
    have h12 : (B * W / 2) ^ 2 ≤ (B * W') ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (mul_nonneg hB0' hW0.le) two_pos.le) ?_ 2
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hW'half hB0'
    have h13 : 0 < (B * W / 2) ^ 2 := pow_pos (half_pos (mul_pos hB0 hW0)) 2
    have h14 : 0 ≤ h * (Cr * t * B ^ 4 + V⁻¹) :=
      mul_nonneg hh.le (add_nonneg (mul_nonneg (mul_nonneg hCr.le ht0.le) (pow_nonneg hB0' 4)) hVi0)
    refine (div_le_div₀ h14 h6 h13 h12).trans ?_
    have h15 : h * (Cr * t * B ^ 4 + V⁻¹) / (B * W / 2) ^ 2 =
        4 * h * (Cr * t * (B / W) ^ 2 + V⁻¹ * (B * W)⁻¹ ^ 2) := by
      field_simp
      ring
    have h16 : (B / W) ^ 2 ≤ 9 := by
      have h17 : B / W ≤ 3 := (div_le_iff₀ hW0).2 (by linarith)
      have h18 := pow_le_pow_left₀ (div_nonneg hB0' hW0.le) h17 2
      norm_num at h18
      exact h18
    have h19 : V⁻¹ * (B * W)⁻¹ ^ 2 ≤ t := by
      have h20 : t ^ 17 ≤ B * W := by
        have h21 : t ^ 17 = t ^ 10 * t ^ 7 := by rw [← pow_add]
        rw [h21, ← hη]
        exact mul_le_mul hηB hW (pow_nonneg ht0.le 7) hB0'
      have h22 : (B * W)⁻¹ ≤ u ^ 17 := by
        refine (inv_anti₀ (pow_pos ht0 17) h20).trans_eq ?_
        rw [ht, inv_pow, inv_inv]
      have h23 : V⁻¹ * (B * W)⁻¹ ^ 2 ≤ t ^ 80 * (u ^ 17) ^ 2 :=
        mul_le_mul hVi (pow_le_pow_left₀ (inv_nonneg.2 (mul_nonneg hB0' hW0.le)) h22 2)
          (sq_nonneg _) (pow_nonneg ht0.le 80)
      have h24 : t ^ 80 * (u ^ 17) ^ 2 = t ^ 46 * (u * t) ^ 34 := by ring
      rw [h24, hut, one_pow, mul_one] at h23
      have h25 : t ^ 46 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      rw [pow_one] at h25
      exact h23.trans h25
    rw [h15]
    have h26 : (36 * Cr + 4) / u = (36 * Cr + 4) * t := by rw [ht, div_eq_mul_inv]
    rw [h26]
    have h27 : Cr * t * (B / W) ^ 2 + V⁻¹ * (B * W)⁻¹ ^ 2 ≤ Cr * t * 9 + t :=
      add_le_add (mul_le_mul_of_nonneg_left h16 (mul_nonneg hCr.le ht0.le)) h19
    refine (mul_le_mul_of_nonneg_left h27 (show 0 ≤ 4 * h by linarith)).trans_eq ?_
    ring
  · intro hWB
    have hIb : I ≤ h * (rF + V⁻¹) / (2 * B) / W' := by
      have hFb : ∀ z, |S.indicator (fun z => F z - F₀) z| ≤ V⁻¹ := by
        intro z
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz]
          exact hclose z hz
        · rw [Set.indicator_of_notMem hz, abs_zero]
          exact hVi0
      have hFi : Integrable (S.indicator fun z => F z - F₀) (stdGauss ι) :=
        hint _ _ ((hFm.sub_const _).indicator hS) hFb
      have h3 : ∀ z, G z ≤ S.indicator (fun z => F z - F₀) z / (2 * B) / W' := by
        intro z
        by_cases hz : z ∈ S
        swap
        · rw [hGn z hz, Set.indicator_of_notMem hz, zero_div, zero_div]
        rw [hGS z hz, Set.indicator_of_mem hz]
        exact div_le_div_of_nonneg_right (hconc z) hW'0.le
      have h4 : I ≤ (∫ z, S.indicator (fun z => F z - F₀) z ∂stdGauss ι) / (2 * B) / W' := by
        rw [← integral_div, ← integral_div]
        exact integral_mono hGi ((hFi.div_const _).div_const _) h3
      refine h4.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_
        (mul_pos two_pos hB0).le) hW'0.le)
      linarith [(abs_le.1 h1).2]
    rw [hmean]
    have h5 : c = B * (1 - W' / W) / W' := by
      rw [hc]
      field_simp
    have h6 : h * (rF + V⁻¹) / (2 * B) ≤
        h * (-(B / 3) + η / 3 + Cr * D / 2 + V⁻¹ / (2 * η)) := by
      rw [div_le_iff₀ (mul_pos two_pos hB0), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      have h7 : Real.sqrt F₀ ≤ B := by
        rw [hB]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have h8 : Cr * Real.sqrt F₀ * D ≤ Cr * B * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hCr.le) hD
      have h9 : V⁻¹ ≤ V⁻¹ / (2 * η) * (2 * B) := by
        have h10 : V⁻¹ / (2 * η) * (2 * B) = V⁻¹ * (B / η) := by field_simp
        rw [h10]
        exact le_mul_of_one_le_right hVi0 ((one_le_div hη0).2 hηB)
      have h11 : η ^ 2 ≤ η * B := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hηB hη0.le
      have h12 : F₀ = B ^ 2 - η ^ 2 := by linarith
      linear_combination hr + h8 + h9 + (2 / 3 : ℝ) * h11 - (2 / 3 : ℝ) * h12
    have h13 : B * (1 - W' / W) ≤ h * (B / 3) - h * (Cr * D + η) := by
      have h14 : B * (1 - W' / W) =
          B * (1 - Real.exp (-(h / 3))) - B / W * (h * (Cr * D + η)) := by
        rw [hW']
        field_simp
        ring
      have h15 : B * (1 - Real.exp (-(h / 3))) ≤ h * (B / 3) := by
        have := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(h / 3)) ≤ h / 3 by linarith) hB0'
        linarith
      have h16 : h * (Cr * D + η) ≤ B / W * (h * (Cr * D + η)) :=
        le_mul_of_one_le_left (mul_nonneg hh.le hinner) ((one_le_div hW0).2 hWB)
      linarith
    have h17 : B * (1 - W' / W) + h * (rF + V⁻¹) / (2 * B) ≤ 0 := by
      have h18 : V⁻¹ / (2 * η) ≤ 2 / 3 * η := by
        rw [div_le_iff₀ (mul_pos two_pos hη0), hη]
        have h19 : t ^ 80 ≤ t ^ 20 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
        have h20 : (t ^ 10) ^ 2 = t ^ 20 := by ring
        have h21 : 2 / 3 * t ^ 10 * (2 * t ^ 10) = 4 / 3 * (t ^ 10) ^ 2 := by ring
        rw [h21, h20]
        have h22 := pow_nonneg ht0.le 20
        linarith
      have h23 : h * (V⁻¹ / (2 * η)) ≤ h * (2 / 3 * η) := mul_le_mul_of_nonneg_left h18 hh.le
      have h24 : 0 ≤ h * (Cr * D) := mul_nonneg hh.le (mul_nonneg hCr.le hD)
      linear_combination h13 + h6 + h23 + (1 / 2 : ℝ) * h24
    refine (add_le_add h5.le hIb).trans ?_
    rw [← add_div]
    exact div_nonpos_of_nonpos_of_nonneg h17 hW'0.le

/-- The deterministic end of §25.4 [sub:common-path-4]: a ratio that starts below `1/2`, moves by
small steps, and has nonpositive mean above `1`, stays below `2` while its martingale part is below
`1/4`. -/
private theorem dirPrefix_contra {R Δ m : ℕ → ℝ} {K : ℕ} (h0 : R 0 ≤ 1 / 2)
    (hstep : ∀ i < K, R i ≤ 3 → |R (i + 1) - R i| ≤ 1 / 4 ∧ R (i + 1) - R i = Δ i + m i ∧
      (1 ≤ R i → m i ≤ 0))
    (hΔ : ∀ J ≤ K, |∑ i ∈ Finset.range J, Δ i| < 1 / 4) : ∀ J ≤ K, R J ≤ 2 := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    intro hJ
    by_cases hJ0 : J = 0
    · subst hJ0
      linarith
    set a := Nat.findGreatest (fun i => R i < 1) (J - 1) with ha
    have ha0 : R 0 < 1 := by linarith
    have haR : R a < 1 := Nat.findGreatest_spec (P := fun i => R i < 1) (Nat.zero_le _) ha0
    have haJ : a < J := lt_of_le_of_lt (Nat.findGreatest_le _) (Nat.sub_lt (Nat.pos_of_ne_zero hJ0)
      one_pos)
    have hmid : ∀ i ∈ Finset.Ico (a + 1) J, R (i + 1) - R i ≤ Δ i := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have hi1' : 1 ≤ R i := by
        by_contra hc
        exact Nat.findGreatest_is_greatest (P := fun i => R i < 1) (n := J - 1)
          (show a < i by omega) (by omega) (not_le.1 hc)
      have hiK : i < K := lt_of_lt_of_le hi2 hJ
      have h3 := (hstep i hiK ((ih i hi2 hiK.le).trans (by norm_num)))
      have h4 := h3.2.2 hi1'
      linarith [h3.2.1]
    have haK : a < K := lt_of_lt_of_le haJ hJ
    have h1 := (hstep a haK (haR.le.trans (by norm_num))).1
    have h2 : R J - R (a + 1) ≤ ∑ i ∈ Finset.Ico (a + 1) J, Δ i := by
      rw [← Finset.sum_Ico_sub R haJ]
      exact Finset.sum_le_sum hmid
    rw [Finset.sum_Ico_eq_sub Δ haJ] at h2
    have h3 := (abs_lt.1 (hΔ J hJ)).2
    have h4 := (abs_lt.1 (hΔ (a + 1) (Nat.succ_le_of_lt haK))).1
    have h5 := (abs_le.1 h1).2
    linarith

/-! ### One direction -/

/-- Variation of constants for one direction, §25.4 [sub:common-path-4]: except on an event of
relative size `2 exp(−u/(C log u))`, `B` stays below twice the comparison `W` of the convolution of
`D`. -/
private theorem dirPrefix_prob {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type*}
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {β : Type*} [MeasurableSpace β] {k₀ K : ℕ} (hKn : k₀ + K ≤ n)
    (X : ℕ → GridSpace ι n Ωs → β) (hX : ∀ j, Measurable[gridPast (k₀ + j)] (X j))
    (mv : β → ℝ → (ι → ℝ) → β) (hmv : ∀ r, Measurable fun p : β × (ι → ℝ) => mv p.1 r p.2)
    (F D : β → ℝ → ℝ) (hFm : ∀ t, Measurable fun x => F x t)
    (hDm : ∀ t, Measurable fun x => D x t) (hF0 : ∀ x t, 0 ≤ F x t) (hD0 : ∀ x t, 0 ≤ D x t)
    (s var : ℕ → ℝ) (S : ℕ → Set (ι → ℝ)) (hS : ∀ j, MeasurableSet (S j))
    (hXs : ∀ j < K, ∀ ω, X (j + 1) ω = mv (X j ω) (var j) (drawAt ω (k₀ + j)))
    (good : ℕ → Set (GridSpace ι n Ωs)) (hgood : ∀ j, MeasurableSet[gridPast (k₀ + j)] (good j))
    {u Cr Y V w₀ : ℝ} (hu : 10 ≤ u) (hCr : 0 < Cr) (huC : 12 * (Cr * Y + 2) ≤ u)
    (hV : u ^ 80 ≤ V) (hw : 1 ≤ w₀)
    (hs : ∀ j < K, s j < s (j + 1) ∧ s (j + 1) - s j ≤ V⁻¹)
    (hlen : s K - s 0 = 20 * Real.log u)
    (hstart : ∀ ω ∈ good 0, Real.sqrt (F (X 0 ω) (s 0) + (u⁻¹ ^ 10) ^ 2) ≤ w₀ / 2)
    (hstep : ∀ j < K, ∀ ω ∈ good j, D (X j ω) (s j) ≤ Y ∧
      (∀ z ∈ S j, |F (mv (X j ω) (var j) z) (s (j + 1)) - F (X j ω) (s j)| ≤ V⁻¹) ∧
      ∃ rF bF : ℝ,
        |(∫ z, (S j).indicator (fun z => F (mv (X j ω) (var j) z) (s (j + 1)) - F (X j ω) (s j)) z
            ∂stdGauss ι) - (s (j + 1) - s j) * rF| ≤ (s (j + 1) - s j) * V⁻¹ ∧
        |(∫ z, (S j).indicator
              (fun z => (F (mv (X j ω) (var j) z) (s (j + 1)) - F (X j ω) (s j)) ^ 2) z
            ∂stdGauss ι) - (s (j + 1) - s j) * bF| ≤ (s (j + 1) - s j) * V⁻¹ ∧
        rF ≤ -(2 / 3 * F (X j ω) (s j)) + Cr * Real.sqrt (F (X j ω) (s j)) * D (X j ω) (s j) ∧
        bF ≤ Cr / u * F (X j ω) (s j) ^ 2)
    {E' : Set (GridSpace ι n Ωs)} (hE' : MeasurableSet[gridPast k₀] E') :
    (gridMeasure P).real (E' ∩ {ω | (∀ j < K, drawAt ω (k₀ + j) ∈ S j) ∧ (∀ j ≤ K, ω ∈ good j) ∧
        2 * (Real.exp (-((s K - s 0) / 3)) * w₀ + ∑ i ∈ Finset.range K,
          Real.exp (-((s K - s (i + 1)) / 3)) * ((s (i + 1) - s i) *
            (Cr * D (X i ω) (s i) + u⁻¹ ^ 10))) <
          Real.sqrt (F (X K ω) (s K) + (u⁻¹ ^ 10) ^ 2)}) ≤
      2 * Real.exp (-(u / (1280 * (36 * Cr + 4) * Real.log u))) * (gridMeasure P).real E' := by
  have hμ : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
    unfold gridMeasure stdGauss
    infer_instance
  have hγP : IsProbabilityMeasure (stdGauss ι) := by
    unfold stdGauss
    infer_instance
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hu
  set Λ : ℝ := Real.log u with hΛdef
  have hΛ0 : 0 < Λ := by linarith
  set t : ℝ := u⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hu0
  have ht10 : t ≤ 1 / 10 := by
    rw [ht, one_div]
    exact inv_anti₀ (by norm_num) hu
  have ht1 : t ≤ 1 := by linarith
  have htΛ : Real.exp (-Λ) = t := by rw [Real.exp_neg, hΛdef, Real.exp_log hu0]
  set η : ℝ := t ^ 10 with hηdef
  have hη0 : 0 < η := pow_pos ht0 10
  set κσ : ℝ := 36 * Cr + 4 with hκσ
  have hκ0 : 0 < κσ := by positivity
  set σ0 : ℝ := κσ / u with hσ0
  have hσ00 : 0 ≤ σ0 := div_nonneg hκ0.le hu0.le
  set h : ℕ → ℝ := fun j => s (j + 1) - s j with hhdef
  have hh0 : ∀ j < K, 0 < h j := fun j hj => sub_pos.2 (hs j hj).1
  have hsm : ∀ a b, a ≤ b → b ≤ K → s a ≤ s b := by
    intro a b hab hbK
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (hs b (by omega)).1.le
  set W : ℕ → GridSpace ι n Ωs → ℝ := fun j ω => Real.exp (-((s j - s 0) / 3)) * w₀ +
    ∑ i ∈ Finset.range j, Real.exp (-((s j - s (i + 1)) / 3)) *
      (h i * (Cr * D (X i ω) (s i) + η)) with hWdef
  set B : β → ℝ → ℝ := fun x r => Real.sqrt (F x r + η ^ 2) with hBdef
  have hWrec : ∀ j ω, W (j + 1) ω =
      Real.exp (-(h j / 3)) * W j ω + h j * (Cr * D (X j ω) (s j) + η) := by
    intro j ω
    have e1 : ∀ a : ℝ, Real.exp (-((s (j + 1) - a) / 3)) =
        Real.exp (-(h j / 3)) * Real.exp (-((s j - a) / 3)) := fun a => by
      rw [← Real.exp_add, hhdef]
      ring_nf
    have e2 : ∑ i ∈ Finset.range j, Real.exp (-((s (j + 1) - s (i + 1)) / 3)) *
          (h i * (Cr * D (X i ω) (s i) + η)) =
        Real.exp (-(h j / 3)) * ∑ i ∈ Finset.range j,
          Real.exp (-((s j - s (i + 1)) / 3)) * (h i * (Cr * D (X i ω) (s i) + η)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [e1, mul_assoc]
    simp only [hWdef]
    rw [Finset.sum_range_succ, e2, sub_self, zero_div, neg_zero, Real.exp_zero, one_mul, e1 (s 0)]
    ring
  have hterm : ∀ j ω, j ≤ K → 0 ≤ ∑ i ∈ Finset.range j,
      Real.exp (-((s j - s (i + 1)) / 3)) * (h i * (Cr * D (X i ω) (s i) + η)) := by
    intro j ω hj
    refine Finset.sum_nonneg fun i hi => mul_nonneg (Real.exp_pos _).le (mul_nonneg ?_ ?_)
    · exact (hh0 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)).le
    · exact add_nonneg (mul_nonneg hCr.le (hD0 _ _)) hη0.le
  have hWlow : ∀ j ω, j ≤ K → t ^ 7 ≤ W j ω := by
    intro j ω hj
    have h1 : s j - s 0 ≤ 20 * Λ := by
      have h2 := hsm j K hj le_rfl
      linarith
    have h3 : t ^ 7 ≤ Real.exp (-((s j - s 0) / 3)) := by
      rw [← htΛ, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have h4 : Real.exp (-((s j - s 0) / 3)) ≤ Real.exp (-((s j - s 0) / 3)) * w₀ :=
      le_mul_of_one_le_right (Real.exp_pos _).le hw
    exact h3.trans (h4.trans (le_add_of_nonneg_right (hterm j ω hj)))
  have hW0 : ∀ j ω, j ≤ K → 0 < W j ω := fun j ω hj => lt_of_lt_of_le (pow_pos ht0 7) (hWlow j ω hj)
  have hDm' : ∀ i j, i ≤ j → Measurable[gridPast (k₀ + j)] fun ω => D (X i ω) (s i) :=
    fun i j hij => (hDm (s i)).comp ((hX i).mono (gridPast_mono (by omega)) le_rfl)
  have hWm : ∀ j, Measurable[gridPast (k₀ + j)] (W j) := by
    intro j
    have h1 : ∀ i ∈ Finset.range j, Measurable[gridPast (k₀ + j)] fun ω =>
        Real.exp (-((s j - s (i + 1)) / 3)) * (h i * (Cr * D (X i ω) (s i) + η)) := by
      intro i hi
      have h2 := hDm' i j (Finset.mem_range.1 hi).le
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
      exact (((h2.const_mul Cr).add_const η).const_mul (h i)).const_mul _
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
    exact measurable_const.add (Finset.measurable_sum _ h1)
  set χ : ℕ → GridSpace ι n Ωs → ℝ := fun j ω =>
    (good j ∩ {ω | B (X j ω) (s j) ≤ 3 * W j ω ∧ j ≤ K}).indicator (fun _ => (1 : ℝ)) ω with hχdef
  have hBm : ∀ r, Measurable fun x => B x r := fun r => ((hFm r).add_const _).sqrt
  have hχm : ∀ j, Measurable[gridPast (k₀ + j)] (χ j) := by
    intro j
    have h1 := hWm j
    have h2 := hX j
    have h3 := hgood j
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
    refine measurable_const.indicator (h3.inter ((measurableSet_le ((hBm _).comp h2)
      (h1.const_mul 3)).inter (MeasurableSet.const _)))
  set Yf : ℕ → GridSpace ι n Ωs → β × ℝ × ℝ := fun j ω => (X j ω, W j ω, χ j ω) with hYf
  have hYm : ∀ j, Measurable[gridPast (k₀ + j)] (Yf j) := by
    intro j
    have h1 := hWm j
    have h2 := hX j
    have h3 := hχm j
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j)
    exact h2.prodMk (h1.prodMk h3)
  set Wn : ℕ → β × ℝ × ℝ → ℝ := fun j y =>
    Real.exp (-(h j / 3)) * y.2.1 + h j * (Cr * D y.1 (s j) + η) with hWn
  set φ : ℕ → β × ℝ × ℝ → (ι → ℝ) → ℝ := fun j y z => y.2.2 *
    (B y.1 (s j) * (1 / Wn j y - 1 / y.2.1) +
      (S j).indicator (fun z => (B (mv y.1 (var j) z) (s (j + 1)) - B y.1 (s j)) / Wn j y) z)
    with hφ
  have hφm : ∀ j, Measurable (Function.uncurry (φ j)) := by
    intro j
    have e1 : Function.uncurry (φ j) = fun p => p.1.2.2 *
        (B p.1.1 (s j) * (1 / Wn j p.1 - 1 / p.1.2.1) +
          (Prod.snd ⁻¹' S j).indicator (fun p =>
            (B (mv p.1.1 (var j) p.2) (s (j + 1)) - B p.1.1 (s j)) / Wn j p.1) p) := by
      funext p
      obtain ⟨y, z⟩ := p
      simp only [Function.uncurry, hφ]
      by_cases hz : z ∈ S j
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show (y, z) ∈ Prod.snd ⁻¹' S j from hz)]
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show (y, z) ∉ Prod.snd ⁻¹' S j from hz)]
    have hx : Measurable fun p : (β × ℝ × ℝ) × (ι → ℝ) => p.1.1 := measurable_fst.fst
    have hw' : Measurable fun p : (β × ℝ × ℝ) × (ι → ℝ) => p.1.2.1 := measurable_fst.snd.fst
    have hBx : Measurable fun p : (β × ℝ × ℝ) × (ι → ℝ) => B p.1.1 (s j) := (hBm (s j)).comp hx
    have hWp : Measurable fun p : (β × ℝ × ℝ) × (ι → ℝ) => Wn j p.1 :=
      (hw'.const_mul _).add ((((hDm (s j)).comp hx).const_mul Cr |>.add_const η).const_mul (h j))
    have hBy : Measurable fun p : (β × ℝ × ℝ) × (ι → ℝ) =>
        B (mv p.1.1 (var j) p.2) (s (j + 1)) :=
      (hBm (s (j + 1))).comp ((hmv (var j)).comp (hx.prodMk measurable_snd))
    rw [e1]
    refine measurable_fst.snd.snd.mul ((hBx.mul ?_).add (Measurable.indicator
      ((hBy.sub hBx).div hWp) (measurable_snd (hS j))))
    exact (measurable_const.div hWp).sub (measurable_const.div hw')
  set mj : ℕ → β × ℝ × ℝ → ℝ := fun j y => ∫ z, φ j y z ∂stdGauss ι with hmj
  have hmm : ∀ j, Measurable (mj j) := fun j =>
    ((hφm j).stronglyMeasurable.integral_prod_right').measurable
  set Δ : ℕ → GridSpace ι n Ωs → ℝ := fun j ω =>
    if j < K then φ j (Yf j ω) (drawAt ω (k₀ + j)) - mj j (Yf j ω) else 0 with hΔdef
  have hone : ∀ j < K, ∀ ω, (∀ z, |φ j (Yf j ω) z| ≤ t ^ 10) ∧
      ∫ z, (φ j (Yf j ω) z - mj j (Yf j ω)) ^ 2 ∂stdGauss ι ≤ h j * σ0 ∧
      (ω ∈ good j → B (X j ω) (s j) ≤ 3 * W j ω → W j ω ≤ B (X j ω) (s j) → mj j (Yf j ω) ≤ 0) := by
    intro j hj ω
    by_cases hω : ω ∈ good j ∧ B (X j ω) (s j) ≤ 3 * W j ω
    swap
    · have hχ0 : χ j ω = 0 :=
        Set.indicator_of_notMem (show ω ∉ good j ∩ {ω | B (X j ω) (s j) ≤ 3 * W j ω ∧ j ≤ K} from
          fun hm => hω ⟨hm.1, hm.2.1⟩) _
      have e1 : ∀ z, φ j (Yf j ω) z = 0 := fun z => by
        simp only [hφ, hYf, hχ0, zero_mul]
      have e2 : mj j (Yf j ω) = 0 := by simp only [hmj, e1, integral_zero]
      refine ⟨fun z => ?_, ?_, fun hg hb _ => absurd ⟨hg, hb⟩ hω⟩
      · rw [e1, abs_zero]
        exact pow_nonneg ht0.le 10
      · simp only [e1, e2, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          integral_zero]
        exact mul_nonneg (hh0 j hj).le hσ00
    have hχ1 : χ j ω = 1 :=
      Set.indicator_of_mem (s := good j ∩ {ω | B (X j ω) (s j) ≤ 3 * W j ω ∧ j ≤ K})
        ⟨hω.1, hω.2, hj.le⟩ _
    obtain ⟨hDY, hclose, rF, bF, h1, h2, hr, hb⟩ := hstep j hj ω hω.1
    have hφeq : φ j (Yf j ω) = fun z => B (X j ω) (s j) *
          (1 / (Wn j (Yf j ω)) - 1 / W j ω) +
        (S j).indicator (fun z =>
          (Real.sqrt (F (mv (X j ω) (var j) z) (s (j + 1)) + η ^ 2) - B (X j ω) (s j)) /
            Wn j (Yf j ω)) z := by
      funext z
      simp only [hφ, hYf, hχ1, one_mul]
      rfl
    have hFm' : Measurable fun z => F (mv (X j ω) (var j) z) (s (j + 1)) :=
      (hFm _).comp ((hmv (var j)).comp (measurable_const.prodMk measurable_id))
    obtain ⟨-, k1, k2, k3⟩ := dirPrefix_step (hS j) hFm' (fun z => hF0 _ _)
      (F₀ := F (X j ω) (s j)) (D := D (X j ω) (s j)) (rF := rF) (bF := bF) (h := h j)
      (W := W j ω) (η := η) (B := B (X j ω) (s j)) (W' := Wn j (Yf j ω)) (Y := Y) hu hCr huC hV
      (hh0 j hj) (hs j hj).2 hηdef rfl rfl (hWlow j ω hj.le) (hF0 _ _) (hD0 _ _) hDY hω.2
      hclose h1 h2 hr hb hφeq
    exact ⟨k1, k2, fun _ _ hWB => k3 hWB⟩
  have hmjb : ∀ j < K, ∀ ω, |mj j (Yf j ω)| ≤ t ^ 10 := by
    intro j hj ω
    have h5 := norm_integral_le_of_norm_le_const (μ := stdGauss ι)
      (f := φ j (Yf j ω)) (C := t ^ 10) (ae_of_all _ fun z => (hone j hj ω).1 z)
    rwa [probReal_univ, mul_one] at h5
  have hΔb : ∀ j ω, |Δ j ω| ≤ 2 * t ^ 10 := by
    intro j ω
    by_cases hj : j < K
    swap
    · simp only [hΔdef, ite_eq_right hj, abs_zero]
      positivity
    simp only [hΔdef, ite_eq_left hj]
    refine (abs_sub _ _).trans ?_
    linarith [(hone j hj ω).1 (drawAt ω (k₀ + j)), hmjb j hj ω]
  have hdraw : ∀ j (hj : j < K), Measurable[gridPast (k₀ + j + 1)]
      fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + j) := by
    intro j hj
    have hk : k₀ + j < n := by omega
    have e : (fun ω : GridSpace ι n Ωs => drawAt ω (k₀ + j)) = fun ω => ω.2.1 ⟨k₀ + j, hk⟩ :=
      funext fun ω => dite_eq_left hk
    rw [e]
    refine measurable_iff_comap_le.2 (le_sup_of_le_right ?_)
    exact le_iSup₂_of_le (⟨k₀ + j, hk⟩ : Fin n) (Nat.lt_succ_self _) le_rfl
  have hΔm : ∀ j, Measurable[gridPast (k₀ + (j + 1))] (Δ j) := by
    intro j
    by_cases hj : j < K
    swap
    · have e1 : Δ j = fun _ => 0 := funext fun ω => by simp only [hΔdef, ite_eq_right hj]
      rw [e1]
      exact measurable_const
    have h1 := hdraw j hj
    have h2 : Measurable[gridPast (k₀ + j + 1)] (Yf j) :=
      (hYm j).mono (gridPast_mono (Nat.le_succ _)) le_rfl
    have e1 : Δ j = fun ω => Function.uncurry (φ j) (Yf j ω, drawAt ω (k₀ + j)) -
        mj j (Yf j ω) := funext fun ω => by
      simp only [hΔdef, ite_eq_left hj, Function.uncurry]
    rw [e1]
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + j + 1)
    exact ((hφm j).comp (h2.prodMk h1)).sub ((hmm j).comp h2)
  set 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun j => gridPast (k₀ + j)
      mono' := fun a a' ha => gridPast_mono (Nat.add_le_add_left ha k₀)
      le' := fun j => gridPast_le _ } with h𝓕
  set σ : ℕ → ℝ := fun j => if j < K then h j * σ0 else 0 with hσdef
  have hσ : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < K
    · simp only [hσdef, ite_eq_left hj]
      exact mul_nonneg (hh0 j hj).le hσ00
    · simp only [hσdef, ite_eq_right hj, le_refl]
  have hdrawf : ∀ j (hj : j < K), Δ j = fun ω =>
      φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, by omega⟩) - mj j (Yf j ω) := by
    intro j hj
    funext ω
    have hk : k₀ + j < n := by omega
    have e1 : drawAt ω (k₀ + j) = ω.2.1 ⟨k₀ + j, hk⟩ := dite_eq_left hk
    simp only [hΔdef, ite_eq_left hj, e1]
  have hΔm' : ∀ j, Measurable (Δ j) := fun j => (hΔm j).mono (gridPast_le _) le_rfl
  have hφi : ∀ j < K, ∀ ω, Integrable (φ j (Yf j ω)) (stdGauss ι) := by
    intro j hj ω
    refine Integrable.of_bound
      ((hφm j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (t ^ 10)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (hone j hj ω).1 z
  have h0c : ∀ j, (gridMeasure P)[Δ j | 𝓕 j] =ᵐ[gridMeasure P] 0 := by
    intro j
    by_cases hj : j < K
    swap
    · have e1 : Δ j = 0 := funext fun ω => by
        simp only [hΔdef, ite_eq_right hj, Pi.zero_apply]
      rw [e1, condExp_zero]
    have hk : k₀ + j < n := by omega
    have hint : Integrable (fun ω => φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hk⟩) - mj j (Yf j ω))
        (gridMeasure P) := by
      rw [← hdrawf j hj]
      refine Integrable.of_bound (hΔm' j).aestronglyMeasurable (2 * t ^ 10)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact hΔb j ω
    have h1 := grid_freeze P ⟨k₀ + j, hk⟩ (Yf j) (hYm j) (fun y z => φ j y z - mj j y)
      ((hφm j).sub ((hmm j).comp measurable_fst)) hint
    rw [hdrawf j hj]
    refine h1.trans (ae_of_all _ fun ω => ?_)
    simp only [Pi.zero_apply]
    rw [integral_sub (hφi j hj ω) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have h2c : ∀ j, (gridMeasure P)[fun ω => Δ j ω ^ 2 | 𝓕 j] ≤ᵐ[gridMeasure P]
      fun _ => σ j := by
    intro j
    by_cases hj : j < K
    swap
    · have e1 : (fun ω => Δ j ω ^ 2) = 0 := funext fun ω => by
        simp [hΔdef, hj]
      rw [e1, condExp_zero]
      exact ae_of_all _ fun _ => hσ j
    have hk : k₀ + j < n := by omega
    have e2 : (fun ω => Δ j ω ^ 2) =
        fun ω => (φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hk⟩) - mj j (Yf j ω)) ^ 2 := by
      rw [hdrawf j hj]
    have hint : Integrable
        (fun ω => (φ j (Yf j ω) (ω.2.1 ⟨k₀ + j, hk⟩) - mj j (Yf j ω)) ^ 2)
        (gridMeasure P) := by
      rw [← e2]
      refine Integrable.of_bound ((hΔm' j).pow_const 2).aestronglyMeasurable ((2 * t ^ 10) ^ 2)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔb j ω) 2
    have h1 := grid_freeze P ⟨k₀ + j, hk⟩ (Yf j) (hYm j)
      (fun y z => (φ j y z - mj j y) ^ 2)
      (((hφm j).sub ((hmm j).comp measurable_fst)).pow_const 2) hint
    rw [e2]
    refine h1.trans_le (ae_of_all _ fun ω => ?_)
    have e5 : σ j = h j * σ0 := ite_eq_left hj
    simp only [e5]
    exact (hone j hj ω).2.1
  -- the maximal inequality
  set tm : ℝ := u / (160 * κσ * Λ) with htm
  have htm0 : 0 ≤ tm := div_nonneg hu0.le (by positivity)
  have htmB : tm * (2 * t ^ 10) ≤ 1 := by
    have h1 : tm ≤ u := by
      rw [htm]
      refine div_le_self hu0.le ?_
      have h2 : 4 ≤ κσ := by
        rw [hκσ]
        linarith
      have h3 : 1 ≤ 160 * κσ := by linarith
      exact one_le_mul_of_one_le_of_one_le h3 hΛ
    have h4 : u * (2 * t ^ 10) = 2 * t ^ 9 * (u * t) := by ring
    have h5 : u * t = 1 := mul_inv_cancel₀ hu0.ne'
    have h6 : t ^ 9 ≤ 1 / 2 := by
      have h7 : t ^ 9 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      rw [pow_one] at h7
      linarith
    refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg two_pos.le (pow_nonneg ht0.le 10))).trans ?_
    rw [h4, h5]
    linarith
  have hSσ : ∑ j ∈ Finset.range K, σ j = 20 * Λ * σ0 := by
    have h1 : ∑ j ∈ Finset.range K, σ j = (s K - s 0) * σ0 := by
      rw [← Finset.sum_range_sub s K, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)
    rw [h1, hlen]
  have hexpo : -(tm * (1 / 4)) + tm ^ 2 * (∑ j ∈ Finset.range K, σ j) =
      -(u / (1280 * κσ * Λ)) := by
    rw [hSσ, htm, hσ0]
    field_simp
    ring
  have htail : ∀ (Δ' : ℕ → GridSpace ι n Ωs → ℝ), (∀ j, Measurable[𝓕 (j + 1)] (Δ' j)) →
      (∀ j ω, |Δ' j ω| ≤ 2 * t ^ 10) → (∀ j, (gridMeasure P)[Δ' j | 𝓕 j] =ᵐ[gridMeasure P] 0) →
      (∀ j, (gridMeasure P)[fun ω => Δ' j ω ^ 2 | 𝓕 j] ≤ᵐ[gridMeasure P] fun _ => σ j) →
      (gridMeasure P).real (E' ∩ {ω | ∃ J ≤ K, 1 / 4 ≤ ∑ i ∈ Finset.range J, Δ' i ω}) ≤
        Real.exp (-(u / (1280 * κσ * Λ))) * (gridMeasure P).real E' := by
    intro Δ' a b c d
    have h1 := dirPrefix_tail (P := gridMeasure P) 𝓕 Δ' σ (2 * t ^ 10) tm (1 / 4) K a b htm0
      htmB hσ c d (A := E') hE'
    rwa [hexpo] at h1
  have hp := htail Δ hΔm hΔb h0c h2c
  have hn := htail (fun j ω => -Δ j ω) (fun j => (hΔm j).neg)
    (fun j ω => by rw [abs_neg]; exact hΔb j ω)
    (fun j => by
      have h1 := condExp_neg (μ := gridMeasure P) (Δ j) (𝓕 j)
      have e1 : (fun ω => -Δ j ω) = -Δ j := rfl
      rw [e1]
      filter_upwards [h1, h0c j] with ω a b
      rw [a, Pi.neg_apply, b, Pi.zero_apply, neg_zero])
    (fun j => by
      have e1 : (fun ω => (-Δ j ω) ^ 2) = fun ω => Δ j ω ^ 2 := funext fun ω => neg_sq _
      rw [e1]
      exact h2c j)
  have hincl : E' ∩ {ω | (∀ j < K, drawAt ω (k₀ + j) ∈ S j) ∧ (∀ j ≤ K, ω ∈ good j) ∧
        2 * W K ω < B (X K ω) (s K)} ⊆
      (E' ∩ {ω | ∃ J ≤ K, 1 / 4 ≤ ∑ i ∈ Finset.range J, Δ i ω}) ∪
        (E' ∩ {ω | ∃ J ≤ K, 1 / 4 ≤ ∑ i ∈ Finset.range J, -Δ i ω}) := by
    rintro ω ⟨hE, hfr, hg, hbig⟩
    by_contra hcon
    have hsm' : ∀ J ≤ K, |∑ i ∈ Finset.range J, Δ i ω| < 1 / 4 := by
      intro J hJ
      rw [abs_lt]
      constructor
      · by_contra hc
        refine hcon (Or.inr ⟨hE, J, hJ, ?_⟩)
        rw [Finset.sum_neg_distrib]
        linarith [not_lt.1 hc]
      · by_contra hc
        exact hcon (Or.inl ⟨hE, J, hJ, not_lt.1 hc⟩)
    set R : ℕ → ℝ := fun j => B (X j ω) (s j) / W j ω with hR
    have hR0 : R 0 ≤ 1 / 2 := by
      have h1 : W 0 ω = w₀ := by
        simp [hWdef]
      rw [hR]
      simp only [h1]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < w₀)]
      have h2 := hstart ω (hg 0 (Nat.zero_le _))
      have h3 : B (X 0 ω) (s 0) = Real.sqrt (F (X 0 ω) (s 0) + (t ^ 10) ^ 2) := rfl
      linarith
    have hstepR : ∀ i < K, R i ≤ 3 → |R (i + 1) - R i| ≤ 1 / 4 ∧
        R (i + 1) - R i = Δ i ω + mj i (Yf i ω) ∧ (1 ≤ R i → mj i (Yf i ω) ≤ 0) := by
      intro i hi hRi
      have hWi : 0 < W i ω := hW0 i ω hi.le
      have hBW : B (X i ω) (s i) ≤ 3 * W i ω := (div_le_iff₀ hWi).1 hRi
      have hgi := hg i hi.le
      have hχ1 : χ i ω = 1 :=
        Set.indicator_of_mem (s := good i ∩ {ω | B (X i ω) (s i) ≤ 3 * W i ω ∧ i ≤ K})
          ⟨hgi, hBW, hi.le⟩ _
      have hW1 : Wn i (Yf i ω) = W (i + 1) ω := by
        rw [hWrec]
      have hφv : φ i (Yf i ω) (drawAt ω (k₀ + i)) = R (i + 1) - R i := by
        have h1 : φ i (Yf i ω) (drawAt ω (k₀ + i)) =
            B (X i ω) (s i) * (1 / Wn i (Yf i ω) - 1 / W i ω) +
              (B (mv (X i ω) (var i) (drawAt ω (k₀ + i))) (s (i + 1)) - B (X i ω) (s i)) /
                Wn i (Yf i ω) := by
          simp only [hφ, hYf, hχ1, one_mul, Set.indicator_of_mem (hfr i hi)]
        rw [h1, hW1, ← hXs i hi ω]
        simp only [hR]
        have hW2 : 0 < W (i + 1) ω := hW0 (i + 1) ω hi
        field_simp
        ring
      have hΔi : Δ i ω = φ i (Yf i ω) (drawAt ω (k₀ + i)) - mj i (Yf i ω) := by
        simp only [hΔdef, ite_eq_left hi]
      refine ⟨?_, ?_, fun h1 => ?_⟩
      · rw [← hφv]
        refine ((hone i hi ω).1 _).trans ?_
        have h2 : t ^ 10 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
        rw [pow_one] at h2
        linarith
      · rw [hΔi, hφv]
        ring
      · exact (hone i hi ω).2.2 hgi hBW ((one_le_div hWi).1 h1)
    have h2 := dirPrefix_contra (R := R) (Δ := fun i => Δ i ω) (m := fun i => mj i (Yf i ω))
      (K := K) hR0 hstepR hsm' K le_rfl
    have h3 := (div_le_iff₀ (hW0 K ω le_rfl)).1 h2
    exact absurd h3 (not_le.2 hbig)
  refine (measureReal_mono hincl).trans ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add hp hn).trans_eq ?_
  ring

/-! ### The net of directions -/

/-- A finite net of the unit sphere of `ℝ^q`, of mesh `1/M` in each coordinate, §25.4
[sub:common-path-4]. -/
private theorem dirPrefix_net (q M : ℕ) (hM : 0 < M) (hqM : q ≤ M ^ 2) :
    ∃ N : Finset (Fin q → ℝ), (∀ w ∈ N, ∑ i, w i ^ 2 ≤ 4) ∧ N.card ≤ (2 * M + 1) ^ q ∧
      ∀ v : Fin q → ℝ, ∑ i, v i ^ 2 = 1 → ∃ w ∈ N, ∑ i, |v i - w i| ≤ q / M := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set I : Finset ℤ := Finset.Icc (-(M : ℤ)) M with hI
  set N : Finset (Fin q → ℝ) := ((Fintype.piFinset fun _ : Fin q => I).image
    fun f i => (f i : ℝ) / M).filter fun w => ∑ i, w i ^ 2 ≤ 4 with hN
  refine ⟨N, fun w hw => (Finset.mem_filter.1 hw).2, ?_, fun v hv => ?_⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    have h1 : I.card = 2 * M + 1 := by
      rw [hI, Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Finset.prod_const, h1, Finset.card_univ, Fintype.card_fin]
  have hv1 : ∀ i, |v i| ≤ 1 := by
    intro i
    have h1 : v i ^ 2 ≤ 1 := hv ▸ Finset.single_le_sum (f := fun i => v i ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_one_iff_abs_le_one (v i)).1 h1
  set f : Fin q → ℤ := fun i => ⌊v i * M⌋ with hf
  set w : Fin q → ℝ := fun i => (f i : ℝ) / M with hw
  have hfI : ∀ i, f i ∈ I := by
    intro i
    obtain ⟨a, b⟩ := abs_le.1 (hv1 i)
    rw [hI, Finset.mem_Icc]
    constructor
    · refine Int.le_floor.2 ?_
      push_cast
      nlinarith
    · refine Int.floor_le_iff.2 ?_
      push_cast
      nlinarith
  have hvw : ∀ i, |v i - w i| ≤ 1 / M := by
    intro i
    have h1 := Int.floor_le (v i * M)
    have h2 := Int.lt_floor_add_one (v i * M)
    have e1 : v i - w i = (v i * M - f i) / M := by
      simp only [hw]
      field_simp
    rw [e1, abs_div, abs_of_pos hM0]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    rw [abs_le]
    simp only [hf]
    constructor <;> linarith
  have hsum : ∑ i, |v i - w i| ≤ q / M := by
    refine (Finset.sum_le_sum fun i _ => hvw i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have h4 : ∑ i, w i ^ 2 ≤ 4 := by
    have h1 : ∀ i, w i ^ 2 ≤ 2 * v i ^ 2 + 2 * (1 / (M : ℝ)) ^ 2 := by
      intro i
      have h2 := sq_le_sq' (abs_le.1 (hvw i)).1 (abs_le.1 (hvw i)).2
      nlinarith [sq_nonneg (w i - 2 * v i)]
    have h3 : (q : ℝ) * (1 / (M : ℝ)) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, mul_one_div, div_le_one (pow_pos hM0 2)]
      exact_mod_cast hqM
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨f, ?_, rfl⟩, h4⟩, hsum⟩
  exact Fintype.mem_piFinset.2 hfI

/-! ### The list -/

/-- The sum of `D_a = ‖RGa‖²` over the columns `a` of a list of probability columns is at most
`q · max y`, §25.4 [sub:common-path-4]: the trace of the integrated form. -/
theorem list_trace {l q : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    {S₀ : Matrix (Site l) (Fin q) ℝ} (h0 : ∀ x i, 0 ≤ S₀ x i) (h1 : ∀ i, ∑ x, S₀ x i = 1) {Y : ℝ}
    (hY : ∀ x, d.y x ≤ Y) : ∑ i, Rq d (colVec S₀ (Pi.single i 1)) ≤ q * Y := by
  have key : ∀ i, Rq d (colVec S₀ (Pi.single i 1)) ≤ Y := fun i => by
    have h2 : colVec S₀ (Pi.single i 1) = realVec (fun x => S₀ x i) := by
      funext x
      simp only [colVec, realVec, mulVec_single_one, col_apply]
    rw [h2]
    refine (dirPrefix_Rq_le hd hY _).trans_eq ?_
    rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (h0 x i), h1 i, one_pow, mul_one]
  refine (Finset.sum_le_sum fun i _ => key i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The convolution of §25.4 [sub:common-path-4] at the node `k₁` as a sum over the grid:
`∫ e^{−(s₁ − v)/3}D_a(v) dv` from the node `k₀`. -/
def dirConv {l q n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type} (g : GridNodes n) (u E : ℝ) (n₀ : ℕ)
    (H : Matrix (Site l) (Site l) ℂ) (k₀ k₁ : ℕ) (S₀ : Matrix (Site l) (Fin q) ℝ)
    (ω : GridSpace (Site l) n Ωs) (v : Fin q → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico k₀ k₁, (gridTime g (j + 1) - gridTime g j) *
    Real.exp (-((gridTime g k₁ - gridTime g j) / 3)) *
      Rq (nodeSt g u E n₀ H j ω) (colVec S₀ v)

/-- The convolution as a sum over the steps after `k₀`. -/
private theorem dirPrefix_conv_eq {l q n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    (g : GridNodes n) (u E : ℝ) (n₀ : ℕ) (H : Matrix (Site l) (Site l) ℂ) (k₀ K : ℕ)
    (S₀ : Matrix (Site l) (Fin q) ℝ) (ω : GridSpace (Site l) n Ωs) (v : Fin q → ℝ) :
    dirConv g u E n₀ H k₀ (k₀ + K) S₀ ω v = ∑ i ∈ Finset.range K,
      (gridTime g (k₀ + (i + 1)) - gridTime g (k₀ + i)) *
        Real.exp (-((gridTime g (k₀ + K) - gridTime g (k₀ + i)) / 3)) *
          Rq (nodeSt g u E n₀ H (k₀ + i) ω) (colVec S₀ v) := by
  unfold dirConv
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]

/-- A step of the clock `s` has a positive variance, at most its length. -/
private theorem dirPrefix_var {u s s' : ℝ} (hu : 1 ≤ u) (hs : 0 ≤ s) (hss : s < s') :
    0 < remVar (1 / u) s - remVar (1 / u) s' ∧
      remVar (1 / u) s - remVar (1 / u) s' ≤ s' - s := by
  have hu0 : 0 < u := by linarith
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have h6 : 1 / u ≤ 1 := by
    rw [div_le_one hu0]
    exact hu
  have h4 : remVar (1 / u) s ≤ 1 :=
    (mul_le_mul h6 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
      zero_le_one).trans_eq (one_mul 1)
  refine ⟨?_, ?_⟩
  · have h1 : Real.exp (-s') < Real.exp (-s) := Real.exp_lt_exp.2 (by linarith)
    exact sub_pos.2 (mul_lt_mul_of_pos_left h1 hγ)
  · have h1 : remVar (1 / u) s - remVar (1 / u) s' =
        remVar (1 / u) s * (1 - Real.exp (-(s' - s))) := by
      have h2 : Real.exp (-s') = Real.exp (-s) * Real.exp (-(s' - s)) := by
        rw [← Real.exp_add]
        ring_nf
      unfold remVar
      rw [h2]
      ring
    have h3 : 1 - Real.exp (-(s' - s)) ≤ s' - s := by
      linarith [Real.add_one_le_exp (-(s' - s))]
    have h5 : 0 ≤ 1 - Real.exp (-(s' - s)) := by
      have := Real.exp_le_one_iff.2 (show -(s' - s) ≤ 0 by linarith)
      linarith
    rw [h1]
    exact (mul_le_of_le_one_left h5 h4).trans h3

/-- The native potential at the next node is the one at the node plus the draw of the step. -/
private theorem dirPrefix_native_succ {l n : ℕ} [NeZero l] {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (γ : ℝ) (n₀ : ℕ) {k : ℕ} (hk : k < n)
    (ω : GridSpace (Site l) n Ωs) :
    nativeX g γ n₀ (k + 1) ω =
      nativeX g γ n₀ k ω + Real.sqrt (g.stepVarN γ k) • drawAt ω k := by
  funext x
  have h : gridX g γ (k + 1) ω x =
      gridX g γ k ω x + Real.sqrt (g.stepVar γ ⟨k, hk⟩) * ω.2.1 ⟨k, hk⟩ x := by
    unfold gridX
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      by_cases h : (j : ℕ) < k
      · rw [ite_eq_left (by omega), ite_eq_left h, sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right h, sub_self]
    · simp
  have h1 : g.stepVarN γ k = g.stepVar γ ⟨k, hk⟩ := dite_eq_left hk
  have h2 : drawAt ω k = ω.2.1 ⟨k, hk⟩ := dite_eq_left hk
  simp only [nativeX, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, h1, h2]
  ring

/-- The thresholds on `u` of the fourth norm. -/
private theorem dirPrefix_thresh (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u → a ≤ u ∧ 10 ≤ u ∧ b ≤ u ∧ 4 * c ≤ Real.log u ∧
      24 * c * Real.log u ^ 2 ≤ u ^ (0.02 : ℝ) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (0.01 : ℝ)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ (0.01 : ℝ) < 1 / (24 * c + 1) :=
    h1.eventually_lt_const (by positivity)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, a ≤ x ∧ 10 ≤ x ∧ b ≤ x ∧ 4 * c ≤ Real.log x ∧
      24 * c * Real.log x ^ 2 ≤ x ^ (0.02 : ℝ) := by
    filter_upwards [h2, Filter.eventually_ge_atTop a, Filter.eventually_ge_atTop (10 : ℝ),
      Filter.eventually_ge_atTop b,
      Real.tendsto_log_atTop.eventually_ge_atTop (4 * c)] with x hx ha h10 hb h4
    refine ⟨ha, h10, hb, h4, ?_⟩
    have hx0 : 0 < x := by linarith
    have hp : 0 < x ^ (0.01 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [div_lt_div_iff₀ hp (by positivity), one_mul] at hx
    have h5 : (Real.log x * (24 * c + 1)) ^ 2 ≤ (x ^ (0.01 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlog (by positivity)) hx.le 2
    have h6 : (x ^ (0.01 : ℝ)) ^ 2 = x ^ (0.02 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx0.le]
      norm_num
    rw [h6, mul_pow] at h5
    refine le_trans ?_ h5
    rw [mul_comm (Real.log x ^ 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  exact Filter.eventually_atTop.1 h3

/-- The failure probability of all the directions of the net is at most `exp(−u/(1 + log u)^C)`. -/
private theorem dirPrefix_count {u c C : ℝ} {q Nn : ℕ} (hu : 10 ≤ u) (hc : 0 < c)
    (hC : 4 ≤ C) (hq : (q : ℝ) ≤ u ^ (0.98 : ℝ)) (h1 : 4 * c ≤ Real.log u)
    (h2 : 24 * c * Real.log u ^ 2 ≤ u ^ (0.02 : ℝ)) (hN : (Nn : ℝ) ≤ u ^ (6 * q)) :
    Real.exp (-u) + Nn * (2 * Real.exp (-(u / (c * Real.log u)))) ≤
      Real.exp (-(u / (1 + Real.log u) ^ C)) := by
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hu
  set Λ : ℝ := Real.log u with hΛdef
  have hΛ0 : 0 < Λ := by linarith
  set L : ℝ := 1 + Λ with hL
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLC : L ^ 4 ≤ L ^ C := by
    have h3 : L ^ (4 : ℝ) = L ^ 4 := by exact_mod_cast Real.rpow_natCast L 4
    rw [← h3]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  have hw4 : u / L ^ C ≤ u / L ^ 4 := div_le_div_of_nonneg_left hu0.le (pow_pos hL0 4) hLC
  have hw16 : u / L ^ 4 ≤ u / 16 := by
    refine div_le_div_of_nonneg_left hu0.le (by norm_num) ?_
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 4)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have e1 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  set z : ℝ := u / (4 * c * Λ) with hz
  have hz1 : u / L ^ 4 ≤ z := by
    refine div_le_div_of_nonneg_left hu0.le (by positivity) ?_
    have h4 : 4 * c ≤ Λ ^ 3 := h1.trans (le_self_pow₀ hΛ (by norm_num))
    have h5 : Λ ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hΛ0.le (by linarith) 4
    have h6 := mul_le_mul_of_nonneg_right h4 hΛ0.le
    rw [← pow_succ] at h6
    exact h6.trans h5
  have hz2 : 6 * (q : ℝ) * Λ ≤ z := by
    rw [hz, le_div_iff₀ (by positivity)]
    have h7 : u ^ (0.98 : ℝ) * u ^ (0.02 : ℝ) = u := by
      rw [← Real.rpow_add hu0]
      norm_num
    have h8 := mul_le_mul hq h2 (by positivity) (Real.rpow_nonneg hu0.le _)
    rw [h7] at h8
    linear_combination h8
  have hz3 : Real.log 4 ≤ z := by
    rw [hz, le_div_iff₀ (by positivity)]
    have h9 : u ^ (0.02 : ℝ) ≤ u := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ u by linarith)
        (show (0.02 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h10 : Real.log 4 * (4 * c * Λ) ≤ 24 * c * Λ ^ 2 := by
      have h11 := mul_le_mul_of_nonneg_right (hlog4.trans (show (2 : ℝ) ≤ 6 * Λ by linarith))
        (show 0 ≤ 4 * c * Λ by positivity)
      linear_combination h11
    linarith
  have hfour : u / (c * Λ) = 4 * z := by
    rw [hz]
    field_simp
  -- the first term
  have hA : Real.exp (-u) ≤ Real.exp (-(u / L ^ C)) / 2 := by
    have h3 : Real.exp (-u) * 2 ≤ Real.exp (-(u / L ^ C)) := by
      have e2 : Real.exp (-u) * 2 = Real.exp (-u + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log two_pos]
      rw [e2]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  have hB : (Nn : ℝ) * (2 * Real.exp (-(u / (c * Λ)))) ≤ Real.exp (-(u / L ^ C)) / 2 := by
    have h4 : u ^ (6 * q) = Real.exp (6 * q * Λ) := by
      have : Real.exp (6 * q * Λ) = Real.exp ((6 * q : ℕ) * Λ) := by
        push_cast
        rfl
      rw [this, Real.exp_natCast_mul, hΛdef, Real.exp_log hu0]
    have h5 : (Nn : ℝ) * (2 * Real.exp (-(u / (c * Λ)))) * 2 ≤ Real.exp (-(u / L ^ C)) := by
      have e3 : Real.exp (6 * q * Λ) * (2 * Real.exp (-(u / (c * Λ)))) * 2 =
          Real.exp (6 * q * Λ + -(u / (c * Λ)) + Real.log 4) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        ring
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN.trans_eq h4)
        (mul_nonneg two_pos.le (Real.exp_pos _).le)) two_pos.le).trans ?_
      rw [e3]
      have hz0 : 0 ≤ z := div_nonneg hu0.le (by positivity)
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  linarith

set_option maxHeartbeats 1000000 in
-- The proof assembles the net of directions, the process of one direction and the freeze.
/-- Variation of constants for `B_a`, §25.4 [sub:common-path-4], for all unit coefficient vectors at
once: over `20 log u` units `B_a ≤ C(u^{−4} + ∫ e^{−(s₁ − v)/3}D_a(v) dv)`, except for a joint
failure `exp(−u/(1 + log u)^C)`. -/
theorem fourth_prefix (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ Y : ℝ) (hY : 1 ≤ Y) :
    ∃ C Ag ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (l q n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T e b : ℝ) (m₀ : ℂ)
      (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (S₀ : Matrix (Site l) (Fin q) ℝ),
      NatScale ε l u h E T → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₀ ≤ k₁ → k₁ ≤ n →
      physTime g h k₁ ≤ T → 0 ≤ physTime g h k₀ →
      physTime g h k₁ - physTime g h k₀ = 20 * Real.log u →
      StartOp κ k₀ H0 → ProbList u S₀ → b ≤ T →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
            (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
          ∃ v : Fin q → ℝ, ∑ i, v i ^ 2 = 1 ∧
            C * (u ^ (-(4 : ℝ)) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v) <
              Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₁ ω) (colVec S₀ v))}
        (Real.exp (-(u / (1 + Real.log u) ^ C))) := by
  obtain ⟨Cr, ur, hCr, hrate⟩ := dirRate_good p hp hq hk
  obtain ⟨Agm, εm, hεm, hmove⟩ := dirMove_good p hp hq hk κ
  set K0 : ℝ := max (p.O.K 0) 0 with hK0def
  have hK0 : 0 ≤ K0 := le_max_right _ _
  set Fb : ℝ := Y ^ 2 * K0 with hFbdef
  have hFb : 0 ≤ Fb := mul_nonneg (sq_nonneg _) hK0
  set sF : ℝ := Real.sqrt Fb with hsF
  have hsF0 : 0 ≤ sF := Real.sqrt_nonneg _
  set w₀ : ℝ := 2 * (sF + 1) with hw₀def
  set C₁ : ℝ := max (8 * w₀ + 320) (4 * Cr) with hC₁def
  set C : ℝ := max (max (2 * C₁ * (1 + 6 * Y) + 2 * sF) (4 * C₁)) 4 with hCdef
  have hC4 : 4 ≤ C := le_max_right _ _
  have hC1a : 8 * w₀ + 320 ≤ C₁ := le_max_left _ _
  have hC1b : 4 * Cr ≤ C₁ := le_max_right _ _
  have hC10 : 0 ≤ C₁ := le_trans (by positivity) hC1a
  have hCa : 2 * C₁ * (1 + 6 * Y) + 2 * sF ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCb : 4 * C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  set κ₂ : ℝ := 1280 * (36 * Cr + 4) with hκ₂
  have hκ₂0 : 0 < κ₂ := by positivity
  obtain ⟨u₁, hu₁⟩ := dirPrefix_thresh ur (12 * (Cr * Y + 2)) hκ₂0
  set ε : ℝ := min (min εm (1 / 20)) (max u₁ 1)⁻¹ with hεdef
  have hε0 : 0 < ε :=
    lt_min (lt_min hεm (by norm_num)) (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))
  refine ⟨C, max Agm 96, ε, lt_of_lt_of_le (by norm_num) hC4, hε0, ?_⟩
  intro l q n _ Ωs _ P _ u h E T e b m₀ g n₀ k₀ k₁ H0 S₀ hN hmeshc h0 h01 h1n hT hk0 hlen
    hstart hlist hbT E' hE'
  set V : ℝ := (l : ℝ) ^ 2 with hVdef
  -- the scales
  have huu : u₁ ≤ u := by
    have h1 : 1 / (max u₁ 1)⁻¹ ≤ 1 / ε := one_div_le_one_div_of_le hε0 (min_le_right _ _)
    rw [one_div, inv_inv] at h1
    exact (le_max_left _ _).trans (h1.trans hN.large)
  obtain ⟨hur, hu10, hu12, hlog4, hlog2⟩ := hu₁ u huu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left hε0).1 (hlog0.trans hN.log_small)
  have hNm : NatScale εm l u h E T :=
    hN.mono hε0 ((min_le_left _ _).trans (min_le_left _ _)) hT0
  have h20T : 20 * Real.log u ≤ T := by
    have h1 : ε * T ≤ 1 / 20 * T :=
      mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hT0
    linarith [hN.log_small]
  have huV : u ^ 80 ≤ V := by
    have hh0 : 0 < h := hN.base.mesh.1
    have hh1 : h ≤ 1 := hN.base.mesh.2
    have h8 : Real.exp (8 * T) ≤ h ^ 2 * (l : ℝ) ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.exp_pos _).le hN.side.1 2
      rw [← Real.exp_natCast_mul, mul_pow] at h2
      calc Real.exp (8 * T) = Real.exp ((2 : ℕ) * (4 * T)) := by
            congr 1
            push_cast
            ring
        _ ≤ _ := h2
    have h8V : Real.exp (8 * T) ≤ (l : ℝ) ^ 2 :=
      h8.trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hh0.le hh1))
    have h80 : u ^ 80 = Real.exp (80 * Real.log u) := by
      rw [show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hu0]
    rw [h80]
    exact (Real.exp_le_exp.2 (by linarith)).trans h8V
  have huV1 : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans huV
  have hV10 : 10 ≤ V := hu10.trans huV1
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hreal : ∀ ω, RealSym (H0 ω) := fun ω => (hstart.2 ω).1
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  have hμ : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure stdGauss
    infer_instance
  -- the clock
  set K : ℕ := k₁ - k₀ with hKdef
  have hK : k₀ + K = k₁ := by omega
  set s : ℕ → ℝ := fun j => gridTime g (k₀ + j) with hsdef
  set var : ℕ → ℝ := fun j => remVar (1 / u) (s j) - remVar (1 / u) (s (j + 1)) with hvdef
  have hjn : ∀ j, j < K → k₀ + j < n := fun j hj => by omega
  have htime : ∀ j (hj : j < K),
      s j = g.time (Fin.castSucc ⟨k₀ + j, hjn j hj⟩) ∧
        s (j + 1) = g.time (Fin.succ ⟨k₀ + j, hjn j hj⟩) := by
    intro j hj
    have h1 := hjn j hj
    constructor
    · simp only [hsdef, gridTime]
      congr 1
      exact Fin.ext (min_eq_left h1.le)
    · simp only [hsdef, gridTime]
      congr 1
      exact Fin.ext (min_eq_left (show k₀ + (j + 1) ≤ n by omega))
  have hs_lt : ∀ j, j < K → s j < s (j + 1) := by
    intro j hj
    rw [(htime j hj).1, (htime j hj).2]
    exact g.strictMono Fin.castSucc_lt_succ
  have hs_mesh : ∀ j, j < K → s (j + 1) - s j ≤ V ^ (-(max Agm 96)) := by
    intro j hj
    have h1 := le_ciSup (Set.finite_range fun k : Fin n =>
      g.time k.succ - g.time k.castSucc).bddAbove ⟨k₀ + j, hjn j hj⟩
    rw [(htime j hj).1, (htime j hj).2]
    exact h1.trans hmeshc
  have hs_V : ∀ j, j < K → s (j + 1) - s j ≤ V ^ (-Agm) := fun j hj =>
    (hs_mesh j hj).trans
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_left _ _)))
  have hs_V96 : ∀ j, j < K → s (j + 1) - s j ≤ V ^ (-(96 : ℝ)) := fun j hj =>
    (hs_mesh j hj).trans
      (Real.rpow_le_rpow_of_exponent_le hV1 (neg_le_neg (le_max_right _ _)))
  have hs_inv : ∀ j, j < K → s (j + 1) - s j ≤ V⁻¹ := fun j hj => by
    refine (hs_V96 j hj).trans ?_
    rw [← Real.rpow_neg_one V]
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
  have htm : ∀ a a' : ℕ, a ≤ a' → gridTime g a ≤ gridTime g a' := fun a a' ha =>
    gridTime_mono g ha
  have hlogh : Real.log h ≤ 0 := Real.log_nonpos hN.base.mesh.1.le hN.base.mesh.2
  have hs_lo : ∀ j, -(2 * Real.log h) ≤ s j := by
    intro j
    have h1 := htm k₀ (k₀ + j) (Nat.le_add_right _ _)
    unfold physTime at hk0
    simp only [hsdef]
    linarith
  have hs0 : ∀ j, 0 ≤ s j := fun j => le_trans (by linarith) (hs_lo j)
  have hs_hi : ∀ j, j < K → s (j + 1) ≤ T - 2 * Real.log h := by
    intro j hj
    have h1 := htm (k₀ + (j + 1)) k₁ (by omega)
    unfold physTime at hT
    simp only [hsdef]
    linarith
  have hs_len : s K - s 0 = 20 * Real.log u := by
    unfold physTime at hlen
    simp only [hsdef, hK, Nat.add_zero]
    linarith
  have hvar : ∀ j, j < K → 0 < var j ∧ var j ≤ s (j + 1) - s j := fun j hj =>
    dirPrefix_var hu1 (hs0 j) (hs_lt j hj)
  have hvsum : ∑ j ∈ Finset.range K, var j ≤ 1 := by
    have h1 : ∑ j ∈ Finset.range K, var j = remVar (1 / u) (s 0) - remVar (1 / u) (s K) :=
      Finset.sum_range_sub' (fun j => remVar (1 / u) (s j)) K
    have h2 : 0 ≤ remVar (1 / u) (s K) := (mul_pos hγ (Real.exp_pos _)).le
    have h3 : remVar (1 / u) (s 0) ≤ 1 := by
      have h4 : 1 / u ≤ 1 := by
        rw [div_le_one hu0]
        exact hu1
      exact (mul_le_mul h4 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hs0 _))) (Real.exp_pos _).le
        zero_le_one).trans_eq (one_mul 1)
    linarith
  -- the good nodes
  set Nd : ℕ → Set (GridSpace (Site l) n Ωs) := fun j =>
    {ω | (nodePt g u n₀ j ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
        StateGood p m₀ e b (nodeSt g u E n₀ (H0 ω) j ω)) ∧
      ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧ (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y}
    with hNd
  have hptm : ∀ j, n₀ ≤ j → Measurable[gridPast j] fun ω : GridSpace (Site l) n Ωs =>
      nodePt g u n₀ j ω := by
    intro j hj
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    refine Measurable.prodMk (Measurable.of_eval fun x => ?_) measurable_const
    exact ((measurable_pi_apply x).comp
      (Stage.stp_gridX_measurable g (1 / u) (le_refl j))).sub
      ((measurable_pi_apply x).comp (Stage.stp_gridX_measurable g (1 / u) hj))
  have hpair : ∀ j, k₀ ≤ j → Measurable[gridPast j] fun ω =>
      ((⟨H0 ω, hreal ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
        nodePt g u n₀ j ω) := by
    intro j hj
    have h1 := hptm j (h0.trans hj)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have h2 : Measurable H0 := hstart.1.mono (gridPast_mono hj) le_rfl
    exact h2.subtype_mk.prodMk h1
  have hNdm : ∀ j, k₀ ≤ j → MeasurableSet[gridPast j] (Nd j) := by
    intro j hj
    have h1 := stateGood_meas g hu0 E e b p m₀ (h0.trans hj) hj hstart.1 hreal
    have h2 := hpair j hj
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
    have h3 := (rootField_smooth' (l := l) E (1 / u) hγ).2.1.comp h2
    have hν : Measurable fun ω => rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) := h3
    have e0 : Nd j = {ω | nodePt g u n₀ j ω ∈ rootDomain' (H0 ω) E (1 / u) ∧
          StateGood p m₀ e b (nodeSt g u E n₀ (H0 ω) j ω)} ∩
        {ω | ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y} := rfl
    rw [e0]
    refine h1.inter ?_
    have e1 : {ω | ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y} =
        ⋂ x, {ω | Y⁻¹ ≤ (rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) x).im} ∩
          {ω | (rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) x).im ≤ Y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      rfl
    rw [e1]
    refine MeasurableSet.iInter fun x => ?_
    have h4 : Measurable fun ω => (rootField' (H0 ω) E (1 / u) (nodePt g u n₀ j ω) x).im :=
      Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
    exact (measurableSet_le measurable_const h4).inter (measurableSet_le h4 measurable_const)
  set Gd : ℕ → Set (GridSpace (Site l) n Ωs) := fun m =>
    {ω | ∀ j, k₀ ≤ j → j ≤ m → ω ∈ Nd j} with hGd
  have hGdm : ∀ m, MeasurableSet[gridPast m] (Gd m) := by
    intro m
    have e1 : Gd m = ⋂ j, ⋂ (_ : k₀ ≤ j), ⋂ (_ : j ≤ m), Nd j := by
      ext ω
      simp only [hGd, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e1]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast m
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      MeasurableSet.iInter fun hjm => gridPast_mono hjm _ (hNdm j hj)
  -- the process of the directions
  set X : ℕ → GridSpace (Site l) n Ωs →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) := fun j ω =>
    (⟨H0 ω, hreal ω⟩, nativeX g (1 / u) n₀ (k₀ + j) ω) with hXdef
  set mv : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) → ℝ → (Site l → ℝ) →
      {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) := fun x r z =>
    (x.1, x.2 + Real.sqrt r • z) with hmvdef
  have hXm : ∀ j, Measurable[gridPast (k₀ + j)] (X j) := by
    intro j
    have h1 := hpair (k₀ + j) (Nat.le_add_right _ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k₀ + j)
    exact h1.fst.prodMk h1.snd.fst
  have hmvm : ∀ r, Measurable fun p : ({H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ)) × (Site l → ℝ) => mv p.1 r p.2 := fun r =>
    measurable_fst.fst.prodMk (measurable_fst.snd.add (measurable_snd.const_smul (Real.sqrt r)))
  have hXs : ∀ j < K, ∀ ω, X (j + 1) ω = mv (X j ω) (var j) (drawAt ω (k₀ + j)) := by
    intro j hj ω
    have h1 := dirPrefix_native_succ g (1 / u) n₀ (hjn j hj) ω
    have h2 : g.stepVarN (1 / u) (k₀ + j) = var j := by
      have h3 : g.stepVarN (1 / u) (k₀ + j) = g.stepVar (1 / u) ⟨k₀ + j, hjn j hj⟩ :=
        dite_eq_left (hjn j hj)
      rw [h3]
      simp only [hvdef, GridNodes.stepVar, (htime j hj).1, (htime j hj).2]
    rw [h2] at h1
    exact Prod.ext rfl h1
  have hst : ∀ t : ℝ, ∀ ξ : Site l → ℂ,
      (Measurable fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        Rq (stateData' x.1.val E (1 / u) (x.2, t)) ξ) ∧
      Measurable fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        Fq (stateData' x.1.val E (1 / u) (x.2, t)) ξ := by
    intro t ξ
    have h1 : Measurable fun x : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (x.1, (x.2, t)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hG := (rootField_smooth' (l := l) E (1 / u) hγ).2.2.comp h1
    have hν := (rootField_smooth' (l := l) E (1 / u) hγ).2.1.comp h1
    exact dirPrefix_meas (1 / (1 / u)) (remVar (1 / u) t) hG hν ξ
  have hmass0 : ∀ (H : Matrix (Site l) (Site l) ℂ) (z : Site l → ℝ) (t : ℝ) (a : Site l),
      0 ≤ (stateData' H E (1 / u) (z, t)).mass a := by
    intro H z t a
    refine mul_nonneg (div_nonneg ?_ ?_) (sq_nonneg _)
    · exact (mul_pos hγ (Real.exp_pos _)).le
    · exact (one_div_pos.2 hγ).le
  -- the net
  have hq1 : 1 ≤ q := hlist.1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hq98 : (q : ℝ) ≤ u ^ (0.98 : ℝ) := hlist.2.1
  have hqu : (q : ℝ) ≤ u := by
    refine hq98.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hu1 (show (0.98 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  set M : ℕ := ⌈Real.sqrt q * u ^ 4⌉₊ with hMdef
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hM1 : Real.sqrt q * u ^ 4 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < Real.sqrt q * u ^ 4 + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hsq.le (pow_nonneg hu0.le 4))
  have hM0 : 0 < M := Nat.ceil_pos.2 (mul_pos hsq (pow_pos hu0 4))
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMsq : (q : ℝ) * u ^ 8 ≤ (M : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hsq.le (pow_nonneg hu0.le 4)) hM1 2
    have h2 : (Real.sqrt q * u ^ 4) ^ 2 = q * u ^ 8 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q)]
      ring
    rwa [h2] at h1
  have hqM : q ≤ M ^ 2 := by
    have h1 : (q : ℝ) ≤ (M : ℝ) ^ 2 :=
      le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hu1)) hMsq
    exact_mod_cast h1
  obtain ⟨Nt, hNt4, hNtc, hNtnet⟩ := dirPrefix_net q M hM0 hqM
  have hcard : (Nt.card : ℝ) ≤ u ^ (6 * q) := by
    have h1 : ((2 * M + 1 : ℕ) : ℝ) ≤ u ^ 6 := by
      have h2 : Real.sqrt q ≤ u := by
        rw [Real.sqrt_le_left hu0.le]
        exact hqu.trans (le_self_pow₀ hu1 two_ne_zero)
      have h3 : Real.sqrt q * u ^ 4 ≤ u ^ 5 := by
        refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg hu0.le 4)).trans_eq ?_
        ring
      have h4 : (100 : ℝ) ≤ u ^ 5 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu10 5)
      have h5 : 10 * u ^ 5 ≤ u ^ 6 := by
        rw [pow_succ u 5, mul_comm (u ^ 5)]
        exact mul_le_mul_of_nonneg_right hu10 (pow_nonneg hu0.le 5)
      push_cast
      linarith
    have h6 : (Nt.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ q := by exact_mod_cast hNtc
    refine h6.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) h1 q).trans_eq ?_)
    rw [← pow_mul]
  -- one direction of the net
  set v₀ : (Fin q → ℝ) → Site l → ℝ := fun w => (2 * Real.sqrt q)⁻¹ • (S₀ *ᵥ w) with hv₀
  have hsum_le : ∀ z : Fin q → ℝ, ∑ x, |(S₀ *ᵥ z) x| ≤ ∑ i, |z i| := by
    intro z
    have h1 : ∀ x, |(S₀ *ᵥ z) x| ≤ ∑ i, S₀ x i * |z i| := by
      intro x
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlist.2.2.1 x i)]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hlist.2.2.2 i, one_mul]
  have hv₀l1 : ∀ w ∈ Nt, ∑ x, |v₀ w x| ≤ 1 := by
    intro w hw
    have h1 : ∑ i, |w i| ≤ 2 * Real.sqrt q := by
      have h2 : (∑ i, |w i|) ^ 2 ≤ q * ∑ i, w i ^ 2 := by
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |w i|)
        simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using h3
      have h4 : (∑ i, |w i|) ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q)]
        have h5 := mul_le_mul_of_nonneg_left (hNt4 w hw) (by linarith : (0 : ℝ) ≤ q)
        linarith
      exact le_of_sq_le_sq h4 (by positivity)
    have h6 : ∑ x, |v₀ w x| = (2 * Real.sqrt q)⁻¹ * ∑ x, |(S₀ *ᵥ w) x| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hv₀, Pi.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (by positivity))]
    rw [h6, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hsum_le w).trans h1
  have hv₀sq : ∀ w ∈ Nt, ∑ x, v₀ w x ^ 2 ≤ 1 := by
    intro w hw
    have h1 : ∑ x, v₀ w x ^ 2 ≤ (∑ x, |v₀ w x|) ^ 2 := by
      have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun x => |v₀ w x|)
        fun x _ => abs_nonneg _
      simpa only [sq_abs] using h2
    exact h1.trans (pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hv₀l1 w hw))
  -- the facts at a good node
  have hnode : ∀ j ≤ K, ∀ ω ∈ Gd (k₀ + j),
      (nativeX g (1 / u) n₀ (k₀ + j) ω, s j) ∈ rootDomain' (H0 ω) E (1 / u) ∧
      StateGood p m₀ e b (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)) ∧
      (∀ x, (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)).y x ≤ Y) ∧
      Stage.SrcRoot (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)) := by
    intro j hj ω hω
    obtain ⟨⟨hmem, hgood⟩, hy⟩ := hω (k₀ + j) (Nat.le_add_right _ _) le_rfl
    simp only [nodeSt, nodePt] at hmem hgood hy
    exact ⟨hmem, hgood, fun x => (hy x).2, dirPrefix_src (hreal ω) hγ hmem⟩
  have hJ0 : ∀ d : RespData l, StateGood p m₀ e b d → d.J 0 ≤ K0 := fun d hd =>
    (hd.moments 0 hp).trans (le_max_left _ _)
  have hD1 : ∀ w ∈ Nt, ∀ j ≤ K, ∀ ω ∈ Gd (k₀ + j),
      Rq (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j))
        (realVec (v₀ w)) ≤ Y := by
    intro w hw j hj ω hω
    obtain ⟨-, -, hy, hsrc⟩ := hnode j hj ω hω
    refine (dirPrefix_Rq_le hsrc hy _).trans (mul_le_of_le_one_right (by linarith) ?_)
    exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hv₀l1 w hw)
  have hF1 : ∀ w ∈ Nt, ∀ j ≤ K, ∀ ω ∈ Gd (k₀ + j),
      Fq (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j))
        (realVec (v₀ w)) ≤ Fb := by
    intro w hw j hj ω hω
    obtain ⟨-, hgood, hy, hsrc⟩ := hnode j hj ω hω
    refine (dirPrefix_Fq_le hsrc hy hK0 (hJ0 _ hgood) _).trans (mul_le_of_le_one_right hFb ?_)
    exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hv₀l1 w hw)
  have hsF1 : Real.sqrt (Fb + (u⁻¹ ^ 10) ^ 2) ≤ w₀ / 2 := by
    have h1 : (u⁻¹ ^ 10) ^ 2 ≤ 1 :=
      pow_le_one₀ (pow_nonneg (inv_nonneg.2 hu0.le) _)
        (pow_le_one₀ (inv_nonneg.2 hu0.le) (inv_le_one_of_one_le₀ hu1))
    have h2 : Real.sqrt (Fb + (u⁻¹ ^ 10) ^ 2) ≤ sF + 1 := by
      rw [Real.sqrt_le_left (by linarith)]
      have h3 : sF ^ 2 = Fb := Real.sq_sqrt hFb
      nlinarith
    rw [hw₀def]
    linarith
  have hprob : ∀ w ∈ Nt, (gridMeasure P).real (E' ∩ {ω |
        (∀ j < K, drawAt ω (k₀ + j) ∈ gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))) ∧
        (∀ j ≤ K, ω ∈ Gd (k₀ + j)) ∧
        2 * (Real.exp (-((s K - s 0) / 3)) * w₀ + ∑ i ∈ Finset.range K,
          Real.exp (-((s K - s (i + 1)) / 3)) * ((s (i + 1) - s i) *
            (Cr * Rq (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + i) ω, s i))
              (realVec (v₀ w)) + u⁻¹ ^ 10))) <
          Real.sqrt (Fq (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + K) ω, s K))
            (realVec (v₀ w)) + (u⁻¹ ^ 10) ^ 2)}) ≤
      2 * Real.exp (-(u / (κ₂ * Real.log u))) * (gridMeasure P).real E' := by
    intro w hw
    have hSm : ∀ j, MeasurableSet
        (gaussFreezeSet (ι := Site l) (var j ^ (-(1 / 12) : ℝ))) := by
      intro j
      have e1 : gaussFreezeSet (ι := Site l) (var j ^ (-(1 / 12) : ℝ)) =
          ⋂ x, {z : Site l → ℝ | |z x| ≤ var j ^ (-(1 / 12) : ℝ)} := by
        ext z
        simp [gaussFreezeSet]
      rw [e1]
      exact MeasurableSet.iInter fun x =>
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply x))
          measurable_const
    refine dirPrefix_prob P (k₀ := k₀) (K := K) (by omega) X hXm mv hmvm
      (fun x t => Fq (stateData' x.1.val E (1 / u) (x.2, t)) (realVec (v₀ w)))
      (fun x t => Rq (stateData' x.1.val E (1 / u) (x.2, t)) (realVec (v₀ w)))
      (fun t => (hst t _).2) (fun t => (hst t _).1)
      (fun x t => dirPrefix_Fq_nonneg (hmass0 _ _ _) _)
      (fun x t => dirPrefix_Rq_nonneg _ _) s var
      (fun j => gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))) hSm hXs (fun j => Gd (k₀ + j))
      (fun j => hGdm (k₀ + j)) (Y := Y) (V := V) (w₀ := w₀) (Cr := Cr) hu10 hCr hu12 huV
      (by rw [hw₀def]; linarith) (fun j hj => ⟨hs_lt j hj, hs_inv j hj⟩) hs_len
      (fun ω hω => ?_) (fun j hj ω hω => ?_) hE'
    · have h1 := hF1 w hw 0 (Nat.zero_le _) ω hω
      exact (Real.sqrt_le_sqrt (add_le_add h1 le_rfl)).trans hsF1
    · have hjK : j ≤ K := hj.le
      obtain ⟨hmem, hgood, -, hsrc⟩ := hnode j hjK ω hω
      have hmv1 := hmove l u h E T e b m₀ (H0 ω) (nativeX g (1 / u) n₀ (k₀ + j) ω) (v₀ w) (s j)
        (s (j + 1)) hNm (hstart.2 ω) (hs_lo j) (hs_lt j hj) (hs_hi j hj) (hs_V j hj) hmem
        hgood hbT (hv₀sq w hw)
      have hell : 1 / 4 ≤ ellOf (stateData' (H0 ω) E (1 / u)
          (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)) := by
        have h1 : (stateData' (H0 ω) E (1 / u)
            (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)).h = remVar (1 / u) (s j) / (1 / (1 / u)) :=
          rfl
        have h2 : remVar (1 / u) (s j) / (1 / (1 / u)) ≤ 1 := by
          rw [one_div_one_div]
          have h3 : remVar (1 / u) (s j) ≤ 1 := by
            have h4 : 1 / u ≤ 1 := by
              rw [div_le_one hu0]
              exact hu1
            exact (mul_le_mul h4 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hs0 j)))
              (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
          exact (div_le_self (mul_pos hγ (Real.exp_pos _)).le hu1).trans h3
        have h5 : 0 < remVar (1 / u) (s j) / (1 / (1 / u)) := by
          rw [one_div_one_div]
          exact div_pos (mul_pos hγ (Real.exp_pos _)) hu0
        unfold ellOf
        rw [h1]
        have h6 : Real.sqrt (remVar (1 / u) (s j) / (1 / (1 / u))) ≤ 1 := by
          rw [Real.sqrt_le_left zero_le_one, one_pow]
          exact h2
        have h7 : 1 ≤ 1 / Real.sqrt (remVar (1 / u) (s j) / (1 / (1 / u))) :=
          (one_le_div (Real.sqrt_pos.2 h5)).2 h6
        linarith
      have hm : ur ≤ (stateData' (H0 ω) E (1 / u)
          (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)).m := by
        have h1 : (stateData' (H0 ω) E (1 / u)
            (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)).m = 1 / (1 / u) := rfl
        rw [h1, one_div_one_div]
        exact hur
      have hrt := hrate l (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j))
        m₀ e b (v₀ w) hsrc hm hell hgood
      have hmm : (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)).m = u := by
        have h1 : (stateData' (H0 ω) E (1 / u)
            (nativeX g (1 / u) n₀ (k₀ + j) ω, s j)).m = 1 / (1 / u) := rfl
        rw [h1, one_div_one_div]
      have hrV : (s (j + 1) - s j) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) =
          (s (j + 1) - s j) * V⁻¹ := by rw [Real.rpow_neg_one]
      have hcV : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) = V⁻¹ := Real.rpow_neg_one _
      refine ⟨hD1 w hw j hjK ω hω, fun z hz => ?_,
        rateF (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j))
          (realVec (v₀ w)),
        brF (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + j) ω, s j))
          (realVec (v₀ w)), ?_, ?_, hrt.2.2.1, ?_⟩
      · exact ((hmv1.1 z hz).2.2).trans_eq hcV
      · exact (hmv1.2.2.2.1).trans_eq hrV
      · exact (hmv1.2.2.2.2).trans_eq hrV
      · refine hrt.2.2.2.trans_eq ?_
        rw [hmm]
  -- the union of the directions
  set Fz : Set (GridSpace (Site l) n Ωs) := ⋃ j ∈ Finset.range K,
    E' ∩ {ω | drawAt ω (k₀ + j) ∉ gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))} with hFz
  have hFzle : (gridMeasure P).real Fz ≤ Real.exp (-u) * (gridMeasure P).real E' := by
    have hcardV : (Fintype.card (Site l) : ℝ) = V := by
      rw [Fintype.card_prod, ZMod.card, hVdef]
      push_cast
      ring
    exact dirPrefix_freeze P (k₀ := k₀) (K := K) (by omega) hV10 huV1 hcardV var
      (fun j hj => ⟨(hvar j hj).1, (hvar j hj).2.trans (hs_V96 j hj)⟩) hvsum hE'
  set A : (Fin q → ℝ) → Set (GridSpace (Site l) n Ωs) := fun w => E' ∩ {ω |
    (∀ j < K, drawAt ω (k₀ + j) ∈ gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))) ∧
    (∀ j ≤ K, ω ∈ Gd (k₀ + j)) ∧
    2 * (Real.exp (-((s K - s 0) / 3)) * w₀ + ∑ i ∈ Finset.range K,
      Real.exp (-((s K - s (i + 1)) / 3)) * ((s (i + 1) - s i) *
        (Cr * Rq (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + i) ω, s i))
          (realVec (v₀ w)) + u⁻¹ ^ 10))) <
      Real.sqrt (Fq (stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + K) ω, s K))
        (realVec (v₀ w)) + (u⁻¹ ^ 10) ^ 2)} with hA
  have hincl : E' ∩ {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
        ∃ v : Fin q → ℝ, ∑ i, v i ^ 2 = 1 ∧
          C * (u ^ (-(4 : ℝ)) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v) <
            Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₁ ω) (colVec S₀ v))} ⊆
      Fz ∪ ⋃ w ∈ Nt, A w := by
    rintro ω ⟨hE, hgo, hy, v, hv1, hlt⟩
    by_cases hfr : ∃ j < K, drawAt ω (k₀ + j) ∉ gaussFreezeSet (var j ^ (-(1 / 12) : ℝ))
    · obtain ⟨j, hj, hj'⟩ := hfr
      exact Or.inl (Set.mem_biUnion (Finset.mem_range.2 hj) ⟨hE, hj'⟩)
    have hfr' : ∀ j < K, drawAt ω (k₀ + j) ∈ gaussFreezeSet (var j ^ (-(1 / 12) : ℝ)) :=
      fun j hj => by
        by_contra hc
        exact hfr ⟨j, hj, hc⟩
    have hG : ∀ j ≤ K, ω ∈ Gd (k₀ + j) := by
      intro j hj i hi1 hi2
      have hik : i ≤ k₁ := by omega
      exact ⟨hgo i hi1 hik, hy i hi1 hik⟩
    obtain ⟨w, hw, hvw⟩ := hNtnet v hv1
    refine Or.inr (Set.mem_biUnion hw ⟨hE, hfr', hG, ?_⟩)
    by_contra hcon
    rw [not_lt] at hcon
    -- the deterministic bound
    obtain ⟨-, hgoodK, hyK, hsrcK⟩ := hnode K le_rfl ω (hG K le_rfl)
    set dK := stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + K) ω, s K) with hdK
    set d : ℕ → RespData l := fun i =>
      stateData' (H0 ω) E (1 / u) (nativeX g (1 / u) n₀ (k₀ + i) ω, s i) with hd
    set t : ℝ := u⁻¹ with ht
    have ht0 : 0 < t := inv_pos.2 hu0
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ hu1
    have hut : u * t = 1 := mul_inv_cancel₀ hu0.ne'
    set x : Site l → ℝ := S₀ *ᵥ v with hx
    set y : Site l → ℝ := S₀ *ᵥ w with hy'
    have hcolx : colVec S₀ v = realVec x := rfl
    have hcoly : colVec S₀ w = realVec y := rfl
    have hvu : (2 * Real.sqrt q) • v₀ w = y := by
      simp only [hv₀]
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have hxy : x = y + S₀ *ᵥ (v - w) := by
      rw [mulVec_sub]
      abel
    have h2q : (2 * Real.sqrt q) ^ 2 = 4 * q := by
      rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ q)]
      ring
    -- the weights of the convolution
    set wt : ℕ → ℝ := fun i => (s (i + 1) - s i) * Real.exp (-((s K - s i) / 3)) with hwt
    have hwt0 : ∀ i < K, 0 ≤ wt i := fun i hi =>
      mul_nonneg (sub_pos.2 (hs_lt i hi)).le (Real.exp_pos _).le
    have hwtsum : ∑ i ∈ Finset.range K, wt i ≤ 3 := dirPrefix_weight s K
    have hconv : ∀ z : Fin q → ℝ, dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω z =
        ∑ i ∈ Finset.range K, wt i * Rq (d i) (colVec S₀ z) := by
      intro z
      rw [← hK, dirPrefix_conv_eq]
      rfl
    have hconv0 : ∀ z : Fin q → ℝ, 0 ≤ dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω z := by
      intro z
      rw [hconv]
      exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (hwt0 i (Finset.mem_range.1 hi)) (dirPrefix_Rq_nonneg _ _)
    have hqt : (q : ℝ) * t ^ 6 ≤ t ^ 4 := by
      have h1 : (q : ℝ) * t ^ 6 ≤ u * t ^ 6 := mul_le_mul_of_nonneg_right hqu (pow_nonneg ht0.le 6)
      have h2 : u * t ^ 6 = t ^ 5 := by
        rw [show u * t ^ 6 = (u * t) * t ^ 5 by ring, hut, one_mul]
      have h3 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      linarith
    have hqt8 : (q : ℝ) * t ^ 8 ≤ t ^ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by norm_num : 6 ≤ 8))
        (by linarith : (0 : ℝ) ≤ q)).trans hqt
    -- the net error
    have hl1 : ∑ z, |(S₀ *ᵥ (v - w)) z| ≤ q / M :=
      (hsum_le _).trans (by simpa only [Pi.sub_apply] using hvw)
    have hl2 : (∑ z, |(S₀ *ᵥ (v - w)) z|) ^ 2 ≤ q * t ^ 8 := by
      refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 2).trans ?_
      rw [div_pow, div_le_iff₀ (pow_pos hM0' 2)]
      have h1 := mul_le_mul_of_nonneg_left hMsq
        (mul_nonneg (show (0 : ℝ) ≤ q by linarith) (pow_nonneg ht0.le 8))
      have h2 : q * t ^ 8 * (q * u ^ 8) = (q : ℝ) ^ 2 * (u * t) ^ 8 := by ring
      rw [h2, hut, one_pow, mul_one] at h1
      exact h1
    have hmassK := dirPrefix_mass hsrcK
    have hFqe : Real.sqrt (Fq dK (realVec (S₀ *ᵥ (v - w)))) ≤ sF * (q * t ^ 8) := by
      have h1 := dirPrefix_Fq_le hsrcK hyK hK0 (hJ0 _ hgoodK) (S₀ *ᵥ (v - w))
      have h2 : Real.sqrt (Fq dK (realVec (S₀ *ᵥ (v - w)))) ≤
          sF * (∑ z, |(S₀ *ᵥ (v - w)) z|) ^ 2 := by
        rw [Real.sqrt_le_left (mul_nonneg hsF0 (sq_nonneg _))]
        refine h1.trans_eq ?_
        rw [mul_pow, hsF, Real.sq_sqrt hFb]
        ring
      exact h2.trans (mul_le_mul_of_nonneg_left hl2 hsF0)
    -- the source of the net direction
    have hconvw : dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w ≤
        2 * dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v + 6 * Y * (q * t ^ 8) := by
      have h1 : ∀ i < K, Rq (d i) (colVec S₀ w) ≤
          2 * Rq (d i) (colVec S₀ v) + 2 * (Y * (q * t ^ 8)) := by
        intro i hi
        obtain ⟨-, -, hyi, hsrci⟩ := hnode i hi.le ω (hG i hi.le)
        have h2 : y = x + (-1 : ℝ) • (S₀ *ᵥ (v - w)) := by
          rw [hxy, neg_one_smul]
          abel
        rw [hcoly, hcolx, h2]
        refine (dirPrefix_Rq_add _ _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
          two_pos.le))
        rw [dirPrefix_Rq_smul, neg_one_sq, one_mul]
        exact (dirPrefix_Rq_le hsrci hyi _).trans
          (mul_le_mul_of_nonneg_left hl2 (by linarith))
      rw [hconv, hconv]
      have h3 : ∑ i ∈ Finset.range K, wt i * Rq (d i) (colVec S₀ w) ≤
          ∑ i ∈ Finset.range K, (2 * (wt i * Rq (d i) (colVec S₀ v)) +
            wt i * (2 * (Y * (q * t ^ 8)))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h4 := mul_le_mul_of_nonneg_left (h1 i (Finset.mem_range.1 hi))
          (hwt0 i (Finset.mem_range.1 hi))
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h3
      have h5 : (∑ i ∈ Finset.range K, wt i) * (2 * (Y * (q * t ^ 8))) ≤
          3 * (2 * (Y * (q * t ^ 8))) :=
        mul_le_mul_of_nonneg_right hwtsum (mul_nonneg two_pos.le (mul_nonneg (by linarith)
          (mul_nonneg (by linarith) (pow_nonneg ht0.le 8))))
      linarith
    -- the fourth norm of the net direction
    have hFw : Real.sqrt (Fq dK (realVec y)) ≤
        C₁ * (t ^ 4 + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w) := by
      set Wk : ℝ := Real.exp (-((s K - s 0) / 3)) * w₀ + ∑ i ∈ Finset.range K,
        Real.exp (-((s K - s (i + 1)) / 3)) * ((s (i + 1) - s i) *
          (Cr * Rq (d i) (realVec (v₀ w)) + u⁻¹ ^ 10)) with hWk
      have h1 : Real.sqrt (Fq dK (realVec y)) = 4 * q * Real.sqrt (Fq dK (realVec (v₀ w))) := by
        rw [← hvu, dirPrefix_Fq_smul]
        have e1 : (2 * Real.sqrt q) ^ 4 = (4 * (q : ℝ)) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2q]
        rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have h2 : Real.sqrt (Fq dK (realVec (v₀ w))) ≤ 2 * Wk :=
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans hcon
      have h3 : Wk ≤ t ^ 6 * w₀ + 2 * Cr * (∑ i ∈ Finset.range K,
          wt i * Rq (d i) (realVec (v₀ w))) + 20 * Real.log u * t ^ 10 := by
        have h4 : Real.exp (-((s K - s 0) / 3)) ≤ t ^ 6 := by
          have e1 : t = Real.exp (-Real.log u) := by rw [Real.exp_neg, Real.exp_log hu0]
          rw [e1, ← Real.exp_natCast_mul, hs_len]
          refine Real.exp_le_exp.2 ?_
          push_cast
          linarith
        have h5 : ∀ i ∈ Finset.range K, Real.exp (-((s K - s (i + 1)) / 3)) *
              ((s (i + 1) - s i) * (Cr * Rq (d i) (realVec (v₀ w)) + u⁻¹ ^ 10)) ≤
            2 * Cr * (wt i * Rq (d i) (realVec (v₀ w))) + (s (i + 1) - s i) * t ^ 10 := by
          intro i hi
          have hi' := Finset.mem_range.1 hi
          have hh0 : 0 ≤ s (i + 1) - s i := (sub_pos.2 (hs_lt i hi')).le
          have hh1 : s (i + 1) - s i ≤ 1 := (hs_inv i hi').trans (inv_le_one_of_one_le₀ hV1)
          have h6 : s (i + 1) ≤ s K := by
            have := htm (k₀ + (i + 1)) (k₀ + K) (by omega)
            simpa only [hsdef] using this
          have h7 : Real.exp (-((s K - s (i + 1)) / 3)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by linarith)
          have h8 : Real.exp (-((s K - s (i + 1)) / 3)) ≤ 2 * Real.exp (-((s K - s i) / 3)) := by
            have e1 : Real.exp (-((s K - s (i + 1)) / 3)) =
                Real.exp ((s (i + 1) - s i) / 3) * Real.exp (-((s K - s i) / 3)) := by
              rw [← Real.exp_add]
              ring_nf
            have h9 : Real.exp ((s (i + 1) - s i) / 3) ≤ 2 := by
              have h10 := Real.abs_exp_sub_one_sub_id_le (x := (s (i + 1) - s i) / 3)
                (by rw [abs_of_nonneg (by linarith)]; linarith)
              have h11 := (abs_le.1 h10).2
              have h12 : ((s (i + 1) - s i) / 3) ^ 2 ≤ (1 / 3) ^ 2 :=
                pow_le_pow_left₀ (by linarith) (by linarith) 2
              nlinarith
            rw [e1]
            exact mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le
          have hR0 := dirPrefix_Rq_nonneg (d i) (realVec (v₀ w))
          have ht10 : 0 ≤ t ^ 10 := pow_nonneg ht0.le 10
          have h13 : Real.exp (-((s K - s (i + 1)) / 3)) *
              ((s (i + 1) - s i) * (Cr * Rq (d i) (realVec (v₀ w)))) ≤
              2 * Cr * (wt i * Rq (d i) (realVec (v₀ w))) := by
            refine (mul_le_mul_of_nonneg_right h8 (mul_nonneg hh0 (mul_nonneg hCr.le hR0))).trans_eq
              ?_
            simp only [hwt]
            ring
          have h14 : Real.exp (-((s K - s (i + 1)) / 3)) * ((s (i + 1) - s i) * t ^ 10) ≤
              (s (i + 1) - s i) * t ^ 10 :=
            mul_le_of_le_one_left (mul_nonneg hh0 ht10) h7
          have e2 : u⁻¹ = t := rfl
          rw [e2, mul_add, mul_add]
          linarith
        have h15 := Finset.sum_le_sum h5
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_range_sub,
          hs_len] at h15
        have h16 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ w₀ by rw [hw₀def]; linarith)
        rw [hWk]
        linarith
      have h17 : dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w =
          4 * q * ∑ i ∈ Finset.range K, wt i * Rq (d i) (realVec (v₀ w)) := by
        rw [hconv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoly, ← hvu, dirPrefix_Rq_smul, h2q]
        ring
      have h18 : 0 ≤ ∑ i ∈ Finset.range K, wt i * Rq (d i) (realVec (v₀ w)) :=
        Finset.sum_nonneg fun i hi =>
          mul_nonneg (hwt0 i (Finset.mem_range.1 hi)) (dirPrefix_Rq_nonneg _ _)
      have h19 : (q : ℝ) * Real.log u * t ^ 10 ≤ t ^ 4 := by
        have h20 : Real.log u ≤ u := Real.log_le_self hu0.le
        have h21 : (q : ℝ) * Real.log u * t ^ 10 ≤ u * u * t ^ 10 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hqu h20 hlog0 hu0.le) (pow_nonneg ht0.le 10)
        have h22 : u * u * t ^ 10 = t ^ 8 := by
          rw [show u * u * t ^ 10 = (u * t) ^ 2 * t ^ 8 by ring, hut, one_pow, one_mul]
        have h23 : t ^ 8 ≤ t ^ 4 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
        linarith
      have h24 : Real.sqrt (Fq dK (realVec y)) ≤ 8 * w₀ * (q * t ^ 6) +
          4 * Cr * (4 * q * ∑ i ∈ Finset.range K, wt i * Rq (d i) (realVec (v₀ w))) +
          160 * (q * Real.log u * t ^ 10) := by
        rw [h1]
        have h25 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 two_pos.le))
          (show (0 : ℝ) ≤ 4 * q by positivity)
        refine h25.trans_eq ?_
        ring
      have h26 : 8 * w₀ * (q * t ^ 6) ≤ 8 * w₀ * t ^ 4 :=
        mul_le_mul_of_nonneg_left hqt (by rw [hw₀def]; linarith)
      have h27 : 4 * Cr * (4 * q * ∑ i ∈ Finset.range K, wt i * Rq (d i) (realVec (v₀ w))) ≤
          C₁ * dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w := by
        rw [h17]
        exact mul_le_mul_of_nonneg_right hC1b (mul_nonneg (by positivity) h18)
      have h28 : (8 * w₀ + 160) * t ^ 4 ≤ C₁ * t ^ 4 :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) hC1a) (pow_nonneg ht0.le 4)
      linarith
    -- the conclusion for `v`
    have hfinal : Real.sqrt (Fq dK (realVec x)) ≤
        C * (t ^ 4 + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v) := by
      have h1 : Real.sqrt (Fq dK (realVec x)) ≤ 2 * Real.sqrt (Fq dK (realVec y)) +
          2 * Real.sqrt (Fq dK (realVec (S₀ *ᵥ (v - w)))) := by
        rw [hxy]
        exact dirPrefix_sqrtFq_add hmassK _ _
      have h2 := hconv0 v
      have ht4 : (0 : ℝ) ≤ t ^ 4 := pow_nonneg ht0.le 4
      have h3 : C₁ * (t ^ 4 + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w) ≤
          C₁ * (t ^ 4 + (2 * dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v + 6 * Y * t ^ 4)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (hconvw.trans ?_)) hC10
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hqt8 (by linarith))
      have h4 : sF * (q * t ^ 8) ≤ sF * t ^ 4 := mul_le_mul_of_nonneg_left hqt8 hsF0
      have h5 : (2 * C₁ * (1 + 6 * Y) + 2 * sF) * t ^ 4 ≤ C * t ^ 4 :=
        mul_le_mul_of_nonneg_right hCa ht4
      have h6 : 4 * C₁ * dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v ≤
          C * dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v := mul_le_mul_of_nonneg_right hCb h2
      linarith [h1, hFw, h3, hFqe, h4]
    have ht4 : u ^ (-(4 : ℝ)) = t ^ 4 := by
      rw [ht, Real.rpow_neg hu0.le, inv_pow]
      norm_num
    have hstate : nodeSt g u E n₀ (H0 ω) k₁ ω = dK := by
      simp only [hdK, nodeSt, nodePt, hK, hsdef]
    rw [ht4, hstate, hcolx] at hlt
    exact absurd hfinal (not_le.2 hlt)
  have hfin : (gridMeasure P).real (E' ∩ {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
        ∃ v : Fin q → ℝ, ∑ i, v i ^ 2 = 1 ∧
          C * (u ^ (-(4 : ℝ)) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v) <
            Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₁ ω) (colVec S₀ v))}) ≤
      Real.exp (-(u / (1 + Real.log u) ^ C)) * (gridMeasure P).real E' := by
    refine (measureReal_mono hincl).trans ((measureReal_union_le _ _).trans ?_)
    have h1 : (gridMeasure P).real (⋃ w ∈ Nt, A w) ≤
        Nt.card * (2 * Real.exp (-(u / (κ₂ * Real.log u))) * (gridMeasure P).real E') := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => 2 * Real.exp (-(u / (κ₂ * Real.log u))) *
        (gridMeasure P).real E') fun w hw => hprob w hw).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine (add_le_add hFzle h1).trans ?_
    have h2 := dirPrefix_count (c := κ₂) (C := C) (q := q) (Nn := Nt.card) hu10 hκ₂0 hC4 hq98
      hlog4 hlog2 hcard
    have h3 := mul_le_mul_of_nonneg_right h2 (measureReal_nonneg (μ := gridMeasure P) (s := E'))
    refine le_trans (le_of_eq ?_) h3
    ring
  have h1 := ENNReal.ofReal_le_ofReal hfin
  rwa [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ofReal_measureReal (measure_ne_top _ _)] at h1

/-! ### The retained span -/

/-- The integrated form at a positive solution: `S₀ᵗ(Im G)S₀` is positive semidefinite and its
quadratic form is `D_a`. -/
private theorem dirPrefix_gram {l q : ℕ} [NeZero l] {d : RespData l} (hd : Stage.SrcRoot d)
    (S₀ : Matrix (Site l) (Fin q) ℝ) : (Stage.srcGram d S₀).PosSemidef ∧
      ∀ v : Fin q → ℝ, v ⬝ᵥ (Stage.srcGram d S₀ *ᵥ v) = Rq d (colVec S₀ v) := by
  have h1 : ∀ v : Fin q → ℝ, v ⬝ᵥ (Stage.srcGram d S₀ *ᵥ v) = Rq d (colVec S₀ v) := by
    intro v
    have h2 : colVec S₀ v = realVec (S₀ *ᵥ v) := rfl
    rw [h2, dirPrefix_ward hd]
    unfold Stage.srcGram
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsym : (d.G.map Complex.im)ᵀ = d.G.map Complex.im := by
    rw [← transpose_map, dirPrefix_sym hd]
  have hH : (Stage.srcGram d S₀).IsHermitian := by
    unfold Stage.srcGram
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, hsym, Matrix.mul_assoc]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_, h1⟩
  rw [star_trivial, h1]
  exact dirPrefix_Rq_nonneg _ _

/-- The thresholds on `u` of the retained span. -/
private theorem dirPrefix_thresh_span (A a : ℝ) (ha : 1 ≤ a) :
    ∃ u₁ : ℝ, ∀ u : ℝ, u₁ ≤ u →
      10 ≤ u ∧ A ≤ Real.log u ∧ 2 * Real.log 2 * (1 + Real.log u) ^ a ≤ u := by
  set r : ℝ := 1 / (2 * a) with hr
  have hr0 : 0 < r := by positivity
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ r) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hr0).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ (-r)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hr0
  have h3 : ∀ᶠ x : ℝ in Filter.atTop,
      10 ≤ x ∧ A ≤ Real.log x ∧ 2 * Real.log 2 * (1 + Real.log x) ^ a ≤ x := by
    filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      h2.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      Filter.eventually_ge_atTop (10 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop A]
      with x h4 h5 h10 hA
    refine ⟨h10, hA, ?_⟩
    have hx0 : 0 < x := by linarith
    have hxr : 0 < x ^ r := Real.rpow_pos_of_pos hx0 _
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h6 : 1 + Real.log x ≤ x ^ r := by
      rw [div_lt_iff₀ hxr] at h4
      have h7 : x ^ (-r) * x ^ r = 1 := by
        rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
      have h8 := mul_le_mul_of_nonneg_right h5.le hxr.le
      rw [h7] at h8
      linarith
    have h9 : (1 + Real.log x) ^ a ≤ Real.sqrt x := by
      refine (Real.rpow_le_rpow (by linarith) h6 (by linarith)).trans_eq ?_
      rw [← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
      congr 1
      rw [hr]
      field_simp
    have h11 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    have h12 : 2 * Real.sqrt x ≤ x := by
      have h13 := mul_le_mul_of_nonneg_right h11 (Real.sqrt_nonneg x)
      rwa [Real.mul_self_sqrt hx0.le] at h13
    have h14 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    have h15 := mul_le_mul (show 2 * Real.log 2 ≤ 2 by linarith) h9
      (Real.rpow_nonneg (by linarith) _) two_pos.le
    exact h15.trans h12
  exact Filter.eventually_atTop.1 h3

/-- The retained span at `s₁`, §25.4 [sub:common-path-4]: a list with the Gram count at `s_w` has at
least `c₂q/log(2 + q)` directions with `D_a ≥ lo` and `B_a ≤ (1 + log u)^C D_a`, except for a joint
failure `exp(−u/(1 + log u)^C)`. -/
theorem span_prefix (p : GoodPar) (hp : 0 ∈ p.low) (hq : 0 ≤ p.q ∧ p.q < 1) (hk : 5 ≤ p.k)
    (κ Y c' : ℝ) (hY : 1 ≤ Y) (hc : 0 < c') :
    ∃ C Ag ε c₂ lo : ℝ, 0 < C ∧ 0 < ε ∧ 0 < c₂ ∧ 0 < lo ∧
    ∀ (l q n : ℕ) [NeZero l] (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (u h E T e b : ℝ) (m₀ : ℂ)
      (g : GridNodes n) (n₀ k₀ k₁ : ℕ)
      (H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ) (S₀ : Matrix (Site l) (Fin q) ℝ),
      NatScale ε l u h E T → g.MeshCond ((l : ℝ) ^ 2) Ag → n₀ ≤ k₀ → k₀ ≤ k₁ → k₁ ≤ n →
      physTime g h k₁ ≤ T → 0 ≤ physTime g h k₀ →
      physTime g h k₁ - physTime g h k₀ = 20 * Real.log u →
      StartOp κ k₀ H0 → ProbList u S₀ → b ≤ T →
      JointFailureBound (gridMeasure P) (gridPast k₀)
        {ω | GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c' ∧
          GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
          (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
            (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
          ¬ SpanOK (nodeSt g u E n₀ (H0 ω) k₁ ω) S₀ c₂ lo ((1 + Real.log u) ^ C)}
        (Real.exp (-(u / (1 + Real.log u) ^ C))) := by
  obtain ⟨Cg, Agg, εg, c₂g, hCg, hεg, hc₂g, hg⟩ := gram_prefix p hp hq hk κ Y c' hY hc
  obtain ⟨Cf, Agf, εf, hCf, hεf, hf⟩ := fourth_prefix p hp hq hk κ Y hY
  set A : ℝ := Cf * (1 + 6 * Y / c₂g) / c₂g with hA
  set a : ℝ := max (max Cg Cf) 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have haCg : Cg ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have haCf : Cf ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  set C : ℝ := a + 1 with hCdef
  obtain ⟨u₁, hu₁⟩ := dirPrefix_thresh_span A a ha1
  set ε : ℝ := min (min εg εf) (max u₁ 1)⁻¹ with hεdef
  have hε0 : 0 < ε :=
    lt_min (lt_min hεg hεf) (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))
  refine ⟨C, max Agg Agf, ε, c₂g / 2, c₂g, by linarith, hε0, half_pos hc₂g, hc₂g, ?_⟩
  intro l q n _ Ωs _ P _ u h E T e b m₀ g n₀ k₀ k₁ H0 S₀ hN hmeshc h0 h01 h1n hT hk0 hlen
    hstart hlist hbT E' hE'
  have huu : u₁ ≤ u := by
    have h1 : 1 / (max u₁ 1)⁻¹ ≤ 1 / ε := one_div_le_one_div_of_le hε0 (min_le_right _ _)
    rw [one_div, inv_inv] at h1
    exact (le_max_left _ _).trans (h1.trans hN.large)
  obtain ⟨hu10, hAlog, h2a⟩ := hu₁ u huu
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hu10
  have hT0 : 0 ≤ T := (mul_nonneg_iff_of_pos_left hε0).1 (hlog0.trans hN.log_small)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne l))
  have hmg : g.MeshCond ((l : ℝ) ^ 2) Agg :=
    le_trans hmeshc (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_left _ _)))
  have hmf : g.MeshCond ((l : ℝ) ^ 2) Agf :=
    le_trans hmeshc (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_right _ _)))
  have hgr := hg l q n Ωs P u h E T e b m₀ g n₀ k₀ k₁ H0 S₀
    (hN.mono hε0 ((min_le_left _ _).trans (min_le_left _ _)) hT0) hmg h0 h01 h1n hT hk0 hlen.le
    hstart hlist hbT E' hE'
  have hfr := hf l q n Ωs P u h E T e b m₀ g n₀ k₀ k₁ H0 S₀
    (hN.mono hε0 ((min_le_left _ _).trans (min_le_right _ _)) hT0) hmf h0 h01 h1n hT hk0 hlen
    hstart hlist hbT E' hE'
  have hreal : ∀ ω, RealSym (H0 ω) := fun ω => (hstart.2 ω).1
  have hγ : 0 < 1 / u := one_div_pos.2 hu0
  -- the scales of the list
  have hq1 : 1 ≤ q := hlist.1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqu : (q : ℝ) ≤ u := by
    refine hlist.2.1.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hu1 (show (0.98 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  set L : ℝ := 1 + Real.log u with hL
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlq0 : 0 < Real.log (2 + q) := Real.log_pos (by linarith)
  have hlqL : Real.log (2 + q) ≤ L := by
    have h1 : Real.log (2 + q) ≤ Real.log (2 * u) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * u) = Real.log 2 + Real.log u :=
      Real.log_mul two_ne_zero hu0.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    linarith
  -- the span at the end of the interval
  have hincl : E' ∩ {ω | GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c' ∧
        GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
        ¬ SpanOK (nodeSt g u E n₀ (H0 ω) k₁ ω) S₀ (c₂g / 2) c₂g (L ^ C)} ⊆
      (E' ∩ {ω | GramCount (nodeSt g u E n₀ (H0 ω) k₀ ω) S₀ c' ∧
        GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
        ¬ ∀ j, k₀ ≤ j → j ≤ k₁ → GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂g}) ∪
      (E' ∩ {ω | GoodOn p m₀ e b g u E n₀ (H0 ω) k₀ k₁ ω ∧
        (∀ j, k₀ ≤ j → j ≤ k₁ → ∀ x, Y⁻¹ ≤ (nodeSt g u E n₀ (H0 ω) j ω).y x ∧
          (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y) ∧
        ∃ v : Fin q → ℝ, ∑ i, v i ^ 2 = 1 ∧
          Cf * (u ^ (-(4 : ℝ)) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v) <
            Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₁ ω) (colVec S₀ v))}) := by
    rintro ω ⟨hE, hGC, hgo, hy, hnot⟩
    by_cases hgram : ∀ j, k₀ ≤ j → j ≤ k₁ → GramCount (nodeSt g u E n₀ (H0 ω) j ω) S₀ c₂g
    swap
    · exact Or.inl ⟨hE, hGC, hgo, hy, hgram⟩
    refine Or.inr ⟨hE, hgo, hy, ?_⟩
    by_contra hcon
    refine hnot ?_
    have hfourth : ∀ v : Fin q → ℝ, ∑ i, v i ^ 2 = 1 →
        Real.sqrt (Fq (nodeSt g u E n₀ (H0 ω) k₁ ω) (colVec S₀ v)) ≤
          Cf * (u ^ (-(4 : ℝ)) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω v) := fun v hv => by
      by_contra hc'
      exact hcon ⟨v, hv, not_le.1 hc'⟩
    -- the states of the interval
    have hsrc : ∀ j, k₀ ≤ j → j ≤ k₁ → Stage.SrcRoot (nodeSt g u E n₀ (H0 ω) j ω) ∧
        ∀ x, (nodeSt g u E n₀ (H0 ω) j ω).y x ≤ Y := by
      intro j h1 h2
      refine ⟨?_, fun x => (hy j h1 h2 x).2⟩
      exact dirPrefix_src (hreal ω) hγ (hgo j h1 h2).1
    set K : ℕ := k₁ - k₀ with hKdef
    have hK : k₀ + K = k₁ := by omega
    set s : ℕ → ℝ := fun j => gridTime g (k₀ + j) with hsdef
    set d : ℕ → RespData l := fun i => nodeSt g u E n₀ (H0 ω) (k₀ + i) ω with hd
    set wt : ℕ → ℝ := fun i => (s (i + 1) - s i) * Real.exp (-((s K - s i) / 3)) with hwt
    have hwt0 : ∀ i, 0 ≤ wt i := fun i =>
      mul_nonneg (sub_nonneg.2 (gridTime_mono g (by omega))) (Real.exp_pos _).le
    have hwtsum : ∑ i ∈ Finset.range K, wt i ≤ 3 := dirPrefix_weight s K
    have hconv : ∀ z : Fin q → ℝ, dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω z =
        ∑ i ∈ Finset.range K, wt i * Rq (d i) (colVec S₀ z) := by
      intro z
      rw [← hK, dirPrefix_conv_eq]
    have hdi : ∀ i ∈ Finset.range K, Stage.SrcRoot (d i) ∧ ∀ x, (d i).y x ≤ Y := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      exact hsrc (k₀ + i) (Nat.le_add_right _ _) (by omega)
    set dK : RespData l := nodeSt g u E n₀ (H0 ω) k₁ ω with hdK
    obtain ⟨hsrcK, -⟩ := hsrc k₁ h01 le_rfl
    have hsrcK' : Stage.SrcRoot dK := hsrcK
    obtain ⟨hY0, hY0q⟩ := dirPrefix_gram hsrcK' S₀
    set M : Matrix (Fin q) (Fin q) ℝ := ∑ i ∈ Finset.range K, wt i • Stage.srcGram (d i) S₀
      with hM
    have hMpsd : M.PosSemidef :=
      Matrix.posSemidef_sum _ fun i hi => (dirPrefix_gram (hdi i hi).1 S₀).1.smul (hwt0 i)
    have hMq : ∀ z : Fin q → ℝ, z ⬝ᵥ (M *ᵥ z) = dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω z := by
      intro z
      rw [hconv, hM, sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, (dirPrefix_gram (hdi i hi).1 S₀).2]
    have hMtr : M.trace ≤ 3 * (q * Y) := by
      have h1 : ∀ i ∈ Finset.range K, (Stage.srcGram (d i) S₀).trace ≤ q * Y := by
        intro i hi
        have h2 : (Stage.srcGram (d i) S₀).trace =
            ∑ a, Rq (d i) (colVec S₀ (Pi.single a 1)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← (dirPrefix_gram (hdi i hi).1 S₀).2, mulVec_single_one, single_one_dotProduct]
          rfl
        rw [h2]
        exact list_trace (hdi i hi).1 hlist.2.2.1 hlist.2.2.2 (hdi i hi).2
      have h3 : M.trace = ∑ i ∈ Finset.range K, wt i * (Stage.srcGram (d i) S₀).trace := by
        rw [hM, trace_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [trace_smul, smul_eq_mul]
      rw [h3]
      refine (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (h1 i hi) (hwt0 i)).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hwtsum (mul_nonneg (by linarith) (by linarith))
    -- the space of low trace
    set N : ℕ := Fintype.card {i // c₂g ≤ hY0.isHermitian.eigenvalues i} with hNdef
    have hNlow : c₂g * (q / Real.log (2 + q)) ≤ N :=
      hgram k₁ h01 le_rfl hY0.isHermitian
    have hqlog : 0 < (q : ℝ) / Real.log (2 + q) := div_pos (by linarith) hlq0
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (mul_pos hc₂g hqlog) hNlow
    obtain ⟨r, D, hr, hD, hDb⟩ := span_of_trace hY0 hMpsd (N := N) (δ := (N : ℝ) / 2)
      (half_pos hNpos) hc₂g le_rfl hMtr
    refine ⟨r, D, ?_, hD, fun v => ?_⟩
    · have h1 : c₂g / 2 * (q / Real.log (2 + q)) ≤ (N : ℝ) / 2 := by
        linear_combination (1 / 2 : ℝ) * hNlow
      exact h1.trans (by linarith)
    have hcol : colVec (S₀ * D) v = colVec S₀ (D *ᵥ v) := by
      funext x
      simp only [colVec, mulVec_mulVec]
    rw [hcol]
    set w : Fin q → ℝ := D *ᵥ v with hw
    obtain ⟨hlow, hhigh⟩ := hDb v
    have hwv : ∑ i, w i ^ 2 = ∑ j, v j ^ 2 := by
      have h1 : w ⬝ᵥ w = v ⬝ᵥ v := by
        rw [hw, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hD, one_mulVec]
      simpa only [dotProduct, sq] using h1
    have hv0 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hRlow : c₂g * ∑ j, v j ^ 2 ≤ Rq dK (colVec S₀ w) := hlow.trans_eq (hY0q w)
    refine ⟨hRlow, ?_⟩
    have hconvw : dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w ≤ 6 * Y * L / c₂g * ∑ j, v j ^ 2 := by
      rw [← hMq]
      refine hhigh.trans (mul_le_mul_of_nonneg_right ?_ hv0)
      have h1 : 3 * (q * Y) / ((N : ℝ) / 2) = 6 * Y * q / N := by
        field_simp
        ring
      rw [h1, div_le_div_iff₀ hNpos hc₂g]
      have h2 : c₂g * q ≤ N * Real.log (2 + q) := by
        have h3 := mul_le_mul_of_nonneg_right hNlow hlq0.le
        have h4 : c₂g * (q / Real.log (2 + q)) * Real.log (2 + q) = c₂g * q := by
          field_simp
        rwa [h4] at h3
      have h5 : c₂g * q ≤ N * L := h2.trans (mul_le_mul_of_nonneg_left hlqL hNpos.le)
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 6 * Y by linarith)
      linear_combination h6
    -- the fourth norm, by homogeneity
    have hfw : Real.sqrt (Fq dK (colVec S₀ w)) ≤
        Cf * (u ^ (-(4 : ℝ)) * (∑ j, v j ^ 2) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w) := by
      rw [← hwv]
      have hcolw : ∀ z : Fin q → ℝ, colVec S₀ z = realVec (S₀ *ᵥ z) := fun z => rfl
      by_cases hz : ∑ i, w i ^ 2 = 0
      · have h1 : w = 0 := by
          funext i
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 hz i
            (Finset.mem_univ i)
          exact pow_eq_zero_iff two_ne_zero |>.1 h2
        have h3 : Fq dK (colVec S₀ w) = 0 := by
          have h4 := dirPrefix_Fq_smul dK 0 (S₀ *ᵥ w)
          rw [zero_pow four_ne_zero, zero_mul, zero_smul] at h4
          rw [hcolw, h1, mulVec_zero]
          exact h4
        rw [h3, Real.sqrt_zero, hz, mul_zero, zero_add]
        refine mul_nonneg hCf.le ?_
        rw [← hMq]
        have h5 := hMpsd.dotProduct_mulVec_nonneg w
        rwa [star_trivial] at h5
      set τ : ℝ := Real.sqrt (∑ i, w i ^ 2) with hτ
      have hS0 : 0 < ∑ i, w i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hz)
      have hτ0 : 0 < τ := Real.sqrt_pos.2 hS0
      have hτ2 : τ ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt hS0.le
      set w₁ : Fin q → ℝ := τ⁻¹ • w with hw₁
      have h1 : ∑ i, w₁ i ^ 2 = 1 := by
        simp only [hw₁, Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [← Finset.mul_sum, ← hτ2, inv_pow, inv_mul_cancel₀ (pow_pos hτ0 2).ne']
      have h2 : w = τ • w₁ := by
        rw [hw₁, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul]
      have h3 : S₀ *ᵥ w = τ • (S₀ *ᵥ w₁) := by rw [h2, mulVec_smul]
      have h4 : Real.sqrt (Fq dK (colVec S₀ w)) = τ ^ 2 * Real.sqrt (Fq dK (colVec S₀ w₁)) := by
        rw [hcolw, h3, dirPrefix_Fq_smul, ← hcolw,
          show τ ^ 4 = (τ ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (sq_nonneg _)]
      have h5 : dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w =
          τ ^ 2 * dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w₁ := by
        rw [hconv, hconv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcolw, hcolw, h3, dirPrefix_Rq_smul]
        ring
      have h6 := mul_le_mul_of_nonneg_left (hfourth w₁ h1) (sq_nonneg τ)
      rw [h4, h5, ← hτ2]
      linear_combination h6
    have hu4 : u ^ (-(4 : ℝ)) ≤ L := by
      have h1 : u ^ (-(4 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hu0.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 (by norm_num))
      linarith
    have hfin : Real.sqrt (Fq dK (colVec S₀ w)) ≤ Cf * (1 + 6 * Y / c₂g) * L * ∑ j, v j ^ 2 := by
      refine hfw.trans ?_
      have h1 := mul_le_mul_of_nonneg_right hu4 hv0
      have h2 : Cf * (u ^ (-(4 : ℝ)) * (∑ j, v j ^ 2) + dirConv g u E n₀ (H0 ω) k₀ k₁ S₀ ω w) ≤
          Cf * (L * (∑ j, v j ^ 2) + 6 * Y * L / c₂g * (∑ j, v j ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 hconvw) hCf.le
      refine h2.trans_eq ?_
      field_simp
    have hH : A * L ≤ L ^ C := by
      have h1 : A * L ≤ L ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (le_trans hAlog (by linarith)) hL0.le
      have h2 : L ^ 2 ≤ L ^ C := by
        have h3 : L ^ (2 : ℝ) = L ^ 2 := by exact_mod_cast Real.rpow_natCast L 2
        rw [← h3]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact h1.trans h2
    refine hfin.trans ?_
    have h1 : Cf * (1 + 6 * Y / c₂g) * L * ∑ j, v j ^ 2 = A * L * (c₂g * ∑ j, v j ^ 2) := by
      rw [hA]
      field_simp
    rw [h1]
    exact mul_le_mul hH hRlow (mul_nonneg hc₂g.le hv0) (Real.rpow_nonneg hL0.le _)
  -- the two failures
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans
    ((add_le_add hgr hfr).trans ?_))
  rw [← add_mul]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmono : ∀ c : ℝ, c ≤ a → Real.exp (-(u / L ^ c)) ≤ Real.exp (-(u / L ^ a)) := by
    intro c hca
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left hu0.le (Real.rpow_pos_of_pos hL0 _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hca)
  refine (add_le_add (hmono Cg haCg) (hmono Cf haCf)).trans ?_
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL0 _
  have hz : u / L ^ C ≤ u / L ^ a / 2 := by
    have h1 : L ^ C = L ^ a * L := by rw [hCdef, Real.rpow_add_one hL0.ne']
    rw [h1, ← div_div]
    exact div_le_div_of_nonneg_left (div_nonneg hu0.le hLa.le) two_pos hL2
  have hlog2 : Real.log 2 ≤ u / L ^ a / 2 := by
    rw [le_div_iff₀ two_pos, le_div_iff₀ hLa]
    linear_combination h2a
  have h2 : Real.exp (-(u / L ^ a)) + Real.exp (-(u / L ^ a)) =
      Real.exp (-(u / L ^ a) + Real.log 2) := by
    rw [Real.exp_add, Real.exp_log two_pos, mul_two]
  rw [h2]
  exact Real.exp_le_exp.2 (by linarith)

end AndersonEdge
